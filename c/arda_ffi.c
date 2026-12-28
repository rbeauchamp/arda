#define _DEFAULT_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <unistd.h>
#include <sqlite3.h>
#include <lean/lean.h>

typedef struct { sqlite3 *db; } arda_db_t;
typedef struct { int fd; } arda_lock_t;

static lean_external_class *g_db_class = NULL;
static lean_external_class *g_lock_class = NULL;

static void arda_noop_foreach(void *p, b_lean_obj_arg f) { (void)p; (void)f; }

static void arda_db_finalize(void *p) {
    arda_db_t *h = (arda_db_t *)p;
    if (h) { if (h->db) { sqlite3_close_v2(h->db); h->db = NULL; } free(h); }
}

static void arda_lock_finalize(void *p) {
    arda_lock_t *h = (arda_lock_t *)p;
    if (h) { if (h->fd >= 0) { (void)flock(h->fd, LOCK_UN); (void)close(h->fd); h->fd = -1; } free(h); }
}

static lean_obj_res io_err_msg(const char *msg) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg ? msg : "ffi error")));
}

static lean_obj_res io_err_join(const char *prefix, const char *detail) {
    char buf[384];
    size_t plen = prefix ? strlen(prefix) : 0, dlen = detail ? strlen(detail) : 0, pos = 0;
    if (plen > 160) plen = 160;
    if (plen > 0) { memcpy(buf, prefix, plen); pos = plen; buf[pos++] = ':'; buf[pos++] = ' '; }
    if (dlen > sizeof(buf) - pos - 1) dlen = sizeof(buf) - pos - 1;
    if (dlen > 0) { memcpy(buf + pos, detail, dlen); pos += dlen; }
    buf[pos] = '\0';
    return io_err_msg(buf);
}

static lean_obj_res io_err_sqlite(sqlite3 *db, const char *op, int rc, const char *detail) {
    char buf[384];
    int erc = db ? sqlite3_extended_errcode(db) : rc;
    int code = erc != SQLITE_OK ? erc : rc;
    const char *msg = detail ? detail : (db ? sqlite3_errmsg(db) : sqlite3_errstr(rc));
    (void)snprintf(buf, sizeof(buf), "%.64s [rc=%d]: %.280s", op ? op : "sqlite", code, msg ? msg : "sqlite error");
    return io_err_msg(buf);
}

static int cstr_no_nul(b_lean_obj_arg s, const char **out_ptr, size_t *out_len) {
    size_t sz = lean_string_size(s), len = sz > 0 ? sz - 1 : 0;
    const char *p = lean_string_cstr(s);
    if (len > 0 && memchr(p, '\0', len) != NULL) return 0;
    *out_ptr = p;
    *out_len = len;
    return 1;
}

static sqlite3 *unwrap_db(b_lean_obj_arg h_obj) {
    arda_db_t *h = (arda_db_t *)lean_get_external_data(h_obj);
    return h ? h->db : NULL;
}

static lean_obj_res prepare_and_bind(sqlite3 *db, b_lean_obj_arg sql_obj, b_lean_obj_arg params_obj, sqlite3_stmt **out_stmt) {
    const char *sql = NULL, *tail = NULL;
    size_t sql_len = 0;
    lean_obj_res err = NULL;
    if (!cstr_no_nul(sql_obj, &sql, &sql_len) || sql_len == 0 || sql_len > 0x7fffffff) return io_err_msg("invalid SQL statement");
    int prc = sqlite3_prepare_v2(db, sql, (int)sql_len, out_stmt, &tail);
    if (prc != SQLITE_OK || !*out_stmt) return io_err_sqlite(db, "sqlite3_prepare_v2", prc, NULL);
    while (tail && tail < sql + sql_len) {
        char c = *tail++;
        if (c != ' ' && c != '\t' && c != '\n' && c != '\r') { err = io_err_msg("multi-statement SQL refused"); goto fail; }
    }
    size_t n = lean_array_size(params_obj);
    if (n > 0x7fffffff || (int)n != sqlite3_bind_parameter_count(*out_stmt)) { err = io_err_msg("SQL parameter count mismatch"); goto fail; }
    for (size_t i = 0; i < n; i++) {
        b_lean_obj_arg p = lean_array_get_core(params_obj, i);
        int idx = (int)(i + 1), rc = SQLITE_ERROR;
        if (lean_is_scalar(p)) {
            rc = sqlite3_bind_null(*out_stmt, idx);
        } else if (lean_obj_tag(p) == 1) {
            rc = sqlite3_bind_int64(*out_stmt, idx, (int64_t)lean_ctor_get_uint64(p, 0));
        } else if (lean_obj_tag(p) == 2) {
            b_lean_obj_arg s = lean_ctor_get(p, 0);
            size_t ssz = lean_string_size(s), slen = ssz > 0 ? ssz - 1 : 0;
            if (slen > 0x7fffffff) { err = io_err_msg("SQL text parameter too large"); goto fail; }
            rc = sqlite3_bind_text(*out_stmt, idx, lean_string_cstr(s), (int)slen, SQLITE_TRANSIENT);
        } else { err = io_err_msg("unknown SQL parameter tag"); goto fail; }
        if (rc != SQLITE_OK) { err = io_err_sqlite(db, "sqlite3_bind", rc, NULL); goto fail; }
    }
    return NULL;
fail:
    sqlite3_finalize(*out_stmt);
    *out_stmt = NULL;
    return err;
}

LEAN_EXPORT lean_obj_res arda_ffi_flock_acquire(b_lean_obj_arg path_obj) {
    const char *path = NULL;
    size_t len = 0;
    if (!cstr_no_nul(path_obj, &path, &len) || len == 0) return io_err_msg("invalid lock path");
    int fd = open(path, O_CREAT | O_RDWR | O_CLOEXEC | O_NOFOLLOW, 0600);
    if (fd < 0) return io_err_join("flock open", strerror(errno));
    while (flock(fd, LOCK_EX) < 0) {
        if (errno != EINTR) { int e = errno; (void)close(fd); return io_err_join("flock LOCK_EX", strerror(e)); }
    }
    arda_lock_t *h = (arda_lock_t *)malloc(sizeof(arda_lock_t));
    if (!h) { (void)flock(fd, LOCK_UN); (void)close(fd); return io_err_msg("out of memory"); }
    h->fd = fd;
    if (!g_lock_class) g_lock_class = lean_register_external_class(arda_lock_finalize, arda_noop_foreach);
    return lean_io_result_mk_ok(lean_alloc_external(g_lock_class, h));
}

LEAN_EXPORT lean_obj_res arda_ffi_flock_release(b_lean_obj_arg h_obj) {
    arda_lock_t *h = (arda_lock_t *)lean_get_external_data(h_obj);
    if (h && h->fd >= 0) {
        int rc1 = flock(h->fd, LOCK_UN), e1 = errno, rc2 = close(h->fd), e2 = errno;
        h->fd = -1;
        if (rc1 < 0) return io_err_join("flock LOCK_UN", strerror(e1));
        if (rc2 < 0) return io_err_join("flock close", strerror(e2));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res arda_ffi_setpgid(uint32_t pid, uint32_t pgid) {
    if (setpgid((pid_t)pid, (pid_t)pgid) < 0) {
        int e = errno;
        pid_t self = getpid();
        if (e == EPERM && (pid == 0 || (pid_t)pid == self) && (pgid == 0 || (pid_t)pgid == self) && getpgrp() == self) {
            return lean_io_result_mk_ok(lean_box(0));
        }
        return io_err_join("setpgid", strerror(e));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res arda_ffi_sqlite_open(b_lean_obj_arg path_obj, uint8_t mode) {
    const char *path = NULL;
    size_t len = 0;
    if (!cstr_no_nul(path_obj, &path, &len) || len == 0) return io_err_msg("invalid SQLite path");
    int flags;
    if (mode == 0) flags = SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE;
    else if (mode == 1) flags = SQLITE_OPEN_READWRITE;
    else if (mode == 2) flags = SQLITE_OPEN_READONLY | SQLITE_OPEN_URI;
    else return io_err_msg("invalid SQLite open mode");
    sqlite3 *db = NULL;
    int rc = sqlite3_open_v2(path, &db, flags, NULL);
    if (rc != SQLITE_OK || !db) {
        lean_obj_res err = io_err_sqlite(db, "sqlite3_open_v2", rc, NULL);
        if (db) sqlite3_close_v2(db);
        return err;
    }
    sqlite3_extended_result_codes(db, 1);
    arda_db_t *h = (arda_db_t *)malloc(sizeof(arda_db_t));
    if (!h) { sqlite3_close_v2(db); return io_err_msg("out of memory"); }
    h->db = db;
    if (!g_db_class) g_db_class = lean_register_external_class(arda_db_finalize, arda_noop_foreach);
    return lean_io_result_mk_ok(lean_alloc_external(g_db_class, h));
}

LEAN_EXPORT lean_obj_res arda_ffi_sqlite_close(b_lean_obj_arg h_obj) {
    arda_db_t *h = (arda_db_t *)lean_get_external_data(h_obj);
    if (h && h->db) {
        int rc = sqlite3_close_v2(h->db);
        h->db = NULL;
        if (rc != SQLITE_OK) return io_err_sqlite(NULL, "sqlite3_close_v2", rc, NULL);
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res arda_ffi_sqlite_exec(b_lean_obj_arg h_obj, b_lean_obj_arg sql_obj) {
    sqlite3 *db = unwrap_db(h_obj);
    const char *sql = NULL;
    size_t len = 0;
    if (!db) return io_err_msg("SQLite handle closed");
    if (!cstr_no_nul(sql_obj, &sql, &len) || len == 0) return io_err_msg("invalid SQL");
    char *errmsg = NULL;
    int rc = sqlite3_exec(db, sql, NULL, NULL, &errmsg);
    if (rc != SQLITE_OK) {
        lean_obj_res err = io_err_sqlite(db, "sqlite3_exec", rc, errmsg);
        if (errmsg) sqlite3_free(errmsg);
        return err;
    }
    if (errmsg) sqlite3_free(errmsg);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res arda_ffi_sqlite_exec_params(b_lean_obj_arg h_obj, b_lean_obj_arg sql_obj, b_lean_obj_arg params_obj) {
    sqlite3 *db = unwrap_db(h_obj);
    if (!db) return io_err_msg("SQLite handle closed");
    sqlite3_stmt *stmt = NULL;
    lean_obj_res prep_err = prepare_and_bind(db, sql_obj, params_obj, &stmt);
    if (prep_err) return prep_err;
    int rc = sqlite3_step(stmt);
    if (rc != SQLITE_DONE) {
        lean_obj_res err = io_err_sqlite(db, "sqlite3_step", rc, NULL);
        sqlite3_finalize(stmt);
        return err;
    }
    sqlite3_finalize(stmt);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res arda_ffi_sqlite_query_params(b_lean_obj_arg h_obj, b_lean_obj_arg sql_obj, b_lean_obj_arg params_obj) {
    sqlite3 *db = unwrap_db(h_obj);
    if (!db) return io_err_msg("SQLite handle closed");
    sqlite3_stmt *stmt = NULL;
    lean_obj_res prep_err = prepare_and_bind(db, sql_obj, params_obj, &stmt);
    if (prep_err) return prep_err;
    lean_object *rows = lean_mk_empty_array();
    int ncols = sqlite3_column_count(stmt), rc;
    while ((rc = sqlite3_step(stmt)) == SQLITE_ROW) {
        lean_object *row = lean_mk_empty_array();
        for (int c = 0; c < ncols; c++) {
            if (sqlite3_column_type(stmt, c) == SQLITE_NULL) {
                row = lean_array_push(row, lean_box(0));
            } else {
                const unsigned char *txt = sqlite3_column_text(stmt, c);
                int nb = sqlite3_column_bytes(stmt, c);
                if (!txt && sqlite3_errcode(db) == SQLITE_NOMEM) {
                    lean_dec(row); lean_dec(rows); sqlite3_finalize(stmt);
                    return io_err_msg("sqlite3_column_text: out of memory");
                }
                lean_object *s = lean_mk_string_from_bytes(txt ? (const char *)txt : "", nb > 0 ? (size_t)nb : 0);
                lean_object *opt = lean_alloc_ctor(1, 1, 0);
                lean_ctor_set(opt, 0, s);
                row = lean_array_push(row, opt);
            }
        }
        rows = lean_array_push(rows, row);
    }
    if (rc != SQLITE_DONE) {
        lean_dec(rows);
        lean_obj_res err = io_err_sqlite(db, "sqlite3_step", rc, NULL);
        sqlite3_finalize(stmt);
        return err;
    }
    sqlite3_finalize(stmt);
    return lean_io_result_mk_ok(rows);
}
