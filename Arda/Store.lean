module

public import Arda.Json

@[expose] public section

namespace Arda.Store

open Arda
open Arda.Json

opaque DbHandlePointed : NonemptyType
def DbHandle : Type := DbHandlePointed.type
instance : Nonempty DbHandle := DbHandlePointed.property

opaque LockHandlePointed : NonemptyType
def LockHandle : Type := LockHandlePointed.type
instance : Nonempty LockHandle := LockHandlePointed.property

inductive SqlParam where
  | null
  | int (v : Int64)
  | text (s : String)

@[extern "arda_ffi_flock_acquire"] opaque flockAcquire (path : @& String) : IO LockHandle
@[extern "arda_ffi_flock_release"] opaque flockRelease (h : @& LockHandle) : IO Unit
@[extern "arda_ffi_setpgid"] opaque setPgid (pid pgid : UInt32) : IO Unit
@[extern "arda_ffi_sqlite_open"] opaque sqliteOpen (path : @& String) (mode : UInt8) : IO DbHandle
@[extern "arda_ffi_sqlite_close"] opaque sqliteClose (db : @& DbHandle) : IO Unit
@[extern "arda_ffi_sqlite_exec"] opaque sqliteExec (db : @& DbHandle) (sql : @& String) : IO Unit
@[extern "arda_ffi_sqlite_exec_params"] opaque sqliteExecParams (db : @& DbHandle) (sql : @& String) (params : @& Array SqlParam) : IO Unit
@[extern "arda_ffi_sqlite_query_params"] opaque sqliteQueryParams (db : @& DbHandle) (sql : @& String) (params : @& Array SqlParam) : IO (Array (Array (Option String)))

def schemaPragmas : String :=
  "PRAGMA busy_timeout=5000; PRAGMA journal_mode=WAL; PRAGMA synchronous=FULL; PRAGMA foreign_keys=ON;"

def readPragmas : String :=
  "PRAGMA busy_timeout=5000; PRAGMA query_only=ON; PRAGMA foreign_keys=ON;"

def schemaDdl : String :=
  "CREATE TABLE IF NOT EXISTS seeds (seed TEXT PRIMARY KEY CHECK(length(seed) >= 1 AND length(seed) <= 20 AND seed NOT GLOB '*[^0-9]*' AND (seed = '0' OR substr(seed, 1, 1) != '0') AND (length(seed) < 20 OR seed <= '18446744073709551615')), namespace TEXT NOT NULL CHECK(namespace IN ('exploratory','blind_holdout','sealed_target')), origin TEXT NOT NULL CHECK(length(trim(origin)) > 0), retired INTEGER NOT NULL CHECK(retired IN (0,1)), campaign_id TEXT NOT NULL CHECK(length(trim(campaign_id)) > 0), CHECK(retired = 0 OR namespace = 'blind_holdout')) STRICT; " ++
  "CREATE TABLE IF NOT EXISTS sources (source_id TEXT PRIMARY KEY CHECK(length(trim(source_id)) > 0), revision_pin TEXT NOT NULL CHECK(length(trim(revision_pin)) > 0), state TEXT NOT NULL CHECK(state IN ('unread','abstract_only','read_verified')), provenance_sha256 TEXT, inspected_span TEXT, predates_claim INTEGER NOT NULL CHECK(predates_claim IN (0,1)), CHECK((state = 'read_verified' AND provenance_sha256 IS NOT NULL AND length(provenance_sha256) = 64 AND provenance_sha256 NOT GLOB '*[^0-9a-f]*' AND inspected_span IS NOT NULL AND length(trim(inspected_span)) > 0) OR (state != 'read_verified' AND provenance_sha256 IS NULL AND inspected_span IS NULL))) STRICT;"

def ignoring (act : IO Unit) : IO Unit :=
  try act catch _ => pure ()

def encodeSqliteUriPath (p : String) : String := Id.run do
  let mut out := ""
  for c in p.toList do
    if c == '%' then out := out ++ "%25"
    else if c == '?' then out := out ++ "%3F"
    else if c == '#' then out := out ++ "%23"
    else out := out.push c
  return out

def withWriteTx {α : Type} (dbPath : String) (action : DbHandle → IO (Bool × α)) : IO α := do
  let lock ← flockAcquire (dbPath ++ ".lock")
  try
    let db ← sqliteOpen dbPath 0
    try
      sqliteExec db schemaPragmas
      sqliteExec db schemaDdl
      sqliteExec db "BEGIN IMMEDIATE;"
      let res ← try
        let (commit, val) ← action db
        if commit then sqliteExec db "COMMIT;" else sqliteExec db "ROLLBACK;"
        pure val
      catch err =>
        ignoring (sqliteExec db "ROLLBACK;")
        throw err
      return res
    finally ignoring (sqliteClose db)
  finally ignoring (flockRelease lock)

def parseSqliteErr (err : IO.Error) : Option (String × Nat) :=
  match err with
  | .userError msg =>
    match msg.splitOn " [rc=" with
    | op :: rest :: _ =>
      match rest.splitOn "]: " with
      | numStr :: _ => numStr.toNat?.map (op, ·)
      | _ => none
    | _ => none
  | _ => none

def isReadOnlyOpenError (err : IO.Error) : Bool :=
  match parseSqliteErr err with
  | some (op, rc) =>
    let isRoRc := rc == 3 || rc == 8 || rc == 520 || rc == 1288 || rc == 1544
    let isRoOp := op == "sqlite3_open_v2" || op == "sqlite3_exec" || op == "sqlite3_prepare_v2" || op == "sqlite3_step"
    let isWalShmCantOpen := rc == 14 && (op == "sqlite3_prepare_v2" || op == "sqlite3_step")
    (isRoOp && isRoRc) || isWalShmCantOpen
  | none => false

def tryOpenRwReadOnly (dbPath : String) : IO (Except IO.Error DbHandle) := do
  let db ← try
    pure (← sqliteOpen dbPath 1)
  catch err =>
    return .error err
  try
    sqliteExec db readPragmas
    let _ ← sqliteQueryParams db "SELECT 1 FROM sqlite_master LIMIT 1;" #[]
    return .ok db
  catch err =>
    ignoring (sqliteClose db)
    return .error err

def checkNoActiveSidecar (path : System.FilePath) (label : String) : IO Unit := do
  let meta? ← try
    pure (some (← path.symlinkMetadata))
  catch
    | .noFileOrDirectory .. => pure none
    | err => throw err
  if let some m := meta? then
    if m.type != .file || m.byteSize > 0 then
      throw <| IO.userError s!"refusing immutable read with non-regular or non-empty {label}: {path}"

def openReadDb (dbPath : String) : IO DbHandle := do
  match ← tryOpenRwReadOnly dbPath with
  | .ok db => return db
  | .error err =>
    unless isReadOnlyOpenError err do throw err
    let realDb ← IO.FS.realPath dbPath
    let dbMeta ← realDb.symlinkMetadata
    if dbMeta.type != .file then
      throw <| IO.userError s!"database is not a regular file: {realDb}"
    let realStr := realDb.toString
    unless realStr.startsWith "/" do
      throw <| IO.userError s!"resolved database path is not absolute: {realStr}"
    checkNoActiveSidecar (System.FilePath.mk (realStr ++ "-wal")) "WAL"
    checkNoActiveSidecar (System.FilePath.mk (realStr ++ "-journal")) "rollback journal"
    let cleanAbs := "/" ++ String.ofList (realStr.toList.dropWhile (· == '/'))
    let uri := "file://" ++ encodeSqliteUriPath cleanAbs ++ "?immutable=1"
    let db ← sqliteOpen uri 2
    try
      sqliteExec db "PRAGMA query_only=ON; PRAGMA foreign_keys=ON;"
      return db
    catch immErr =>
      ignoring (sqliteClose db)
      throw immErr

def withReadDb {α : Type} (dbPath : String) (action : DbHandle → IO α) : IO α := do
  unless ← (System.FilePath.mk dbPath).pathExists do throw <| IO.userError s!"database does not exist: {dbPath}"
  let db ← openReadDb dbPath
  try
    action db
  finally ignoring (sqliteClose db)

def loadSeeds (db : DbHandle) : IO (List SeedEntry × List UInt64) := do
  let rows ← sqliteQueryParams db "SELECT seed, namespace, origin, retired FROM seeds ORDER BY length(seed), seed;" #[]
  let mut active : List SeedEntry := []
  let mut retired : List UInt64 := []
  for row in rows do
    match row.toList with
    | [some seedStr, some nsStr, some origin, some retStr] =>
      let seed ← IO.ofExcept (parseCanonicalUInt64 seedStr)
      let ns ← IO.ofExcept (parseNamespaceStr nsStr)
      if retStr == "1" then
        if ns != .blindHoldout then
          throw <| IO.userError s!"corrupt seeds row: non-holdout seed '{seedStr}' marked retired in namespace '{nsStr}'"
        retired := retired ++ [seed]
      else if retStr == "0" then active := active ++ [{ seed, seedNamespace := ns, origin }]
      else throw <| IO.userError s!"invalid retired flag '{retStr}'"
    | _ => throw <| IO.userError "corrupt seeds row"
  return (active, retired)

def insertSeed (db : DbHandle) (entry : SeedEntry) (retired : Bool) (campaignId : String) : IO Unit := do
  if retired && entry.seedNamespace != .blindHoldout then
    throw <| IO.userError s!"cannot retire non-holdout seed in namespace '{formatNamespace entry.seedNamespace}'"
  sqliteExecParams db "INSERT INTO seeds (seed, namespace, origin, retired, campaign_id) VALUES (?, ?, ?, ?, ?);"
    #[.text (toString entry.seed), .text (formatNamespace entry.seedNamespace), .text entry.origin, .int (if retired then 1 else 0), .text campaignId]

def retireSeed (db : DbHandle) (seed : UInt64) : IO Unit := do
  sqliteExecParams db "UPDATE seeds SET retired = 1 WHERE seed = ? AND namespace = 'blind_holdout' AND retired = 0;"
    #[.text (toString seed)]
  let rows ← sqliteQueryParams db "SELECT changes();" #[]
  match rows.toList with
  | [#[some "1"]] => pure ()
  | _ => throw <| IO.userError s!"failed to retire blind_holdout seed '{seed}'"

def loadSources (db : DbHandle) : IO (List PriorArtRecord) := do
  let rows ← sqliteQueryParams db "SELECT source_id, revision_pin, state, provenance_sha256, inspected_span, predates_claim FROM sources ORDER BY source_id;" #[]
  let mut acc : List PriorArtRecord := []
  for row in rows do
    match row.toList with
    | [some sid, some pin, some stStr, sha?, span?, some predStr] =>
      let state ← IO.ofExcept (parsePriorArtStateStr stStr)
      let predatesClaim ← if predStr == "1" then pure true else if predStr == "0" then pure false else throw <| IO.userError s!"invalid predates_claim '{predStr}'"
      acc := acc ++ [{ sourceId := sid, revisionPin := pin, state, provenanceSha256 := sha?, inspectedSpan := span?, predatesClaim }]
    | _ => throw <| IO.userError "corrupt sources row"
  return acc

def upsertSource (db : DbHandle) (r : PriorArtRecord) : IO Unit :=
  sqliteExecParams db
    "INSERT INTO sources (source_id, revision_pin, state, provenance_sha256, inspected_span, predates_claim) VALUES (?, ?, ?, ?, ?, ?) ON CONFLICT(source_id) DO UPDATE SET revision_pin=excluded.revision_pin, state=excluded.state, provenance_sha256=excluded.provenance_sha256, inspected_span=excluded.inspected_span, predates_claim=excluded.predates_claim;"
    #[.text r.sourceId, .text r.revisionPin, .text (formatPriorArtState r.state),
      match r.provenanceSha256 with | some s => .text s | none => .null,
      match r.inspectedSpan with | some s => .text s | none => .null,
      .int (if r.predatesClaim then 1 else 0)]

end Arda.Store
