#!/bin/sh
set -eu

fail=0

tmp_list="$(mktemp)"
tmp_links="$(mktemp)"
trap 'rm -f -- "$tmp_list" "$tmp_links"' EXIT HUP INT TERM

for f in \
  INTENT.md \
  SPEC.md \
  docs/concepts/domain-model.md \
  README.md \
  LICENSE \
  SECURITY.md \
  CONTRIBUTING.md \
  CODE_OF_CONDUCT.md \
  plugin.json \
  assets/logo.svg \
  rules/AGENTS.md \
  skills/arda/SKILL.md \
  skills/arda/templates/campaign-remit.md \
  skills/arda/templates/prior-art-ledger.md \
  skills/arda/templates/referee-packet.md \
  skills/arda/templates/handoff-package.md \
  scripts/arda.sh \
  scripts/check-docs.sh \
  c/arda_ffi.c \
  c/lakefile.lean \
  Arda/Store.lean \
  Arda/CLI.lean \
  Arda/Main.lean \
  specification/ArdaSpecification/Execution.lean \
  .github/CODEOWNERS \
  .github/ISSUE_TEMPLATE/config.yml \
  .github/pull_request_template.md \
  .github/dependabot.yml \
  .github/workflows/auto-assign-issue.yml \
  .github/workflows/check.yml
do
  if [ ! -f "$f" ]; then
    printf 'ERROR: missing required file: %s\n' "$f" >&2
    fail=1
  fi
done

if [ -e "AGENTS.md" ]; then
  printf 'ERROR: root AGENTS.md must not coexist with plugin.json (use rules/AGENTS.md and CONTRIBUTING.md)\n' >&2
  fail=1
fi

if [ -e "VISION.md" ]; then
  printf 'ERROR: retired VISION.md must not exist at repository root\n' >&2
  fail=1
fi

if [ -e "MISSION.md" ]; then
  printf 'ERROR: MISSION.md must not coexist with INTENT.md at repository root\n' >&2
  fail=1
fi

if [ -f "plugin.json" ]; then
  if ! command -v jq >/dev/null 2>&1; then
    printf 'ERROR: jq is required to validate plugin.json\n' >&2
    fail=1
  else
    if ! jq empty plugin.json >/dev/null 2>&1; then
      printf 'ERROR: invalid JSON in plugin.json\n' >&2
      fail=1
    elif ! jq -e 'type == "object" and (.name | type == "string" and length > 0) and (.version | type == "string" and length > 0) and (.logo | type == "string" and length > 0) and (.license | type == "string" and length > 0) and (.repository | type == "string" and length > 0)' plugin.json >/dev/null 2>&1; then
      printf 'ERROR: plugin.json missing required non-empty string fields (name, version, logo, license, repository)\n' >&2
      fail=1
    else
      logo_path="$(jq -r '.logo' plugin.json)"
      case "$logo_path" in
        /*|*..*)
          printf 'ERROR: plugin.json logo must be a safe repository-relative path: %s\n' "$logo_path" >&2
          fail=1
          ;;
        *)
          if [ ! -f "$logo_path" ]; then
            printf 'ERROR: plugin.json logo target does not exist: %s\n' "$logo_path" >&2
            fail=1
          fi
          ;;
      esac
    fi
  fi
fi

if [ -f "rules/AGENTS.md" ]; then
  first_rule_line="$(sed -n '1p' rules/AGENTS.md)"
  if [ "$first_rule_line" = "---" ]; then
    printf 'ERROR: rules/AGENTS.md must not start with YAML frontmatter\n' >&2
    fail=1
  fi
fi

if command -v git >/dev/null 2>&1 && git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  tracked_py="$(git ls-files '*.py')"
  if [ -n "$tracked_py" ]; then
    printf 'ERROR: forbidden Python files tracked in git:\n%s\n' "$tracked_py" >&2
    fail=1
  fi
fi

if [ -f "scripts/arda.sh" ] && [ ! -x "scripts/arda.sh" ]; then
  printf 'ERROR: scripts/arda.sh must be executable\n' >&2
  fail=1
fi

untracked_py="$(find . -not -path './.git/*' -not -path './.lake/*' -not -path './c/.lake/*' -not -path './specification/.lake/*' -type f -name '*.py' -print)"
if [ -n "$untracked_py" ]; then
  printf 'ERROR: forbidden Python files found in workspace:\n%s\n' "$untracked_py" >&2
  fail=1
fi

if command -v shellcheck >/dev/null 2>&1; then
  if ! shellcheck scripts/arda.sh scripts/check-docs.sh; then
    printf 'ERROR: shellcheck failed on shell scripts\n' >&2
    fail=1
  fi
fi

forbidden_tests="$(find . -maxdepth 4 -not -path './.git/*' -not -path './.lake/*' -not -path './c/.lake/*' -not -path './specification/.lake/*' \( -name 'tests' -o -name 'test' -o -name '*_test.*' -o -name '*.test.*' -o -name '*Test*.lean' \) -print)"
if [ -n "$forbidden_tests" ]; then
  printf 'ERROR: forbidden test paths found (policy: forbid):\n%s\n' "$forbidden_tests" >&2
  fail=1
fi

# Scan tracked text files for machine-local paths and file:// URIs (skip this script).
find . -not -path './.git/*' -not -path './.lake/*' -not -path './c/.lake/*' -not -path './specification/.lake/*' -not -path './scripts/check-docs.sh' -type f \( -name '*.md' -o -name '*.yml' -o -name '*.yaml' -o -name '*.json' -o -name '*.toml' -o -name '*.svg' -o -name '*.sh' \) -print | sort > "$tmp_list"
while IFS= read -r f; do
  if grep -n -E '(/Users/|/home/|file:///|[A-Za-z]:\\Users\\|[A-Za-z]:/Users/)' "$f" >&2; then
    printf 'ERROR: machine-local path or file URI detected in %s\n' "$f" >&2
    fail=1
  fi
done < "$tmp_list"

# Scan Markdown files outside fenced code blocks for raw HTML block openers and broken relative links.
find . -not -path './.git/*' -not -path './.lake/*' -not -path './c/.lake/*' -not -path './specification/.lake/*' -type f -name '*.md' -print | sort > "$tmp_list"
while IFS= read -r f; do
  dir="$(dirname "$f")"
  if ! awk '
    BEGIN { in_fence = 0; fence_char = ""; fence_len = 0; err = 0 }
    {
      line = $0
      if (match(line, /^[ \t]*(`{3,}|~{3,})/)) {
        marker = substr(line, RSTART, RLENGTH)
        gsub(/^[ \t]+/, "", marker)
        ch = substr(marker, 1, 1)
        n = length(marker)
        if (!in_fence) {
          in_fence = 1; fence_char = ch; fence_len = n; next
        } else if (ch == fence_char && n >= fence_len && line ~ /^[ \t]*(`{3,}|~{3,})[ \t]*$/) {
          in_fence = 0; fence_char = ""; fence_len = 0; next
        }
      }
      if (in_fence) next
      if (line ~ /^[ \t]*<\/?(details|summary|div|span|table|tr|td|th|br|p|img|a|script|style)([ \t>\/]|$)/) {
        printf "ERROR: raw HTML tag at %s:%d: %s\n", FILENAME, NR, line > "/dev/stderr"
        err = 1
      }
    }
    END { exit err }
  ' "$f"; then
    fail=1
  fi

  awk '
    BEGIN { in_fence = 0; fence_char = ""; fence_len = 0 }
    {
      line = $0
      if (match(line, /^[ \t]*(`{3,}|~{3,})/)) {
        marker = substr(line, RSTART, RLENGTH)
        gsub(/^[ \t]+/, "", marker)
        ch = substr(marker, 1, 1)
        n = length(marker)
        if (!in_fence) {
          in_fence = 1; fence_char = ch; fence_len = n; next
        } else if (ch == fence_char && n >= fence_len && line ~ /^[ \t]*(`{3,}|~{3,})[ \t]*$/) {
          in_fence = 0; fence_char = ""; fence_len = 0; next
        }
      }
      if (in_fence) next
      # Strip inline code spans so example links inside backticks are ignored.
      gsub(/`[^`]*`/, "", line)
      while (match(line, /\]\([^) \t]+\)/)) {
        target = substr(line, RSTART + 2, RLENGTH - 3)
        print target
        line = substr(line, RSTART + RLENGTH)
      }
    }
  ' "$f" > "$tmp_links"

  while IFS= read -r target; do
    case "$target" in
      http://*|https://*|mailto:*|\#*)
        continue
        ;;
    esac
    path_only="${target%%#*}"
    if [ -z "$path_only" ]; then
      continue
    fi
    if [ ! -e "$dir/$path_only" ]; then
      printf 'ERROR: broken relative link in %s: %s (resolved: %s/%s)\n' "$f" "$target" "$dir" "$path_only" >&2
      fail=1
    fi
  done < "$tmp_links"
done < "$tmp_list"

if [ "$fail" -ne 0 ]; then
  exit 1
fi

printf 'check-docs ok\n'
