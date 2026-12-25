#!/bin/sh
set -eu

fail=0

req_files="
INTENT.md
docs/concepts/domain-model.md
README.md
LICENSE
SECURITY.md
CONTRIBUTING.md
CODE_OF_CONDUCT.md
AGENTS.md
.github/CODEOWNERS
.github/ISSUE_TEMPLATE/config.yml
.github/pull_request_template.md
.github/dependabot.yml
.github/workflows/auto-assign-issue.yml
.github/workflows/check.yml
"

for f in $req_files; do
  if [ ! -f "$f" ]; then
    printf 'ERROR: missing required file: %s\n' "$f" >&2
    fail=1
  fi
done

if [ -e "VISION.md" ]; then
  printf 'ERROR: retired VISION.md must not exist at repository root\n' >&2
  fail=1
fi

if [ -e "MISSION.md" ]; then
  printf 'ERROR: MISSION.md must not coexist with INTENT.md at repository root\n' >&2
  fail=1
fi

forbidden_tests="$(find . -maxdepth 4 -not -path './.git/*' \( -name 'tests' -o -name 'test' -o -name '*_test.*' -o -name '*.test.*' \) -print)"
if [ -n "$forbidden_tests" ]; then
  printf 'ERROR: forbidden test paths found (policy: forbid):\n%s\n' "$forbidden_tests" >&2
  fail=1
fi

# Scan tracked text files for machine-local paths and file:// URIs (skip this script).
leak_files="$(find . -not -path './.git/*' -not -path './scripts/check-docs.sh' -type f \( -name '*.md' -o -name '*.yml' -o -name '*.yaml' -o -name '*.json' -o -name '*.toml' \) -print | sort)"
for f in $leak_files; do
  if grep -n -E '(/Users/|/home/|file:///|[A-Za-z]:\\Users\\)' "$f" >&2; then
    printf 'ERROR: machine-local path or file URI detected in %s\n' "$f" >&2
    fail=1
  fi
done

# Scan Markdown files outside fenced code blocks for raw HTML block openers and broken relative links.
md_files="$(find . -not -path './.git/*' -type f -name '*.md' -print | sort)"
for f in $md_files; do
  dir="$(dirname "$f")"
  if awk '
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
    :
  else
    fail=1
  fi

  links="$(awk '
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
  ' "$f")"

  for target in $links; do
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
  done
done

if [ "$fail" -ne 0 ]; then
  exit 1
fi

printf 'check-docs ok\n'
