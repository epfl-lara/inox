#!/bin/sh
# check.sh DIR [JOBS] [FLAGS]: checks the certificates of every file of DIR, each what Inox prints
# for an input with `get-proof` commands, with the checker in Lean, JOBS files at a time (2 by
# default), each within 300 seconds. Fails unless the checker accepts every certificate.
# FLAGS are passed to inox-check, such as `--terms`. The checks write their lines whole
# (`--line-buffered`), so that those of two checks don't interleave in the log.
set -e
cd "$(dirname "$0")"
CHECK=$PWD/.lake/build/bin/inox-check
[ -x "$CHECK" ] || lake build inox-check
FLAGS="${3:-}"
export CHECK FLAGS
ls "$1"/* | grep -v '/check\.log$' | xargs -P "${2:-2}" -I{} sh -c '
  timeout 300 "$CHECK" $FLAGS {} 2>&1 | grep --line-buffered "^ok \|^FAIL " || echo "FAIL {}: no answer: the checker crashed, or took more than 300 seconds"' | tee "$1/check.log"
total=$(grep -c . "$1/check.log")
ok=$(grep -c '^ok ' "$1/check.log" || true)
echo "The Lean checker accepts $ok of $total certificates"
[ "$ok" = "$total" ] && [ "$ok" -gt 0 ]
