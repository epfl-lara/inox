#!/bin/bash
# answers.sh OUT [JOBS] [SUITE...]: what Inox prints for each regression file of the SUITEs
# (default: smtlib3 and tip), with a `get-proof` after each `check-sat`, as
# OUT/<suite>_<path with / as _>.txt, the input of `measure.sh`. Runs JOBS files at a time (2 by
# default), each within 900 seconds, with the `inox` script at the root of the repository, which
# `sbt script` makes, and cvc5 on the PATH, as CheckerSuite runs Inox.
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
[ $# -ge 1 ] || { sed -n '2,6p' "$0" | sed 's/^# \{0,1\}//'; exit 2; }
OUT=$(mkdir -p "$1" && cd "$1" && pwd); JOBS=${2:-2}; shift $(($# < 2 ? $# : 2))
[ -x "$ROOT/inox" ] || { echo "no inox script: run sbt script at the root of the repository"; exit 2; }
SUITES=${*:-smtlib3 tip}
export ROOT OUT
cd "$ROOT/src/it/resources/regression"
for s in $SUITES; do find "$s" -type f \( -name '*.smt3' -o -name '*.tip' -o -name '*.smt2' \); done | sort |
  xargs -P "$JOBS" -I{} bash -c '
    name=$(echo {} | tr / _)
    tmp=$(mktemp -d)
    sed "s/(check-sat)/(check-sat)\n(get-proof)/g" {} > "$tmp/$(basename {})"
    timeout 900 "$ROOT/inox" --solvers=smt-cvc5 --timeout=60 --model-format=smtlib --no-colors \
      "$tmp/$(basename {})" > "$OUT/$name.txt" 2>&1
    echo "$name $?"
    rm -rf "$tmp"'
