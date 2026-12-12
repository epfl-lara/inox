#!/bin/bash
# measure.sh [options] ANSWERS [NAME...]
#
# Runs `inox-solution --input` on what Inox prints for each file of the directory ANSWERS (one
# `<name>.txt` per input, run with a `get-proof` after each `check-sat`), JOBS files at a time,
# and says of each certificate which theorem applies to it. NAMEs restrict the run to the files
# whose names contain one of them.
#
#   -b BIN    the inox-solution binary (default: verification/.lake/build/bin/inox-solution here)
#   -o OUT    where the results go (default: ./measure-<time>): OUT/res/<name>.out, what
#             inox-solution prints; OUT/times.tsv, the exit code and seconds of each file;
#             OUT/verdicts.tsv, one line per certificate; OUT/summary.md, the counts by suite
#   -B BASE   the OUT of an earlier run: also lists the verdicts that differ from its own
#   -j JOBS   files at a time (default: the number of processors)
#   -t SECS   the time limit of each file (default 600)
#   -s SKIP   a file of names to leave out, one per line
#   -x ARGS   more arguments of inox-solution, such as `--trusted`
#
# The suite of a file is its name up to the first `_` (`smtlib3`, `tip`), as the names that
# `src/it/resources/regression/<suite>/...` gets when its `/` become `_`.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
BIN=$HERE/verification/.lake/build/bin/inox-solution
OUT=""; BASE=""; JOBS=$(nproc); TMO=600; SKIP=""; XARGS=""
usage() { sed -n '2,22p' "$0" | sed 's/^# \{0,1\}//'; exit 2; }
while getopts "b:o:B:j:t:s:x:" o; do case $o in
  b) BIN=$OPTARG;; o) OUT=$OPTARG;; B) BASE=$OPTARG;; j) JOBS=$OPTARG;; t) TMO=$OPTARG;;
  s) SKIP=$OPTARG;; x) XARGS=$OPTARG;; *) usage;; esac; done
shift $((OPTIND - 1))
[ $# -ge 1 ] || usage
ANS=$1; shift
[ -x "$BIN" ] || { echo "no inox-solution at $BIN: lake build inox-solution in proofs/lean/verification"; exit 2; }
[ -n "$OUT" ] || OUT=measure-$(date +%Y%m%d-%H%M%S)
mkdir -p "$OUT/res"
ls "$ANS" | grep '\.txt$' | sed 's/\.txt$//' > "$OUT/all"
if [ $# -gt 0 ]; then printf '%s\n' "$@" | grep -F -f - "$OUT/all" > "$OUT/files" || true
else cp "$OUT/all" "$OUT/files"; fi
if [ -n "$SKIP" ]; then grep -v -x -F -f "$SKIP" "$OUT/files" > "$OUT/files.k"; mv "$OUT/files.k" "$OUT/files"; fi
echo "$(wc -l < "$OUT/files") files, $JOBS at a time, ${TMO}s each, into $OUT"

# the slowest files of the earlier run first, so that the run doesn't end on one of them
if [ -n "$BASE" ] && [ -f "$BASE/times.tsv" ]; then
  sort -t$'\t' -k3 -g -r "$BASE/times.tsv" | cut -f1 | grep -x -F -f "$OUT/files" > "$OUT/order"
  grep -v -x -F -f "$OUT/order" "$OUT/files" >> "$OUT/order"
else cp "$OUT/files" "$OUT/order"; fi
export BIN ANS OUT TMO XARGS
start=$(date +%s%N)
xargs -P "$JOBS" -I{} bash -c '
  s=$(date +%s%N)
  timeout "$TMO" "$BIN" --input $XARGS "$ANS/{}.txt" > "$OUT/res/{}.out" 2>&1; rc=$?
  printf "%s\t%s\t%d.%02d\n" {} $rc $((($(date +%s%N) - s) / 1000000000)) $((($(date +%s%N) - s) / 10000000 % 100))' \
  < "$OUT/order" > "$OUT/times.tsv"
wall=$((($(date +%s%N) - start) / 1000000000))

# One line per certificate: the file, the certificate's number, what the theorem on the terms
# says (`applies`, `tr: ...` where it applies trusting facts, `no: ...`) and what the theorem on
# the input says. A file without an answer, timed out or crashed, has one line with the number of
# unsat answers that Inox printed for it.
while read -r f; do
  if grep -q "^no_solution_of_reached applies to" "$OUT/res/$f.out"; then
    awk -v f="$f" '
      function flush() { if (n) print f "\t" n "\t" v "\t" i }
      /^(no solution|not shown )/ {
        flush(); n++; v = $0; sub(/^[^:]*: /, "", v)
        v = (substr($0, 1, 11) == "no solution") ? "applies" : "no: " v; i = "" }
      /^  no_solution_of_reachedTr: / { v = "tr: " substr($0, 29) }
      /^  no_input_solution: / { i = substr($0, 22) }
      END { flush() }' "$OUT/res/$f.out"
  else
    rc=$(awk -F'\t' -v f="$f" '$1 == f { print $2 }' "$OUT/times.tsv")
    printf '%s\t-\tNO ANSWER (exit %s)\t%s unsat answers\n' "$f" "$rc" "$(grep -c '^unsat' "$ANS/$f.txt")"
  fi
done < "$OUT/files" | sort > "$OUT/verdicts.tsv"

# The counts, by suite. Each certificate is counted once on the theorem on the input, by the first
# of: from its certificate without trust (where the counterexamples are ones, or the members of
# sets satisfy their refinements, or through the encoding of its bags, included), a constraint that
# simplifies to false (`isFalse`),
# one of the theorems on lambdas, trusting facts, trusting the lowering, or none.
{
  echo "Ran in ${wall} s, $JOBS files at a time, with ${TMO} s for each file."
  echo
  awk -F'\t' '
    function add(s, k, n) { c[s, k] += n; c["all", k] += n; if (!(s in seen)) { seen[s] = 1; names[++ns] = s } }
    {
      s = $1; sub(/_.*/, "", s)
      if ($2 == "-") { add(s, "files", 1); add(s, "noanswer", 1); u = $4; sub(/ .*/, "", u); add(s, "lost", u); next }
      if ($2 == 1) add(s, "files", 1)
      add(s, "certs", 1)
      if ($3 == "applies") add(s, "script", 1)
      else if ($3 ~ /^tr: /) add(s, "scriptTr", 1)
      i = $4
      if (i ~ /^the input has no solution($|, where | \(|, through the encoding of its bags$)/) add(s, "proved", 1)
      else if (i ~ /^the input has no solution: a constraint simplifies to false/) add(s, "isFalse", 1)
      else if (i ~ /^the input has no solution: (its (two lambdas|lambda)|the bodies of its lambdas|the outcomes of its functions)/) add(s, "special", 1)
      else if (i ~ /^the input has no solution, trusting its lowering/) add(s, "lowering", 1)
      else if (i ~ /^the input has no solution, trusting/) add(s, "facts", 1)
      else add(s, "none", 1)
    }
    END {
      n = ns; names[n + 1] = "all"
      split("files|certs|script|scriptTr|proved|isFalse|special|facts|lowering|none|noanswer|lost", keys, "|")
      label["files"] = "Files with certificates"
      label["certs"] = "Certificates read"
      label["script"] = "Theorem on the terms applies"
      label["scriptTr"] = "Theorem on the terms applies, trusting facts"
      label["proved"] = "**Input has no solution, from the certificate, without trust**"
      label["isFalse"] = "Input has no solution: a constraint simplifies to false"
      label["special"] = "Input has no solution: a theorem on lambdas"
      label["facts"] = "Input has no solution, trusting facts"
      label["lowering"] = "Input has no solution, trusting the lowering"
      label["none"] = "No theorem on the input applies"
      label["noanswer"] = "Files without an answer (time limit or crash)"
      label["lost"] = "Unsat answers in those files"
      printf "| |"; for (j = 1; j <= n + 1; j++) printf " %s |", names[j]; print ""
      printf "|---|"; for (j = 1; j <= n + 1; j++) printf "---:|"; print ""
      for (k = 1; k in keys; k++) {
        printf "| %s |", label[keys[k]]
        for (j = 1; j <= n + 1; j++) printf " %d |", c[names[j], keys[k]]
        print ""
      }
    }' "$OUT/verdicts.tsv"
  echo
  echo "Slowest files (exit code, seconds):"
  echo
  sort -t$'\t' -k3 -g -r "$OUT/times.tsv" | head -8 | awk -F'\t' '{ printf "- `%s` %s %s\n", $1, $2, $3 }'
} > "$OUT/summary.md"
cat "$OUT/summary.md"

if [ -n "$BASE" ] && [ -f "$BASE/verdicts.tsv" ]; then
  # on the files of both runs
  awk -F'\t' 'NR == FNR { keep[$1] = 1; next } keep[$1]' "$OUT/files" "$BASE/verdicts.tsv" > "$OUT/base.tsv"
  diff "$OUT/base.tsv" "$OUT/verdicts.tsv" | grep '^[<>]' | sed 's/^</-/; s/^>/+/' > "$OUT/changed.txt"
  echo
  echo "Verdicts that differ from $BASE (- there, + here): $(grep -c '^+' "$OUT/changed.txt")"
  cat "$OUT/changed.txt"
fi
