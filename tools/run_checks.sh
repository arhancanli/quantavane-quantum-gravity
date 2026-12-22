#!/bin/sh
# Runs the quick exact checks, three at a time (about a minute). Needs Python 3 with numpy, scipy, highspy, and a C++17 compiler.
# usage: tools/run_checks.sh [python]
cd "$(dirname "$0")/.." || exit 1
QG_ROOT=$PWD; export QG_ROOT OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
PY=${1:-python3}; OUT=$(mktemp -d); export PY OUT
for f in ntypes ntypes_partial; do [ -x hec6/$f ] || c++ -O2 -std=c++17 -o hec6/$f hec6/$f.cpp || exit 1; done
if command -v shasum >/dev/null; then SHA='shasum -a 256'; else SHA=sha256sum; fi; export SHA
cat > "$OUT/jobs" <<'J'
lean-hashes|lean|$SHA -c REPLAYED.sha256
paper-hashes|paper/anc|$SHA -c MANIFEST.sha256
paper-graphs|paper/anc|$PY check_graphs.py
paper-certificate|paper/anc|$PY check_certificate.py
paper-examples|paper/anc|$PY check_examples.py
paper-JC|paper/anc|$PY check_JC.py
paper-facets5|paper/anc|$PY check_facets5.py
paper-tamper|paper/anc|$PY test_tamper.py
emptied-42|paper/anc/emptied|$PY verify.py@@42 of 42$
emptied-42-second|paper/anc/emptied|$PY verify2.py@@42 of 42
certificate-second|hec6|$PY referee_method/verify_hard.py method/cert_row1_minus_bell.json@@^VALID N=7 labels 140 
graphs-39|hec6|$PY exact39.py@@exact integer graphs 39 of 39 
theorem-C-random|hec6|$PY coord_thmC.py@@^data sets 1500 .* construction ok 1500 . final count ok .corrected. 1500 
theorem-D-random|hec6|$PY coord_thmD.py@@random cases, failures: 0$
theorem-K-random|.|$PY prior_art/coord_lock.py@@^random e .*: 400 . negative on some graph: 0 
J
cat > "$OUT/one.sh" <<'J'
l=$(grep "^$1|" "$OUT/jobs"); d=$(echo "$l" | cut -d'|' -f2); c=$(echo "$l" | cut -d'|' -f3-); e=; case $c in *@@*) e=${c#*@@}; c=${c%%@@*};; esac
( cd "$d" && eval "$c" ) > "$OUT/$1.log" 2>&1; r=$?; [ -z "$e" ] || grep -q "$e" "$OUT/$1.log" || r=99      # 99: the expected verdict was not printed
echo "$r" > "$OUT/$1.rc"
if [ "$r" = 0 ]; then echo "ok    $1"; else echo "FAIL  $1 (exit $r), log $OUT/$1.log"; fi
J
want=$(wc -l < "$OUT/jobs" | tr -d ' ')
cut -d'|' -f1 "$OUT/jobs" | xargs -P 3 -n 1 sh "$OUT/one.sh"
good=$(cat "$OUT"/*.rc | grep -c '^0$')
echo "$good of $want checks passed. Logs: $OUT"; [ "$good" = "$want" ]      # a check that never ran counts as a failure
