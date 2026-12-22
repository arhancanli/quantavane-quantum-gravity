#!/bin/zsh
# Dilworth corollary (QGDil) and Theorem L (QGL files), on top of the compiled Theorem A, C, D files. Waits (at most 6 min) while another
# Lean process of this project (files QG*) is running, and before each file.
cd "$(dirname "$0")"
echo "START $(date)"; shasum -a 256 $(ls QG*.lean | grep -v "^QGW")
files=("$@"); (( $# )) || files=(QGDil QGLFun QGLGraph QGLThm)
for f in $files; do
  n=0; while pgrep -f 'bin/lean .*QG[A-Za-z]*\.lean' > /dev/null && (( n < 36 )); do sleep 10; n=$((n+1)); done
  pgrep -f 'bin/lean .*QG[A-Za-z]*\.lean' > /dev/null && { echo "RESULT another Lean job of this project still runs, not started $(date)"; exit 2 }
  ./check.sh $f < /dev/null | grep -v '^ALL COMPILED' ; (( pipestatus[1] == 0 )) || { echo "RESULT compile failed at $f $(date)"; exit 1 }
done
echo "forbidden words: $(cat QGDil.lean QGL[A-Z]*.lean | grep -cE 'sorry|native_decide|^axiom|set_option|admit|unsafe|implemented_by')"
echo "RESULT done $(date)"
