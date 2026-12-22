#!/bin/zsh
# Theorem C: recompiles the five QGC files on top of the compiled Theorem A files (./check.sh first if build/ is empty)
cd "$(dirname "$0")"
echo "START $(date)"; shasum -a 256 *.lean
rm -f build/QGC{Fun,Graph,Local,Thm,Check}.olean
./check.sh QGCFun QGCGraph QGCLocal QGCThm QGCCheck < /dev/null || { echo "RESULT compile failed $(date)"; exit 1 }
echo "forbidden words: $(grep -nE 'sorry|native_decide|^axiom|set_option|admit|unsafe|implemented_by' QGC*.lean | grep -vc '^QGCube')"
echo "RESULT done $(date)"
