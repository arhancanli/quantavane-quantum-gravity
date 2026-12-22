#!/bin/zsh
# usage: ./check.sh [File ...]   compiles the files in order (default: all), one Lean process, -j2.
# Full output goes to build/<File>.log; errors and axiom lines are printed.
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$(printf '%s:' ${MATHLIB_DIR:?set MATHLIB_DIR to a project with a built Mathlib}/.lake/packages/*/.lake/build/lib/lean)$PWD/build"
mkdir -p build
files=("$@"); (( $# )) || files=(QGDefs QGFarkas QGCube QGLocal QGGraph QGThmA)
for f in $files; do
  rm -f build/$f.olean; t=$SECONDS
  nice -n 10 lean -j2 -DautoImplicit=false -Dlinter.all=false -o build/$f.olean $f.lean > build/$f.log 2>&1; rc=$?
  echo "== $f exit $rc, $((SECONDS-t)) s, errors $(grep -c 'error' build/$f.log), sorry $(grep -c "declaration uses" build/$f.log)"
  grep -A14 "error" build/$f.log | cut -c1-220 | head -${LINES_MAX:-60}
  grep -A3 "depends on axioms" build/$f.log
  (( rc == 0 )) || { echo "STOPPED at $f"; exit 1 }
done
echo "ALL COMPILED"
