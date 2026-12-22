#!/bin/zsh
# Theorem W rebuilt from nothing in its own folder build_W (nothing else is touched). One Lean process, -j2.
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
rm -rf build_W; mkdir build_W
export LEAN_PATH="$(printf '%s:' ${MATHLIB_DIR:?set MATHLIB_DIR to a project with a built Mathlib}/.lake/packages/*/.lake/build/lib/lean)$PWD/build_W"
files=(QGDefs QGFarkas QGCube QGLocal QGGraph QGThmA QGWGraph QGWStar QGWStep QGWImprove QGWThm)
echo "START $(date)"; lean --version; for f in $files; do shasum -a 256 $f.lean; done
echo "sorry/native_decide/axiom/set_option lines in the sources: $(cat ${files/%/.lean} | grep -vE '^#print' | grep -cE '\bsorry\b|native_decide|^axiom |set_option|unsafe|implemented_by')"
for f in $files; do
  t=$SECONDS
  nice -n 10 lean -j2 -DautoImplicit=false -Dlinter.all=false -o build_W/$f.olean $f.lean > build_W/$f.log 2>&1; rc=$?
  echo "== $f exit $rc, $((SECONDS-t)) s, errors $(grep -c 'error' build_W/$f.log), sorry $(grep -c 'declaration uses' build_W/$f.log)"
  grep "depends on axioms" build_W/$f.log
  (( rc == 0 )) || { echo "RESULT compile failed at $f $(date)"; exit 1 }
done
echo "RESULT done $(date)"
