#!/bin/zsh
# full rebuild from nothing (the 22 Dec run also tried leanchecker: 11 GB, killed by the governor; not for the Mac)
cd "$(dirname "$0")"
echo "START $(date)"; shasum -a 256 *.lean
./check.sh || { echo "RESULT compile failed $(date)"; exit 1 }
echo "RESULT done $(date)"
