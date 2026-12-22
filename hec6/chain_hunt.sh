#!/bin/zsh
cd $QG_ROOT/hec6; export OMP_NUM_THREADS=1
while pgrep -f 'hec6/stubborn2.py' >/dev/null; do sleep 15; done
nice -n 10 python3 "$PWD/merge_hunt2.py" 3000 2400 > data/merge_3000.log 2>&1
