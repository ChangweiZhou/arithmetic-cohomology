#!/bin/bash
# slot.sh CMD... : run CMD holding one of 2 global compile slots (RAM: ~6.5 GB per Lean process)
while true; do
  for i in 1 2; do
    exec 9>/tmp/claude-0/leanslot$i.lock
    if flock -n 9; then "$@"; rc=$?; flock -u 9; exit $rc; fi
  done
  sleep 3
done
