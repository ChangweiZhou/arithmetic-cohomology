#!/bin/bash
# tl.sh FILE OUT : time a lean check with default heartbeats, write output+time to OUT
# Waits for a free global compile slot (max 2 concurrent Lean processes).
cd /home/user/falt
export PATH=$HOME/.elan/bin:$PATH
/home/user/rrwork/slot.sh bash -c 's=$(date +%s); timeout ${TL_TIMEOUT:-590} lake env lean -DmaxRecDepth=4096 -DsynthInstance.maxHeartbeats=400000 "$1" > "$2" 2>&1; echo "EXIT $? TIME $(( $(date +%s) - s ))s" >> "$2"' _ "$1" "$2"
