#!/bin/bash
# lb.sh MODULE : lake build one module while holding a global compile slot
cd /home/user/falt
export PATH=$HOME/.elan/bin:$PATH
/home/user/rrwork/slot.sh bash -c 'timeout 1500 lake build "$1" 2>&1 | grep -E "error|Build completed" | head -20' _ "$1"
