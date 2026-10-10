#!/bin/bash
# Provenance grep: all remote branches, all file types (text), case-insensitive, fixed strings.
cd /home/user/arithmetic-cohomology
OUT=/tmp/claude-0/-home-user/439dba46-ea27-5371-8799-7c0ca3c27f90/scratchpad/petri_support/freeze/grep_raw.txt
REFS=$(git branch -r | grep -v HEAD | sed 's/^ *//')
git grep -I -i -n -F \
  -e "no-two-face" -e "no two face" -e "two-face" \
  -e "zero-sum" -e "zero sum" \
  -e "subset-face" -e "subset face" \
  -e "descendant" \
  -e "thickness outlet" -e "outlet" \
  -e "primitive Petri" -e "jet estimate" \
  -e "remaining-gaps" -e "remaining gaps" \
  -e "stable-frame" -e "finite-place" -e "common-divisor" \
  $REFS > $OUT 2>/dev/null
wc -l $OUT
