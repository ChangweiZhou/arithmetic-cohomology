#!/usr/bin/env bash
# Receipt for a wF1 (FRR rows C01/E08/E09) milestone.
# usage: scripts/wf1_receipt.sh <milestone_tag> <audit.lean> <module>... -- <extra sha files>...
set -u
tag="$1"; audit="$2"; shift 2
mods=(); extra=()
while [ $# -gt 0 ]; do [ "$1" = "--" ] && { shift; extra=("$@"); break; }; mods+=("$1"); shift; done
out="verification/universal_weierstrass/RECEIPT_$(date -u +%Y-%m-%d)_${tag}.txt"
files=(); for m in "${mods[@]}"; do files+=("$(echo "$m" | tr . /).lean"); done
{
  echo "# Receipt (targeted: the listed modules' oleans were deleted and rebuilt)"
  echo "date_utc: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "git_head_before_commit: $(git rev-parse HEAD)"
  echo "lean: $(lean --version)"
  echo "lake: $(lake --version)"
  echo "mathlib checkout HEAD: $(git -C .lake/packages/mathlib rev-parse HEAD)"
  echo; echo "## sha256 of checked sources"
  sha256sum "${files[@]}" "$audit" "${extra[@]}"
  for f in "${files[@]}"; do rm -f ".lake/build/lib/lean/${f%.lean}.olean"; done
  echo; echo "## command 1: lake build ${mods[*]}"
  lake build "${mods[@]}" 2>&1 | grep -v "Replayed" | tail -20
  echo "exit_code: ${PIPESTATUS[0]}"
  echo; echo "## command 2: lake env lean $audit"
  lake env lean "$audit" 2>&1
  echo "exit_code: $?"
  echo; echo "## source scan: grep -nwE sorry|admit|axiom|unsafe|implemented_by|native_decide (lines containing #print axioms removed)"
  r=$(grep -nwE 'sorry|admit|axiom|unsafe|implemented_by|native_decide' "${files[@]}" "$audit" | grep -v '#print axioms')
  [ -z "$r" ] && echo "(no matches)" || echo "$r"
  echo; echo "## axiom check: every '#print axioms' line is within [propext, Classical.choice, Quot.sound]"
  bad=$(lake env lean "$audit" 2>&1 | grep "depends on axioms" | grep -v -E "\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$")
  [ -z "$bad" ] && echo "(all within)" || echo "$bad"
} > "$out"
echo "$out"
