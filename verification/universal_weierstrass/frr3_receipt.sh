#!/usr/bin/env bash
# Usage: frr3_receipt.sh <milestone> <label> <audit.lean> <module>...   (run from the repo root)
# Deletes the listed modules' oleans, rebuilds them, runs the axiom audit, scans the sources.
set -u
MS="$1"; LABEL="$2"; AUDIT="$3"; shift 3
OUT="verification/universal_weierstrass/RECEIPT_$(date -u +%Y-%m-%d)_${MS}_${LABEL}.txt"
FILES=(); for m in "$@"; do FILES+=("$(echo "$m" | tr . /).lean"); done
{
echo "# Receipt (targeted: the listed modules' oleans were deleted and rebuilt)"
echo "date_utc: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo "git_head_before_commit: $(git rev-parse HEAD)"
echo "lean: $(lean --version)"
echo "mathlib checkout HEAD: $(git -C .lake/packages/mathlib rev-parse HEAD)"
echo; echo "## sha256 of checked sources"
sha256sum "${FILES[@]}" "$AUDIT"
for f in "${FILES[@]}"; do rm -f ".lake/build/lib/lean/${f%.lean}.olean"; done
echo; echo "## command 1: lake build $*"
lake build "$@" 2>&1 | grep -E "Built RequestProject\.Deligne\.FRR|error|completed"; echo "exit_code: ${PIPESTATUS[0]}"
echo; echo "## command 2: lake env lean $AUDIT"
lake env lean "$AUDIT" 2>&1; echo "exit_code: $?"
echo; echo "## source scan: grep -nwE sorry|admit|axiom|unsafe|implemented_by|native_decide (lines containing #print axioms removed)"
grep -nwE "sorry|admit|axiom|unsafe|implemented_by|native_decide" "${FILES[@]}" "$AUDIT" | grep -v "#print axioms" || echo "(no matches)"
} > "$OUT"
echo "$OUT"
