#!/bin/sh
# First build Iut.Wall.QPilotRegion, Iut.Wall.EtaAlg and
# Iut.WallEquiv.NonDerivable in the pinned checkout, then run:
#   sh verify.sh /absolute/path/to/iut-checkout
set -eu

if [ "$#" -ne 1 ]; then
  printf '%s\n' 'Usage: sh verify.sh /absolute/path/to/pinned-iut-checkout' >&2
  exit 2
fi

proof_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
checkout_dir=$(CDPATH= cd -- "$1" && pwd)
expected_rev=0fdaadca72db4e95854ad3daa4fc9fb6a42d7726
actual_rev=$(git -C "$checkout_dir" rev-parse HEAD)
if [ "$actual_rev" != "$expected_rev" ]; then
  printf 'Expected revision %s; found %s\n' "$expected_rev" "$actual_rev" >&2
  exit 2
fi

cd "$checkout_dir"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p "$proof_dir/verification"

for proof_module in MochizukiFinalStep UpstreamInsufficiency ConditionalAudit MochizukiTriangles; do
  if lake env lean --root="$proof_dir" -DrelaxedAutoImplicit=false -Dwarn.sorry=true \
      "$proof_dir/$proof_module.lean" \
      -o "$checkout_dir/.lake/build/lib/lean/$proof_module.olean" \
      > "$proof_dir/verification/$proof_module.log" 2>&1; then
    printf 'Checked %s\n' "$proof_module"
  else
    cat "$proof_dir/verification/$proof_module.log"
    exit 1
  fi
done

if lake env lean --root="$proof_dir" -DrelaxedAutoImplicit=false -Dwarn.sorry=true \
    "$proof_dir/Audit.lean" > "$proof_dir/verification/Audit.log" 2>&1; then
  cat "$proof_dir/verification/Audit.log"
else
  cat "$proof_dir/verification/Audit.log"
  exit 1
fi

printf '%s\n' "$actual_rev" > "$proof_dir/verification/upstream-commit.txt"
printf '%s\n' 'Compilation completed. Inspect Audit.log for theorem assumptions and kernel axioms.'
