#!/bin/sh
set -eu

route_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo_dir=$(CDPATH= cd -- "$route_dir/../.." && pwd)
upstream_dir='/Users/pencilbard/.codex/worktrees/cor312-upstream/Mochizuki project'
upstream_commit=0fdaadca72db4e95854ad3daa4fc9fb6a42d7726
spec_sha=063b5969b23105a7b13ee9eae6ebb74a35d6a9a8971179fac078a9d240b7b358

test "$(git -C "$upstream_dir" rev-parse HEAD)" = "$upstream_commit"
actual_spec_sha=$(shasum -a 256 "$upstream_dir/Iut/Multiradial/Spec.lean")
test "${actual_spec_sha%% *}" = "$spec_sha"
cd "$repo_dir"
mkdir -p "$route_dir/isolated/Iut/Multiradial"
export LEAN_NUM_THREADS=2
export XDG_CACHE_HOME="$repo_dir/.cache-home"

# Set the search prefix *inside* lake env, ahead of the old primary Iut tree.
run_lean() {
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH"; export LEAN_PATH; shift; exec lean "$@"' \
    lean-run "$route_dir/isolated:$route_dir" "$@"
}

run_lean --root="$route_dir" -DrelaxedAutoImplicit=false -Dwarn.sorry=true \
  "$route_dir/CollapsedHull.lean" -o "$route_dir/CollapsedHull.olean"
run_lean --root="$upstream_dir" -DrelaxedAutoImplicit=false -Dwarn.sorry=true \
  "$upstream_dir/Iut/Multiradial/Spec.lean" \
  -o "$route_dir/isolated/Iut/Multiradial/Spec.olean"
run_lean --root="$route_dir" -DrelaxedAutoImplicit=false -Dwarn.sorry=true \
  "$route_dir/FixedGluingRecovery.lean" -o "$route_dir/FixedGluingRecovery.olean"
run_lean --root="$route_dir" -DrelaxedAutoImplicit=false -Dwarn.sorry=true \
  "$route_dir/FixedGluingMR.lean" -o "$route_dir/FixedGluingMR.olean"
run_lean --root="$route_dir" -DrelaxedAutoImplicit=false -Dwarn.sorry=true \
  "$route_dir/FixedGluingAudit.lean" > "$route_dir/FixedGluingAudit.log" 2>&1
cat "$route_dir/FixedGluingAudit.log"
