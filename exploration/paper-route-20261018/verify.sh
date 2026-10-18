#!/bin/sh
set -eu

route_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
repo_dir=$(CDPATH= cd -- "$route_dir/../.." && pwd)
cd "$repo_dir"

export LEAN_NUM_THREADS=2
export LEAN_PATH="$route_dir"
export XDG_CACHE_HOME="$repo_dir/.cache-home"

lake env lean --root="$route_dir" -DrelaxedAutoImplicit=false -Dwarn.sorry=true \
  "$route_dir/CollapsedHull.lean" -o "$route_dir/CollapsedHull.olean"
lake env lean --root="$route_dir" -DrelaxedAutoImplicit=false -Dwarn.sorry=true \
  "$route_dir/CompatibleAssignments.lean" -o "$route_dir/CompatibleAssignments.olean"
lake env lean --root="$route_dir" -DrelaxedAutoImplicit=false -Dwarn.sorry=true \
  "$route_dir/Audit.lean" > "$route_dir/Audit.log" 2>&1
cat "$route_dir/Audit.log"
