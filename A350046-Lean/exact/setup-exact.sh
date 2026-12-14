#!/usr/bin/env bash
# Run inside the extracted exact project. Git and elan must be installed.
set -euo pipefail
cd "$(dirname "$0")"
fetch_pinned() {
  local path=".lake/packages/$1" url="$2" commit="$3"
  if [ ! -d "$path" ]; then
    git clone "$url" "$path"
    git -C "$path" checkout --quiet --detach "$commit"
  fi
  test "$(git -C "$path" rev-parse HEAD)" = "$commit"
  test -z "$(git -C "$path" status --porcelain)"
}
mkdir -p .lake/packages
fetch_pinned grh-lean https://github.com/lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207
fetch_pinned schoenfeld-rh-lean https://github.com/AndrewVSutherland/schoenfeld-rh-lean 0e52d7b1a83fb548f6395546828a923a2e3d9627
lake exe cache get
