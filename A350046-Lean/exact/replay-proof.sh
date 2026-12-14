#!/usr/bin/env bash
# Alternative to the source build of grh-compact. See README.md.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
input=compact-solution.ndjson
expected=ab7b4223b9bd748a1aa68bdb63afb6d6264121fc834aadba7ba3d3796c32115b
python3 - "$input" "$expected" <<'PY'
import hashlib,sys
digest=hashlib.sha256()
with open(sys.argv[1],"rb") as f:
    for buf in iter(lambda:f.read(4194304), b""):
        digest.update(buf)
if digest.hexdigest()!=sys.argv[2]:
    sys.exit("Proof export checksum mismatch")
print("SHA-256 matched", digest.hexdigest())
PY
lake build Bridge SchoenfeldRH.Main
mkdir -p replay
lean -c replay/ReplayExport.c ReplayExport.lean
leanc -O3 -o replay/ReplayExport replay/ReplayExport.c -lLeanExport
lake env ./replay/ReplayExport "$input" replay/Main.olean Mathlib Main riemannHypothesis | tee replay/replay.log
bash finish-replay.sh
