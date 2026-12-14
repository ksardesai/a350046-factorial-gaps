#!/usr/bin/env bash
# Use only after the successful export replay in replay-proof.sh.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
test -f replay/Main.olean
paths=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$PWD/replay:$paths"
lean --version
lean -j1 -o replay/BoundSolution.olean BoundSolution.lean
lean -j1 -o replay/Exact.olean Exact.lean
lean -j1 AuditExact.lean | tee replay/verification.txt
lean -j1 Direct.lean | tee replay/direct.txt
