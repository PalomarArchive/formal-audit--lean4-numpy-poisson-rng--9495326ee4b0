#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
mkdir -p results
for name in cells numerics verify shifts thresholds atlas audit events extremes; do
    opts=()
    if [[ "$name" == atlas ]]; then opts=(-j "${JOBS:-1}"); fi
    python3 "verification/$name.py" "${opts[@]}" | tee "results/$name.txt"
done
lake build
lake env lean Audit.lean | tee results/lean.txt
if [[ "${1:-}" == --extras ]]; then
    for name in demo independent recheck contacts; do
        python3 "verification/$name.py" | tee "results/$name.txt"
    done
fi
