#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
if [[ $# -gt 1 || ( $# == 1 && $1 != --extras ) ]]; then
    echo "Usage: bash scripts/check.sh [--extras]" >&2
    exit 2
fi

if grep -rEnw --include='*.lean' 'sorry|sorryAx|admit|axiom|native_decide|implemented_by' Poisson.lean Poisson Palomar/Solution.lean; then
    echo "Unexpected proof placeholder or external computation." >&2
    exit 1
fi

mkdir -p .lake
work=$(mktemp -d -p .lake checks.XXXXXXXX)
for name in cells numerics verify shifts thresholds atlas audit events extremes; do
    options=()
    if [[ "$name" == atlas ]]; then
        options=(-j "${JOBS:-1}" --output "$work/data")
    fi
    echo "Checking $name"
    python3 "scripts/$name.py" "${options[@]}" > "$work/$name.txt"
    diff -u "docs/results/$name.txt" "$work/$name.txt"
    if [[ "$name" == atlas ]]; then
        diff -ru docs/data "$work/data"
    fi
done

if [[ "${1:-}" == --extras ]]; then
    for name in demo independent recheck contacts; do
        python3 "scripts/$name.py" | tee "$work/$name.txt"
    done
fi
echo "Reproduction output in $work"
