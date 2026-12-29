#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail

project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)

scan_sources() {
    local source_dir=$1 status=0 failed=0
    [[ -d "$source_dir" ]] || { echo "ERROR: missing source directory: $source_dir" >&2; return 2; }
    # Scan all Lean files except RegistryChallenge.lean for sorry / forbidden constructs.
    (cd "$source_dir" && rg --hidden --no-ignore -n -w --glob '*.lean' \
        --glob '!.lake/**' --glob '!.git/**' --glob '!RegistryChallenge.lean' \
        'sorry|admit|sorryAx|native_decide|implemented_by|extern|unsafe|debug[.]skipKernelTC|csimp' .) || status=$?
    if (( status == 0 )); then
        echo 'ERROR: proof hole or forbidden proof construct in local Lean sources.' >&2
        failed=1
    elif (( status != 1 )); then return "$status"; fi
    # Zero custom axioms anywhere (including RegistryChallenge.lean).
    status=0
    (cd "$source_dir" && rg --hidden --no-ignore -n -w --glob '*.lean' \
        --glob '!.lake/**' --glob '!.git/**' '^\s*axiom\b' .) || status=$?
    if (( status == 0 )); then
        echo 'ERROR: custom axiom declaration found in local Lean sources.' >&2
        failed=1
    elif (( status != 1 )); then return "$status"; fi
    return "$failed"
}

main() {
    cd "$project_dir"
    scan_sources .
    lake build HeatKernelQI RegistryChallenge RegistrySolution
    lake env lean PrintAxioms.lean
    echo 'PASS: project builds; source policy passes; all axioms are standard.'
}

main "$@"
