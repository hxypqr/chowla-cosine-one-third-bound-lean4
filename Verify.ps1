# Rebuild, check the public statements, inventory axiom dependencies and
# replay the proof terms in a fresh Lean environment containing only Mathlib.
[CmdletBinding()]
param([int]$Jobs = 6, [switch]$FetchCache)
$ErrorActionPreference = "Stop"
$previous = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    if ($Jobs -lt 1) { throw "Jobs must be positive." }
    $env:LEAN_NUM_THREADS = "$Jobs"
    if ($FetchCache) {
        & lake exe cache get
        if ($LASTEXITCODE -ne 0) { throw "Mathlib cache retrieval failed." }
    }
    & lean --version
    if ($LASTEXITCODE -ne 0) { throw "Lean was not found." }
    & lake build
    if ($LASTEXITCODE -ne 0) { throw "Lake build failed." }
    & lake env lean "-j$Jobs" Audit.lean
    if ($LASTEXITCODE -ne 0) { throw "Statement or axiom audit failed." }
    & lake env lean "-j$Jobs" --run Replay.lean
    if ($LASTEXITCODE -ne 0) { throw "Kernel replay failed." }
    & lake env lean "-j$Jobs" ChowlaOneThird.lean
    if ($LASTEXITCODE -ne 0) { throw "Single-file check failed." }
} finally {
    Pop-Location
    $env:LEAN_NUM_THREADS = $previous
}
