#Requires -Version 5.1
<#
  Build script for the Lean 4 formalization of Chapters 5-22 of
  "An Unconditional Proof of the Strong Goldbach Conjecture (1+1)".

  Steps
    1. check the Lean toolchain   (lean-toolchain / lake --version)
    2. fetch mathlib's prebuilt .olean files   (lake exe cache get)
    3. build all 53 modules                        (lake build)

  Usage
    powershell -ExecutionPolicy Bypass -File build.ps1
    powershell -ExecutionPolicy Bypass -File build.ps1 -SkipCache
#>
[CmdletBinding()]
param([switch]$SkipCache)

$ErrorActionPreference = 'Stop'
$root = if ($PSScriptRoot) { $PSScriptRoot } else { (Get-Location).Path }
Set-Location $root

function Step($m) { Write-Host "`n=== $m ===" -ForegroundColor Cyan }
function Fail($m) { Write-Host "`nERROR: $m" -ForegroundColor Red; exit 1 }

# ---------------------------------------------------------------- 1. toolchain
Step '1/3  Checking the Lean toolchain'

$tcFile = Join-Path $root 'lean-toolchain'
if (-not (Test-Path $tcFile)) { Fail "lean-toolchain not found in $root" }
$want    = (Get-Content $tcFile -Raw).Trim()
$wantVer = ($want -split ':')[-1].TrimStart('v')

if (-not (Get-Command lake -ErrorAction SilentlyContinue)) {
  Fail @"
'lake' was not found on PATH.

Install elan (the Lean toolchain manager) first:
    https://github.com/leanprover/elan
then re-run this script; elan fetches the toolchain '$want' automatically.
"@
}

$lakeOut = (& lake --version 2>&1 | Out-String).Trim()
Write-Host "  required : $want"
Write-Host "  detected : $lakeOut"
if ($lakeOut -notmatch [regex]::Escape($wantVer)) {
  Fail @"
Wrong Lean toolchain.

  required : $want
  detected : $lakeOut

Install the pinned toolchain and re-run:
    elan toolchain install $want
"@
}
Write-Host '  toolchain OK' -ForegroundColor Green

# ------------------------------------------------------------ 2. mathlib oleans
Step '2/3  Fetching prebuilt mathlib artifacts'

$mathlibOlean = Join-Path $root '.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean'
if ($SkipCache) {
  Write-Host '  skipped (-SkipCache)'
} elseif (Test-Path $mathlibOlean) {
  Write-Host '  mathlib artifacts already present, skipping'
} else {
  Write-Host '  lake exe cache get   (a few GB on the first run)'
  & lake exe cache get
  if ($LASTEXITCODE -ne 0) {
    Write-Warning 'lake exe cache get failed. The build will then try to compile mathlib from source, which takes hours.'
  }
}
Write-Host '  mathlib OK' -ForegroundColor Green

# ---------------------------------------------------------------- 3. build
Step '3/3  Building the Goldbach chapters'
& lake build
if ($LASTEXITCODE -ne 0) { Fail 'lake build failed' }

$n = (Get-ChildItem (Join-Path $root 'Goldbach') -Filter *.lean -File).Count
Write-Host "`nBuild finished successfully: $n chapter modules." -ForegroundColor Green