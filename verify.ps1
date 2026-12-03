#Requires -Version 5.1
<#
  Recompute the SHA-256 of every source and configuration file listed in
  SHA256_MANIFEST.txt and report any mismatch.
#>
$ErrorActionPreference = 'Stop'
Set-Location $PSScriptRoot

$bad = 0; $n = 0
foreach ($line in Get-Content 'SHA256_MANIFEST.txt') {
  if ($line -notmatch '^([0-9a-fA-F]{64})\s{2}(.+)$') { continue }
  $want = $Matches[1].ToUpperInvariant()
  $file = $Matches[2].Trim()
  $n++
  if (-not (Test-Path -LiteralPath $file)) { Write-Host "MISSING  $file"; $bad++; continue }
  $got = (Get-FileHash -LiteralPath $file -Algorithm SHA256).Hash
  if ($got -ne $want) { Write-Host "MISMATCH $file"; $bad++ }
}
if ($bad -eq 0) { Write-Host "OK: $n/$n files match SHA256_MANIFEST.txt" -ForegroundColor Green }
else { Write-Host "FAILED: $bad of $n files differ" -ForegroundColor Red; exit 1 }