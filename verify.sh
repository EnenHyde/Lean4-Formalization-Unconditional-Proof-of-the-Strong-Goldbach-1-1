#!/usr/bin/env bash
# Recompute the SHA-256 of every source and configuration file listed in
# SHA256_MANIFEST.txt and report any mismatch.
set -uo pipefail
cd "$(dirname "$0")"

if command -v sha256sum >/dev/null 2>&1; then
  hash_of() { sha256sum "$1" | awk '{print toupper($1)}'; }
else
  hash_of() { shasum -a 256 "$1" | awk '{print toupper($1)}'; }
fi

bad=0; n=0
while IFS= read -r line; do
  printf '%s' "$line" | grep -Eq '^[0-9a-fA-F]{64}  ' || continue
  want=$(printf '%s' "$line" | cut -c1-64 | tr 'a-f' 'A-F')
  file=$(printf '%s' "$line" | cut -c67-)
  n=$((n + 1))
  if [ ! -f "$file" ]; then echo "MISSING  $file"; bad=$((bad + 1)); continue; fi
  got=$(hash_of "$file")
  if [ "$got" != "$want" ]; then echo "MISMATCH $file"; bad=$((bad + 1)); fi
done < SHA256_MANIFEST.txt

if [ "$bad" -eq 0 ]; then echo "OK: $n/$n files match SHA256_MANIFEST.txt"
else echo "FAILED: $bad of $n files differ"; exit 1; fi