#!/usr/bin/env bash
# Build script for the Lean 4 formalization of Chapters 5-22 of
# "An Unconditional Proof of the Strong Goldbach Conjecture (1+1)".
#
# Steps
#   1. check the Lean toolchain   (lean-toolchain / lake --version)
#   2. fetch mathlib's prebuilt .olean files   (lake exe cache get)
#   3. build all 53 modules                        (lake build)
#
# Usage
#   ./build.sh               # toolchain check -> cache get -> build
#   ./build.sh --skip-cache  # skip the mathlib cache download

set -euo pipefail
cd "$(dirname "$0")"

step() { printf '\n=== %s ===\n' "$1"; }
die()  { printf '\nERROR: %s\n' "$1" >&2; exit 1; }

# ---------------------------------------------------------------- 1. toolchain
step '1/3  Checking the Lean toolchain'

[ -f lean-toolchain ] || die "lean-toolchain not found"
want="$(tr -d '[:space:]' < lean-toolchain)"
want_ver="${want##*:}"
want_ver="${want_ver#v}"

command -v lake >/dev/null 2>&1 || die "'lake' not found on PATH.
Install elan (the Lean toolchain manager) from https://github.com/leanprover/elan
and re-run; elan fetches the toolchain '$want' automatically."

lake_out="$(lake --version 2>&1 | tr -d '\r')"
printf '  required : %s\n' "$want"
printf '  detected : %s\n' "$lake_out"

case "$lake_out" in
  *"$want_ver"*) : ;;
  *) die "Wrong Lean toolchain.
  required : $want
  detected : $lake_out
Install it with:  elan toolchain install $want" ;;
esac
printf '  toolchain OK\n'

# ------------------------------------------------------------ 2. mathlib oleans
step '2/3  Fetching prebuilt mathlib artifacts'

skip_cache=0
for a in "$@"; do [ "$a" = "--skip-cache" ] && skip_cache=1; done

if [ "$skip_cache" = 1 ]; then
  printf '  skipped (--skip-cache)\n'
elif [ -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  printf '  mathlib artifacts already present, skipping\n'
else
  printf '  lake exe cache get   (a few GB on the first run)\n'
  lake exe cache get || printf 'WARNING: lake exe cache get failed; the build will try to compile mathlib from source.\n' >&2
fi
printf '  mathlib OK\n'

# ---------------------------------------------------------------- 3. build
step '3/3  Building the Goldbach chapters'
lake build

n="$(find Goldbach -maxdepth 1 -name '*.lean' -type f | wc -l | tr -d ' ')"
printf '\nBuild finished successfully: %s chapter modules.\n' "$n"