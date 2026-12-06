# Reproducible build (Goldbach 1+1 formalization, Chapters 1-22)

This archive is a self-contained snapshot of the Lean 4 package `goldbach-ch122-en`.

## Toolchain
* Lean / Lake: `leanprover/lean4:v4.33.1` (see `lean-toolchain`), Windows x86_64.
* mathlib is vendored as a source checkout in `.lake/packages/mathlib` (no network needed).
* `toolchain/lean.exe` + `toolchain/lake.exe` are copies of the Lean 4.33.1 binaries;`toolchain/lean_patched_4.33.1.exe` is a PE-patched Lean copy kept because some antivirus products delete the original. If Lake reports "could not detect the configuration of the Lake installation", copy `toolchain/lean.exe` to `<lean-sysroot>\bin\lean.exe` and `toolchain/lake.exe` to `<lean-sysroot>\bin\lake.exe`.

## Build
```
lake build            # builds every module of the Goldbach library (expected: Build completed successfully, 8800 jobs)
powershell -ExecutionPolicy Bypass -File verify.ps1   # expected: OK: 115/115 files match SHA256_MANIFEST.txt
```

## Expected state (this snapshot)
| item | expected |
|---|---|
| Lean files | 95 modules in `Goldbach/` + `Goldbach.lean` (96 files) |
| total lines | 125,066 |
| `sorry` | 0 (`Select-String -Path Goldbach\*.lean -Pattern '\bsorry\b'` returns nothing) |
| axiom declarations | 7 (3 classical external: vinogradov_korobov_L_bound, pnt_effective, siegel_walfisz; 4 interface: Vmin_31_perron_axiom, Cmin_o_of_N, Vmin_11_o_of_NL, Vmin_21_o_of_NL) |
| main theorem | `Goldbach.Main.strong_goldbach_conjecture` (type-checks; proof depends on the listed axioms) |

## Audit commands
```
# list axioms declared in the package
Select-String -Path Goldbach\*.lean -Pattern '^axiom '
# theorem-level dependency audit (in a file importing Goldbach.Main)
import Goldbach.Main
#print axioms strong_goldbach_conjecture
```

## External contribution (GitHub PR #18)

The Perron contour-shift machinery of `Goldbach/PerronCentered*.lean`, `Goldbach/PerronCoefficient*.lean`,
`Goldbach/PerronLogMellin*.lean`, `Goldbach/PerronProduct*.lean`, `Goldbach/PerronRepresentation.lean`
(and large additions to `Goldbach/PerronD31.lean`, `Goldbach/PerronContour.lean`, `Goldbach/Chapter17_Ramanujan.lean`,
`Goldbach/AxerM1U.lean`, `Goldbach/Chapter18_PoleCancellation.lean`) is integrated from
GitHub PR #18 by **imzhou** (commit `a60dfde`, `123b9b5`), merged in round 315.
It reduces `Vmin_31_perron_axiom` to the concrete estimate
`centeredCoeffWeightedRawLeftRemainder = o(N/log N)` (see `PerronCoefficientWeightedResidue.lean`).
The axiom count stayed at 7 (the PR's removal of `perron_representation_axiom` was already done in round 110).

## Note on the Clean snapshot

The clean reproducibility package excludes all build artifacts (`.lake/build`, `.lake/packages/*/.lake`).
Everything needed for a from-scratch build is vendored: the pinned toolchain (`lean-toolchain`),
the dependency sources under `.lake/packages/`, and `lake-manifest.json`.
