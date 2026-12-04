# Reproducible build (Goldbach 1+1 formalization, Chapters 1-22)

This archive is a self-contained snapshot of the Lean 4 package `goldbach-ch122-en`.

## Toolchain
* Lean / Lake: `leanprover/lean4:v4.33.1` (see `lean-toolchain`), Windows x86_64.
* mathlib is vendored as a source checkout in `.lake/packages/mathlib` (no network needed).
* `toolchain/lean.exe` is a PE-patched copy of the Lean 4.33.1 executable, kept because some
  antivirus products delete the original; if Lake reports "could not detect the configuration of the
  Lake installation", copy `toolchain/lean.exe` to `<lean-sysroot>\bin\lean.exe`.

## Build
```
lake build            # builds every module of the Goldbach library (expected: Build completed successfully, 8765 jobs)
powershell -ExecutionPolicy Bypass -File verify.ps1   # expected: OK: 82/82 files match SHA256_MANIFEST.txt
```

## Expected state (this snapshot)
| item | expected |
|---|---|
| Lean files | 62 modules in `Goldbach/` + `Goldbach.lean` (63 files) |
| total lines | 84,406 |
| `sorry` | 0 (`Select-String -Path Goldbach\*.lean -Pattern '\bsorry\b'` returns nothing) |
| axiom declarations | 13 (6 classical external + 7 interface) |
| main theorem | `Goldbach.Main.strong_goldbach_conjecture` (type-checks; proof depends on the listed axioms) |

## Audit commands
```
# list axioms declared in the package
Select-String -Path Goldbach\*.lean -Pattern '^axiom '
# theorem-level dependency audit (in a file importing Goldbach.Main)
import Goldbach.Main
#print axioms strong_goldbach_conjecture
```
