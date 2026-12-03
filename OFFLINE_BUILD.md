# Offline build notes (fully self-contained resource package)

This directory is the **complete, offline-compilable** resource package for the English
edition of the Lean 4 formalization of Chapters 1–22 of
*An Unconditional Proof of the Strong Goldbach Conjecture (1+1)*.

## What is inside (compared with the small `goldbach-ch122.zip`)

| Item | Size (unpacked) | Note |
|---|---:|---|
| `Goldbach/` + `Goldbach.lean` | 2.8 MB | 53 modules, 53,565 lines |
| `.lake/build/` | 347 MB | prebuilt artifacts for all 53 project modules |
| `.lake/packages/mathlib/` | **11.0 GB** | mathlib source checkout **plus its prebuilt `.olean` build tree** |
| `.lake/packages/{aesop,…}` | 376 MB | mathlib's 8 dependencies, already built |
| docs & scripts | — | README, PREBUILT, SOURCE_FILE_INDEX, SHA256_MANIFEST, NOTE_ch18_completion |

Because mathlib's compiled artifacts are **bundled**, no network access and no
`lake exe cache get` is needed: the whole package builds offline.

## Requirements

* **Lean 4.33.1 toolchain** (`leanprover/lean4:v4.33.1`), installed via
  [elan](https://github.com/leanprover/elan) from the `lean-toolchain` file.
  If a sibling `toolchain/lean-4.33.1-windows/` directory is present (in the parent
  directory of this package), it can be used directly instead — see below.
* About **15 GB** of free disk in total.

## Build

```powershell
# with elan on PATH:
powershell -ExecutionPolicy Bypass -File build.ps1   # skips cache get automatically
# or by hand:
lake build
```

`build.ps1` / `build.sh` detect `.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean`
and therefore **skip** the `lake exe cache get` step entirely.

If you want to use the bundled toolchain copy (parent directory):

```powershell
$env:PATH = "<parent>\toolchain\lean-4.33.1-windows\bin;" + $env:PATH
cd <this directory>
lake build
```

## Expected result

```
Build completed successfully (8759 jobs)
```

* incremental (using the shipped artifacts): **about 6–10 seconds**
* from scratch (project modules only, mathlib replayed from the bundled artifacts):
  **797 s ≈ 13.3 min** measured on the author's machine

## Integrity

`SHA256_MANIFEST.txt` covers all 64 source/configuration files (65 with this note);
verify with

```powershell
powershell -ExecutionPolicy Bypass -File verify.ps1
```

expected: `OK: 65/65 files match SHA256_MANIFEST.txt` (64/64 for the manifest without this note).

## Status

* Chapters 5–18: **no `sorry`**.
* Chapters 19–22: 23 `sorry` (the synthesis block).
* 11 custom `axiom`s (unchanged from the previous release, plus `perron_representation_axiom`
  already present in Chapter 18).
* The final theorem `Goldbach/Main.lean:strong_goldbach_conjecture` is stated but still depends on
  the synthesis gaps listed above; see `README.md` and `NOTE_ch18_completion.md`.
