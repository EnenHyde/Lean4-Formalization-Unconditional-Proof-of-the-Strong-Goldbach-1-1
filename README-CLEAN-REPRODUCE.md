# Clean, self-contained, reproducible build package

**Snapshot**: `goldbach-ch122` — Lean 4 formalization of *An Unconditional Proof of the Strong Goldbach
Conjecture 1+1* (Chapters 1–22) by Zitai Qin, including the GitHub PR #18 contribution (imzhou).

**This package is CLEAN**: it contains only sources (Lean files, lake configuration, vendored dependency
sources, the manuscript, and audit docs). All build artifacts (`.lake/build`, `.lake/packages/*/.lake`,
`*.olean`, `*.ilean`, `*.c`) are excluded.

## Expected state

| item | expected |
|---|---|
| Lean modules/chapter files | 95 modules in `Goldbach/` + `Goldbach.lean` (96 files) |
| total Lean lines | 125,477 |
| `sorry` | 0 |
| axiom declarations | 7 (3 classical external + 4 interface) |
| main theorem | `Goldbach.Main.strong_goldbach_conjecture` |
| full build | `Build completed successfully (8800 jobs)` |
| SHA256 verification | `OK: 115/115 files match SHA256_MANIFEST.txt` |

Axioms (7):
* classical: `vinogradov_korobov_L_bound`, `pnt_effective`, `siegel_walfisz`
* interface: `Vmin_31_perron_axiom`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`

## How to build from scratch (Windows x86_64)

1. Install Lean 4 / Lake via [elan](https://github.com/leanprover/elan): `elan toolchain install leanprover/lean4:v4.33.1`.
   The pin is also recorded in `lean-toolchain`; Lake will honour it automatically.
2. Unpack this archive, then from its root:
   ```
   lake exe cache get     # optional: download mathlib .olean cache (needs network); if unavailable, skip
   lake build             # expected: Build completed successfully (8800 jobs)
   ```
   Note: mathlib is **vendored as source** under `.lake/packages/mathlib` at the commit pinned in
   `lake-manifest.json`, so `lake build` works fully offline (from scratch it takes a long time,
   roughly comparable to building mathlib itself, because no `.olean` cache is shipped in this CLEAN
   snapshot; using `lake exe cache get` first is recommended).
3. Verify the integrity of all sources:
   ```
   powershell -ExecutionPolicy Bypass -File verify.ps1
   # expected: OK: 115/115 files match SHA256_MANIFEST.txt
   ```
4. Audit axioms and `sorry`:
   ```
   Select-String -Path Goldbach\*.lean -Pattern '^axiom '
   Select-String -Path Goldbach\*.lean -Pattern '\bsorry\b'
   ```
5. Theorem-level dependency audit: create a scratch file `Audit.lean` with
   ```
   import Goldbach.Main
   #print axioms strong_goldbach_conjecture
   ```
   and run `lake env lean Audit.lean`.

## Package layout

```
lean-toolchain, lakefile.toml, lake-manifest.json   -- build configuration (pinned)
Goldbach/                  -- 95 Lean modules (Chapters 1-22 + Perron machinery + Main)
Goldbach.lean              -- root module importing everything
.lake/packages/            -- vendored dependency sources (mathlib, batteries, aesop, Qq,
                              proofwidgets, importGraph, LeanSearchClient, plausible) at pinned commits
REPRODUCE.md               -- original reproducibility notes (build commands, audit commands)
SHA256_MANIFEST.txt        -- SHA256 of every shipped Lean-file group (115 entries)
SOURCE_FILE_INDEX.txt      -- index of source files
NOTE_chain_after_ch13.md   -- detailed engineering log (round-by-round, with error analysis)
AUDIT_ASSUMPTIONS.md, FIDELITY.md, NOTE_*.md -- audit/assumption documents
An Unconditional Proof of the Strong Goldbach Conjecture 1+1.txt -- the paper being formalized
_work/                     -- auxiliary regeneration scripts used to produce the docs
```

## Toolchain note

The build was validated on Windows with Lean 4.33.1. If Lake reports
"could not detect the configuration of the Lake installation", make sure `lean`/`lake`
from the pinned toolchain are on `PATH` (or use `elan`).

## Round / commit

* snapshot round: **r322** (post-PR#18 integration r315, PR#18 machinery + V11 Step-4 inputs at r318–r321)
* mirror repository: https://github.com/Qinzt-foreer/Lean4-Formalization-Unconditional-Proof-of-the-Strong-Goldbach-1-1
  (branch `main`, integration merged as `Merge GitHub PR #18`)
