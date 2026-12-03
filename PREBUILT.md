# What is bundled in this archive

The archive carries the Lean 4 formalization of **Chapters 5–22** of
*An Unconditional Proof of the Strong Goldbach Conjecture (1+1)* together with
everything needed to build it **without cloning mathlib**. This is the English
edition: comments and docstrings have been translated from the original Chinese,
the Lean code is unchanged.

## Bundled

| Item | Size (unpacked) | Notes |
|---|---:|---|
| `Goldbach/` — 52 modules, plus `Goldbach.lean` | 2.8 MB | 54,162 lines of Lean; 0 `sorry` in Chapters 5–18, 16 placeholders in Chapters 19–22 |
| `.lake/build/` | 346 MB | prebuilt `.olean` / `.ilean` for **all 53 modules** |
| `.lake/packages/mathlib/` | 97 MB | **mathlib source checkout** at `v4.33.1` (9,030 files); no `.git` needed |
| `.lake/packages/{aesop,batteries,Qq,proofwidgets,importGraph,plausible,LeanSearchClient,Cli}` | 376 MB | mathlib's dependencies, with git metadata and prebuilt artifacts |
| `build.sh`, `build.ps1` | — | toolchain check → `cache get` → `lake build` |
| `verify.sh`, `verify.ps1` | — | re-check `SHA256_MANIFEST.txt` |
| `README.md`, `SOURCE_FILE_INDEX.txt`, `SHA256_MANIFEST.txt` | — | documentation and integrity data |

Total unpacked: about 825 MB.

## Not bundled

* **The Lean toolchain**, `leanprover/lean4:v4.33.1`. `elan` installs it from the
  pinned `lean-toolchain` file on first use.
* **mathlib's compiled artifacts**, about 5.8 GB of `.olean` files. These are
  downloaded once from mathlib's own cache:

  ```bash
  lake exe cache get
  ```

  Because mathlib's *source* is already in the archive, this is the only network
  step; no `git clone` of mathlib is required. The cache tool keys its downloads
  on the content hash of each source file rather than on a git commit, so a
  checkout without `.git` works.

  If the cache server no longer serves the artifacts for this mathlib revision,
  mathlib has to be compiled from source, which takes several hours.

## Measured build times

| Scenario | Time |
|---|---|
| fresh tree, no prebuilt artifacts, project sources only | measured: **797 s (13.3 min)** for 8,759 jobs |
| with the shipped `.lake/build` (after `cache get`) | **~10 s** |
| `lake exe cache get` on a cold machine | a few minutes, a few GB |

The full rebuild on the author's machine (after the English translation touched
most modules) took about 15 minutes over two runs, including one transient
Windows file-read error that a plain re-run fixed.

## Scripts

```bash
./build.sh                 # Linux / macOS
./verify.sh                # re-check the SHA-256 manifest
```
```powershell
powershell -ExecutionPolicy Bypass -File build.ps1    # Windows
powershell -ExecutionPolicy Bypass -File verify.ps1
```

The build scripts perform the same three steps and accept `--skip-cache` /
`-SkipCache` to skip the download.

`.lake/` is listed in `.gitignore` only so that a git working tree stays clean.
This archive is a plain ZIP rather than a `git archive`, so `.lake/` is included.
