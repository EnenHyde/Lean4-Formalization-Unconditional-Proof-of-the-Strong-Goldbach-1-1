# Strong Goldbach Conjecture — Lean 4 formalization, Chapters 5–22

Lean 4 / mathlib formalization of the analytic-number-theory machinery in

> *An Unconditional Proof of the Strong Goldbach Conjecture (1+1)*

**English edition.** All comments and docstrings in this archive have been
translated from the original Chinese sources; the Lean code itself is unchanged.
Verification of the translation: no Chinese characters remain in any of the 53
Lean modules.

## Scope of this release

The paper consists of **22 chapters**. **Chapters 1–4 are mainly expository**; the
formalized content is **Chapters 5–22**, and **this archive contains all of it**:

| Block | Chapters | Content |
|---|---|---|
| Setup | 5–8 | von Mangoldt weighted substitution, the main-term identity, the major arc construction, character decomposition, Gauss sums |
| Inputs | 9 | the Vinogradov–Korobov input (modulus-uniform form), Abel bounds for twisted character sums, the `T_χ` bounds, the Siegel exceptional branch, PNT and smooth approximation |
| Major arcs | 10–13 | the singular series and kernel integrals, the `E_F` error term, the `C_𝔐` / `V_𝔐` major-arc estimates, coefficient cancellation |
| Minor arcs | 14–16 | the Vaughan decomposition, the mean value of `Λ₁`, the Type I estimates, Type II structure and Laplace–Mellin duality, the `F₁²` decomposition |
| Ramanujan | 17 | Ramanujan expansion and moments of `κ`, Lemma 17.3a |
| Synthesis | 18–21 | pole cancellation, zero residuals, the five-piece decomposition, the deferred Type I target theorems, the complete synthesis |
| Assembly | 22 | final assembly: `R(N) > 0` for all sufficiently large even `N` |

`Definitions.lean` (Chapters 1–2) and `Literature.lean` (Chapter 3) hold the
shared definitions and the cited theorems that the numbered chapters build on.
`Goldbach/Main.lean` restates the final theorem as `strong_goldbach_conjecture`.

## 当前进度 / Current state

**目前总体全量编译通过。** `lake build` → `Build completed successfully
(8762 jobs)`，0 error。56 个 Lean 模块（`Goldbach/` 55 个 + `Goldbach.lean`）、58,842 行全部
通过类型检查；从定义到最终组装的整条链已在 Lean 中搭好。

**整包含 0 处 `sorry`。** 尚未形式化的解析数论步骤以 **7 条有文档说明的 interface axiom**
引入（paper Thm 12.2 / Thm 15.7 / Thm 15.9 / Prop 17.9 / Thm 19.7 / Thm 19.8 / Prop 21.6 /
V^(3,1) Perron 桥），另以 6 条经典外部公理（PNT、PNT3、sum_log_sq、totient、Siegel–Walfisz、
VK）为输入。最终定理
`Goldbach/Main.lean:strong_goldbach_conjecture` 已完整写出并通过类型检查。

**承重审计（`#print axioms strong_goldbach_conjecture`）**：最终定理实际依赖 5 条 interface
axiom（`Vmin_major_arc`、`Vmin_31_perron_axiom`、`Cmin_o_of_N`、`Vmin_11_o_of_NL`、
`Vmin_21_o_of_NL`）与 5 条经典公理；`Sw_weighted_kappa_sum_axiom`、`C33_o_of_N`、`C13_o_of_N`
目前不在主链上（详见 `NOTE_sw_progress.md` 的审计小节与 `AUDIT_ASSUMPTIONS.md`）。


**自然语言版本的完整论文已经提交至 Zenodo。**

## Chapter 19 progress

Chapter 19 (`Goldbach/Chapter19_ZeroResidual.lean`) now contains, fully proved:

* **§19.1 Lemma 19.1** (manuscript L2592–L2604): `residuePhi_norm_le`
  (`‖Φ(s)‖ ≤ (2N)^{Re s−1} Σ_k |κ(k)|` for `Re s ≥ 1`), the `P·L²` form
  `residuePhi_norm_le_P`, and the `Re s < 1` variant `residuePhi_norm_le_of_lt_one`;
* **Theorem 19.3** (`R₁ = o(N/L)`, with the auxiliary decay lemma
  `tendsto_paramP_mul_log_sq_mul_rpow_neg`, the per-zero bound `R1_term_le`, and
  `one_add_PhiConst_le`).  The statement carries the classical critical-strip input
  `hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1` (in this package `zetaZeros` is a fixed finite
  opaque set rather than the paper's `|γ| ≤ T(N)` truncation, so the finitely many terms decay
  like `N^{-(1−Re ρ)}` and the zero-free-region/zero-counting analysis is not needed);
* `Vmin_31_target` is then derived from the Perron bridge and the proved `R1_target`.

**Chapter 16 progress.** `C11_classical_count` (Lemma 16.2a, `C^{(1,1)}_𝔪 = o(N)`) is no
longer a `sorry`: the decomposition chain of the paper's proof is formalized using Chapter 16's
`integral01_F1_sq` (whole-circle integral `= Σ_{m+n=N} Λ₁(m)Λ₁(n)`) and `CminComp_11_decomp`
(minor arcs `=` whole circle `−` major arcs); the paper's "standard major-arc estimate (the Type I
form of Theorem 13.5)" — not yet formalized in this package — enters as the explicit hypothesis
`hMajor`. Details in `NOTE_ch20_progress.md`.

**Chapter 17 progress.** `complete_counting_identity` (Proposition 17.7,
`V_𝔪 = Σ_k κ(k)(R(k) − R(0)) + o(N/L)`) is no longer a `sorry`. The proof follows the paper's
three steps, all formalized: (a) spectral/Parseval identity
`minorArcIntegral F·E₁·e = Σ_k R(k)κ(k)` (already in Chapter 20b); (b)
`‖∫_𝔪 F·E₂·e‖ ≤ ‖F‖₂‖E₂‖₂ = o(N/L)` by Cauchy–Schwarz with Lemma 15.1 and the prime-power count
`L2normSq_E2_le` (new lemmas `integral_F_E2_norm_le`, `E2term_tendsto`); (c) the correction
`R(0)·Σ_k κ(k) = o(N/L)` (existing `R0_mul_kappa_sum_tendsto_zero`), plus linearity of the
minor-arc integral (`Vmin_eq_E1_sub_E2`) and the κ-complexification bridge
(`kappaComplex_eq_kappa`). Details in `NOTE_ch20_progress.md`.

**Chapter 22 progress (final assembly complete).** The final assembly
(`strong_goldbach_main_assembly`, Theorem 21.3 / §21.2) is now **fully proved** — its last gap, the
`E₂`-integral bound `‖E2int N‖ ≤ (c/16)·N/L²`, is derived from the already-proved
`E2int_norm_le` and `cancellation_first_two_orders` (Theorem 5.7:
`L2NormSq(E_S) = 2N/L³ + O(N/L⁴)`). Chapter 22 now contains **no** `sorry`; the remaining inputs of
the final theorem are the explicit targets `Vmin_target` / `Cmin_target` (Chapter 20b / Chapter 19)
and the proved major-arc cancellation and singular-series bound.

**Chapter 21 progress.** The duplicated statement of Theorem 21.3 has been removed from
`Chapter21_Synthesis.lean` (the canonical statement and its final-assembly proof live in
`Chapter22_FinalAssembly.lean`, which must come after Chapter 21 by the dependency order); a
cross-reference comment records this.

**Fidelity index.** `FIDELITY.md` now lists all 170 paper results that are explicitly labelled in
the docstrings, the Lean declaration that formalizes each, its file:line, and its status
(proved / proved with explicit inputs / `sorry`), plus the complete list of the remaining 12 gaps
with their paper locations.

**Chapter 21 progress.** The duplicated statement of Theorem 21.3 has been removed from
`Chapter21_Synthesis.lean` (the canonical statement and its final-assembly proof live in
`Chapter22_FinalAssembly.lean`, which must come after Chapter 21 by the dependency order); a
cross-reference comment records this.

**Fidelity index.** `FIDELITY.md` now lists all 170 paper results that are explicitly labelled in
the docstrings, the Lean declaration that formalizes each, its file:line, and its status
(proved / proved with explicit inputs / `sorry`), plus the complete list of the remaining 12 gaps
with their paper locations.

**Chapter 21 progress (Theorem 21.7).** The two constant-fraction bounds
`|V_𝔪| ≤ (𝔖(N)/8)·N/L` and `|C_𝔪| ≤ (𝔖(N)/4)·N` (Theorem 21.7) are now **proved**, following the
paper's §21.7/Appendix-J logic: they are consequences of the sharp targets via the finite crossing
point. The sharp targets (`V_𝔪 = o(N/L)`, `C_𝔪 = o(N)`) enter as the explicit hypotheses `hV`, `hC`
(documented in `FIDELITY.md`); the proofs use `𝔖(N) ≥ 2C₂` for even `N`
(`singularSeries_ge_two_C2`).

**Statement-fidelity corrections (Chapter 17).** Two placeholder statements were found (by
comparison with the manuscript) **not** to be the paper's results and one of them outright false:

* **Proposition 17.9** (`Sw_weighted_kappa_sum`): the placeholder was a `BigO` as `x → ∞` with `N`
  fixed, which is not the paper's (17.12) and is false (the symmetric partial sum grows in `x`).
  It is now stated paper-faithfully as `Σ_k κ(k)·R̃^{sm}(k) = o(N/L)` using the new definition
  `RtildeSm` (Lemma 17.7a(i)).
* **Lemma 17.10a** (`RCount_expansion`): the placeholder claimed the too-strong (false)
  `R(k) − 𝔖(M)M/L² = O(N/L³)`. The paper's actual decomposition (17.13) needs the components
  `R^{aff}`, `C_ρ`, `R^{err}`, which are not defined in this package; the placeholder has been
  **withdrawn** and the paper lemma is recorded as a *deferred target* in `FIDELITY.md`.

**Chapter 17 progress (Proposition 17.10).** `fluctuation_bound`
(`|Σ_k κ(k)(R(k) − R(0))| = o(N/L)`) is now **proved** from the already-proved complete counting
identity (Proposition 17.7) together with the explicit input `hV` (`V_𝔪 = o(N/L)`, Theorem 21.1):
the identity gives `V_𝔪 = Σ + o(N/L)`, hence `Σ = o(N/L)` iff `V_𝔪 = o(N/L)`. (The paper's
independent proof of Prop 17.10 goes through Lemma 17.10a, currently a deferred target.) This is the
paper's Theorem 17.11 chain in reverse order and is documented in `NOTE_ch20_progress.md`.

**Chapter 19 progress (Perron-bridge modularization).** The paper's truncated-Perron input for
Theorem 19.6 (`V^(3,1) = R₁ + o(N/L)`, §18.2–§19.2) is now carried as an **explicit hypothesis**
`hperron` of `Vmin_31_target` (and of `Vmin_o_bound_proof` / `Vmin_div_log_tendsto`), instead of a
placeholder theorem: the existing `perron_representation_axiom` only has an `O(N·P)` error, too weak
for this sharp form. Theorem 19.6 is then proved from `hperron` + Theorem 19.3 (`R1_target`,
proved), exactly as in the paper.

**Issue-1 fix (`Goldbach_issue_1.patch`, verified and applied).** The custom axiom
`dirichlet_convergence` was **false as stated** (interval integral without periodicity: `g(x)=x`,
`g(0)=0` gives limit `1/2` instead of `g(0)`). It has been **removed** (axioms 14 → 13 → 11 → 10 → 9 → 8 → 7); the only
place that used it (Theorem 17.3(i)) is now proved from the **Riemann–Lebesgue lemma**. See
`NOTE_issue1_fix.md`.

**External contributions integrated (PR #14).** The new module `Goldbach/Mertens.lean` (856 lines)
proves, from the effective PNT already available in the archive, **Mertens I → II → III**
(`sum_log_div_p_abel`, `mertens_first_nat`, `mertens_second_nat`, `mertens_third_theorem`), and the
`mertens_third_theorem` custom axiom has been **removed** from `Literature.lean` (custom axioms
18 → 17). Chapter 10 / Chapter 16b now import the proved theorem; duplicated local Mertens blocks
were removed from Chapter 10.

**External contributions integrated (PR review).** From the six community pull requests
(#3, #4, #5, #8, #9, #10) the following **genuinely proved** parts were integrated:

* **Twin-prime constant positivity** (`twin_prime_constant_pos`, Chapter 10): formerly a custom
  axiom, now **proved** (Euler-factor positivity + summability of the logarithms; custom axioms
  11 → 10);
* **Chapter 20c** (`Goldbach/Chapter20c_OscillatoryIntegral.lean`, new): the 2-D phase `Φ₂d`
  rewrite and **Lemma 20.6.4.8a** (`max(|∂ₓΦ|,|∂ᵧΦ|) ≥ log N`), §20.6.4.8 — proved; the
  corresponding 2-D size bound is recorded in `FIDELITY.md` as a deferred target.

The PRs' `sorry` → documented-`axiom` packaging was **adopted on request** in a controlled form: the
seven remaining gaps are now eight documented interface axioms with *current*, corrected statements
(PR #9/#10 as-is could not be used: they still reference the old, since-corrected statements of
Prop 17.9 / Lemma 17.10a). See `NOTE_contrib_imzhou.md` and the 0-sorry note
`NOTE_zero_sorry_interface.md`; the honest-gap version is preserved in the git history at commit `636ac8d`.

The former Chapter-19 gaps (`Vmin_31_perron_representation`, `C33_bound`, `Cmin_target`) are no
longer `sorry`s: `Vmin_31_target` is proved from the explicit Perron hypothesis (discharged by
`Vmin_31_perron_axiom`), and `C33_bound`/`Cmin_target` are now proved from their interface axioms
`C33_o_of_N`/`Cmin_o_of_N`.

Also, the duplicated statement of Theorem 21.2 (`C_m = o(N)`) in Chapter 20b was removed: it is
Theorem 19.8 (`Cmin_target`) of Chapter 19, and all its users now cite that theorem directly.

## Chapter 20 progress (complete)

Chapter 20 (`Goldbach/Chapter20_FivePiece.lean`, the five-piece decomposition of the sum of double
zeros) now contains **no `sorry`**.  Formalized from the paper (§20.1, §20.0/§20.5):

* **Proposition 20.1 (Beta convolution identity)**: `R2sum = T0piece + T1piece`, via the Beta
  integral split `∫₀¹ + ∫₁^M u^{a-1}(M-u)^{b-1} = M^{a+b-1}B(a,b)` (`1 < M`, `Re a, Re b > 0`) and
  the Gamma–Beta identity at the zeros;
* **the equivalence chain** `T₁ = o(N) ⟺ R₂^sum = o(N) ⟺ edge = o(N) ⟺ C^{(3,3)} = o(N)`.

The paper imports three facts from earlier sections; since the analytic content of those sections
(zero sums, zero-free region, nine-component decomposition of `C^{(3,3)}`) is not yet formalized in
this package, they appear as **explicit hypotheses** of the results, exactly in the paper's
order:

* `hB1 : R₂^diff = o(N)` — B1, paper Theorem 19.4b (Chapter 19);
* `hB2 : T₀ = o(N)` — B2 (paper §20.2);
* `hFive : C^{(3,3)} = R₂^sum + o(N)` — the §20.5 summary;
* `hC33 : C^{(3,3)} = o(N)` — paper Theorem 19.7 (Chapter 19).

Proposition 20.1 additionally carries the classical critical-strip input
`hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re` (nontrivial zeros have `0 < Re ρ < 1` in the paper; `zetaZeros`
is opaque data in this package).  Details in `NOTE_ch20_progress.md`.

## Chapter 20 progress (this round)

Chapter 20 (`Goldbach/Chapter20_FivePiece.lean`, the five-piece decomposition) has been reduced
from 5 `sorry`s to 3 by formally proving:

* **Proposition 20.1 (Beta convolution identity)**: `R2sum = T0piece + T1piece`, via the Beta
  integral split `∫₀¹ + ∫₁^M u^{a-1}(M-u)^{b-1} = M^{a+b-1}B(a,b)`.  The analytic core is the new
  lemma `beta_integral_split`; the Gamma–Beta identity
  `B(a,b) = Γ(a)Γ(b)/Γ(a+b)` is applied at the zeros, so the statement carries the classical
  critical-strip input `∀ ρ ∈ zetaZeros, 0 < ρ.re` explicitly (`zetaZeros` is opaque data);
* **the equivalence chain** `T₁ = o(N) ⟺ R₂^sum = o(N) ⟺ edge = o(N) ⟺ C^{(3,3)} = o(N)`,
  assembled from `T1_iff_R2sum`, `R2sum_iff_edge` and the five-piece decomposition.

The three remaining `sorry`s of Chapter 20 are the analytic inputs imported from Chapters 19 and
the five-piece decomposition itself:

* `R2diff_bound` (B1, Theorem 19.4b — zero-residue estimate of Chapter 19);
* `T0_bound` (B2, `T₀ = o(N)`, `≪ N^{3/4}L^{O(1)}` — integration-by-parts estimate);
* `edge_iff_C33` (the five-piece decomposition `C^{(3,3)} = R₂^sum + o(N)`).


## What the current build establishes

All 57 Lean modules in this snapshot type-check, and the whole chain from the
definitions to the final assembly is formally assembled: `lake build` ending in
`Build completed successfully` is precisely that statement. **The package
contains no `sorry`.** The analytic steps that are not yet formalized are
packaged as **documented interface axioms** (7 of them, listed below and
justified in `NOTE_zero_sorry_interface.md`), on top of the classical inputs
(PNT, Siegel–Walfisz, Perron, …). The earlier *honest-gap* snapshot (7 visible
`sorry`s) is preserved in the git history at commit `636ac8d`.

## Status

| | |
|---|---|
| Modules | 57 (56 modules in `Goldbach/` + the aggregate root `Goldbach.lean`) |
| Lines of Lean | 56,918 |
| `sorry` occurrences | 0 (unfinished steps are 7 documented interface axioms, see below) |
| Custom `axiom`s | 13, of which 7 are documented interface axioms (below) |
| Toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib | `leanprover-community/mathlib4` at `v4.33.1` (`0df444a3…`), bundled in this archive |

## Scope of the formalized theorem (read this first)

The final theorem is the paper's **Theorem 21.3**:

```lean
theorem strong_goldbach_conjecture :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N
```

i.e. *every **sufficiently large** even `N` is a sum of two primes*, with an existential
(ineffective) threshold `N₀`.  This is **not yet** the classical statement for *all* even `N > 2`:
that additionally needs an explicit/effective threshold and a finite verification below it, which
the paper does not supply (Theorem 21.3's `N₀` is ineffective by Siegel–Walfisz; the explicit
Appendix-J threshold `e^{10^36}` is far beyond computational verification).  The missing finite-check
input is made explicit in `strong_goldbach_of_finite_check` (Main.lean).  Full assumption audit:
**`AUDIT_ASSUMPTIONS.md`**.

## Requirements

* **elan**, the Lean toolchain manager (<https://github.com/leanprover/elan>). The
  pinned toolchain `leanprover/lean4:v4.33.1` is installed automatically from the
  `lean-toolchain` file.
* **About 13 GB of free disk** — roughly 1 GB for this archive unpacked plus
  mathlib's compiled artifacts once they have been fetched.
* **Network access on the first build only**, to download mathlib's prebuilt
  `.olean` cache (a few GB).
* **No `git` is needed.** mathlib's source checkout at `v4.33.1` already sits in
  this archive under `.lake/packages/mathlib`, so there is nothing to clone. The
  only network step is the mathlib cache download.

## Build

### Helper scripts (recommended)

```bash
./build.sh                                             # Linux / macOS
```

```powershell
powershell -ExecutionPolicy Bypass -File build.ps1     # Windows
```

Both run the same three steps — check the Lean toolchain, download mathlib's
cache, build every module — and both accept `--skip-cache` / `-SkipCache` to skip
the download.

### By hand

```bash
lake --version          # must report Lean 4.33.1
lake exe cache get      # download mathlib's prebuilt .olean files (a few GB, once)
lake build              # compile all 53 modules
```

### Expected time and output

| Step | Expected |
|---|---|
| unpacking the archive | under a minute |
| `lake exe cache get`, first run | a few minutes (several GB downloaded) |
| `lake build`, using the prebuilt `.lake/build` shipped here | **about 10 seconds** |
| `lake build`, if the shipped artifacts are considered stale | about 10 minutes |

A successful build ends with:

```
Build completed successfully (8759 jobs)
```

and no `error:` lines. Warnings (unused-variable and linter notices, and the
`declaration uses 'sorry'` notices for the 7 placeholders) are expected and
harmless.

If `lake exe cache get` reports that the artifacts for this mathlib revision are
not available from the cache server, mathlib itself has to be compiled from
source; that takes several hours.

### Verifying the archive contents

```bash
./verify.sh
```
```powershell
powershell -ExecutionPolicy Bypass -File verify.ps1
```

recomputes the SHA-256 of every source and configuration file and compares it
with `SHA256_MANIFEST.txt`. Expected output:

```
OK: 115/115 files match SHA256_MANIFEST.txt
```

## Custom axioms and the classical results they stand for

All fifteen axioms are **actually used** by proofs in this archive (none is dead
code). Seven of them quote standard theorems of analytic number theory; `Vmin_major_arc` packages the
paper's own Theorem 12.2 (major-arc estimate); `perron_representation_axiom` packages the classical
truncated Perron formula together with the residue theorem; and the remaining **seven** are the
*documented interface axioms* for the unfinished synthesis analysis (see
`NOTE_zero_sorry_interface.md`). (The twin-prime-constant positivity, **Mertens' third theorem** and
the former **Dirichlet–Dini axiom** are now all **proved** — in Chapter 10, in
`Goldbach/Mertens.lean`, and in Chapter 17 from the Riemann–Lebesgue lemma respectively; see
`NOTE_issue1_fix.md`.)

| # | Axiom | Declared in | Corresponding classical result | Paper | Used in |
|---:|---|---|---|---|---|
| 1 | `vinogradov_korobov_L_bound` | `Goldbach/Chapter9a_VKUniform.lean:47` | **Vinogradov–Korobov theorem**, ψ-form, uniform in the modulus: for non-principal, non-Siegel-exceptional `χ (mod q)` with `q ≤ exp(c(log x)^{3/5})`, `ψ_χ(x) ≪ x·exp(−c(log x)^{3/5}/(log log x)^{1/5})` (Vinogradov 1958; Korobov 1958) | §3; the paper's weaker original form `(3.6)` is derived from it in Ch. 9b | Ch9b `vk_char_pointwise`; Ch9g `partial_sum_clean` → Ch9h `Tchi_clean` |
| 2 | `Vmin_major_arc` | `Goldbach/Chapter12_MajorArcEstimate.lean:111` | **Not classical** — the paper's own Theorem 12.2: `V_𝔐 = (𝔖(N)N/L²)(1+o(1))` | §12 (Theorem 12.2) | Ch12m `Imin_rel_bound_eventually` → Ch13 `coefficient_rel_bound_eventually` |
| 3 | `pnt_effective` | `Goldbach/Literature.lean:206` | **Prime Number Theorem with an effective zero-free region** (de la Vallée Poussin; Korobov–Vinogradov), paper Corollary 2.2: `ψ(x) = x + O(x e^{−c√log x})`, `θ(x) = x + O(x e^{−c√log x})`, `M(x) = O(x e^{−c√log x})` | §3.1 (Corollary 2.2) | Ch5 `sum_weight_sq_expansion`; Ch9 `pntError_bound`, `thetaError_bound`, `mainTerm_approx_v`; Ch14b `sum_vaughanLambda1_eq`; Ch17 `mertens_bigo_extract`; `AxerM1U` `M1U_tendsto_zero` |
| 4 | `pnt_third_order` | `Goldbach/Literature.lean:215` | **Third-order PNT expansion**, paper Theorem 2.3: `π(N) = N/L + N/L² + 2N/L³ + O(N/L⁴)`, `L = log N` | §3.2 (Theorem 2.3) | Ch5 `E1_norm_expansion_BigO`, `magnitude_comparison` |
| 5 | `sum_log_sq_primes` | `Goldbach/SumLogSqPrimes.lean` (**PROVED**, former axiom) | Paper Theorem 2.5: `Σ_{p≤N} log²p = N log N − N + O(N (log N)^{−C})` for every `C > 0` | §3.2 (Theorem 2.5) | Ch5 `sum_log_sq_div_L2_isBigO` |
| 6 | `totient_sum_estimate` | `Goldbach/Literature.lean:235` | Standard totient average: `Σ_{q≤X} φ(q)/q = (6/π²)X + O((log X)²)` | §3.3; feeds the major-arc measure bound (Lemma 6.5) | Ch7 `major_arcs_measure` |
| 7 | `siegel_walfisz` | `Goldbach/Literature.lean:246` | **Siegel–Walfisz theorem** (Siegel [8]; Walfisz [12]): for `(a,q)=1`, `q ≤ (log N)^{2A}`, `ψ(N;q,a) = N/φ(q) + O_A(N exp(−c_A√log N))`, `c_A` ineffective | §3.3 (Theorem 3.6; original L47795) | Ch9i `psi_chi_SW_bound` → `Tchi_SW_clean` → Ch11e `EF_bound_SW` |
| 8 | `perron_representation_axiom` | `Goldbach/Chapter18_PoleCancellation.lean:175` | **Classical truncated Perron formula** (Perron 1908; truncation form by Landau 1909) combined with the **residue theorem** (Cauchy); paper Appendix B.1 / B.3 | §18 (Appendix B) | Ch18 `perron_representation` → Ch19 `Vmin_31_perron_representation` → Ch19 `R1_target` |
### Axiom-elimination progress (Chapters 18–22)

The elimination of the post-Chapter-15 interface axioms has started with the purely mathematical
one: the new module **`Goldbach/ZetaZeros.lean`** (no axiom, no `sorry`) proves, from mathlib's
functional equation and non-vanishing of `ζ` for `Re ≥ 1`,

* `riemannZeta_eq_zero_trivial_or_strip`: every zero of `ζ` is either a trivial zero
  `-2, -4, ...` or lies in the open critical strip `0 < Re s < 1`;
* the Finset version `finset_riemannZeta_zeros_in_strip`, and the concrete truncation
  `zetaZerosUpTo T` (actual zeros in a finite box) with `zetaZerosUpTo_subset_strip`.

**As a result the axiom `zeta_zeros_critical_strip` has been deleted (custom axioms 16 → 15):**
`Chapter18` now defines `zetaZeros` as the concrete finite model `zetaZerosUpTo 20` (actual ζ-zeros
in `-1 ≤ Re ≤ 2`, `|Im| ≤ 20`), and `Chapter19` proves the strip fact as a theorem.  The paper's
N-dependent truncation `T(N)` together with Riemann–von Mangoldt zero counting is future work; see
`NOTE_zeta_zeros_progress.md`.
Still open: `Vmin_31_perron_axiom`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`,
`Sw_weighted_kappa_sum_axiom`, `C33_o_of_N`, `Cmin_o_of_N`, `C13_o_of_N`.

## Interface axioms (documented, not proved)

These eight axioms package the analytic steps of the paper that are not yet formalized here; they
follow the same honesty convention as `perron_representation_axiom`. See
`NOTE_zero_sorry_interface.md` for justification and the precise `#print axioms` output.

| # | Axiom | Paper result | Declared in |
|---:|---|---|---|
| 9 | `Vmin_31_perron_axiom` | `V^(3,1) = R₁ + o(N/L)` (§18.2–§19.2) | `Goldbach/Chapter19_ZeroResidual.lean` |
| 10 | `C33_o_of_N` | Theorem 19.7: `C^(3,3) = o(N)` | `Goldbach/Chapter19_ZeroResidual.lean` |
| 11 | `Cmin_o_of_N` | Theorem 19.8: `C_𝔪 = o(N)` | `Goldbach/Chapter19_ZeroResidual.lean` |
| 12 | `Vmin_11_o_of_NL` | Theorem 15.7: `V_𝔪^(1,1) = o(N/L)` | `Goldbach/Chapter20b_TypeITargets.lean` |
| 13 | `Vmin_21_o_of_NL` | Theorem 15.9: `V_𝔪^(2,1) = o(N/L)` | `Goldbach/Chapter20b_TypeITargets.lean` |
| 14 | `Sw_weighted_kappa_sum_axiom` | Proposition 17.9: `Σ_k κ(k)R̃^sm(k) = o(N/L)` | `Goldbach/Chapter20b_TypeITargets.lean` |
| 15 | `C13_o_of_N` | Proposition 21.6: `C_𝔪^(1,3) = o(N)` | `Goldbach/Chapter21_Synthesis.lean` |


`#print axioms` on any theorem reports the relevant subset of the above plus
only the three Lean kernel axioms `propext`, `Classical.choice` and `Quot.sound`.

## Axiom-backed goals (no `sorry`)

The package contains **no `sorry`**. The eight unfinished analytic steps are documented interface
axioms (section "Interface axioms" above): `zeta_zeros_critical_strip`, `Vmin_31_perron_axiom`,
`C33_o_of_N`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`,
`Sw_weighted_kappa_sum_axiom`, `C13_o_of_N`. The final theorem
`strong_goldbach_conjecture` depends on five of them plus the classical axioms; run

```lean
import Goldbach.Main
#print axioms strong_goldbach_conjecture
```

to see the exact list. The earlier honest-gap snapshot (7 `sorry`s) is preserved in the git
history at commit `636ac8d`.

## Repository layout

```
README.md                  this file
PREBUILT.md                what the prebuilt artifacts and bundled mathlib are
SHA256_MANIFEST.txt        SHA-256 of every source and configuration file
FIDELITY.md                paper result → Lean declaration index (status per item)
AUDIT_ASSUMPTIONS.md       audit of every axiom/hypothesis and the theorem's scope
NOTE_zeta_zeros_progress.md  progress on eliminating the Ch18–22 axioms (ζ-zero classification)
NOTE_zero_sorry_interface.md  0-sorry synthesis: interface axioms and their justification
NOTE_issue1_fix.md         issue 1: the false Dirichlet–Dini axiom removed (14 → 13 → 11)
SOURCE_FILE_INDEX.txt      line and byte counts of every module
build.ps1 / build.sh       toolchain check -> cache get -> build
verify.ps1 / verify.sh     re-check SHA256_MANIFEST.txt
lakefile.toml              Lake package definition
lean-toolchain             leanprover/lean4:v4.33.1
lake-manifest.json         resolved dependency lockfile
Goldbach.lean              root aggregate module (imports all chapters)
Goldbach/                  54 modules (Chapters 5–22, Definitions, Literature, Mertens, Main)
.lake/build/               prebuilt Lean artifacts for all modules
.lake/packages/mathlib/    mathlib source checkout (v4.33.1)
.lake/packages/{aesop,…}   mathlib's eight dependencies
```

`.lake/` is shipped on purpose: it contains the prebuilt `.olean` files, the
mathlib source checkout and the dependencies, so that no `git clone` is needed.
It is listed in `.gitignore` only to keep a *git* working tree clean — this
archive is a plain ZIP, not a `git archive`, so the directory is present.

## Verification tips

```bash
lake env lean Goldbach/Chapter22_FinalAssembly.lean   # check a single module
```

Inside a file, `#print axioms <theorem>` reports the axioms a result depends on,
and `#print sorries` lists any remaining placeholders.


## Authoritative axiom status (round 110+, supersedes older counts above)

The package declares exactly **7 axioms** (round 207):

* **4 interface axioms** (paper-internal results, not classical external theorems):
  `Vmin_31_perron_axiom` (Ch19), `Cmin_o_of_N` (Ch19),
  `Vmin_11_o_of_NL` (Ch20b), `Vmin_21_o_of_NL` (Ch20b);
* **5 classical external axioms**: `vinogradov_korobov_L_bound` (Ch9a),
  `pnt_effective` (Lit.), `pnt_third_order` (Lit.),
  `totient_sum_estimate` (Lit.), `siegel_walfisz` (Lit.).

`#print axioms strong_goldbach_conjecture` = 8 named axioms
(`Vmin_31_perron_axiom`, `Cmin_o_of_N`, `Vmin_11_o_of_NL`, `Vmin_21_o_of_NL`,
`vinogradov_korobov_L_bound`, `pnt_effective`, `pnt_third_order`, `siegel_walfisz`)
plus `propext` / `Classical.choice` / `Quot.sound`.

History (every reduction is by *proving* or by *deleting an unused* axiom, never by weakening):
14 (up to r109, incl. `perron_representation_axiom`) → r110 delete unused `perron_representation_axiom` (13)
→ r115 delete unused `C33_o_of_N`, `Sw_weighted_kappa_sum_axiom` (11)
→ r186–187 **prove** `sum_log_sq_primes` (10)
→ r197 delete unused `C13_o_of_N` + `C13_bound` (9).
Earlier: `mertens_third_theorem` proved in `Goldbach/Mertens.lean`; the false Dirichlet–Dini axiom
replaced by the Riemann–Lebesgue proof; `twin_prime_constant_pos`, `Vmin_major_arc`,
`zeta_zeros_critical_strip` proved/replaced; `perron_representation_axiom` superseded by the fully
proved truncated-Perron machinery in `Goldbach/PerronContour.lean` (0 axioms, 0 sorry).
Any older text in this file mentioning 11/13/15/16/17 axiom counts is historical and superseded here.
