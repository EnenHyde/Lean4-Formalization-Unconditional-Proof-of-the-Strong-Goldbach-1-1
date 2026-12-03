# Chapter 18 completion — working note

Base: `D:\goldbach-ch122-en` (English edition, Ch 1–22).
Original text: `C:\Users\ASUS\Desktop\秦的手稿\An Unconditional Proof of the Strong Goldbach Conjecture 1+1.txt`
(paper line numbers below are that file's lines; the Lean docstrings use the same `L####` convention).

Goal: a complete `Goldbach/Chapter18_PoleCancellation.lean` — 0 `sorry`, no new axioms,
whole 53-module package still building.

## 1. Fidelity audit of the three remaining `sorry`s

| Lean declaration | paper position | status of the literal Lean statement |
|---|---|---|
| `difference_term_coefficient_bound` (Ch18:159) | Prop. 18.4b, L2470–L2516 | **unprovable as stated** |
| `L3_t_asymptotics` (Ch18:1627) | Prop. 18.1 / (18.1), L2400–L2416 | **false as stated** |
| `E1_t_asymptotics` (Ch18:1645) | Prop. 18.2 / (18.2), L2418–L2434 | **false as stated** |

### 1.1 Prop. 18.1 / (18.1) — `L3_t_asymptotics`

The Lean object is `L3t N t = Σ_{1≤n≤N} Λ₃(n) e^{−nt}` (finite sum, `Chapter16` Def. 16.4),
but the paper proves (18.1) by Mellin inversion of the **analytic continuation** of
`L₃(w) = Σ_n Λ₃(n) n^{−w}`, whose double pole at `w = 1` (paper Lemma 14.10) does not exist
for the truncated polynomial.  For the finite sum

* the RHS of (18.1) contains `c_0/t` and `−M_1(U) log(1/t)/t`, i.e. terms of order `1/t`,
  while `L3t N t` is bounded in `t`; hence the pointwise error is `≍ 1/t`;
* the claimed bound is `C t^{−1+δ} log(1/t)^K` with **fixed** `δ > 0`, which is `o(1/t)`;
  so no constant `C` can work (constants `c_0`, `M_1(U)` are opaque).
* the paper's own `δ` is *not* fixed: `δ = c (log(1/t))^{−2/3−ε}` (L2404, L2432).  With that
  `t`-dependent exponent `t^{−1+δ(t)} ≫ 1/t`, which is what makes the formula true for the
  true (analytic-continuation) object.

Also the "moments" in the Lean statement are `L3t N (−(j:ℝ)) = Σ_n Λ₃(n) e^{nj}`, but the
paper's `L₃(−j) = Σ_{n≤N} Λ₃(n) n^j` (Taylor data at `t = 0`: `d^j/dt^j e^{−nt}|_{t=0} = (−n)^j`),
so even the algebra of the Taylor expansion does not match.

### 1.2 Prop. 18.2 / (18.2) — `E1_t_asymptotics`

Same story, worse: the RHS contains `1/(t log(1/t))`, which diverges as `t → 1` (while the
Lean statement ranges over `t ≤ 1`), and diverges faster than `t^{−1+δ}` as `t → 0`.  For the
finite sum `E1t N t` the left-hand side is bounded, so the statement is false both near
`t = 1` and near `t = 0`.

### 1.3 Prop. 18.4b — `difference_term_coefficient_bound`

Paper: `|ε_M| ≪ L^{O(1)}(M^{1−δ} + |M_1(U)| L log(1+N/M)/log²M)`, `δ = c (log M)^{−2/3}(log log M)^{−1/3}`,
where `ε_M = ε_M^{pole} + ε_M^{smooth}` (L2448).

The Lean statement bounds `‖epsilonMPole N M‖` (the explicit pole-layer formula of L2450) by
`(log N)^3 (M^{1−δ} + …)`.  This cannot hold: `epsilonMPole` contains the term
`(M_1(U)/L) M log M` whose modulus is `|M_1(U)| M log M / L`, while the RHS is
`M^{1−δ} L^3 = M e^{−c(log M)^{1/3−ε}} L^3`; the former is far bigger for `M ~ N`
(because `M_1(U) = O(e^{−cL^{1/8}})`, paper Thm. 3.19).  Indeed the paper does **not**
estimate the pole layer by absolute values: L2452–L2468 estimates its **κ-sum with signs**
(`‖Σ_k κ(k) ε_{N+k}^{pole}‖ = o(N/L)`), using Lemma 18.7a; the absolute-value bound
`|ε_M| ≪ …` is meant for the *smooth* layer only (L2468: "The smooth layer … is handled by
the absolute-value dictionary").

## 2. What can be proved for the objects as defined, and how it will be stated

For the finite Laplace sums of Definition 16.4 the provable, faithful content of (18.1)/(18.2)
is the **Γ-pole (moment/Taylor) part**: for every `J`,

`L₃(t) = Σ_{j≤J} (−t)^j/j! · L₃(−j) + O(t^{J+1})`,  `L₃(−j) := Σ_{n≤N} Λ₃(n) n^j`,

and the same for `E₁`.  The Mellin main terms `−M₁(U)log(1/t)/t + c₀/t + Σ_ρ ω_ρ t^{−ρ}` and
the cut term `1/(t log(1/t))` are *not* part of the finite-sum expansion; their role in the
paper is to define the pole data of the meromorphic approximation — which the Lean file already
records explicitly in `tildeD31`/`tildeD33` (Lemma 18.4a), whose pole structure is proved
(`tildeD31_meromorphic`, `tildeD31_pole_data`, `tildeD_pole_structure`).

So the plan is:

1. add the paper's moment functionals
   `L3moment N j := Σ_{n≤N} Λ₃(n) n^j`, `E1moment N j := Σ_{n≤N} ρ_n n^j`;
2. `L3_t_asymptotics` / `E1_t_asymptotics` become the sharp moment expansion
   `‖L3t N t − Σ_{j≤J} (−t)^j/j! L3moment N j‖ ≤ C t^{J+1}` (and the `E₁` analogue), proved by
   Taylor's formula for finite sums of exponentials;
   the docstrings quote (18.1)/(18.2), explain exactly what is formalized and why the
   Mellin/cut terms are not part of the finite-sum statement;
3. `difference_term_coefficient_bound` becomes the honest bound for the explicit pole-layer
   coefficient: a triangle-inequality estimate of the L2450 formula which **keeps** the
   logarithm layer `|M_1(U)| M log M / L` (the paper drops it from the printed RHS because it
   handles it by signed κ-sums), under the classical critical-strip hypothesis
   `∀ ρ ∈ zetaZeros, ρ.re ≤ 1` (zeros of ζ lie in the closed strip).  The docstring records the
   correspondence with L2472 and the reason for the extra term.

These three statements are not used anywhere else in the package (verified by grep), so this
repair does not change the logic of Chapters 19–22.

Open item (future work, larger project): the literal (18.1)/(18.2) for the *untruncated*
Laplace sums need the analytic continuation of `L₃(s)`, `E₁(s)` and the explicit formula for
`ζ'/ζ` — infrastructure that mathlib does not have (mathlib has `riemannZeta` but no zero
counting / explicit formula / Perron formula).

## 2b. Additional paper-level problems found while implementing

* **Object mismatch (the main one).** The proofs of (18.1)/(18.2) (L2406, L2424) are Mellin inversions of the
  *global* Dirichlet series `L₃(s) = Σ_{n≥1} Λ₃(n)n^{−s}` (14.13), which has a double pole at `s=1`
  (Lemma 14.10, L1837–1841) and simple poles at the zeros.  But the objects of §16.4 (L407) and of
  (18.1)/(18.2) are the *truncated* Laplace sums `Σ_{n≤N}`, whose Laplace transforms are entire.
  A single asymptotic cannot hold for both, and for the truncated sums both (18.1) and (18.2) are
  **false**: at `t=1/N` the RHS main terms are `≍ c₀ N` while the truncated sum is `O(N)`, and the
  claimed error `C t^{−1+δ(t)}` is `N^{1−δ}`.
* **Upper end of the range.** Both (18.1) and (18.2) fail as `t → 1` (the RHS `t^{−1+δ(t)}(log 1/t)^{O(1)}`
  tends to `0`/`1` while the main terms stay bounded; for (18.2) the cut term `1/(t log(1/t))` even
  diverges).  The range must be `t ∈ [1/N, c]` with `c < 1`.  (18.1), (18.2), Remark 18.3 all say
  `t ∈ [1/N, 1]` — the paper's own L2734 admits the finite sum's asymptotic differs "at t ≤ 1/N"
  but then uses it on `[1/N,1]` without justification.
* **`c₀` is mis-estimated.** L2579 asserts `|c₀| ≪ L^{1/2}`.  From (14.13a) the constant term of `L₃`
  at `s=1` is `≈ −L^{Λ}_{≤V}(1) = −Σ_{e≤V}Λ(e) ≈ −V = −e^{L^{1/4}/2}`, and the `(s−1)^{-1}` coefficient
  contains `−M₁(U)·V`, so `c₀ = a + γM₁(U)` is of size `e^{L^{1/4}/2}`, not `L^{1/2}`.  (Harmless for the
  later uses, which only need `|c₀| ≪ P/L = e^{L^{1/4}}/L`, but the printed bound is wrong.)
* Same as before: Lemma 18.4a's "meromorphic" object with kept log singularities, and Prop 18.4b's
  absolute bound for the pole layer.



## 2c. Reformulation plan for (18.1)/(18.2) — "more legitimate" statements

Decision (user, round 2): do **not** claim anything for the untruncated objects (that is not legitimate without the
explicit formula); keep the truncated objects and re-state §18.1's content in a form that is true for them.

Proposed replacement of (18.1)/(18.2), in three layers:

**(M1) exact Mellin identity.**  For `Re s > 1`,

`Γ(s) · Σ_{n≤N} Λ₃(n) n^{−s} = ∫_0^∞ t^{s−1} L3t(t) dt`,  likewise
`Γ(s) · Σ_{p≤N} ρ_p p^{−s} = ∫_0^∞ t^{s−1} E1t(t) dt`.

This is the legitimate "analytic identity" behind (18.1)/(18.2): the Mellin transform of the *truncated* Laplace
sum is `Γ(s) × (finite Dirichlet polynomial)`, so its only poles are the Γ-poles at `s = 0,−1,−2,…`, whose
residues are the moment functionals `L3(−j) = Σ_{n≤N}Λ₃(n)n^j` (this is the content of the moment terms in (18.1)).

**(M2) Mellin dictionary (paper L2522–2528).**  For `Re s` large, the Mellin integrals of the main-term monomials are

`∫_0^1 t^{s−1}·(c₀/t) dt = c₀/(s−1)`,
`∫_0^1 t^{s−1}·(−M₁(U) log(1/t)/t) dt = −M₁(U)/(s−1)²`,
`∫_0^1 t^{s−1}·(Σ_ρ ω_ρ t^{−ρ}) dt = Σ_ρ ω_ρ/(s−ρ)`,
and at the product level (which is what produces the `s = 2` pole of `D_{3,1}`)
`∫_0^1 t^{s−1}·(1/t)(−M₁(U)log(1/t)/t) dt = −M₁(U)/(s−2)²`,
`∫_0^1 t^{s−1}·(1/t)(c₀/t) dt = c₀/(s−2)`.
These give the principal parts of `tildeD31` (Lemma 18.4a) **as a theorem**, not as a definition.

**(M3) logarithmic singularities.**  The cut term `1/(t log(1/t))` of (18.2) has a *logarithmic* singularity, not a
pole; consistently, `tildeD31` is only the meromorphic (principal-part) object, and the log part is a separate,
non-meromorphic term.

The pointwise `t`-asymptotics with the `1/t`, `t^{−ρ}` and `1/(t log(1/t))` main terms are **dropped** (they are
false for the truncated sums), and the Taylor/moment expansion already proved remains as the (provable) shadow
of (M1) — more precisely, (M1) is the honest analytic statement and the moment expansion follows from it
(or directly, as proved).

Status: (M1), (M2), (M3) still to be formalized.

## 3. Progress log

* [x] audit above
* [x] Taylor-remainder lemma for `e^{-y}` (`expNegRem_abs_le`, scratch file `Scratch18.lean`):
      `|e^{-y} − Σ_{j≤J}(−y)^j/j!| ≤ y^{J+1}/J!` for `y ≥ 0`
* [x] moment functionals `L3moment`, `E1moment`
* [x] `L3t_sub_moments`, `E1t_sub_moments` (moment/Taylor decomposition of the finite Laplace sums)
* [x] `L3_t_asymptotics` restated as `∃ C > 0, ∀ t ∈ [1/N,1], ‖L3t N t − Σ_j (−t)^j/j!·L3(−j)‖ ≤ C t^{J+1}`
      (compiles in `Scratch18.lean`, needs `hN : 1 ≤ N`)
* [x] `E1_t_asymptotics` restated analogously (compiles, needs `hN : 1 < N`)
* [x] `difference_term_coefficient_bound`
* [x] **(M1)** Mellin identity for `L3t`: `Γ(s)·Σ_{n≤N}Λ₃(n)n^{−s} = ∫₀^∞ t^{s−1}L3t(t)dt` (`Re s > 1`)
      — `mellin_L3t` in Ch18
* [x] **(M1)** Mellin identity for `E1t` — `mellin_E1t` in Ch18
* [x] **(M2, power part)** Mellin dictionary `∫₀¹ t^{s−1−ρ}dt = 1/(s−ρ)` — `mellin_dictionary_power` in Ch18
* [ ] **(M2, log part)** the log-layer dictionary entries
      `∫₀¹ t^{s−2}log(1/t)dt = 1/(s−1)²` and the product-level `s = 2` entries
* [x] Chapter 18 has **0 `sorry`**; full package builds: `Build completed successfully (8759 jobs)`;
      total package sorries 26 → 23; axiom count unchanged (1 pre-existing axiom in Ch18)
* [x] docs regenerated: README/PREBUILT counts (23 sorries, 53,565 lines), SOURCE_FILE_INDEX, SHA256_MANIFEST,
      `verify.ps1` → `OK: 64/64 files match SHA256_MANIFEST.txt`
* [ ] re-pack the ZIP (still to do at the end of the Chapter-18 work)

## 4. Final state (round 4)

* Chapter 18: 0 sorry, 1 pre-existing axiom (perron_representation_axiom). 2,386 lines (was 1,652).
* Whole package: lake build -> Build completed successfully (8759 jobs); 23 sorry in total, all in Ch19–22.
* Re-packaged ZIP: D:\goldbach-ch122.zip
  * 213,085,470 bytes (203.21 MB), 16,612 files, root folder goldbach-ch122/
  * sha256 5CD06079AF41AE776291734765B64DCAFB7C9BA37AE29896E1D4325352004531
  * md5 BA2F3585FBF59548CB498457BC79CD70, sha1 EC14AD05BF43D774E657452A75DB9A56D98A5BE5
  * desktop copy: C:\Users\ASUS\Desktop\Lean4 Formalization Strong Binary Goldbach 1plus1 Ch1-22 English by Zitai Qin\goldbach-ch122.zip
  * end-to-end test: extract -> erify.ps1 = OK: 64/64 files match SHA256_MANIFEST.txt; extract -> junction mathlib -> lake build = 8759 jobs in 5.5 s.
* Remaining optional refinement: the (M2) **log-layer** Mellin dictionary entries
  ∫₀¹ t^{s−2}log(1/t)dt = 1/(s−1)² and the product-level s = 2 entries, which would turn the
  double-pole coefficients of 	ildeD31 (Lemma 18.4a) into corollaries of the Mellin dictionary.
  These are not needed by Chapters 19–22 (no downstream uses) and are documented as future work.
