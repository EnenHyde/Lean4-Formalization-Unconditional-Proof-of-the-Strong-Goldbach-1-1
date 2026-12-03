# Chapter 20 — Lean formalization note (complete)

Scope: `Goldbach/Chapter20_FivePiece.lean` (paper Chapter 20: five-piece decomposition of the sum of
double zeros and Theorem 20.5), against the manuscript
`An Unconditional Proof of the Strong Goldbach Conjecture 1+1`, §20 (manuscript lines 2885–3033).

**Status: no `sorry` in Chapter 20.**

## Formalized content

1. **Proposition 20.1 (Beta convolution identity)** `R2sum = T0piece + T1piece`
   (paper §20.1, manuscript L2930–2942).
   * Paper proof: for `Re a, Re b > 0`, `B(a,b) = ∫₀¹ t^{a-1}(1-t)^{b-1}dt = Γ(a)Γ(b)/Γ(a+b)`;
     substituting `u = (N+k)t` in `∫₀^{N+k}u^{ρ₁-1}(N+k-u)^{ρ₂-1}du` gives
     `(N+k)^{ρ₁+ρ₂-1}B(ρ₁,ρ₂)`; summing over the finite range `2-N ≤ k ≤ N` produces
     `Φ(ρ₁+ρ₂)`, and the zero-pair sums are finite, so all interchanges are strict.
   * Lean implementation:
     - `beta_integral_split`: `∫₀¹ + ∫₁^M u^{a-1}(M-u)^{b-1} = M^{a+b-1}B(a,b)` for `1 < M`,
       `Re a, Re b > 0` — two substitutions `u = Mt` on `(0,1)` and `(1,M)`, plus additivity of
       the Beta integral on `[0,1]` (`β`-integrability from mathlib's `betaIntegral_convergent`);
     - `beta_pair_identity`: the `(ρ₁,ρ₂)` term identity;
     - `beta_convolution_identity (N) (hZ) : R2sum N = T0piece N + T1piece N`.
2. **The equivalence chain** (paper §20.0/§20.5, manuscript L2903–2907 and L3028–3032):
   `T₁ = o(N) ⟺ R₂^sum = o(N) ⟺ edge = o(N) ⟺ C^{(3,3)} = o(N)`, assembled from
   `T1_iff_R2sum`, `R2sum_iff_edge`, `edge_iff_C33`; Theorem 20.5 (`theorem_20_5`) is derived from
   the chain.

## Explicit hypotheses (paper inputs from earlier sections)

The paper states the following as already proved in earlier chapters; the package's Chapters 19/20b
do not yet formalize their analytic content, so they are carried as explicit hypotheses, in the
paper's own order:

| hypothesis | paper statement | where the paper proves it |
|---|---|---|
| `hB1 : R₂^diff = o(N)` | B1 | Theorem 19.4b (Ch. 19, §19.2–19.4) |
| `hB2 : T₀ = o(N)` (`≪ N^{3/4}L^{O(1)}`) | B2 | §20.2 (integration by parts with `C(u)=Σ_ρ m_ρ u^ρ/ρ`) |
| `hFive : C^{(3,3)} = R₂^sum + o(N)` | §20.5 summary | §20.5 (nine-component decomposition of Ch. 19) |
| `hC33 : C^{(3,3)} = o(N)` | Theorem 19.7 | Ch. 19, §19.5 |

Additionally `Proposition 20.1`/the chain carry the classical critical-strip input
`hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re` (every nontrivial zero has `0 < Re ρ < 1`, unconditional in the
paper), because `zetaZeros` is opaque data (`opaque zetaZeros : Finset ℂ`) in this package — same
convention as Chapter 18.

## Fidelity notes

* All interchanges in Proposition 20.1 are finite, exactly as the paper emphasizes ("the identity
  holds with zero error", L2942).
* The paper's Proposition 20.1 is unconditional; the Lean statement is conditional on `hZ` only
  because the zero set carries no critical-strip information in the current package.
* The paper's numerical verification (§20.5) is not formalized.
* Remaining `sorry`s in the synthesis block are now in Chapters 19/20b/21/22 (18 total), not in
  Chapter 20.


## Chapter 16 progress: Lemma 16.2a (`C^{(1,1)}_𝔪 = o(N)`)

`C11_classical_count` (Lemma 16.2a of the paper, §16.2) is now **proved conditionally**, following
the paper's own proof:

* the minor-arc integral equals `whole circle − major arcs`
  (Chapter 16, `CminComp_11_decomp`);
* the whole-circle integral equals the arithmetic count
  `Σ_{m+n=N} Λ₁(m)Λ₁(n)` (Chapter 16, `integral01_F1_sq`);
* hence `C^{(1,1)}_𝔪 = −((major-arc integral) − (arithmetic count))`, and the paper's assertion
  that "the major-arc part gives the same main term by the standard major-arc estimate (the Type I
  form of Theorem 13.5)" becomes the explicit hypothesis

  ```
  hMajor : ‖(∫_𝔐 F₁²e(−Nα)) − Σ_{m+n=N} Λ₁(m)Λ₁(n)‖ / N → 0 .
  ```

  That estimate is not yet formalized in this package (the Chapter 16 file contains the
  decomposition machinery — `integral_F1_sq_majorArc_decomp`, `majorArc_integral_decomp`,
  `F1sq_single_arc`, `F1_on_single_arc`, … — but not the final main-term evaluation).

Once `hMajor` is discharged, `C11_classical_count` becomes unconditional (Lemma 16.2a).


## Chapter 17 progress: Proposition 17.7 (complete counting identity, proved)

`complete_counting_identity`
(`V_𝔪 = Σ_k κ(k)(R(k) − R(0)) + o(N/L)`) is now **proved** unconditionally, following the paper's
proof in §17.4:

1. **Spectral form** (Prop 17.7(a), already formalized in this file):
   `∫_𝔪 F·E₁·e(−Nα) = Σ_k R(k)κ(k)` (`integral_F_E1_eq_sum_kappa_R`), built from the Fourier
   expansion `F·E₁·e = Σ_k R(k)e(kα)`.
2. **The `E₂` term is `o(N/L)`** (Prop 17.7(b)): linearity of the minor-arc integral gives
   `V_𝔪 = ∫_𝔪 F·E₁·e − ∫_𝔪 F·E₂·e` (`Vmin_eq_E1_sub_E2`); Cauchy–Schwarz plus Lemma 15.1
   (`L2normSq_F_le`) and the prime-power count (`L2normSq_E2_le`) give
   `‖∫_𝔪 F·E₂·e‖ ≤ ‖F‖₂‖E₂‖₂ ≤ √((N+1)L²)·√((√N+1)(log₂N+1)) = o(N/L)`
   (new lemmas `integral_F_E2_norm_le` and `E2term_tendsto`, with the auxiliary bounds
   `natLog2_le_two_logN`, `sqrt_sqrtN_add_one_le`).
3. **The `R(0)·Σκ` correction is `o(N/L)`** (Prop 17.7(c), already formalized:
   `R0_mul_kappa_sum_tendsto_zero`, using `|Φ(1)| ≪ 1/P`).

The remaining algebraic step identifies `Σ_k κ(k)(R(k) − R(0))` with
`Σ_k κ(k)R(k) − R(0)Σ_k κ(k)` and uses the complexification bridge
`kappaComplex N k = (kappa N k : ℂ)` (`kappaComplex_eq_kappa`) to match the paper's real `κ`.


## Chapter 22 progress: final assembly (`strong_goldbach_main_assembly`)

The final assembly of Theorem 21.3/§21.2 in `Chapter22_FinalAssembly.lean` is now **fully proved**.
Its last remaining gap was the `E₂`-integral bound

```
‖E2int N‖ ≤ (c/16) · N / (log N)²   (eventually; c = C₂ > 0 the twin-prime constant)
```

which is derived as follows, entirely from proved lemmas:
* `E2int_norm_le` (this chapter of Ch20b): `‖E2int N‖ ≤ L2normSq (ES N)`;
* `cancellation_first_two_orders` (Theorem 5.7):
  `|L2normSq (ES N) − 2N/L³| ≤ C·N/L⁴`, hence `L2normSq (ES N) ≤ 2N/L³ + C·N/L⁴`;
* `2/L + C/L² → 0`, so eventually `2/L + C/L² ≤ c/16`, and
  `2N/L³ + C·N/L⁴ = (N/L²)·(2/L + C/L²) ≤ (c/16)·N/L²`.

Hence Chapter 22 has no `sorry` left. The final theorem's remaining *inputs* are the explicit
targets `Vmin_target` (Ch20b) and `Cmin_target` (Ch19, Theorem 19.8); the major-arc coefficient
cancellation (`coefficient_cancellation`, Ch13) and the singular-series bound
(`singularSeries_ge_two_C2`) used by the assembly are proved.


## Chapter 21 progress: Theorem 21.7 (constant-fraction positivity)

The two constant-fraction bounds of Theorem 21.7 are now proved:

```
constant_fraction_Vmin (hV : ‖V_𝔪‖/(N/L) → 0) :
    ∃ N₀, ∀ N ≥ N₀, Even N → ‖Vmin (majorArcs N) N‖ ≤ (𝔖(N)/8)·N/log N
constant_fraction_Cmin (hC : ‖C_𝔪‖/N → 0) :
    ∃ N₀, ∀ N ≥ N₀, Even N → ‖Cmin (majorArcs N) N‖ ≤ (𝔖(N)/4)·N
```

This follows the paper's §21.7 + Appendix J logic: the sharp targets are strictly stronger, and the
sharp bound crosses the constant at a finite `N₀`. Concretely, since `𝔖(N) ≥ 2C₂` for even `N`
(`singularSeries_ge_two_C2`), it suffices that the sharp ratio be eventually `≤ C₂/4`
(resp. `≤ C₂/2`), which is exactly what `hV` (resp. `hC`) provides. The sharp targets are therefore
**explicit hypotheses** here — an honest modularization: the remaining gap is precisely
`Vmin_target` (Theorem 15.10) and `Cmin_target` (Theorem 19.8), and Theorem 21.7 itself is proved
from them.


## Statement-fidelity corrections in the Chapter 17 block

Comparing the deferred Chapter 17 targets against the manuscript revealed two misstated placeholders
(both were unused):

1. **`Sw_weighted_kappa_sum` (Proposition 17.9, paper (17.12)).** The old statement quantified a
   `BigO` as `x → ∞` for fixed `N`, whereas the paper bounds the symmetric partial sum over
   `|k| ≤ N`. The old form is false: for fixed `N` the symmetric partial sum grows like
   `P·log J·x` in `x`. The statement is now, faithfully,
   `Σ_k κ(k)·R̃^{sm}(k) = o(N/L)` with the smooth model
   `R̃^{sm}(k) = 𝔖(N+k)(N+k)/L²` (new definition `RtildeSm`; the parity indicator `1_{2|N+k}` is
   built into `𝔖`, which vanishes on odd arguments). This matches (17.12) after absorbing
   `g_norm = 1_{2|M}/L²` into `R̃^{sm}`.
2. **`RCount_expansion` (Lemma 17.10a, paper (17.13)).** The old statement claimed
   `R(k) − 𝔖(M)M/L² = O(N/L³)`, which is not the paper's lemma and is false (the zero-residue sum
   `Σ_{|γ|≤T} (m_ρ/(Lρ))C_ρ M^ρ` is of size `≫ N/L³`). The paper's actual content is the
   five-term decomposition (17.13)/(17.13a), which requires definitions of `R^{aff}`, `C_ρ` and the
   strict remainder `R^{err}` that the package does not yet have. The false placeholder has been
   withdrawn and the paper lemma recorded as a *deferred target* in `FIDELITY.md`.


## Chapter 17 progress: Proposition 17.10 (fluctuation, proved from Prop. 17.7 + Thm 15.10)

`fluctuation_bound` (`|Σ_k κ(k)(R(k) − R(0))| = o(N/L)`) is now **proved**, with the sharp target
`V_𝔪 = o(N/L)` (`hV`, Theorem 15.10) as an explicit hypothesis:

* Proposition 17.7 (`complete_counting_identity`, proved in an earlier round) gives
  `‖V_𝔪 − Σ_k κ(k)(R(k) − R(0))‖ / (N/L) → 0`;
* therefore `Σ = (Σ − V_𝔪) + V_𝔪` is `o(N/L)` whenever `V_𝔪 = o(N/L)`;
* conversely `V_𝔪 = Σ + o(N/L)`, so in this package Prop 17.7 and Theorem 15.10 together are
  *equivalent* to Prop 17.10 — this is the paper's Theorem 17.11 chain (Prop 17.7 + 17.9 + 17.10)
  used here in the reverse direction.

The paper's independent proof of Prop 17.10 uses the expansion of `R(k)` (Lemma 17.10a), which is a
deferred target in this package (see `FIDELITY.md`).
