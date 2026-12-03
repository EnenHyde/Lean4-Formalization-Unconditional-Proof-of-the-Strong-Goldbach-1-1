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
