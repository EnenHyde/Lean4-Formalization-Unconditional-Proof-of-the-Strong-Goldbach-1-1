# Chapter 20 — Lean formalization progress note

Scope: `Goldbach/Chapter20_FivePiece.lean` (the paper's Chapter 20, five-piece decomposition of the
sum of double zeros and Theorem 20.5), against the manuscript
`An Unconditional Proof of the Strong Goldbach Conjecture 1+1` (§20, manuscript lines 2885–3033).

## What was formalized in this round

1. **Proposition 20.1 (Beta convolution identity, paper §20.1, manuscript L2930–2942)**
   `R2sum = T0piece + T1piece`.

   Paper proof: for `Re a, Re b > 0`, `B(a,b) = ∫₀¹ t^{a-1}(1-t)^{b-1} dt = Γ(a)Γ(b)/Γ(a+b)`;
   substituting `u = (N+k)t` in `∫₀^{N+k} u^{ρ₁-1}(N+k-u)^{ρ₂-1}du` gives
   `(N+k)^{ρ₁+ρ₂-1}B(ρ₁,ρ₂)`; summing over `k` (finite range `2-N ≤ k ≤ N`) produces `Φ(ρ₁+ρ₂)`,
   and the zero-pair sums are finite, so all interchanges are strict.

   Lean implementation:
   * `beta_integral_split`: `∫₀¹ + ∫₁^M u^{a-1}(M-u)^{b-1} = M^{a+b-1}B(a,b)` for `1 < M`,
     `Re a, Re b > 0`, proved by the two substitutions `u = Mt` on `(0,1)` and `(1,M)` plus
     additivity of the Beta integral on `[0,1]`;
   * `beta_pair_identity`: the `(ρ₁,ρ₂)` term identity;
   * `beta_convolution_identity (N) (hZ)` with
     `hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re`.

   **Critical-strip hypothesis.** The paper uses `0 < Re ρ < 1` for every nontrivial zero
   (unconditional).  In this package `zetaZeros` is opaque data (`opaque zetaZeros : Finset ℂ`)
   carrying no properties, so the positivity needed for `A ∈ (0,1)` is carried as the explicit
   hypothesis `hZ` instead of being derivable.  This is the same convention introduced in
   Chapter 18 (`difference_term_coefficient_bound`).

2. **The equivalence chain** (paper §20.0/§20.5, manuscript L2903–2907 and L3028–3032)
   `T₁ = o(N) ⟺ R₂^sum = o(N) ⟺ edge = o(N) ⟺ C^{(3,3)} = o(N)`.
   Assembled from `T1_iff_R2sum` (uses B2: `T₀ = o(N)`), `R2sum_iff_edge` (uses B1:
   `R₂^diff = o(N)`) and `edge_iff_C33` (five-piece decomposition).

## Remaining `sorry` in Chapter 20 (3)

| declaration | paper reference | mathematical content |
|---|---|---|
| `R2diff_bound` | B1 = Theorem 19.4b | `R₂^diff = o(N)`: zero-residue estimate (centered bound + zero-free region + diagonal/regular pieces) |
| `T0_bound` | B2 (§20.2) | `T₀ = o(N)`, `≪ N^{3/4}L^{O(1)}`: integration-by-parts with `C(u)=Σ_ρ m_ρ u^ρ/ρ` |
| `edge_iff_C33` | §20.5 summary | `C^{(3,3)} = R₂^sum + o(N)` (the remaining eight components are `o(N)`) |

These are analytic inputs whose proofs in the paper rest on the zero-sum estimates of Chapter 19
(itself not yet formalized) and on the exact `C^{(3,3)}`/`R₂` dictionary; they are kept as
`sorry` rather than hidden in hypotheses.

## Fidelity notes

* All interchanges in Proposition 20.1 are finite, exactly as the paper emphasizes ("the identity
  holds with zero error", L2942).
* The paper's statement of Proposition 20.1 is unconditional (nontrivial zeros lie in the open
  critical strip); the Lean statement is conditional on the explicit critical-strip input `hZ`
  because the zero set is opaque.
* Paper's numerical verification (§20.5) is not formalized.
