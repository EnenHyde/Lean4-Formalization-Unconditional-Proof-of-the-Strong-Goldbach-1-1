import Goldbach.Chapter12b_MajorArcF

/-!
# Chapter 12n: towards Theorem 12.2 (`V_ℳ = ᵊ(N)N/L²(1+o(1))`)

Foundational lemmas for the major-arc evaluation of `V_ℳ = ∫_ℳ F·E_S·e(−Nα)`:

* periodicity of `E₁`, `E₂`, `E_S`, and of `F·E_S·e(−Nα)`;
* `Vmin (minorArcs N) N = ∫_{majorArcs N} F·E_S·e(−Nα)` (the object of Theorem 12.2).

The remaining work is the arc decomposition and the four-term estimate of the original proof.
-/

open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach

open Goldbach.MajorArcF

lemma E1_periodic (N : ℕ) (α : ℝ) : E1 N (α + 1) = E1 N α := by
  unfold E1
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [show (α + 1) * (p : ℝ) = α * (p : ℝ) + ((p : ℕ) : ℝ) from by push_cast; ring,
    e_add_nat]

lemma E2_periodic (N : ℕ) (α : ℝ) : E2 N (α + 1) = E2 N α := by
  unfold E2
  congr 1
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [show (α + 1) * (n : ℝ) = α * (n : ℝ) + ((n : ℕ) : ℝ) from by push_cast; ring,
    e_add_nat]

lemma ES_periodic (N : ℕ) (α : ℝ) : ES N (α + 1) = ES N α := by
  unfold ES
  rw [E1_periodic, E2_periodic]

lemma FES_e_periodic (N : ℕ) (α : ℝ) :
    F N (α+1) * ES N (α+1) * e (-(N:ℝ)*(α+1))
      = F N α * ES N α * e (-(N:ℝ)*α) := by
  rw [F_periodic, ES_periodic]
  rw [show -(N:ℝ)*(α+1) = (-(N:ℝ)*α) + (-(N:ℝ)) from by ring, ← e_add]
  have hN : e (-(N:ℝ)) = 1 := by
    have h := e_int (-(N:ℤ))
    simpa using h
  rw [hN, mul_one]

/-- The object of Theorem 12.2: `V_ℳ = ∫_{ℳ} F·E_S·e(−Nα)`. -/
lemma Vmin_eq_integral_majorArcs (N : ℕ) :
    Vmin (minorArcs N) N = ∫ α in majorArcs N, F N α * ES N α * e (-(N:ℝ)*α) := by
  unfold Vmin minorArcIntegral
  rw [Icc_diff_minorArcs_eq_majorArcs N]

end Goldbach
