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

/-- Single-arc translation: `∫_{arc} F·E_S·e(−Nα) = e(−Na/q)·∫ F(a/q+β)E_S(a/q+β)e(−Nβ)` (`a ≥ 1`). -/
lemma FES_single_arc (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ))
    (hq : 1 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) :
    (∫ α in majorArc N q a, F N α * ES N α * e (-(N:ℝ)*α))
      = e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F N ((a:ℝ)/(q:ℝ) + β) * ES N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β) := by
  let f : ℝ → ℂ := fun β => F N β * ES N β * e (-(N:ℝ)*β)
  have h1 : (∫ β in ((a:ℝ)/(q:ℝ) - paramDelta N q)..((a:ℝ)/(q:ℝ) + paramDelta N q), f β)
      = ∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)) := by
    have h : (∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)))
        = ∫ x in (-(paramDelta N q)) + (a:ℝ)/(q:ℝ)..(paramDelta N q) + (a:ℝ)/(q:ℝ), f x :=
      intervalIntegral.integral_comp_add_right f ((a:ℝ)/(q:ℝ))
    rw [show (-(paramDelta N q)) + (a:ℝ)/(q:ℝ) = (a:ℝ)/(q:ℝ) - paramDelta N q from by ring] at h
    rw [show (paramDelta N q) + (a:ℝ)/(q:ℝ) = (a:ℝ)/(q:ℝ) + paramDelta N q from by ring] at h
    exact h.symm
  have h2 : (∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)))
      = ∫ x in (-(paramDelta N q))..(paramDelta N q),
          e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) * (F N (x + (a:ℝ)/(q:ℝ)) * ES N (x + (a:ℝ)/(q:ℝ)) * e (-(N:ℝ)*x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [f]
    rw [show -(N:ℝ)*(x + (a:ℝ)/(q:ℝ)) = (-(N:ℝ)*((a:ℝ)/(q:ℝ))) + (-(N:ℝ)*x) from by ring]
    rw [show e ((-(N:ℝ)*((a:ℝ)/(q:ℝ))) + (-(N:ℝ)*x)) = e (-(N:ℝ)*((a:ℝ)/(q:ℝ))) * e (-(N:ℝ)*x) from (e_add _ _).symm]
    ring
  have h3 : (∫ x in (-(paramDelta N q))..(paramDelta N q),
        e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) * (F N (x + (a:ℝ)/(q:ℝ)) * ES N (x + (a:ℝ)/(q:ℝ)) * e (-(N:ℝ)*x)))
      = e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F N ((a:ℝ)/(q:ℝ) + β) * ES N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β) := by
    rw [mul_comm (e _), ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  calc (∫ α in majorArc N q a, F N α * ES N α * e (-(N:ℝ)*α))
      = ∫ β in ((a:ℝ)/(q:ℝ) - paramDelta N q)..((a:ℝ)/(q:ℝ) + paramDelta N q), f β := by
          exact majorArc_integral_eq_interval N q a hN hq ha1 haq (fun α => F N α * ES N α * e (-(N:ℝ)*α))
    _ = ∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)) := h1
    _ = ∫ x in (-(paramDelta N q))..(paramDelta N q),
          e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) * (F N (x + (a:ℝ)/(q:ℝ)) * ES N (x + (a:ℝ)/(q:ℝ)) * e (-(N:ℝ)*x)) := h2
    _ = e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F N ((a:ℝ)/(q:ℝ) + β) * ES N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β) := h3

/-- The `a = 0` arc: `∫_{arc(1,0)} = ∫_{−Δ₁}^{Δ₁} F·E_S·e(−Nβ)`. -/
lemma FES_majorArc_one_zero_decomp (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    (∫ α in majorArc N 1 0, F N α * ES N α * e (-(N:ℝ)*α))
      = ∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          F N β * ES N β * e (-(N:ℝ)*β) := by
  have hN : 2 * paramP N * paramP N ≤ (N:ℝ) := le_of_lt hstrict
  have hcont : Continuous (fun α : ℝ => F N α * ES N α * e (-(N:ℝ)*α)) :=
    ((continuous_F N).mul (continuous_ES N)).mul (by unfold e; fun_prop)
  have hper : ∀ x : ℝ, F N (x+1) * ES N (x+1) * e (-(N:ℝ)*(x+1)) = F N x * ES N x * e (-(N:ℝ)*x) :=
    fun x => FES_e_periodic N x
  rw [integral_majorArc_one_zero_general N hN hstrict (fun α => F N α * ES N α * e (-(N:ℝ)*α)) hcont hper]
  rw [intervalIntegral.integral_of_le (by linarith [paramDelta_one_pos N hN])]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]


end Goldbach
