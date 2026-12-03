import Goldbach.Chapter16b_MajorArcDecomp
import Goldbach.Chapter11c_EFBound

/-!
# Chapter 12c: L¹ estimate for the kernel `v` (needed for the cross term)

Original §12.1: `∫_{−Δ_q}^{Δ_q}|v(β)|dβ ≪ L`.
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.KernelL1

/-- `v N (-β)` and `v N β` have equal norm. -/
lemma norm_v_neg (N : ℕ) (β : ℝ) : ‖v N (-β)‖ = ‖v N β‖ := by
  by_cases hβ : β = 0
  · subst hβ
    simp
  · have hβ' : -β ≠ 0 := neg_ne_zero.mpr hβ
    rw [v_explicit N (-β) hβ', v_explicit N β hβ, Complex.norm_div, Complex.norm_div,
      show e ((N:ℝ) * (-β)) = star (e ((N:ℝ) * β)) from by
        rw [show (N:ℝ) * (-β) = -((N:ℝ) * β) from by ring]
        exact (conj_e ((N:ℝ) * β)).symm]
    have hnum : ‖star (e ((N : ℝ) * β)) - 1‖ = ‖e ((N : ℝ) * β) - 1‖ := by
      have h1 : star (e ((N : ℝ) * β)) - 1 = star (e ((N : ℝ) * β) - 1) := by
        rw [star_sub, star_one]
      rw [h1]
      exact norm_star _
    have hden : ‖(2 * Real.pi * Complex.I * ((-β : ℝ) : ℂ))‖ = ‖(2 * Real.pi * Complex.I * ((β : ℝ) : ℂ))‖ := by
      have h1 : (2 * Real.pi * Complex.I * ((-β : ℝ) : ℂ))
          = -(2 * Real.pi * Complex.I * ((β : ℝ) : ℂ)) := by push_cast; ring
      rw [h1, norm_neg]
    rw [hnum, hden]

/-- First segment on the half-axis: `∫_0^{1/N}‖v‖ ≤ 1`. -/
lemma integral_norm_v_first (N : ℕ) (hN : 0 < N) :
    (∫ β in (0:ℝ)..(1/(N:ℝ)), ‖v N β‖) ≤ 1 := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hx : (0:ℝ) < 1/(N:ℝ) := by positivity
  have hcontv : Continuous (fun β : ℝ => ‖v N β‖) := (continuous_v N).norm
  have hmono := intervalIntegral.integral_mono_on hx.le (hcontv.intervalIntegrable _ _)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (N:ℝ)) volume (0:ℝ) (1/(N:ℝ)))
    (fun x _ => norm_v_le_N N x)
  have hconst : (∫ _x in (0:ℝ)..(1/(N:ℝ)), (N:ℝ)) = 1 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hNne : (N:ℝ) ≠ 0 := by positivity
    field_simp
  linarith [hmono, hconst]

/-- Second segment on the half-axis: `∫_{1/N}^{Δ}‖v‖ ≤ (1/π)log(ΔN)`. -/
lemma integral_norm_v_second (N : ℕ) (hN : 0 < N) (Δ : ℝ) (hΔ : 0 < Δ) (hΔN : 1 ≤ Δ * (N : ℝ)) :
    (∫ β in (1/(N:ℝ))..Δ, ‖v N β‖) ≤ (1/Real.pi) * Real.log (Δ * (N : ℝ)) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hx : (0:ℝ) < 1/(N:ℝ) := by positivity
  have hxΔ : (1:ℝ)/(N:ℝ) ≤ Δ := by
    rw [div_le_iff₀ hNpos]
    linarith
  have hcontv : Continuous (fun β : ℝ => ‖v N β‖) := (continuous_v N).norm
  have hcontg : ContinuousOn (fun β : ℝ => (Real.pi * β)⁻¹) (Set.uIcc (1/(N:ℝ)) Δ) := by
    apply ContinuousOn.inv₀
    · exact ((continuous_const.mul continuous_id).continuousOn)
    · intro x hx'
      have hxpos : 0 < x := by
        rcases Set.mem_uIcc.mp hx' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact lt_of_lt_of_le hx h1
        · exact lt_of_lt_of_le hΔ h1
      have hpi : (0:ℝ) < Real.pi := Real.pi_pos
      positivity
  have hint_g : IntervalIntegrable (fun β : ℝ => (Real.pi * β)⁻¹) volume (1/(N:ℝ)) Δ :=
    hcontg.intervalIntegrable
  have hint_v : IntervalIntegrable (fun β : ℝ => ‖v N β‖) volume (1/(N:ℝ)) Δ :=
    hcontv.intervalIntegrable _ _
  have hpoint : ∀ x ∈ Set.Icc (1/(N:ℝ)) Δ, ‖v N x‖ ≤ (Real.pi * x)⁻¹ := by
    intro x hx'
    have hxpos : 0 < x := lt_of_lt_of_le hx hx'.1
    have h := v_bound N x (ne_of_gt hxpos)
    rw [abs_of_pos hxpos] at h
    simpa [one_div] using h
  have hmono := intervalIntegral.integral_mono_on hxΔ hint_v hint_g hpoint
  have hcalc : (∫ β in (1/(N:ℝ))..Δ, (Real.pi * β)⁻¹) = (1/Real.pi) * Real.log (Δ * (N : ℝ)) := by
    rw [show (fun β : ℝ => (Real.pi * β)⁻¹) = (fun β : ℝ => (1/Real.pi) * β⁻¹) from by
      funext β; field_simp]
    rw [intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos hx hΔ]
    congr 1
    field_simp
  linarith [hmono, hcalc]
/-- **L¹ estimate for the kernel**: `∫_{−Δ}^{Δ}‖v‖ ≤ 2 + (2/π)·log(Δ·N)`. -/
lemma integral_norm_v_le (N : ℕ) (hN : 0 < N) (Δ : ℝ) (hΔ : 0 < Δ) (hΔN : 1 ≤ Δ * (N : ℝ)) :
    (∫ β in (-Δ)..Δ, ‖v N β‖) ≤ 2 + (2/Real.pi) * Real.log (Δ * (N : ℝ)) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hx : (0:ℝ) < 1/(N:ℝ) := by positivity
  have hxΔ : (1:ℝ)/(N:ℝ) ≤ Δ := by
    rw [div_le_iff₀ hNpos]; linarith
  have hcontv : Continuous (fun β : ℝ => ‖v N β‖) := (continuous_v N).norm
  have hsym : (∫ β in (-Δ)..0, ‖v N β‖) = ∫ β in (0:ℝ)..Δ, ‖v N β‖ := by
    have h1 : (∫ β in (-Δ)..0, ‖v N β‖) = ∫ β in (-Δ)..(-0), ‖v N β‖ := by rw [neg_zero]
    rw [h1, ← intervalIntegral.integral_comp_neg]
    apply intervalIntegral.integral_congr
    intro x _
    exact norm_v_neg N x
  have hsplit2 : (∫ β in (0:ℝ)..Δ, ‖v N β‖)
      = (∫ β in (0:ℝ)..(1/(N:ℝ)), ‖v N β‖) + (∫ β in (1/(N:ℝ))..Δ, ‖v N β‖) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcontv.intervalIntegrable _ _) (hcontv.intervalIntegrable _ _)]
  have h1 := integral_norm_v_first N hN
  have h2 := integral_norm_v_second N hN Δ hΔ hΔN
  calc (∫ β in (-Δ)..Δ, ‖v N β‖)
      = (∫ β in (-Δ)..0, ‖v N β‖) + (∫ β in (0:ℝ)..Δ, ‖v N β‖) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
          (hcontv.intervalIntegrable _ _) (hcontv.intervalIntegrable _ _)]
    _ = 2 * ((∫ β in (0:ℝ)..(1/(N:ℝ)), ‖v N β‖) + (∫ β in (1/(N:ℝ))..Δ, ‖v N β‖)) := by
        rw [hsym, hsplit2]; ring
    _ ≤ 2 * (1 + (1/Real.pi) * Real.log (Δ * (N : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith
    _ = 2 + (2/Real.pi) * Real.log (Δ * (N : ℝ)) := by ring

end Goldbach.KernelL1
