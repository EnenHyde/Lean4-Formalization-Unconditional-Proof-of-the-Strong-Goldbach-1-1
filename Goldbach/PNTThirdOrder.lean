import Goldbach.SumLogSqPrimes
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open scoped BigOperators
open Filter MeasureTheory

noncomputable section

/-- The packaged `chebyshevTheta` agrees with mathlib's `θ`. -/
lemma chebyshevTheta_eq_theta (x : ℝ) : chebyshevTheta x = Chebyshev.theta x := by
  rw [chebyshevTheta, Chebyshev.theta_eq_sum_Icc]
  congr 1
  ext k
  simp [Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]

/-- The packaged `primeCount` agrees with mathlib's `π` at the floor (for `x ≥ 0`). -/
lemma primeCount_eq_primeCounting_floor (x : ℝ) (hx : 0 ≤ x) :
    primeCount x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  unfold primeCount
  congr 1
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp1, hpp, _⟩
    exact ⟨by omega, hpp⟩
  · rintro ⟨hp1, hpp⟩
    have hp3 : p ≤ ⌊x⌋₊ := by omega
    have h1 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hp3
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    exact ⟨hp1, hpp, by linarith⟩

/-- Abel-summation identity (mathlib's Chebyshev lemma, in package notation):
`π(x) = θ(x)/log x + ∫_2^x θ(t)/(t log²t) dt`. -/
lemma primeCount_eq_theta_div_add_integral (x : ℝ) (hx : 2 ≤ x) :
    primeCount x
      = chebyshevTheta x / Real.log x
        + ∫ t in (2 : ℝ)..x, chebyshevTheta t / (t * Real.log t ^ 2) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have h := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  rw [← primeCount_eq_primeCounting_floor x hx0] at h
  simp_rw [← chebyshevTheta_eq_theta] at h
  exact h

lemma hasDerivAt_inv_log_sq (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => ((Real.log s) ^ 2)⁻¹) (-(2 / (t * (Real.log t) ^ 3))) t := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have hsq : HasDerivAt (fun s : ℝ => (Real.log s) ^ 2) (2 * (Real.log t) * t⁻¹) t := by
    refine (hlog.pow 2).congr_deriv ?_
    push_cast
    norm_num
  have hlogne : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (lt_trans zero_lt_one ht) (ne_of_gt ht)
  have hne : (Real.log t) ^ 2 ≠ 0 := pow_ne_zero 2 hlogne
  have hinv := hsq.inv hne
  refine hinv.congr_deriv ?_
  field_simp

/-- For `y ∈ uIcc 2 x` with `x ≥ 2`, `1 < y`. -/
lemma one_lt_of_mem_uIcc (x y : ℝ) (hx : 2 ≤ x) (hy : y ∈ Set.uIcc (2 : ℝ) x) :
    (1 : ℝ) < y := by
  have hmem : y ∈ Set.Icc (2 : ℝ) x := by
    simpa [Set.uIcc_of_le hx] using hy
  linarith [hmem.1]

/-- First integration by parts: `∫_2^x 1/(log t)^2 = x/(log x)^2 - 2/(log 2)^2 + 2∫_2^x 1/(log t)^3`. -/
lemma integral_one_div_log_sq_eq (x : ℝ) (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2)
      = x / (Real.log x) ^ 2 - 2 / (Real.log 2) ^ 2
        + 2 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 3 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le h2 hx
  have hderiv : ∀ y ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun s : ℝ => ((Real.log s) ^ 2)⁻¹) (-(2 / (y * (Real.log y) ^ 3))) y :=
    fun y hy => hasDerivAt_inv_log_sq y (one_lt_of_mem_uIcc x y hx hy)
  have hderiv_v : ∀ y ∈ Set.uIcc (2 : ℝ) x, HasDerivAt (fun s : ℝ => s) 1 y :=
    fun y _ => hasDerivAt_id y
  have hint_u' : IntervalIntegrable (fun t : ℝ => -(2 / (t * (Real.log t) ^ 3))) volume 2 x := by
    have hcont : ContinuousOn (fun t : ℝ => -(2 / (t * (Real.log t) ^ 3))) (Set.uIcc 2 x) := by
      refine ContinuousOn.neg ?_
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · refine ContinuousOn.mul continuousOn_id ?_
        refine ContinuousOn.pow ?_ 3
        refine (Real.continuousOn_log).mono ?_
        intro t ht
        exact ne_of_gt (by linarith [one_lt_of_mem_uIcc x t hx ht] : (0:ℝ) < t)
      · intro t ht
        have ht1 : (1:ℝ) < t := one_lt_of_mem_uIcc x t hx ht
        have hlog1 : (0:ℝ) < Real.log t := Real.log_pos ht1
        positivity
    exact hcont.intervalIntegrable
  have hint_v' : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 2 x := intervalIntegrable_const
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv hderiv_v hint_u' hint_v'
  -- simplify the identity
  have hL2 : (0:ℝ) < Real.log 2 := Real.log_pos h2
  have hLx : (0:ℝ) < Real.log x := Real.log_pos hx1
  have h_u2 : ((Real.log (2:ℝ))^2)⁻¹ * 2 = 2 / (Real.log 2)^2 := by field_simp
  have h_ux : ((Real.log x)^2)⁻¹ * x = x / (Real.log x)^2 := by field_simp
  have h_int : (∫ t in (2:ℝ)..x, (-(2 / (t * (Real.log t) ^ 3))) * t)
      = -(2 * ∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 3) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht1 : (1:ℝ) < t := one_lt_of_mem_uIcc x t hx ht
    have hlogt : (0:ℝ) < Real.log t := Real.log_pos ht1
    field_simp
  simp only [mul_one] at h
  rw [h_u2, h_ux, h_int] at h
  have h' : (∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2)
      = x / (Real.log x) ^ 2 - 2 / (Real.log 2) ^ 2
          - (-(2 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 3)) := by
    simpa only [one_div] using h
  calc (∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2)
      = x / (Real.log x) ^ 2 - 2 / (Real.log 2) ^ 2
          - (-(2 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 3)) := h'
    _ = x / (Real.log x) ^ 2 - 2 / (Real.log 2) ^ 2
          + 2 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 3 := by ring
/-- `d/dt (log t)^{-3} = -3/(t (log t)^4)` for `t > 1`. -/
lemma hasDerivAt_inv_log_cube (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => ((Real.log s) ^ 3)⁻¹) (-(3 / (t * (Real.log t) ^ 4))) t := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
  have hcube : HasDerivAt (fun s : ℝ => (Real.log s) ^ 3) (3 * (Real.log t) ^ 2 * t⁻¹) t := by
    refine (hlog.pow 3).congr_deriv ?_
    push_cast
    norm_num
  have hlogne : Real.log t ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (lt_trans zero_lt_one ht) (ne_of_gt ht)
  have hne : (Real.log t) ^ 3 ≠ 0 := pow_ne_zero 3 hlogne
  have hinv := hcube.inv hne
  refine hinv.congr_deriv ?_
  field_simp

/-- Second integration by parts:
`∫_2^x 1/(log t)^3 = x/(log x)^3 - 8/(log 2)^3 + 3∫_2^x 1/(log t)^4`. -/
lemma integral_one_div_log_cube_eq (x : ℝ) (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 3)
      = x / (Real.log x) ^ 3 - 2 / (Real.log 2) ^ 3
        + 3 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 4 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le h2 hx
  have hderiv : ∀ y ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun s : ℝ => ((Real.log s) ^ 3)⁻¹) (-(3 / (y * (Real.log y) ^ 4))) y :=
    fun y hy => hasDerivAt_inv_log_cube y (one_lt_of_mem_uIcc x y hx hy)
  have hderiv_v : ∀ y ∈ Set.uIcc (2 : ℝ) x, HasDerivAt (fun s : ℝ => s) 1 y :=
    fun y _ => hasDerivAt_id y
  have hint_u' : IntervalIntegrable (fun t : ℝ => -(3 / (t * (Real.log t) ^ 4))) volume 2 x := by
    have hcont : ContinuousOn (fun t : ℝ => -(3 / (t * (Real.log t) ^ 4))) (Set.uIcc 2 x) := by
      refine ContinuousOn.neg ?_
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · refine ContinuousOn.mul continuousOn_id ?_
        refine ContinuousOn.pow ?_ 4
        refine (Real.continuousOn_log).mono ?_
        intro t ht
        exact ne_of_gt (by linarith [one_lt_of_mem_uIcc x t hx ht] : (0:ℝ) < t)
      · intro t ht
        have ht1 : (1:ℝ) < t := one_lt_of_mem_uIcc x t hx ht
        have hlog1 : (0:ℝ) < Real.log t := Real.log_pos ht1
        positivity
    exact hcont.intervalIntegrable
  have hint_v' : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 2 x := intervalIntegrable_const
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv hderiv_v hint_u' hint_v'
  have hL2 : (0:ℝ) < Real.log 2 := Real.log_pos h2
  have hLx : (0:ℝ) < Real.log x := Real.log_pos hx1
  have h_u2 : ((Real.log (2:ℝ))^3)⁻¹ * 2 = 2 / (Real.log 2)^3 := by field_simp
  have h_ux : ((Real.log x)^3)⁻¹ * x = x / (Real.log x)^3 := by field_simp
  have h_int : (∫ t in (2:ℝ)..x, (-(3 / (t * (Real.log t) ^ 4))) * t)
      = -(3 * ∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 4) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht1 : (1:ℝ) < t := one_lt_of_mem_uIcc x t hx ht
    have hlogt : (0:ℝ) < Real.log t := Real.log_pos ht1
    field_simp
  simp only [mul_one] at h
  rw [h_u2, h_ux, h_int] at h
  have h' : (∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 3)
      = x / (Real.log x) ^ 3 - 2 / (Real.log 2) ^ 3
          - (-(3 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 4)) := by
    simpa only [one_div] using h
  calc (∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 3)
      = x / (Real.log x) ^ 3 - 2 / (Real.log 2) ^ 3
          - (-(3 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 4)) := h'
    _ = x / (Real.log x) ^ 3 - 2 / (Real.log 2) ^ 3
          + 3 * ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 4 := by ring
