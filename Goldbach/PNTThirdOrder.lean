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

/-- Monotonicity bound. -/
lemma integral_one_div_log_pow_le (k : ℕ) {a b : ℝ} (hab : a ≤ b) (ha : 1 < a) :
    (∫ t in a..b, 1 / (Real.log t) ^ k) ≤ (b - a) / (Real.log a) ^ k := by
  have hapos : (0 : ℝ) < a := lt_trans zero_lt_one ha
  have hlogapos : (0 : ℝ) < Real.log a := Real.log_pos ha
  have hint : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ k) volume a b := by
    have hcont : ContinuousOn (fun t : ℝ => 1 / (Real.log t) ^ k) (Set.uIcc a b) := by
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · refine ContinuousOn.pow ?_ k
        refine (Real.continuousOn_log).mono ?_
        intro t ht
        have hmem : t ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using ht
        exact ne_of_gt (by linarith [hmem.1] : (0:ℝ) < t)
      · intro t ht
        have hmem : t ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using ht
        have ht1 : (1 : ℝ) < t := by linarith [hmem.1]
        have hlogt : (0:ℝ) < Real.log t := Real.log_pos ht1
        positivity
    exact hcont.intervalIntegrable
  have hstep : (∫ t in a..b, 1 / (Real.log t) ^ k) ≤ ∫ _t in a..b, (1 / (Real.log a) ^ k) := by
    apply intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
    intro t ht
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have hloga : Real.log a ≤ Real.log t := Real.log_le_log hapos ht.1
    have hpow : (Real.log a) ^ k ≤ (Real.log t) ^ k := pow_le_pow_left₀ hlogapos.le hloga k
    have hpowapos : (0:ℝ) < (Real.log a) ^ k := pow_pos hlogapos k
    exact one_div_le_one_div_of_le hpowapos hpow
  have hconst : (∫ _t in a..b, (1 / (Real.log a) ^ k) : ℝ) = (b - a) / (Real.log a) ^ k := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith [hstep, hconst]

/-- Eventually `√x/(log 2)^4 ≤ x/(log x)^4`. -/
lemma eventually_sqrt_div_le : ∀ᶠ x : ℝ in atTop,
    Real.sqrt x / (Real.log 2) ^ 4 ≤ x / (Real.log x) ^ 4 := by
  have hlittle : (fun x : ℝ => (Real.log x) ^ (4 : ℝ)) =o[atTop] (fun x : ℝ => x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ) < 1 / 2)
  have hb := hlittle.bound (by positivity : (0:ℝ) < (Real.log 2) ^ 4)
  filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hxpos : (0:ℝ) < x := by linarith
  have hLpos : (0:ℝ) < Real.log x := Real.log_pos hx1
  have hcpos : (0:ℝ) < (Real.log 2) ^ 4 := by positivity
  have hden : (0:ℝ) < (Real.log x) ^ 4 := pow_pos hLpos 4
  have hlog4 : (Real.log x) ^ 4 ≤ (Real.log 2) ^ 4 * x ^ (1 / 2 : ℝ) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    simpa [Real.rpow_natCast] using hx
  rw [Real.sqrt_eq_rpow]
  have hxr : (0:ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
  have hkey : x ^ (1 / 2 : ℝ) * (Real.log x) ^ 4 ≤ x * (Real.log 2) ^ 4 := by
    calc x ^ (1 / 2 : ℝ) * (Real.log x) ^ 4
        ≤ x ^ (1 / 2 : ℝ) * ((Real.log 2) ^ 4 * x ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = (Real.log 2) ^ 4 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by ring
      _ = (Real.log 2) ^ 4 * x := by
          rw [← Real.rpow_add hxpos]
          norm_num
      _ = x * (Real.log 2) ^ 4 := by ring
  rw [div_le_div_iff₀ hcpos hden]
  linarith [hkey]

/-- Eventually `C ≤ x/(log x)^4` for any constant `C`. -/
lemma eventually_ratio_log_pow_ge (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, C ≤ x / (Real.log x) ^ 4 := by
  have hlittle : (fun x : ℝ => (Real.log x) ^ (4 : ℝ)) =o[atTop] (fun x : ℝ => x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ) < 1)
  have hb := hlittle.bound (div_pos one_pos hC : (0:ℝ) < 1 / C)
  filter_upwards [hb, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hxpos : (0:ℝ) < x := by linarith
  have hLpos : (0:ℝ) < Real.log x := Real.log_pos hx1
  have h1 : (Real.log x) ^ 4 ≤ (1 / C) * x := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hxpos.le 1)] at hx
    simpa [Real.rpow_one, Real.rpow_natCast] using hx
  have hden : (0:ℝ) < (Real.log x) ^ 4 := pow_pos hLpos 4
  rw [le_div_iff₀ hden]
  calc C * (Real.log x) ^ 4 ≤ C * ((1 / C) * x) := mul_le_mul_of_nonneg_left h1 hC.le
    _ = x := by field_simp

/-- Continuity/integrability of `t ↦ 1/(log t)^4` on `[a,b]` with `1 < a ≤ b`. -/
lemma intervalIntegrable_one_div_log_four {a b : ℝ} (hab : a ≤ b) (ha : 1 < a) :
    IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 4) volume a b := by
  apply ContinuousOn.intervalIntegrable
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · refine ContinuousOn.pow ?_ 4
    refine (Real.continuousOn_log).mono ?_
    intro t ht
    have hmem : t ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using ht
    exact ne_of_gt (by linarith [hmem.1] : (0:ℝ) < t)
  · intro t ht
    have hmem : t ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using ht
    have ht1 : (1 : ℝ) < t := by linarith [hmem.1]
    have hlogt : (0:ℝ) < Real.log t := Real.log_pos ht1
    positivity

/-- Eventually `∫_2^x dt/log⁴t ≤ 17 x/(log x)^4`. -/
lemma integral_one_div_log_four_eventually :
    ∀ᶠ x : ℝ in atTop,
      (∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 4) ≤ 17 * (x / (Real.log x) ^ 4) := by
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_sqrt_div_le] with x hx4 hsqrt
  have hx2 : (2:ℝ) ≤ x := by linarith
  have hsq2 : (2:ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith [hx4])
  have hsle : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_one_div_log_four hsq2 (by norm_num : (1:ℝ) < 2))
    (intervalIntegrable_one_div_log_four hsle (by linarith : (1:ℝ) < Real.sqrt x))
  rw [← hsplit]
  have h1 := integral_one_div_log_pow_le 4 hsq2 (by norm_num : (1:ℝ) < 2)
  have h2 := integral_one_div_log_pow_le 4 hsle (by linarith : (1:ℝ) < Real.sqrt x)
  have hLpos : (0:ℝ) < Real.log x := Real.log_pos (by linarith)
  have hlogsqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
  have hB : (x - Real.sqrt x) / (Real.log (Real.sqrt x)) ^ 4
      ≤ 16 * (x / (Real.log x) ^ 4) := by
    rw [hlogsqrt]
    have hpos : (0:ℝ) < Real.log x := hLpos
    rw [show ((Real.log x) / 2) ^ 4 = (Real.log x) ^ 4 / 16 by field_simp; ring]
    have h16 : (0:ℝ) < (Real.log x) ^ 4 := pow_pos hpos 4
    rw [show (x - Real.sqrt x) / (Real.log x ^ 4 / 16)
        = 16 * ((x - Real.sqrt x) / Real.log x ^ 4) by field_simp]
    gcongr
    linarith
  have hA : (Real.sqrt x - 2) / (Real.log 2) ^ 4 ≤ x / (Real.log x) ^ 4 := by
    calc (Real.sqrt x - 2) / (Real.log 2) ^ 4 ≤ Real.sqrt x / (Real.log 2) ^ 4 := by
          gcongr
          linarith
      _ ≤ x / (Real.log x) ^ 4 := hsqrt
  linarith [h1, h2, hA, hB]
/-- Explicit two-term expansion of `∫_2^x dt/log²t`:
`∫ - (x/log²x + 2x/log³x) = -(2/log²2 + 4/log³2) + 6∫ dt/log⁴t`, with an `O(x/log⁴x)` bound. -/
lemma integral_one_div_log_sq_residual_eventually :
    ∀ᶠ x : ℝ in atTop,
      |(∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 2)
          - (x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3)|
        ≤ (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 + 102)
            * (x / (Real.log x) ^ 4) := by
  have hC0pos : (0:ℝ) < 2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 + 102 := by positivity
  filter_upwards [eventually_ge_atTop (4 : ℝ), integral_one_div_log_four_eventually,
    eventually_ratio_log_pow_ge (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 + 102) hC0pos]
    with x hx4 hI4 hratio
  have hx2 : (2:ℝ) ≤ x := by linarith
  have hxpos : (0:ℝ) < x := by linarith
  have hLpos : (0:ℝ) < Real.log x := Real.log_pos (by linarith)
  have h1 := integral_one_div_log_sq_eq x hx2
  have h2 := integral_one_div_log_cube_eq x hx2
  have hC0ge1 : (1:ℝ) ≤ 2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 + 102 := by
    have : (0:ℝ) ≤ 2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 := by positivity
    linarith
  have hxL4_1 : (1:ℝ) ≤ x / (Real.log x) ^ 4 := le_trans hC0ge1 hratio
  have hI4non : (0:ℝ) ≤ ∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 4 :=
    intervalIntegral.integral_nonneg hx2 (fun t _ => by positivity)
  have hval : (∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 2)
        - (x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3)
      = -(2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3)
        + 6 * ∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 4 := by
    rw [h1, h2]
    ring
  have habs : |-(2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3)
        + 6 * ∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 4|
      ≤ (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3)
        + 6 * (∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 4) := by
    calc |-(2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3)
          + 6 * ∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 4|
        ≤ |-(2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3)|
            + |6 * ∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 4| := abs_add_le _ _
      _ = (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3)
            + 6 * (∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 4) := by
          rw [abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3),
            abs_of_nonneg (by nlinarith [hI4non] : (0:ℝ) ≤ 6 * ∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 4)]
  have hb1 : 2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3
      ≤ (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3) * (x / (Real.log x) ^ 4) := by
    have hc : (0:ℝ) ≤ 2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 := by positivity
    calc 2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3
        = (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3) * 1 := by ring
      _ ≤ (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3) * (x / (Real.log x) ^ 4) :=
          mul_le_mul_of_nonneg_left hxL4_1 hc
  have hb2 : 6 * (∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 4)
      ≤ 102 * (x / (Real.log x) ^ 4) := by linarith [hI4]
  rw [hval]
  linarith [habs, hb1, hb2]

/-- Eventual exponential-decay bound with explicit constant. -/
lemma eventually_exp_neg_sqrt_log_le_pow {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      Real.exp (-c * Real.sqrt (Real.log x)) ≤ K * (Real.log x) ^ (-C) := by
  rcases exp_neg_c_sqrt_log_isBigO_pow c C hc hC with ⟨K₀, x₀, hK₀, hK₀'⟩
  refine ⟨max K₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  filter_upwards [eventually_ge_atTop x₀, eventually_gt_atTop (1 : ℝ)] with x hxge hx1
  have hx := hK₀' x hxge
  have hLpos : (0:ℝ) < Real.log x := Real.log_pos hx1
  have hLnon : (0:ℝ) ≤ (Real.log x) ^ (-C) := Real.rpow_nonneg hLpos.le _
  rw [abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hLnon] at hx
  have hmax : K₀ ≤ max K₀ 1 := le_max_left _ _
  have hKmax0 : (0:ℝ) < max K₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  calc Real.exp (-c * Real.sqrt (Real.log x))
      ≤ K₀ * (Real.log x) ^ (-C) := hx
    _ ≤ max K₀ 1 * (Real.log x) ^ (-C) := by
        gcongr

/-- Eventual bound `|θ(x) - x|/log x ≤ K x/(log x)^4`. -/
lemma theta_error_div_log_eventually :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |chebyshevTheta x - x| / Real.log x ≤ K * (x / (Real.log x) ^ 4) := by
  obtain ⟨Cθ, c, hCθ, hc, x₀, hθ⟩ := sumlog_theta_error_bound
  obtain ⟨K₀, hK₀, hdec⟩ := eventually_exp_neg_sqrt_log_le_pow (c := c) (C := 3) hc (by norm_num)
  refine ⟨Cθ * K₀ + 1, by positivity, ?_⟩
  filter_upwards [hdec, eventually_ge_atTop (max x₀ 2), eventually_gt_atTop (1 : ℝ)]
    with x hdecx hxge hx1
  have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hxge
  have hx2 : (2:ℝ) ≤ x := le_trans (le_max_right _ _) hxge
  have hLpos : (0:ℝ) < Real.log x := Real.log_pos hx1
  have hEr := hθ x hx0
  have hEdec : |chebyshevTheta x - x| ≤ Cθ * x * (K₀ * (Real.log x) ^ (-3:ℝ)) := by
    calc |chebyshevTheta x - x| ≤ Cθ * x * Real.exp (-c * Real.sqrt (Real.log x)) := hEr
      _ ≤ Cθ * x * (K₀ * (Real.log x) ^ (-3:ℝ)) := by gcongr
  have hstep : |chebyshevTheta x - x| / Real.log x
      ≤ Cθ * x * (K₀ * (Real.log x) ^ (-3:ℝ)) / Real.log x :=
    div_le_div_of_nonneg_right hEdec hLpos.le
  have hrpow : (Real.log x) ^ (-3:ℝ) / Real.log x = (Real.log x) ^ (-4:ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (Real.log x)]
    rw [← Real.rpow_add hLpos]
    norm_num
  have hrw : Cθ * x * (K₀ * (Real.log x) ^ (-3:ℝ)) / Real.log x
      = (Cθ * K₀) * (x * (Real.log x) ^ (-4:ℝ)) := by
    rw [show Cθ * x * (K₀ * (Real.log x) ^ (-3:ℝ)) / Real.log x
        = Cθ * x * K₀ * ((Real.log x) ^ (-3:ℝ) / Real.log x) by ring]
    rw [hrpow]
    ring
  rw [hrw] at hstep
  have hL4 : (Real.log x) ^ (-4:ℝ) = ((Real.log x) ^ 4)⁻¹ := by
    rw [Real.rpow_neg hLpos.le (4:ℝ)]
    norm_num
  rw [hL4] at hstep
  have htarget : (Cθ * K₀) * (x * ((Real.log x) ^ 4)⁻¹) ≤ (Cθ * K₀ + 1) * (x / (Real.log x) ^ 4) := by
    have hxnn : (0:ℝ) ≤ x := by linarith
    have hden : (0:ℝ) < (Real.log x) ^ 4 := by positivity
    have hfac : x * ((Real.log x) ^ 4)⁻¹ = x / (Real.log x) ^ 4 := by rw [div_eq_mul_inv]
    rw [hfac]
    have hCnn : (0:ℝ) ≤ Cθ * K₀ := by positivity
    have hXnn : (0:ℝ) ≤ x / (Real.log x) ^ 4 := by positivity
    nlinarith
  linarith [hstep, htarget]
