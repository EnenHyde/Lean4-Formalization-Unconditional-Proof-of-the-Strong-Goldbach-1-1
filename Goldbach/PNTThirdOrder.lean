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

/-- `θ` is monotone. -/
lemma chebyshevTheta_mono {a b : ℝ} (h : a ≤ b) : chebyshevTheta a ≤ chebyshevTheta b := by
  unfold chebyshevTheta
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    have hfloor : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor h
    exact ⟨by omega, hp.2⟩
  · intro p _ _
    rcases Nat.eq_zero_or_pos p with h0 | hp
    · subst h0; simp
    · exact Real.log_nonneg (by exact_mod_cast hp)

/-- Integrability of the `θ`-error integrand on `[a,b]` with `2 ≤ a ≤ b`. -/
lemma intervalIntegrable_theta_error {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
      volume a b := by
  have ha1 : (1:ℝ) < a := by linarith
  have hb1 : (1:ℝ) < b := by linarith
  have hθicc : IntegrableOn (fun t : ℝ => chebyshevTheta t / (t * (Real.log t) ^ 2))
      (Set.Icc 2 b) volume := by
    have h := Chebyshev.integrableOn_theta_div_id_mul_log_sq b
    simp_rw [← chebyshevTheta_eq_theta] at h
    exact h
  have hθioc : IntegrableOn (fun t : ℝ => chebyshevTheta t / (t * (Real.log t) ^ 2))
      (Set.Ioc a b) volume :=
    hθicc.mono_set (by intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)
  have hθint : IntervalIntegrable (fun t : ℝ => chebyshevTheta t / (t * (Real.log t) ^ 2))
      volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hθioc
  have hlogint : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2) volume a b :=
    Chebyshev.intervalIntegrable_one_div_log_sq ha1 hb1
  have htint : IntervalIntegrable (fun t : ℝ => t / (t * (Real.log t) ^ 2)) volume a b := by
    have hfun : (fun t : ℝ => t / (t * (Real.log t) ^ 2)) = fun t => 1 / (Real.log t) ^ 2 := by
      funext t
      by_cases ht : t = 0
      · simp [ht]
      · field_simp
    rw [hfun]
    exact hlogint
  simpa [sub_div] using hθint.sub htint
/-- `θ` is nonnegative. -/
lemma chebyshevTheta_nonneg_real (x : ℝ) : 0 ≤ chebyshevTheta x := by
  unfold chebyshevTheta
  apply Finset.sum_nonneg
  intro p hp
  rcases Nat.eq_zero_or_pos p with h0 | hpos
  · subst h0; simp
  · exact Real.log_nonneg (by exact_mod_cast hpos)

/-- Low-part pointwise bound for the `θ`-error integrand. -/
lemma theta_error_pointwise_small {t b : ℝ} (ht2 : 2 ≤ t) (htb : t ≤ b) :
    |(chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
      ≤ (chebyshevTheta b + b) / (2 * (Real.log 2) ^ 2) := by
  have htpos : (0:ℝ) < t := by linarith
  have htL : (0:ℝ) < Real.log t := Real.log_pos (by linarith)
  have hθmono : chebyshevTheta t ≤ chebyshevTheta b := chebyshevTheta_mono htb
  have hθnn : 0 ≤ chebyshevTheta t := chebyshevTheta_nonneg_real t
  have haux : |chebyshevTheta t - t| ≤ chebyshevTheta b + b := by
    rw [abs_le]
    constructor <;> linarith
  have hden : (0:ℝ) < t * (Real.log t) ^ 2 := by positivity
  have hden2 : (0:ℝ) < 2 * (Real.log 2) ^ 2 := by
    have : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  rw [abs_div, abs_of_pos hden]
  have hden_ge : 2 * (Real.log 2) ^ 2 ≤ t * (Real.log t) ^ 2 := by
    have h1 : (2:ℝ) ≤ t := ht2
    have h2 : (Real.log 2) ^ 2 ≤ (Real.log t) ^ 2 := by
      have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
      have h2pos : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    nlinarith
  have habs_bound : |chebyshevTheta t - t| / (t * (Real.log t) ^ 2)
      ≤ (chebyshevTheta b + b) / (t * (Real.log t) ^ 2) :=
    div_le_div_of_nonneg_right haux hden.le
  have hmono : (chebyshevTheta b + b) / (t * (Real.log t) ^ 2)
      ≤ (chebyshevTheta b + b) / (2 * (Real.log 2) ^ 2) :=
    div_le_div_of_nonneg_left (add_nonneg (chebyshevTheta_nonneg_real b) (by linarith)) hden2 hden_ge
  linarith

/-- Mid-part pointwise bound (on `[b, √x]`): `|f t| ≤ Cθ/(log 2)^2`. -/
lemma theta_error_pointwise_mid {t b : ℝ} (hCθ : 0 < Cθ) (c : ℝ) (hc : 0 < c)
    (hθ : ∀ t : ℝ, b ≤ t → |chebyshevTheta t - t| ≤ Cθ * t * Real.exp (-c * Real.sqrt (Real.log t)))
    (htb : b ≤ t) (hb2 : 2 ≤ b) :
    |(chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤ Cθ / (Real.log 2) ^ 2 := by
  have ht2 : (2:ℝ) ≤ t := le_trans hb2 htb
  have htpos : (0:ℝ) < t := by linarith
  have htL : (0:ℝ) < Real.log t := Real.log_pos (by linarith)
  have hE := hθ t htb
  have hden : (0:ℝ) < t * (Real.log t) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden]
  have h1 : |chebyshevTheta t - t| / (t * (Real.log t) ^ 2)
      ≤ Cθ * t * Real.exp (-c * Real.sqrt (Real.log t)) / (t * (Real.log t) ^ 2) :=
    div_le_div_of_nonneg_right hE hden.le
  have h2 : Cθ * t * Real.exp (-c * Real.sqrt (Real.log t)) / (t * (Real.log t) ^ 2)
      = Cθ * Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t) ^ 2 := by
    field_simp
  rw [h2] at h1
  have hexp : Real.exp (-c * Real.sqrt (Real.log t)) ≤ 1 := by
    rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
    apply Real.exp_le_exp.mpr
    have hsc : 0 ≤ Real.sqrt (Real.log t) := Real.sqrt_nonneg _
    nlinarith [mul_nonneg (le_of_lt hc) hsc]
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogge : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
  have hpow : (Real.log 2) ^ 2 ≤ (Real.log t) ^ 2 := by nlinarith
  have hL2pos : (0:ℝ) < (Real.log t) ^ 2 := by positivity
  have h3 : Cθ * Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t) ^ 2
      ≤ Cθ / (Real.log 2) ^ 2 := by
    rw [div_le_div_iff₀ hL2pos (by positivity : (0:ℝ) < (Real.log 2) ^ 2)]
    have hexpC : Cθ * Real.exp (-c * Real.sqrt (Real.log t)) ≤ Cθ * 1 := by
      gcongr
    nlinarith [hexpC, pow_pos hlog2pos 2]
  linarith

/-- High-part pointwise bound (on `[√x, x]`):
`|f t| ≤ 4Cθ exp(-c√(log x / 2))/(log x)^2`. -/
lemma theta_error_pointwise_high {t x Cθ c : ℝ} (hCθ : 0 < Cθ) (hc : 0 < c)
    (hθ : ∀ t : ℝ, b₀ ≤ t → |chebyshevTheta t - t| ≤ Cθ * t * Real.exp (-c * Real.sqrt (Real.log t)))
    (hb₀ : 0 ≤ b₀) (hb₀s : b₀ ≤ Real.sqrt x) (hx4 : 4 ≤ x)
    (hst : Real.sqrt x ≤ t) (htx : t ≤ x) :
    |(chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
      ≤ 4 * Cθ * Real.exp (-c * Real.sqrt (Real.log x / 2)) / (Real.log x) ^ 2 := by
  have hxpos : (0:ℝ) < x := by linarith
  have hxL : (0:ℝ) < Real.log x := Real.log_pos (by linarith)
  have hsqpos : (0:ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have htpos : (0:ℝ) < t := lt_of_lt_of_le hsqpos hst
  have hsqrt_ge2 : (2:ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsq_gt1 : (1:ℝ) < Real.sqrt x := by linarith
  have htL : (0:ℝ) < Real.log t := Real.log_pos (lt_of_lt_of_le hsq_gt1 hst)
  have hE := hθ t (le_trans hb₀s hst)
  have hden : (0:ℝ) < t * (Real.log t) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden]
  have h1 : |chebyshevTheta t - t| / (t * (Real.log t) ^ 2)
      ≤ Cθ * t * Real.exp (-c * Real.sqrt (Real.log t)) / (t * (Real.log t) ^ 2) :=
    div_le_div_of_nonneg_right hE hden.le
  have h2 : Cθ * t * Real.exp (-c * Real.sqrt (Real.log t)) / (t * (Real.log t) ^ 2)
      = Cθ * Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t) ^ 2 := by
    field_simp
  rw [h2] at h1
  -- log t ≥ log x / 2
  have hlogt_ge : Real.log x / 2 ≤ Real.log t := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.log t :=
      Real.log_le_log (by positivity) hst
    rwa [Real.log_sqrt hxpos.le] at h1
  have hLpos : (0:ℝ) < Real.log x := hxL
  have hLthalf : (0:ℝ) < Real.log x / 2 := by linarith
  have hexp_le : Real.exp (-c * Real.sqrt (Real.log t))
      ≤ Real.exp (-c * Real.sqrt (Real.log x / 2)) := by
    apply Real.exp_le_exp.mpr
    have hsqrt : Real.sqrt (Real.log x / 2) ≤ Real.sqrt (Real.log t) :=
      Real.sqrt_le_sqrt hlogt_ge
    have : c * Real.sqrt (Real.log x / 2) ≤ c * Real.sqrt (Real.log t) :=
      mul_le_mul_of_nonneg_left hsqrt hc.le
    linarith
  have hlog2 : (Real.log x / 2) ^ 2 ≤ (Real.log t) ^ 2 := by nlinarith
  have hCexp : Cθ * Real.exp (-c * Real.sqrt (Real.log t))
      ≤ Cθ * Real.exp (-c * Real.sqrt (Real.log x / 2)) :=
    mul_le_mul_of_nonneg_left hexp_le hCθ.le
  have hdenpos : (0:ℝ) < (Real.log t) ^ 2 := by positivity
  have hkey : (Real.log x / 2) ^ 2 ≤ (Real.log t) ^ 2 := hlog2
  have hstep1 : Cθ * Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t) ^ 2
      ≤ Cθ * Real.exp (-c * Real.sqrt (Real.log x / 2)) / (Real.log t) ^ 2 :=
    div_le_div_of_nonneg_right hCexp hdenpos.le
  have hstep2 : Cθ * Real.exp (-c * Real.sqrt (Real.log x / 2)) / (Real.log t) ^ 2
      ≤ Cθ * Real.exp (-c * Real.sqrt (Real.log x / 2)) / ((Real.log x / 2) ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hkey
  have hgoal : Cθ * Real.exp (-c * Real.sqrt (Real.log x / 2)) / ((Real.log x / 2) ^ 2)
      = 4 * Cθ * Real.exp (-c * Real.sqrt (Real.log x / 2)) / (Real.log x) ^ 2 := by
    field_simp
    ring
  rw [hgoal] at hstep2
  linarith
/-- `|∫_2^x (θ-t)/(t log²t)| = O(x/log⁴x)`. -/
lemma integral_theta_error_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |∫ t in (2:ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
        ≤ C * (x / (Real.log x) ^ 4) := by
  obtain ⟨Cθ, c, hCθ, hc, x₀, hθ⟩ := sumlog_theta_error_bound
  obtain ⟨Kexp, hKexp, hdec⟩ :=
    eventually_exp_neg_sqrt_log_le_pow (c := c / Real.sqrt 2) (C := 2)
      (by positivity) (by norm_num)
  set b : ℝ := max x₀ 2 with hbdef
  have hb2 : (2:ℝ) ≤ b := le_max_right _ _
  have hbpos : (0:ℝ) < b := by linarith
  have hbx0 : x₀ ≤ b := le_max_left _ _
  set Kb : ℝ := (chebyshevTheta b + b) / (2 * (Real.log 2) ^ 2) * b with hKbdef
  have hKbnon : (0:ℝ) ≤ Kb := by
    rw [hKbdef]
    have h1 := chebyshevTheta_nonneg_real b
    positivity
  refine ⟨Kb + Cθ * (Real.log 2) ^ 2 + 4 * Cθ * Kexp + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max (b ^ 2) (max (16:ℝ) 4)),
    eventually_ratio_log_pow_ge (max Kb 1) (by positivity),
    eventually_sqrt_div_le, hdec] with x hxge hratio hsqrtle hdecx
  have hb2x : b ^ 2 ≤ x := le_trans (le_max_left _ _) hxge
  have h16x : (16:ℝ) ≤ x := by
    have h1 : (16:ℝ) ≤ max (16:ℝ) 4 := le_max_left _ _
    have h2 : max (16:ℝ) 4 ≤ max (b ^ 2) (max (16:ℝ) 4) := le_max_right _ _
    exact le_trans (le_trans h1 h2) hxge
  have hx4 : (4:ℝ) ≤ x := by linarith
  have hxpos : (0:ℝ) < x := by linarith
  have hx1 : (1:ℝ) < x := by linarith
  have hLpos : (0:ℝ) < Real.log x := Real.log_pos hx1
  have hLnon : (0:ℝ) ≤ Real.log x := hLpos.le
  have hsqrt2 : (2:ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsqrt_le_x : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hbnon : (0:ℝ) ≤ b := by linarith
  have hb_le_sqrt : b ≤ Real.sqrt x := by
    have h := Real.sqrt_le_sqrt hb2x
    rw [Real.sqrt_sq hbnon] at h
    exact h
  have hb_le_x : b ≤ x := le_trans hb_le_sqrt hsqrt_le_x
  have hI1 : IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)) volume 2 b :=
    intervalIntegrable_theta_error (by norm_num) hb2
  have hI2 : IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)) volume b (Real.sqrt x) :=
    intervalIntegrable_theta_error hb2 hb_le_sqrt
  have hI3 : IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)) volume (Real.sqrt x) x :=
    intervalIntegrable_theta_error hsqrt2 hsqrt_le_x
  have hIbx : IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)) volume b x :=
    intervalIntegrable_theta_error hb2 hb_le_x
  have hAlow : |∫ t in (2:ℝ)..b, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| ≤ Kb := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (2:ℝ)) (b := b) (C := (chebyshevTheta b + b) / (2 * (Real.log 2) ^ 2))
      (f := fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
      (fun t ht => by
        have ht' : t ∈ Set.Ioc (2:ℝ) b := by simpa [Set.uIoc_of_le hb2] using ht
        rw [Real.norm_eq_abs]
        exact theta_error_pointwise_small (le_of_lt ht'.1) ht'.2)
    have hb2' : |b - 2| = b - 2 := abs_of_nonneg (by linarith)
    rw [Real.norm_eq_abs, hb2'] at hbound
    have hCnn : (0:ℝ) ≤ (chebyshevTheta b + b) / (2 * (Real.log 2) ^ 2) := by
      have h1 := chebyshevTheta_nonneg_real b
      have h2 : (0:ℝ) < 2 * (Real.log 2) ^ 2 := by
        have h3 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      exact div_nonneg (by linarith) h2.le
    calc |∫ t in (2:ℝ)..b, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
        ≤ (chebyshevTheta b + b) / (2 * (Real.log 2) ^ 2) * (b - 2) := hbound
      _ ≤ (chebyshevTheta b + b) / (2 * (Real.log 2) ^ 2) * b :=
          mul_le_mul_of_nonneg_left (by linarith) hCnn
      _ = Kb := by rw [hKbdef]
  have hAmid : |∫ t in b..(Real.sqrt x), (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
      ≤ Cθ / (Real.log 2) ^ 2 * Real.sqrt x := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := b) (b := Real.sqrt x) (C := Cθ / (Real.log 2) ^ 2)
      (f := fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
      (fun t ht => by
        have ht' : t ∈ Set.Ioc b (Real.sqrt x) := by simpa [Set.uIoc_of_le hb_le_sqrt] using ht
        rw [Real.norm_eq_abs]
        exact theta_error_pointwise_mid hCθ c hc (fun s hs => hθ s (le_trans hbx0 hs)) (le_of_lt ht'.1) hb2)
    have hCnn : (0:ℝ) ≤ Cθ / (Real.log 2) ^ 2 := by positivity
    have hle : |(Real.sqrt x) - b| ≤ Real.sqrt x := by
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.sqrt x - b)]
      linarith
    rw [Real.norm_eq_abs] at hbound
    calc |∫ t in b..(Real.sqrt x), (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
        ≤ Cθ / (Real.log 2) ^ 2 * |(Real.sqrt x) - b| := hbound
      _ ≤ Cθ / (Real.log 2) ^ 2 * Real.sqrt x := mul_le_mul_of_nonneg_left hle hCnn
  have hAhigh : |∫ t in (Real.sqrt x)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
      ≤ 4 * Cθ * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log x)) / (Real.log x) ^ 2 * x := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := Real.sqrt x) (b := x)
      (C := 4 * Cθ * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log x)) / (Real.log x) ^ 2)
      (f := fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
      (fun t ht => by
        have ht' : t ∈ Set.Ioc (Real.sqrt x) x := by simpa [Set.uIoc_of_le hsqrt_le_x] using ht
        rw [Real.norm_eq_abs]
        have h1 := theta_error_pointwise_high (t := t) (x := x) hCθ hc
          (fun s hs => hθ s (le_trans hbx0 hs)) hbnon hb_le_sqrt hx4 (le_of_lt ht'.1) ht'.2
        have hexp_eq : Real.sqrt (Real.log x / 2) = Real.sqrt (Real.log x) / Real.sqrt 2 :=
          Real.sqrt_div hLnon 2
        rw [hexp_eq] at h1
        rw [show -c * (Real.sqrt (Real.log x) / Real.sqrt 2)
            = -(c / Real.sqrt 2) * Real.sqrt (Real.log x) by ring] at h1
        exact h1)
    have hCnn : (0:ℝ) ≤ 4 * Cθ * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log x)) / (Real.log x) ^ 2 := by positivity
    have hle : |x - Real.sqrt x| ≤ x := by
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - Real.sqrt x)]
      linarith
    rw [Real.norm_eq_abs] at hbound
    calc |∫ t in (Real.sqrt x)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
        ≤ 4 * Cθ * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log x)) / (Real.log x) ^ 2
            * |x - Real.sqrt x| := hbound
      _ ≤ 4 * Cθ * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log x)) / (Real.log x) ^ 2 * x :=
          mul_le_mul_of_nonneg_left hle hCnn
  have hsplit1 : (∫ t in (2:ℝ)..b, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
      + (∫ t in b..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
      = ∫ t in (2:ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals hI1 hIbx
  have hsplit2 : (∫ t in b..(Real.sqrt x), (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
      + (∫ t in (Real.sqrt x)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
      = ∫ t in b..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2) :=
    intervalIntegral.integral_add_adjacent_intervals hI2 hI3
  rw [← hsplit1, ← hsplit2]
  have htri : |(∫ t in (2:ℝ)..b, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
        + ((∫ t in b..(Real.sqrt x), (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
          + ∫ t in (Real.sqrt x)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))|
      ≤ |∫ t in (2:ℝ)..b, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
        + |∫ t in b..(Real.sqrt x), (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
        + |∫ t in (Real.sqrt x)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| := by
    have h1 := abs_add_le (∫ t in (2:ℝ)..b, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
      ((∫ t in b..(Real.sqrt x), (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
        + ∫ t in (Real.sqrt x)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
    have h2 := abs_add_le (∫ t in b..(Real.sqrt x), (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
      (∫ t in (Real.sqrt x)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
    linarith
  have h1 : Kb ≤ Kb * (x / (Real.log x) ^ 4) := by
    have h1le : (1:ℝ) ≤ x / (Real.log x) ^ 4 := le_trans (le_max_right Kb 1) hratio
    calc Kb = Kb * 1 := by ring
      _ ≤ Kb * (x / (Real.log x) ^ 4) := mul_le_mul_of_nonneg_left h1le hKbnon
  have h2 : Cθ / (Real.log 2) ^ 2 * Real.sqrt x
      ≤ Cθ * (Real.log 2) ^ 2 * (x / (Real.log x) ^ 4) := by
    have hEq : Cθ / (Real.log 2) ^ 2 * Real.sqrt x
        = Cθ * (Real.log 2) ^ 2 * (Real.sqrt x / (Real.log 2) ^ 4) := by
      field_simp
    rw [hEq]
    have hCnn : (0:ℝ) ≤ Cθ * (Real.log 2) ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left hsqrtle hCnn
  have h3 : 4 * Cθ * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log x)) / (Real.log x) ^ 2 * x
      ≤ 4 * Cθ * Kexp * (x / (Real.log x) ^ 4) := by
    have hLexp : Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log x))
        ≤ Kexp * ((Real.log x) ^ 2)⁻¹ := by
      have hLexp2 : Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log x))
          ≤ Kexp * (Real.log x) ^ (-2:ℝ) := hdecx
      have hrw : (Real.log x) ^ (-2:ℝ) = ((Real.log x) ^ 2)⁻¹ := by
        rw [Real.rpow_neg hLnon (2:ℝ)]
        norm_num
      rwa [hrw] at hLexp2
    calc 4 * Cθ * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log x)) / (Real.log x) ^ 2 * x
        ≤ 4 * Cθ * (Kexp * ((Real.log x) ^ 2)⁻¹) / (Real.log x) ^ 2 * x := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          apply div_le_div_of_nonneg_right _ (by positivity)
          gcongr
      _ = 4 * Cθ * Kexp * (x / (Real.log x) ^ 4) := by
          field_simp
  have hsum_bound : Kb + Cθ / (Real.log 2) ^ 2 * Real.sqrt x
        + 4 * Cθ * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log x)) / (Real.log x) ^ 2 * x
      ≤ (Kb + Cθ * (Real.log 2) ^ 2 + 4 * Cθ * Kexp + 1) * (x / (Real.log x) ^ 4) := by
    have hx4nn : (0:ℝ) ≤ x / (Real.log x) ^ 4 := by positivity
    nlinarith [h1, h2, h3, hx4nn]
  have hcombined : |(∫ t in (2:ℝ)..b, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
        + ((∫ t in b..(Real.sqrt x), (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
          + ∫ t in (Real.sqrt x)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))|
      ≤ Kb + Cθ / (Real.log 2) ^ 2 * Real.sqrt x
        + 4 * Cθ * Real.exp (-(c / Real.sqrt 2) * Real.sqrt (Real.log x)) / (Real.log x) ^ 2 * x := by
    linarith [htri, hAlow, hAmid, hAhigh]
  linarith [hcombined, hsum_bound]
/-- The former axiom `pnt_third_order`: third-order expansion of the PNT. -/
theorem pnt_third_order :
    BigO (fun N : ℝ => primeCount N - (N / Real.log N + N / (Real.log N) ^ 2 + 2 * N / (Real.log N) ^ 3))
         (fun N => N / (Real.log N) ^ 4) := by
  obtain ⟨K1, hK1pos, hev1⟩ := theta_error_div_log_eventually
  have hC1pos : (0:ℝ) < 2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 + 102 := by positivity
  obtain ⟨C2, hC2pos, hev3⟩ := integral_theta_error_eventually
  rw [eventually_atTop] at hev1 hev3
  obtain ⟨x1, hx1⟩ := hev1
  obtain ⟨x3, hx3⟩ := hev3
  have hev2 := integral_one_div_log_sq_residual_eventually
  rw [eventually_atTop] at hev2
  obtain ⟨x2, hx2⟩ := hev2
  refine ⟨K1 + (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 + 102) + C2 + 1, max (max x1 x2) (max x3 2), by positivity, ?_⟩
  intro x hx
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2' : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx2x : (2:ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : (0:ℝ) < x := by linarith
  have hx1pos : (1:ℝ) < x := by linarith
  have hLpos : (0:ℝ) < Real.log x := Real.log_pos hx1pos
  have hLnon : (0:ℝ) ≤ Real.log x := hLpos.le
  -- Abel identity
  have habel := primeCount_eq_theta_div_add_integral x hx2x
  -- split the θ-integral
  have hθint : IntervalIntegrable (fun t : ℝ => chebyshevTheta t / (t * (Real.log t) ^ 2)) volume 2 x := by
    have h := Chebyshev.integrableOn_theta_div_id_mul_log_sq x
    simp_rw [← chebyshevTheta_eq_theta] at h
    have h' : IntegrableOn (fun t : ℝ => chebyshevTheta t / (t * (Real.log t) ^ 2)) (Set.Ioc 2 x) volume :=
      h.mono_set (by intro t ht; exact ⟨le_of_lt ht.1, ht.2⟩)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx2x).mpr h'
  have h1int : IntervalIntegrable (fun t : ℝ => 1 / (Real.log t) ^ 2) volume 2 x :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)
  have h2int : IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)) volume 2 x :=
    intervalIntegrable_theta_error (by norm_num) hx2x
  have hsplit_int : (∫ t in (2:ℝ)..x, chebyshevTheta t / (t * (Real.log t) ^ 2))
      = (∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 2)
        + ∫ t in (2:ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2) := by
    have hfun : (fun t : ℝ => chebyshevTheta t / (t * (Real.log t) ^ 2))
        = fun t => 1 / (Real.log t) ^ 2 + (chebyshevTheta t - t) / (t * (Real.log t) ^ 2) := by
      funext t
      by_cases ht : t = 0
      · simp [ht]
      · field_simp
        ring
    rw [hfun]
    exact intervalIntegral.integral_add h1int h2int
  -- the three error terms
  have hE1 : |(chebyshevTheta x - x) / Real.log x| ≤ K1 * (x / (Real.log x) ^ 4) := by
    rw [abs_div, abs_of_pos hLpos]
    exact hx1 x hx1'
  have hI2' : |(∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 2)
      - (x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3)|
      ≤ (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 + 102) * (x / (Real.log x) ^ 4) := hx2 x hx2'
  have hEint : |∫ t in (2:ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
      ≤ C2 * (x / (Real.log x) ^ 4) := hx3 x hx3'
  -- decompose the difference
  have hkey : primeCount x - (x / Real.log x + x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3)
      = (chebyshevTheta x - x) / Real.log x
        + ((∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 2)
            - (x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3))
        + ∫ t in (2:ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2) := by
    rw [habel, hsplit_int]
    ring
  change |primeCount x - (x / Real.log x + x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3)|
      ≤ (K1 + (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 + 102) + C2 + 1)
        * |x / (Real.log x) ^ 4|
  rw [hkey]
  have htri : |(chebyshevTheta x - x) / Real.log x
        + ((∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 2)
            - (x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3))
        + ∫ t in (2:ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)|
      ≤ |(chebyshevTheta x - x) / Real.log x|
        + |(∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 2)
            - (x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3)|
        + |∫ t in (2:ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2)| := by
    have h1 := abs_add_le ((chebyshevTheta x - x) / Real.log x
        + ((∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 2)
            - (x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3)))
      (∫ t in (2:ℝ)..x, (chebyshevTheta t - t) / (t * (Real.log t) ^ 2))
    have h2 := abs_add_le ((chebyshevTheta x - x) / Real.log x)
      ((∫ t in (2:ℝ)..x, 1 / (Real.log t) ^ 2)
            - (x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 3))
    linarith
  have hxL4nn : (0:ℝ) ≤ x / (Real.log x) ^ 4 := by positivity
  have hL4abs : |x / (Real.log x) ^ 4| = x / (Real.log x) ^ 4 := abs_of_nonneg hxL4nn
  rw [hL4abs]
  have htotal : K1 * (x / (Real.log x) ^ 4)
        + (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 + 102) * (x / (Real.log x) ^ 4)
        + C2 * (x / (Real.log x) ^ 4)
      ≤ (K1 + (2 / (Real.log 2) ^ 2 + 4 / (Real.log 2) ^ 3 + 102) + C2 + 1) * (x / (Real.log x) ^ 4) := by
    nlinarith [hxL4nn]
  linarith [htri, hE1, hI2', hEint, htotal]
