import Goldbach.Chapter18_PoleCancellation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open scoped BigOperators Topology Interval
open Complex Classical Filter MeasureTheory

noncomputable section

noncomputable def logMellinF (N j : ℕ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..Real.log (N : ℝ),
    (1 - Complex.exp (-(s + (j : ℂ) - 1) * (u : ℂ))) / (u : ℂ)

noncomputable def logMellinDerivative (N j : ℕ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..Real.log (N : ℝ),
    Complex.exp (-(s + (j : ℂ) - 1) * (u : ℂ))

lemma integrableOn_one_sub_exp_div {z : ℂ} {L : ℝ} (_hz : 0 < z.re) (hL : 0 ≤ L) :
    IntegrableOn (fun u : ℝ =>
      (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)) (Set.Ioc 0 L) := by
  let K : ℝ := ‖z‖ + 1
  let C : ℝ := (Real.exp (K * L) + 1) * K
  have hK : 0 < K := by dsimp [K]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hmeas : Measurable (fun u : ℝ =>
      (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)) := by
    exact (by fun_prop : Measurable (fun u : ℝ =>
      1 - Complex.exp (-z * (u : ℂ)))).div
        (RCLike.measurable_ofReal.comp measurable_id)
  refine Integrable.mono' (MeasureTheory.integrableOn_const (C := C)
    (hs := measure_Ioc_lt_top.ne)) hmeas.aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
    with u hu
  have hu0 : 0 < u := hu.1
  have huL : u ≤ L := hu.2
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  have hnorm : ‖-z * (u : ℂ)‖ = ‖z‖ * u := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  have hre : (-z * (u : ℂ)).re ≤ ‖z‖ * u := by
    rw [← hnorm]
    exact Complex.re_le_norm _
  by_cases hsmall : ‖-z * (u : ℂ)‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_le hsmall
    rw [norm_sub_rev] at h
    have hb : ‖1 - Complex.exp (-z * (u : ℂ))‖ ≤ 2 * K * u := by
      calc
        ‖1 - Complex.exp (-z * (u : ℂ))‖ ≤ 2 * ‖-z * (u : ℂ)‖ := h
        _ = 2 * ‖z‖ * u := by rw [hnorm]; ring
        _ ≤ 2 * K * u := by nlinarith [mul_nonneg hu0.le (show 0 ≤ ‖z‖ by positivity)]
    have h2KC : 2 * K ≤ C := by
      have he : 1 ≤ Real.exp (K * L) :=
        Real.one_le_exp_iff.mpr (mul_nonneg hK.le hL)
      dsimp [C]
      calc
        2 * K = (1 + 1) * K := by ring
        _ ≤ (Real.exp (K * L) + 1) * K :=
          mul_le_mul_of_nonneg_right (by linarith) hK.le
    exact (div_le_iff₀ hu0).2 (by nlinarith [mul_le_mul_of_nonneg_right h2KC hu0.le])
  · have hexp : ‖1 - Complex.exp (-z * (u : ℂ))‖ ≤
        Real.exp ‖-z * (u : ℂ)‖ + 1 := by
      calc
        ‖1 - Complex.exp (-z * (u : ℂ))‖ ≤
            ‖Complex.exp (-z * (u : ℂ))‖ + ‖(1 : ℂ)‖ := by
          have h := norm_sub_le (Complex.exp (-z * (u : ℂ))) (1 : ℂ)
          rw [norm_sub_rev] at h
          simpa only [add_comm] using h
        _ = Real.exp (-z * (u : ℂ)).re + 1 := by simp only [Complex.norm_exp, norm_one]
        _ ≤ Real.exp ‖-z * (u : ℂ)‖ + 1 := by
          rw [hnorm]
          linarith [Real.exp_le_exp.mpr hre]
    rw [hnorm] at hsmall hexp
    have huK : 1 / u ≤ K := by
      have : 1 < ‖z‖ * u := by simpa [hnorm] using lt_of_not_ge hsmall
      have : 1 / u < ‖z‖ := (div_lt_iff₀ hu0).2 (by nlinarith)
      dsimp [K]
      linarith
    have hzK : ‖z‖ * u ≤ K * L := by
      have hzu : ‖z‖ * u ≤ K * u := by dsimp [K]; nlinarith
      exact hzu.trans (mul_le_mul_of_nonneg_left huL hK.le)
    calc
      ‖1 - Complex.exp (-z * (u : ℂ))‖ / u ≤
          (Real.exp (‖z‖ * u) + 1) / u := div_le_div_of_nonneg_right hexp hu0.le
      _ ≤ (Real.exp (K * L) + 1) / u := by
        gcongr
      _ ≤ (Real.exp (K * L) + 1) * K := by
        apply (div_le_iff₀ hu0).2
        have h1 : 1 ≤ K * u := by
          have := mul_le_mul_of_nonneg_right huK hu0.le
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.exp (K * L) + 1)]

lemma logMellinF_integrable (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < (s + (j : ℂ) - 1).re) :
    IntervalIntegrable (fun u : ℝ =>
      (1 - Complex.exp (-(s + (j : ℂ) - 1) * (u : ℂ))) / (u : ℂ)) volume
      0 (Real.log (N : ℝ)) := by
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
  exact integrableOn_one_sub_exp_div hs hL

lemma hasDerivAt_logMellinF (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < (s + (j : ℂ) - 1).re) :
    HasDerivAt (logMellinF N j) (logMellinDerivative N j s) s := by
  let c : ℝ := (s + (j : ℂ) - 1).re
  let S : Set ℂ := {x | c / 2 < (x + (j : ℂ) - 1).re}
  have hc : 0 < c := hs
  have hS : S ∈ 𝓝 s := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop))
    · exact lt_of_lt_of_le (by linarith : c / 2 < c) le_rfl
  have hF_meas : ∀ᶠ x in 𝓝 s, AEStronglyMeasurable
      (fun u : ℝ => (1 - Complex.exp (-(x + (j : ℂ) - 1) * (u : ℂ))) / (u : ℂ))
      (volume.restrict (Set.uIoc (0 : ℝ) (Real.log (N : ℝ)))) := by
    filter_upwards [hS] with x hx
    apply Measurable.aestronglyMeasurable
    exact (by fun_prop : Measurable (fun u : ℝ =>
      1 - Complex.exp (-(x + (j : ℂ) - 1) * (u : ℂ)))).div
        (RCLike.measurable_ofReal.comp measurable_id)
  have hF_int := logMellinF_integrable N j hN hs
  have hF'_meas : AEStronglyMeasurable
      (fun u : ℝ => Complex.exp (-(s + (j : ℂ) - 1) * (u : ℂ)))
      (volume.restrict (Set.uIoc (0 : ℝ) (Real.log (N : ℝ)))) := by
    fun_prop
  have hbound_int : IntervalIntegrable
      (fun u : ℝ => Real.exp (-(c / 2) * u)) volume 0 (Real.log (N : ℝ)) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hbound : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) (Real.log (N : ℝ)) →
      ∀ x ∈ S, ‖Complex.exp (-(x + (j : ℂ) - 1) * (u : ℂ))‖ ≤
        Real.exp (-(c / 2) * u) := by
    filter_upwards with u hu x hx
    have hu0 : 0 ≤ u := by
      rw [Set.uIoc_of_le hL] at hu
      exact hu.1.le
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hx' : c / 2 ≤ (x + (j : ℂ) - 1).re := le_of_lt hx
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [neg_re]
    nlinarith
  have hdiff : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) (Real.log (N : ℝ)) →
      ∀ x ∈ S, HasDerivAt
        (fun y : ℂ => (1 - Complex.exp (-(y + (j : ℂ) - 1) * (u : ℂ))) / (u : ℂ))
        (Complex.exp (-(x + (j : ℂ) - 1) * (u : ℂ))) x := by
    filter_upwards with u hu x hx
    have hune : (u : ℂ) ≠ 0 := by
      have hu0 : u ≠ 0 := by
        rw [Set.uIoc_of_le hL] at hu
        exact ne_of_gt hu.1
      exact_mod_cast hu0
    have hlin : HasDerivAt (fun y : ℂ => -(y + (j : ℂ) - 1) * (u : ℂ))
        (-(u : ℂ)) x := by
      have hb := ((((hasDerivAt_id x).const_add (j : ℂ)).sub_const 1).mul_const
        (u : ℂ)).neg
      have heq : (fun y : ℂ => -(y + (j : ℂ) - 1) * (u : ℂ)) =ᶠ[𝓝 x]
          (-fun y : ℂ => ((j : ℂ) + y - 1) * (u : ℂ)) := by
        filter_upwards with y
        change -(y + (j : ℂ) - 1) * (u : ℂ) = -(((j : ℂ) + y - 1) * (u : ℂ))
        ring
      exact (hb.congr_of_eventuallyEq heq).congr_deriv (by simp)
    have he := (Complex.hasDerivAt_exp (-(x + (j : ℂ) - 1) * (u : ℂ))).comp x hlin
    have hd := (he.const_sub 1).div_const (u : ℂ)
    apply hd.congr_deriv
    field_simp
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x u => (1 - Complex.exp (-(x + (j : ℂ) - 1) * (u : ℂ))) / (u : ℂ))
    (F' := fun x u => Complex.exp (-(x + (j : ℂ) - 1) * (u : ℂ)))
    (bound := fun u => Real.exp (-(c / 2) * u)) hS hF_meas hF_int hF'_meas
    hbound hbound_int hdiff).2
  convert h using 1
  · rfl
  · apply Module.ext'
    intro r m
    rfl
  · rfl
  · rfl

lemma exp_neg_mul_log_natCast (N : ℕ) (hN : 1 ≤ N) (z : ℂ) :
    Complex.exp (-z * (Real.log (N : ℝ) : ℂ)) = (N : ℂ) ^ (-z) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hN0, ← Complex.natCast_log]
  congr 1
  ring

lemma logMellinDerivative_eq_div (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : s + (j : ℂ) - 1 ≠ 0) :
    logMellinDerivative N j s =
      (1 - (N : ℂ) ^ ((1 : ℂ) - s - (j : ℂ))) / (s + (j : ℂ) - 1) := by
  unfold logMellinDerivative
  have hc : -(s + (j : ℂ) - 1) ≠ 0 := neg_ne_zero.mpr hs
  rw [integral_exp_mul_complex hc]
  have hexp : Complex.exp (-(s + (j : ℂ) - 1) * (Real.log (N : ℝ) : ℂ)) =
      (N : ℂ) ^ ((1 : ℂ) - s - (j : ℂ)) := by
    convert exp_neg_mul_log_natCast N hN (s + (j : ℂ) - 1) using 1
    ring
  rw [hexp]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

lemma norm_logMellinDerivative_le_two_div (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hs : 1 < s.re) :
    ‖logMellinDerivative N j s‖ ≤ 2 / ‖s + (j : ℂ) - 1‖ := by
  have hden : s + (j : ℂ) - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
      Complex.zero_re] at this
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  rw [logMellinDerivative_eq_div N j hN hden, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp : ‖(N : ℂ) ^ ((1 : ℂ) - s - (j : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (show 0 < N by omega))]
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re]
    linarith
  calc
    ‖1 - (N : ℂ) ^ ((1 : ℂ) - s - (j : ℂ))‖ ≤
        ‖(1 : ℂ)‖ + ‖(N : ℂ) ^ ((1 : ℂ) - s - (j : ℂ))‖ := norm_sub_le _ _
    _ ≤ 2 := by
      simpa only [norm_one, Nat.cast_one, one_add_one_eq_two] using
        add_le_add_right hexp (1 : ℝ)

lemma hasDerivAt_natCast_cpow_affine (N j : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    HasDerivAt (fun z : ℂ => (N : ℂ) ^ ((1 : ℂ) - z - (j : ℂ)))
      (-((N : ℂ) ^ ((1 : ℂ) - s - (j : ℂ)) * Complex.log (N : ℂ))) s := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hlin : HasDerivAt (fun z : ℂ => (1 : ℂ) - z - (j : ℂ)) (-1) s := by
    simpa using ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)).sub_const (j : ℂ)
  have h := hlin.const_cpow (c := (N : ℂ)) (Or.inl hN0)
  convert h using 1
  ring

lemma logMellinDerivative_eq_dslope (N j : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    logMellinDerivative N j s =
      -dslope (fun z : ℂ => (N : ℂ) ^ ((1 : ℂ) - z - (j : ℂ)))
        ((1 : ℂ) - (j : ℂ)) s := by
  by_cases hs : s = (1 : ℂ) - (j : ℂ)
  · subst s
    rw [dslope_same, (hasDerivAt_natCast_cpow_affine N j hN ((1 : ℂ) - (j : ℂ))).deriv]
    have hpow : (N : ℂ) ^ ((1 : ℂ) - ((1 : ℂ) - (j : ℂ)) - (j : ℂ)) = 1 := by
      ring_nf
      exact Complex.cpow_zero _
    rw [hpow]
    unfold logMellinDerivative
    have hzero : ∀ u : ℝ,
        Complex.exp (-(((1 : ℂ) - (j : ℂ)) + (j : ℂ) - 1) * (u : ℂ)) = 1 := by
      intro u
      rw [show -(((1 : ℂ) - (j : ℂ)) + (j : ℂ) - 1) = 0 by ring]
      simp
    simp_rw [hzero]
    rw [intervalIntegral.integral_const]
    simp [Complex.natCast_log]
  · rw [dslope_of_ne _ hs]
    have hden : s + (j : ℂ) - 1 ≠ 0 := by
      intro h
      apply hs
      linear_combination h
    rw [logMellinDerivative_eq_div N j hN hden]
    have hbase : (N : ℂ) ^ ((1 : ℂ) - ((1 : ℂ) - (j : ℂ)) - (j : ℂ)) = 1 := by
      ring_nf
      exact Complex.cpow_zero _
    rw [slope_def_field, hbase, show s - ((1 : ℂ) - (j : ℂ)) = s + (j : ℂ) - 1 by ring]
    field_simp
    ring

lemma logMellinDerivative_self (N j : ℕ) (hN : 1 ≤ N) :
    logMellinDerivative N j ((1 : ℂ) - (j : ℂ)) = (Real.log (N : ℝ) : ℂ) := by
  rw [logMellinDerivative_eq_dslope N j hN, dslope_same,
    (hasDerivAt_natCast_cpow_affine N j hN ((1 : ℂ) - (j : ℂ))).deriv]
  have hpow : (N : ℂ) ^ ((1 : ℂ) - ((1 : ℂ) - (j : ℂ)) - (j : ℂ)) = 1 := by
    ring_nf
    exact Complex.cpow_zero _
  rw [hpow]
  simp [Complex.natCast_log]

lemma continuous_logMellinDerivative (N j : ℕ) (hN : 1 ≤ N) :
    Continuous (logMellinDerivative N j) := by
  have hfun : logMellinDerivative N j =
      fun s => -dslope (fun z : ℂ => (N : ℂ) ^ ((1 : ℂ) - z - (j : ℂ)))
        ((1 : ℂ) - (j : ℂ)) s :=
    funext (logMellinDerivative_eq_dslope N j hN)
  rw [hfun]
  apply Continuous.neg
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = (1 : ℂ) - (j : ℂ)
  · subst s
    exact continuousAt_dslope_same.mpr
      (hasDerivAt_natCast_cpow_affine N j hN ((1 : ℂ) - (j : ℂ))).differentiableAt
  · apply (continuousAt_dslope_of_ne hs).mpr
    exact (hasDerivAt_natCast_cpow_affine N j hN s).continuousAt

lemma norm_logMellinF_two_le (N j : ℕ) (hN : 1 ≤ N) :
    ‖logMellinF N j 2‖ ≤ ((j : ℝ) + 1) * Real.log (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  unfold logMellinF
  calc
    ‖∫ u in (0 : ℝ)..Real.log (N : ℝ),
        (1 - Complex.exp (-((2 : ℂ) + (j : ℂ) - 1) * (u : ℂ))) / (u : ℂ)‖ ≤
        ((j : ℝ) + 1) * |Real.log (N : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [Set.uIoc_of_le hL] at hu
      by_cases hu0 : u = 0
      · subst u
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div,
          norm_zero]
        positivity
      · have hupos : 0 < u := hu.1
        have hz : (-((2 : ℂ) + (j : ℂ) - 1) * (u : ℂ)) =
            (-(((j : ℝ) + 1) * u) : ℝ) := by
          push_cast
          ring
        rw [hz, ← Complex.ofReal_exp]
        have ha : 0 ≤ ((j : ℝ) + 1) * u := by positivity
        have he : Real.exp (-(((j : ℝ) + 1) * u)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have hnonneg : 0 ≤ 1 - Real.exp (-(((j : ℝ) + 1) * u)) := by linarith
        have hbound : 1 - Real.exp (-(((j : ℝ) + 1) * u)) ≤ ((j : ℝ) + 1) * u := by
          have h := Real.add_one_le_exp (-(((j : ℝ) + 1) * u))
          linarith
        have heq : (1 : ℂ) - (Real.exp (-(((j : ℝ) + 1) * u)) : ℂ) =
            ((1 - Real.exp (-(((j : ℝ) + 1) * u)) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [heq, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hnonneg, Real.norm_eq_abs, abs_of_pos hupos]
        exact (div_le_iff₀ hupos).2 hbound
    _ = ((j : ℝ) + 1) * Real.log (N : ℝ) := by rw [sub_zero, abs_of_nonneg hL]

lemma norm_sub_le_log_of_hasDerivAt_of_re_ge_one {f f' : ℂ → ℂ} {z₀ z c : ℂ}
    (hderiv : ∀ w : ℂ, 2 ≤ w.re → HasDerivAt f (f' w) w)
    (hcont : Continuous f')
    (hbound : ∀ w : ℂ, 2 ≤ w.re → ‖f' w‖ ≤ 2 / ‖w - c‖)
    (hc : c.re ≤ 1) (hz₀ : 2 ≤ z₀.re) (hz : 2 ≤ z.re) :
    ‖f z - f z₀‖ ≤ 8 * ‖z₀ - c‖ + 8 * Real.log (1 + ‖z - c‖ / ‖z₀ - c‖) + 16 := by
  let r : ℝ := ‖z - c‖
  let r₀ : ℝ := ‖z₀ - c‖
  let γ : ℝ → ℂ := fun t => z₀ + (t : ℂ) * (z - z₀)
  let q : ℝ → ℂ := fun t => f' (γ t) * (z - z₀)
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr (by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.zero_re] at this
    linarith)
  have hr₀1 : 1 ≤ r₀ := by
    have := Complex.re_le_norm (z₀ - c)
    simp only [Complex.sub_re] at this
    linarith
  have hγre : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 2 ≤ (γ t).re := by
    intro t ht0 ht1
    dsimp [γ]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re]
    have h₁ := mul_le_mul_of_nonneg_left hz₀ (sub_nonneg.mpr ht1)
    have h₂ := mul_le_mul_of_nonneg_left hz ht0
    nlinarith
  have hγnorm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 1 ≤ ‖γ t - c‖ := by
    intro t ht0 ht1
    have hre : 1 ≤ (γ t - c).re := by
      simp only [Complex.sub_re]
      linarith [hγre t ht0 ht1]
    exact hre.trans (Complex.re_le_norm _)
  have hqderiv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      HasDerivAt (fun u : ℝ => f (γ u)) (q t) t := by
    intro t ht0 ht1
    have hlin : HasDerivAt γ ((z - z₀ : ℂ)) t := by
      have hreal : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t :=
        (hasDerivAt_id t).ofReal_comp
      simpa [γ] using (hreal.mul_const (z - z₀)).const_add z₀
    exact (hderiv (γ t) (hγre t ht0 ht1)).comp t hlin
  have hqint : IntervalIntegrable q volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact hcont.comp (by fun_prop : Continuous γ) |>.mul continuous_const
  have hFTC : ∫ t in (0 : ℝ)..1, q t = f z - f z₀ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := (1 : ℝ)) (f' := q) (fun t ht => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact hqderiv t ht.1 ht.2) hqint
    simpa [γ] using h
  have hqnorm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖q t‖ ≤ (2 / ‖γ t - c‖) * ‖z - z₀‖ := by
    intro t ht0 ht1
    change ‖f' (γ t) * (z - z₀)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound (γ t) (hγre t ht0 ht1)) (norm_nonneg _)
  have hzdiff : ‖z - z₀‖ ≤ r + r₀ := by
    have heq : z - z₀ = (z - c) - (z₀ - c) := by ring
    rw [heq]
    exact norm_sub_le (z - c) (z₀ - c)
  by_cases hsmall : r ≤ 3 * r₀
  · have hqsmall : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖q t‖ ≤ 8 * r₀ := by
      intro t ht0 ht1
      calc
        ‖q t‖ ≤ (2 / ‖γ t - c‖) * ‖z - z₀‖ := hqnorm t ht0 ht1
        _ ≤ (2 / 1) * (r + r₀) := by
          apply mul_le_mul
          · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hγnorm t ht0 ht1)
          · exact hzdiff
          · positivity
          · positivity
        _ ≤ 8 * r₀ := by dsimp [r] at hsmall ⊢; nlinarith
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (1 : ℝ)) (C := 8 * r₀) (fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact hqsmall t ht.1.le ht.2)
    rw [hFTC] at hi
    have hlog : 0 ≤ Real.log (1 + r / r₀) :=
      Real.log_nonneg (by have : 0 ≤ r / r₀ := div_nonneg (norm_nonneg _) hr₀.le; linarith)
    norm_num at hi
    dsimp [r, r₀] at hlog ⊢
    nlinarith
  · have hrlarge : 3 * r₀ ≤ r := le_of_not_ge hsmall
    let t₀ : ℝ := 2 * r₀ / (r + r₀)
    have hden : 0 < r + r₀ := add_pos_of_nonneg_of_pos (norm_nonneg _) hr₀
    have ht₀pos : 0 < t₀ := div_pos (mul_pos (by norm_num) hr₀) hden
    have ht₀half : t₀ ≤ 1 / 2 := by
      dsimp [t₀]
      apply (div_le_iff₀ hden).mpr
      nlinarith
    have hlower_mid : ∀ t : ℝ, t₀ ≤ t → t ≤ 1 / 2 → (t * r) / 2 ≤ ‖γ t - c‖ := by
      intro t ht₀ ht
      have htden : t * (r + r₀) ≥ 2 * r₀ := by
        have := (div_le_iff₀ hden).mp ht₀
        exact this
      have htri : t * r - (1 - t) * r₀ ≤ ‖γ t - c‖ := by
        have heq : γ t - c = (t : ℂ) * (z - c) + ((1 - t : ℝ) : ℂ) * (z₀ - c) := by
          dsimp [γ]
          push_cast
          ring
        rw [heq]
        calc
          t * r - (1 - t) * r₀ = ‖(t : ℂ) * (z - c)‖ - ‖((1 - t : ℝ) : ℂ) * (z₀ - c)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith)]
          _ ≤ ‖(t : ℂ) * (z - c) + ((1 - t : ℝ) : ℂ) * (z₀ - c)‖ := by
            have hh := norm_sub_norm_le (-((t : ℂ) * (z - c)))
              (((1 - t : ℝ) : ℂ) * (z₀ - c))
            have heq : -((t : ℂ) * (z - c)) - ((1 - t : ℝ) : ℂ) * (z₀ - c) =
                -((t : ℂ) * (z - c) + ((1 - t : ℝ) : ℂ) * (z₀ - c)) := by ring
            rw [heq] at hh
            simpa only [norm_neg] using hh
      have ht0 : 0 ≤ t := ht₀pos.le.trans ht₀
      nlinarith
    have hlower_last : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 1 → r / 4 ≤ ‖γ t - c‖ := by
      intro t ht ht1
      have htri : t * r - (1 - t) * r₀ ≤ ‖γ t - c‖ := by
        have heq : γ t - c = (t : ℂ) * (z - c) + ((1 - t : ℝ) : ℂ) * (z₀ - c) := by
          dsimp [γ]
          push_cast
          ring
        rw [heq]
        calc
          t * r - (1 - t) * r₀ = ‖(t : ℂ) * (z - c)‖ - ‖((1 - t : ℝ) : ℂ) * (z₀ - c)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith)]
          _ ≤ ‖(t : ℂ) * (z - c) + ((1 - t : ℝ) : ℂ) * (z₀ - c)‖ := by
            have hh := norm_sub_norm_le (-((t : ℂ) * (z - c)))
              (((1 - t : ℝ) : ℂ) * (z₀ - c))
            have heq : -((t : ℂ) * (z - c)) - ((1 - t : ℝ) : ℂ) * (z₀ - c) =
                -((t : ℂ) * (z - c) + ((1 - t : ℝ) : ℂ) * (z₀ - c)) := by ring
            rw [heq] at hh
            simpa only [norm_neg] using hh
      have hr₀r : r₀ ≤ r / 3 := by linarith
      have ht0 : 0 ≤ t := by linarith
      have ht' : 1 - t ≥ 0 := by linarith
      nlinarith [mul_nonneg ht' hr₀.le]
    have hqfirst : ∀ t : ℝ, t ∈ Set.uIoc 0 t₀ → ‖q t‖ ≤ 2 * (r + r₀) := by
      intro t ht
      rw [Set.uIoc_of_le ht₀pos.le] at ht
      calc
        ‖q t‖ ≤ (2 / ‖γ t - c‖) * ‖z - z₀‖ := hqnorm t ht.1.le (ht.2.trans (ht₀half.trans (by norm_num)))
        _ ≤ (2 / 1) * (r + r₀) := by
          have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
            (by norm_num : (0 : ℝ) < 1)
            (hγnorm t ht.1.le (ht.2.trans (ht₀half.trans (by norm_num))))
          have hmul := mul_le_mul_of_nonneg_right hdiv (norm_nonneg (z - z₀))
          have hmul2 := mul_le_mul_of_nonneg_left hzdiff
            (by positivity : (0 : ℝ) ≤ 2 / 1)
          simpa only [div_one] using hmul.trans hmul2
        _ = 2 * (r + r₀) := by norm_num
    have hqmid : ∀ t : ℝ, t ∈ Set.Ioc t₀ (1 / 2) → ‖q t‖ ≤ 8 / t := by
      intro t ht
      have htpos : 0 < t := ht₀pos.trans_le ht.1.le
      have hrpos : 0 < r := by linarith
      calc
        ‖q t‖ ≤ (2 / ‖γ t - c‖) * ‖z - z₀‖ := hqnorm t htpos.le (ht.2.trans (by norm_num))
        _ ≤ (2 / ((t * r) / 2)) * (r + r₀) := by
          apply mul_le_mul
          · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (hlower_mid t ht.1.le ht.2)
          · exact hzdiff
          · positivity
          · positivity
        _ ≤ 8 / t := by
          have heq : 2 / (t * r / 2) * (r + r₀) = (4 * (r + r₀) / r) / t := by
            field_simp [ne_of_gt htpos, ne_of_gt hrpos]
            ring
          rw [heq]
          apply div_le_div_of_nonneg_right _ htpos.le
          apply (div_le_iff₀ hrpos).mpr
          nlinarith
    have hqlast : ∀ t : ℝ, t ∈ Set.uIoc (1 / 2) 1 → ‖q t‖ ≤ 16 := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)] at ht
      have ht' : 1 / 2 ≤ t := ht.1.le
      have hrpos : 0 < r := by linarith
      calc
        ‖q t‖ ≤ (2 / ‖γ t - c‖) * ‖z - z₀‖ := hqnorm t (by linarith) ht.2
        _ ≤ (2 / (r / 4)) * (r + r₀) := by
          apply mul_le_mul
          · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (hlower_last t ht' ht.2)
          · exact hzdiff
          · positivity
          · positivity
        _ ≤ 16 := by
          have hr₀r : r₀ ≤ r / 3 := by linarith
          have heq : 2 / (r / 4) * (r + r₀) = 8 * (r + r₀) / r := by
            field_simp [ne_of_gt hrpos]
            ring
          rw [heq]
          apply (div_le_iff₀ hrpos).mpr
          nlinarith
    have hq01 : IntervalIntegrable q volume 0 t₀ := hqint.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIcc_of_le ht₀pos.le]
      exact Set.Icc_subset_Icc (le_refl _) (ht₀half.trans (by norm_num)))
    have hq02 : IntervalIntegrable q volume t₀ (1 / 2) := hqint.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIcc_of_le ht₀half]
      exact Set.Icc_subset_Icc ht₀pos.le (by norm_num))
    have hq12 : IntervalIntegrable q volume (1 / 2) 1 := hqint.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),
        Set.uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      exact Set.Icc_subset_Icc (by norm_num) (le_refl _))
    have hi01 := intervalIntegral.norm_integral_le_of_norm_le_const hqfirst
    have hi02 := intervalIntegral.norm_integral_le_of_norm_le ht₀half
      (Filter.Eventually.of_forall hqmid)
      (by
        apply ContinuousOn.intervalIntegrable (μ := MeasureTheory.volume)
        apply ContinuousOn.div (continuousOn_const : ContinuousOn (fun _ : ℝ => (8 : ℝ)) _)
          continuousOn_id
        intro x hx
        rw [Set.uIcc_of_le ht₀half] at hx
        exact ne_of_gt (ht₀pos.trans_le hx.1))
    have hi12 := intervalIntegral.norm_integral_le_of_norm_le_const hqlast
    have hsplit : (∫ t in (0 : ℝ)..1, q t) =
        ((∫ t in (0 : ℝ)..t₀, q t) + (∫ t in t₀..(1 / 2), q t)) +
          ∫ t in (1 / 2)..1, q t := by
      have hhalf := intervalIntegral.integral_add_adjacent_intervals hq01 hq02
      have hfull := intervalIntegral.integral_add_adjacent_intervals (hq01.trans hq02) hq12
      rw [← hfull, ← hhalf]
    rw [← hFTC, hsplit]
    have hlogint : (∫ t in t₀..(1 / 2), 8 / t) =
        8 * Real.log ((1 / 2) / t₀) := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht₀pos (by norm_num)]
      simp only [div_eq_mul_inv]
    rw [hlogint] at hi02
    have hratio : (1 / 2) / t₀ = (r + r₀) / (4 * r₀) := by
      dsimp [t₀]
      field_simp [ne_of_gt hr₀, ne_of_gt hden]
      ring
    rw [hratio] at hi02
    have hlog : Real.log ((r + r₀) / (4 * r₀)) ≤ Real.log (1 + r / r₀) := by
      apply Real.log_le_log (by positivity)
      have hrnonneg : 0 ≤ r := norm_nonneg _
      field_simp
      nlinarith
    have hfirst : 2 * (r + r₀) * |t₀ - 0| = 4 * r₀ := by
      rw [sub_zero, abs_of_pos ht₀pos]
      dsimp [t₀]
      field_simp [ne_of_gt hr₀, ne_of_gt hden]
      ring
    rw [hfirst] at hi01
    have hlast : 16 * |(1 : ℝ) - 1 / 2| = 8 := by norm_num
    rw [hlast] at hi12
    calc
      ‖((∫ t in (0 : ℝ)..t₀, q t) + ∫ t in t₀..(1 / 2), q t) +
          ∫ t in (1 / 2)..1, q t‖ ≤
          ‖(∫ t in (0 : ℝ)..t₀, q t) + ∫ t in t₀..(1 / 2), q t‖ +
            ‖∫ t in (1 / 2)..1, q t‖ := norm_add_le _ _
      _ ≤ (‖∫ t in (0 : ℝ)..t₀, q t‖ + ‖∫ t in t₀..(1 / 2), q t‖) +
            ‖∫ t in (1 / 2)..1, q t‖ :=
        add_le_add_left (norm_add_le _ _) _
      _ ≤ (4 * r₀ + 8 * Real.log ((r + r₀) / (4 * r₀))) + 8 :=
        add_le_add (add_le_add hi01 hi02) hi12
      _ ≤ 8 * r₀ + 8 * Real.log (1 + r / r₀) + 16 := by
        have hlog0 : 0 ≤ Real.log (1 + r / r₀) := by
          apply Real.log_nonneg
          have hratio0 : 0 ≤ r / r₀ := div_nonneg (norm_nonneg _) hr₀.le
          linarith
        nlinarith

lemma norm_logMellinF_sub_le_log (N j : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖logMellinF N j s - logMellinF N j 2‖ ≤
      8 * ‖(2 : ℂ) - ((1 : ℂ) - (j : ℂ))‖ +
        8 * Real.log (1 + ‖s + (j : ℂ) - 1‖ / ‖(2 : ℂ) - ((1 : ℂ) - (j : ℂ))‖) + 16 := by
  have hderiv : ∀ w : ℂ, 2 ≤ w.re → HasDerivAt (logMellinF N j)
      (logMellinDerivative N j w) w := by
    intro w hw
    apply hasDerivAt_logMellinF N j hN
    change 0 < w.re + (j : ℝ) - 1
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hbound : ∀ w : ℂ, 2 ≤ w.re → ‖logMellinDerivative N j w‖ ≤
      2 / ‖w - ((1 : ℂ) - (j : ℂ))‖ := by
    intro w hw
    have heq : w - ((1 : ℂ) - (j : ℂ)) = w + (j : ℂ) - 1 := by ring
    rw [heq]
    have hw1 : 1 < w.re := by linarith
    simpa only [heq] using norm_logMellinDerivative_le_two_div N j hN hw1
  have h := norm_sub_le_log_of_hasDerivAt_of_re_ge_one hderiv
    (continuous_logMellinDerivative N j hN) hbound
    (c := (1 : ℂ) - (j : ℂ)) (z₀ := (2 : ℂ)) (z := s)
    (by
      change (1 : ℝ) - (j : ℝ) ≤ 1
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith) (by simp) hs
  have hz : ‖s - ((1 : ℂ) - (j : ℂ))‖ = ‖s + (j : ℂ) - 1‖ := by
    rw [show s - ((1 : ℂ) - (j : ℂ)) = s + (j : ℂ) - 1 by ring]
  rw [hz] at h
  exact h

lemma norm_logMellinF_le (N j : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖logMellinF N j s‖ ≤
      ((j : ℝ) + 1) * Real.log (N : ℝ) + 8 * ((j : ℝ) + 1) +
        8 * Real.log (1 + ‖s + (j : ℂ) - 1‖ / ((j : ℝ) + 1)) + 16 := by
  have hdist : ‖(2 : ℂ) - ((1 : ℂ) - (j : ℂ))‖ = ((j : ℝ) + 1) := by
    rw [show (2 : ℂ) - ((1 : ℂ) - (j : ℂ)) = (((j : ℝ) + 1 : ℝ) : ℂ) by
      push_cast
      ring]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsub := norm_logMellinF_sub_le_log N j hN hs
  rw [hdist] at hsub
  have hbase := norm_logMellinF_two_le N j hN
  calc
    ‖logMellinF N j s‖ = ‖(logMellinF N j s - logMellinF N j 2) + logMellinF N j 2‖ := by
      congr 1
      abel
    _ ≤ ‖logMellinF N j s - logMellinF N j 2‖ + ‖logMellinF N j 2‖ :=
      norm_add_le _ _
    _ ≤ (8 * ((j : ℝ) + 1) +
        8 * Real.log (1 + ‖s + (j : ℂ) - 1‖ / ((j : ℝ) + 1)) + 16) +
          ((j : ℝ) + 1) * Real.log (N : ℝ) := add_le_add hsub hbase
    _ = _ := by ring

end
