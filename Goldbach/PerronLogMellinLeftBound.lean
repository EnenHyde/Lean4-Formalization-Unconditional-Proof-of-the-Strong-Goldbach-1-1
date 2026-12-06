import Goldbach.PerronLogMellinDictionary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open scoped BigOperators Topology Interval
open Complex Classical Filter MeasureTheory intervalIntegral

noncomputable section

lemma norm_one_sub_exp_div_le_general {z : ℂ} {L : ℝ} (hL : 0 ≤ L)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) L) :
    ‖(1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤
      (Real.exp ((‖z‖ + 1) * L) + 1) * (‖z‖ + 1) := by
  let K : ℝ := ‖z‖ + 1
  let C : ℝ := (Real.exp (K * L) + 1) * K
  have hK : 0 < K := by dsimp [K]; positivity
  have hu0 : 0 < u := hu.1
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
      exact hzu.trans (mul_le_mul_of_nonneg_left hu.2 hK.le)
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

lemma norm_logMellinF_le_general (N j : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    ‖logMellinF N j s‖ ≤
      (Real.exp ((‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ)) + 1) *
        (‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ) := by
  let z : ℂ := s + (j : ℂ) - 1
  let L : ℝ := Real.log (N : ℝ)
  let K : ℝ := ‖z‖ + 1
  let C : ℝ := (Real.exp (K * L) + 1) * K
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hN)
  have hint : IntervalIntegrable
      (fun u : ℝ => (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
    let D : ℝ := C
    refine Integrable.mono' (MeasureTheory.integrableOn_const (C := D)
      (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · exact (by fun_prop : Measurable (fun u : ℝ =>
        1 - Complex.exp (-z * (u : ℂ)))).div
        (RCLike.measurable_ofReal.comp measurable_id) |>.aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
        with u hu
      exact norm_one_sub_exp_div_le_general hL hu
  unfold logMellinF
  change ‖∫ u in (0 : ℝ)..L, (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤ C * L
  calc
    _ ≤ C * |L - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [Set.uIoc_of_le hL] at hu
      exact norm_one_sub_exp_div_le_general hL hu
    _ = C * L := by rw [sub_zero, abs_of_nonneg hL]

lemma norm_one_sub_exp_div_le_of_small {z : ℂ} {K u : ℝ}
    (hK : 0 < K) (hA : ‖z‖ ≤ K) (hu0 : 0 < u) (huK : u ≤ 1 / K) :
    ‖(1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤ 2 * K := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  have hnorm : ‖-z * (u : ℂ)‖ = ‖z‖ * u := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  have hle1 : ‖-z * (u : ℂ)‖ ≤ 1 := by
    rw [hnorm]
    calc ‖z‖ * u ≤ K * u := mul_le_mul_of_nonneg_right hA hu0.le
      _ ≤ K * (1 / K) := mul_le_mul_of_nonneg_left huK hK.le
      _ = 1 := by field_simp
  have h := Complex.norm_exp_sub_one_le hle1
  rw [norm_sub_rev, hnorm] at h
  have hdiv : ‖1 - Complex.exp (-z * (u : ℂ))‖ / u ≤ (2 * (‖z‖ * u)) / u :=
    div_le_div_of_nonneg_right h hu0.le
  have hsimp : (2 * (‖z‖ * u)) / u = 2 * ‖z‖ := by field_simp
  rw [hsimp] at hdiv
  linarith [hdiv, hA]

lemma intervalIntegrable_one_sub_exp_div_small {z : ℂ} {K c : ℝ}
    (hK : 0 < K) (hc : 0 ≤ c) (hA : ‖z‖ ≤ K) (hsmall : c ≤ 1 / K) :
    IntervalIntegrable (fun u : ℝ => (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ))
      volume 0 c := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc]
  refine Integrable.mono' (MeasureTheory.integrableOn_const (C := 2 * K)
    (hs := measure_Ioc_lt_top.ne)) ?_ ?_
  · exact (by fun_prop : Measurable (fun u : ℝ =>
      1 - Complex.exp (-z * (u : ℂ)))).div
      (RCLike.measurable_ofReal.comp measurable_id) |>.aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) c))]
      with u hu
    exact norm_one_sub_exp_div_le_of_small hK hA hu.1 (hu.2.trans hsmall)

lemma norm_one_sub_exp_div_le_two_div {z : ℂ} (hz : 0 ≤ z.re) {u : ℝ} (hu0 : 0 < u) :
    ‖(1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤ 2 / u := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu0]
  have hexp : ‖Complex.exp (-z * (u : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hre : (-z * (u : ℂ)).re = -z.re * u := by
      simp [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re]
    rw [hre]
    nlinarith [hz]
  have hnum : ‖(1 : ℂ) - Complex.exp (-z * (u : ℂ))‖ ≤ 2 := by
    calc ‖(1 : ℂ) - Complex.exp (-z * (u : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-z * (u : ℂ))‖ := norm_sub_le _ _
      _ = 1 + ‖Complex.exp (-z * (u : ℂ))‖ := by simp
      _ ≤ 2 := by linarith [hexp]
  exact div_le_div_of_nonneg_right hnum hu0.le

lemma intervalIntegrable_one_sub_exp_div_large {z : ℂ} (hz : 0 ≤ z.re)
    {c L : ℝ} (hc : 0 < c) (hcL : c ≤ L) :
    IntervalIntegrable (fun u : ℝ => (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ))
      volume c L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcL]
  refine Integrable.mono' (MeasureTheory.integrableOn_const (C := 2 / c)
    (hs := measure_Ioc_lt_top.ne)) ?_ ?_
  · exact (by fun_prop : Measurable (fun u : ℝ =>
      1 - Complex.exp (-z * (u : ℂ)))).div
      (RCLike.measurable_ofReal.comp measurable_id) |>.aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Set.Ioc c L))]
      with u hu
    have hu0 : 0 < u := lt_trans hc hu.1
    have h1 := norm_one_sub_exp_div_le_two_div hz hu0
    have h2 : (2 : ℝ) / u ≤ 2 / c := by
      rw [div_le_div_iff₀ hu0 hc]
      nlinarith [hu.1.le]
    linarith

lemma intervalIntegrable_two_div (c L : ℝ) (hc : 0 < c) (hcL : c ≤ L) :
    IntervalIntegrable (fun u : ℝ => (2 : ℝ) / u) volume c L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcL]
  refine Integrable.mono' (MeasureTheory.integrableOn_const (C := 2 / c)
    (hs := measure_Ioc_lt_top.ne)) ?_ ?_
  · exact (by fun_prop : Measurable fun u : ℝ => (2 : ℝ) / u).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Set.Ioc c L))]
      with u hu
    have hu0 : 0 < u := lt_trans hc hu.1
    have hpos : (0 : ℝ) < 2 / u := by positivity
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    rw [div_le_div_iff₀ hu0 hc]
    nlinarith [hu.1.le]

lemma norm_one_sub_exp_div_le_exp_div {z : ℂ} (hz : -1 ≤ z.re) {u : ℝ} (hu : 0 < u) :
    ‖(1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤ (Real.exp u + 1) / u := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  have hre : (-z * (u : ℂ)).re = -z.re * u := by
    simp [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re]
  have hexp : ‖Complex.exp (-z * (u : ℂ))‖ ≤ Real.exp u := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    rw [hre]
    have hcoef : -z.re ≤ 1 := by linarith [hz]
    have hmul : -z.re * u ≤ 1 * u := mul_le_mul_of_nonneg_right hcoef hu.le
    simpa using hmul
  have hnum : ‖(1 : ℂ) - Complex.exp (-z * (u : ℂ))‖ ≤ Real.exp u + 1 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-z * (u : ℂ))‖ := norm_sub_le _ _
      _ = 1 + ‖Complex.exp (-z * (u : ℂ))‖ := by simp
      _ ≤ 1 + Real.exp u := by linarith [hexp]
      _ = Real.exp u + 1 := by ring
  exact div_le_div_of_nonneg_right hnum hu.le

lemma intervalIntegrable_exp_div (c L : ℝ) (hc : 0 < c) (hcL : c ≤ L) :
    IntervalIntegrable (fun u : ℝ => Real.exp u / u) volume c L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcL]
  refine Integrable.mono' (MeasureTheory.integrableOn_const (C := Real.exp L / c)
    (hs := measure_Ioc_lt_top.ne)) ?_ ?_
  · exact (by fun_prop : Measurable fun u : ℝ => Real.exp u / u).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Set.Ioc c L))]
      with u hu
    have hu0 : 0 < u := lt_trans hc hu.1
    have hpos : 0 < Real.exp u / u := div_pos (Real.exp_pos u) hu0
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    rw [div_le_div_iff₀ hu0 hc]
    have hexp : Real.exp u ≤ Real.exp L := Real.exp_le_exp.mpr hu.2
    have heu : 0 ≤ Real.exp u := (Real.exp_pos u).le
    have h1 : Real.exp u * c ≤ Real.exp u * u := mul_le_mul_of_nonneg_left hu.1.le heu
    have h2 : Real.exp u * u ≤ Real.exp L * u := mul_le_mul_of_nonneg_right hexp hu0.le
    linarith

lemma intervalIntegrable_one_div (c L : ℝ) (hc : 0 < c) (hcL : c ≤ L) :
    IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u) volume c L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcL]
  refine Integrable.mono' (MeasureTheory.integrableOn_const (C := 1 / c)
    (hs := measure_Ioc_lt_top.ne)) ?_ ?_
  · exact (by fun_prop : Measurable fun u : ℝ => (1 : ℝ) / u).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Set.Ioc c L))]
      with u hu
    have hu0 : 0 < u := lt_trans hc hu.1
    have hpos : (0 : ℝ) < 1 / u := by positivity
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact (div_le_div_iff₀ hu0 hc).mpr (by linarith [hu.1.le])

lemma intervalIntegrable_exp_add_one_div (c L : ℝ) (hc : 0 < c) (hcL : c ≤ L) :
    IntervalIntegrable (fun u : ℝ => (Real.exp u + 1) / u) volume c L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcL]
  refine Integrable.mono' (MeasureTheory.integrableOn_const (C := (Real.exp L + 1) / c)
    (hs := measure_Ioc_lt_top.ne)) ?_ ?_
  · exact (by fun_prop : Measurable fun u : ℝ => (Real.exp u + 1) / u).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Set.Ioc c L))]
      with u hu
    have hu0 : 0 < u := lt_trans hc hu.1
    have hpos : 0 < (Real.exp u + 1) / u := div_pos (by positivity) hu0
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    rw [div_le_div_iff₀ hu0 hc]
    have hexp : Real.exp u ≤ Real.exp L := Real.exp_le_exp.mpr hu.2
    have hnonneg : 0 ≤ Real.exp u + 1 := by positivity
    have h1 : (Real.exp u + 1) * c ≤ (Real.exp u + 1) * u :=
      mul_le_mul_of_nonneg_left hu.1.le hnonneg
    have h2 : (Real.exp u + 1) * u ≤ (Real.exp L + 1) * u :=
      mul_le_mul_of_nonneg_right (by linarith [hexp]) hu0.le
    linarith

lemma intervalIntegrable_one_sub_exp_div_of_re_ge_neg_one {z : ℂ} (hz : -1 ≤ z.re)
    {c L : ℝ} (hc : 0 < c) (hcL : c ≤ L) :
    IntervalIntegrable (fun u : ℝ => (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ))
      volume c L := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcL]
  refine Integrable.mono' (MeasureTheory.integrableOn_const (C := (Real.exp L + 1) / c)
    (hs := measure_Ioc_lt_top.ne)) ?_ ?_
  · exact (by fun_prop : Measurable (fun u : ℝ =>
      1 - Complex.exp (-z * (u : ℂ)))).div
      (RCLike.measurable_ofReal.comp measurable_id) |>.aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Set.Ioc c L))]
      with u hu
    have hu0 : 0 < u := lt_trans hc hu.1
    calc
      _ ≤ (Real.exp u + 1) / u := norm_one_sub_exp_div_le_exp_div hz hu0
      _ ≤ (Real.exp L + 1) / c := by
        rw [div_le_div_iff₀ hu0 hc]
        have hexp : Real.exp u ≤ Real.exp L := Real.exp_le_exp.mpr hu.2
        have hnonneg : 0 ≤ Real.exp u + 1 := by positivity
        have h1 : (Real.exp u + 1) * c ≤ (Real.exp u + 1) * u :=
          mul_le_mul_of_nonneg_left hu.1.le hnonneg
        have h2 : (Real.exp u + 1) * u ≤ (Real.exp L + 1) * u :=
          mul_le_mul_of_nonneg_right (by linarith [hexp]) hu0.le
        linarith

lemma intervalIntegral_exp_div_le (c L : ℝ) (hc : 0 < c) (hcL : c < L) :
    ∫ u in c..L, Real.exp u / u ≤ Real.exp L / c := by
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp u / u) volume c L :=
    intervalIntegrable_exp_div c L hc hcL.le
  have hint2 : IntervalIntegrable (fun u : ℝ => (1 / c) * Real.exp u) volume c L := by
    have hcont : Continuous (fun u : ℝ => (1 / c) * Real.exp u) := by continuity
    exact hcont.intervalIntegrable c L
  have hle : ∫ u in c..L, Real.exp u / u ≤ ∫ u in c..L, (1 / c) * Real.exp u := by
    apply intervalIntegral.integral_mono_on hcL.le hint hint2
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hc hu.1
    have hmul : (1 / c) * Real.exp u = Real.exp u / c := by
      field_simp
    rw [hmul]
    exact div_le_div_of_nonneg_left (Real.exp_pos u).le hc hu.1
  have hcalc : ∫ u in c..L, (1 / c) * Real.exp u =
      (1 / c) * (Real.exp L - Real.exp c) := by
    rw [intervalIntegral.integral_const_mul, integral_exp]
  have hfinal : (1 / c) * (Real.exp L - Real.exp c) ≤ Real.exp L / c := by
    have hnonneg : 0 ≤ Real.exp c := (Real.exp_pos c).le
    have hdiff : Real.exp L - Real.exp c ≤ Real.exp L := sub_le_self _ hnonneg
    calc
      (1 / c) * (Real.exp L - Real.exp c) ≤ (1 / c) * Real.exp L :=
        mul_le_mul_of_nonneg_left hdiff (one_div_pos.mpr hc).le
      _ = Real.exp L / c := by field_simp
  exact hle.trans (hcalc.trans_le hfinal)

lemma norm_logMellinF_le_of_re_ge_neg_one (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hz : -1 ≤ (s + (j : ℂ) - 1).re) :
    ‖logMellinF N j s‖ ≤
      2 + (‖s + (j : ℂ) - 1‖ + 1) * (N : ℝ) +
        2 * Real.log (1 + (‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ)) := by
  let z : ℂ := s + (j : ℂ) - 1
  let L : ℝ := Real.log (N : ℝ)
  let K : ℝ := ‖z‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hA : ‖z‖ ≤ K := by dsimp [K]; linarith
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hN)
  by_cases hL0 : L = 0
  · have hlog : Real.log (N : ℝ) = 0 := hL0
    have hzero : logMellinF N j s = 0 := by simp [logMellinF, hlog]
    rw [hzero, norm_zero]
    have hlog2 : Real.log (1 + K * Real.log (N : ℝ)) = 0 := by rw [hlog]; simp
    rw [hlog2]
    positivity
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  let c : ℝ := min L (1 / K)
  have hcL : c ≤ L := min_le_left _ _
  have hcK : c ≤ 1 / K := min_le_right _ _
  have hcpos : 0 < c := lt_min hLpos (one_div_pos.mpr hK)
  have hint0 : IntervalIntegrable
      (fun u : ℝ => (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)) volume 0 c :=
    intervalIntegrable_one_sub_exp_div_small hK hcpos.le hA hcK
  have hint1 : IntervalIntegrable
      (fun u : ℝ => (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)) volume c L :=
    intervalIntegrable_one_sub_exp_div_of_re_ge_neg_one hz hcpos hcL
  have hintG : IntervalIntegrable (fun u : ℝ => (Real.exp u + 1) / u) volume c L :=
    intervalIntegrable_exp_add_one_div c L hcpos hcL
  have hintExp : IntervalIntegrable (fun u : ℝ => Real.exp u / u) volume c L :=
    intervalIntegrable_exp_div c L hcpos hcL
  have hintOne : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u) volume c L :=
    intervalIntegrable_one_div c L hcpos hcL
  have hsmall : ‖∫ u in (0 : ℝ)..c,
      (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤ 2 := by
    calc
      _ ≤ (2 * K) * |c - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u hu
        rw [Set.uIoc_of_le hcpos.le] at hu
        exact norm_one_sub_exp_div_le_of_small hK hA hu.1 (hu.2.trans hcK)
      _ ≤ 2 := by
        rw [sub_zero, abs_of_nonneg hcpos.le]
        have hmul : K * c ≤ 1 := by
          calc K * c ≤ K * (1 / K) := mul_le_mul_of_nonneg_left hcK hK.le
            _ = 1 := by field_simp
        nlinarith
  have hexpL : Real.exp L = (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    dsimp [L]
    rw [Real.exp_log hNpos]
  unfold logMellinF
  change ‖∫ u in (0 : ℝ)..L,
      (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint1]
  by_cases hcL' : c < L
  · have hmin : c = min L (1 / K) := rfl
    have hc_eq : c = 1 / K := by
      rcases le_total L (1 / K) with h | h
      · have hcL_eq : c = L := by rw [hmin, min_eq_left h]
        exact absurd (hcL_eq ▸ hcL') (lt_irrefl L)
      · rw [hmin, min_eq_right h]
    have hbound : ‖∫ u in c..L,
        (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤
        ∫ u in c..L, (Real.exp u + 1) / u := by
      apply intervalIntegral.norm_integral_le_of_norm_le hcL'.le
      · exact Filter.Eventually.of_forall fun u hu =>
          norm_one_sub_exp_div_le_exp_div hz (lt_trans hcpos hu.1)
      · exact hintG
    have hadd : ∫ u in c..L, (Real.exp u + 1) / u =
        (∫ u in c..L, Real.exp u / u) + ∫ u in c..L, (1 : ℝ) / u := by
      have hfun : (fun u : ℝ => (Real.exp u + 1) / u) =
          fun u : ℝ => Real.exp u / u + (1 : ℝ) / u := by
        ext u
        exact add_div (Real.exp u) (1 : ℝ) u
      rw [hfun]
      exact intervalIntegral.integral_add hintExp hintOne
    have hexpint : ∫ u in c..L, Real.exp u / u ≤ K * (N : ℝ) := by
      have h1 := intervalIntegral_exp_div_le c L hcpos hcL'
      calc
        _ ≤ Real.exp L / c := h1
        _ = K * Real.exp L := by
          rw [hc_eq]
          field_simp
        _ = K * (N : ℝ) := by rw [hexpL]
    have hlogint : ∫ u in c..L, (1 : ℝ) / u ≤ Real.log (1 + K * L) := by
      have h1 : ∫ u in c..L, (1 : ℝ) / u = Real.log (L / c) :=
        integral_one_div_of_pos hcpos hLpos
      rw [h1]
      apply Real.log_le_log
      · positivity
      · have hc' : L / c = L * K := by
          rw [hc_eq]
          field_simp
        rw [hc']
        have hKL : 0 ≤ K * L := by positivity
        linarith
    have hlognn : 0 ≤ Real.log (1 + K * L) :=
      Real.log_nonneg (by
        have hKL : 0 ≤ K * L := by positivity
        linarith)
    have hlarge : ‖∫ u in c..L,
        (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤
        K * (N : ℝ) + Real.log (1 + K * L) := by
      calc
        _ ≤ ∫ u in c..L, (Real.exp u + 1) / u := hbound
        _ = (∫ u in c..L, Real.exp u / u) + ∫ u in c..L, (1 : ℝ) / u := hadd
        _ ≤ K * (N : ℝ) + Real.log (1 + K * L) := by linarith [hexpint, hlogint]
    have hsum : 2 + (K * (N : ℝ) + Real.log (1 + K * L)) ≤
        2 + K * (N : ℝ) + 2 * Real.log (1 + K * L) := by linarith [hlognn]
    have hfinal : 2 + K * (N : ℝ) + 2 * Real.log (1 + K * L) ≤
        2 + (‖s + (j : ℂ) - 1‖ + 1) * (N : ℝ) +
          2 * Real.log (1 + (‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ)) := le_rfl
    exact (((norm_add_le _ _).trans (add_le_add hsmall hlarge)).trans hsum).trans hfinal
  · have hcL2 : c = L := le_antisymm hcL (not_lt.mp hcL')
    have hint1' : ∫ u in c..L,
        (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ) = 0 := by
      rw [hcL2, intervalIntegral.integral_same]
    have hlognn : 0 ≤ Real.log (1 + K * L) :=
      Real.log_nonneg (by
        have hKL : 0 ≤ K * L := by positivity
        linarith)
    have hbound2 : (2 : ℝ) ≤ 2 + K * (N : ℝ) + 2 * Real.log (1 + K * L) := by
      have hNnonneg : 0 ≤ (N : ℝ) := by positivity
      nlinarith [mul_nonneg hK.le hNnonneg, hlognn]
    have hfinal : 2 + K * (N : ℝ) + 2 * Real.log (1 + K * L) ≤
        2 + (‖s + (j : ℂ) - 1‖ + 1) * (N : ℝ) +
          2 * Real.log (1 + (‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ)) := le_rfl
    rw [hint1', add_zero]
    exact (hsmall.trans hbound2).trans hfinal

lemma norm_logMellinF_le_of_re_nonneg (N j : ℕ) (hN : 1 ≤ N) {s : ℂ}
    (hz : 0 ≤ (s + (j : ℂ) - 1).re) :
    ‖logMellinF N j s‖ ≤
      2 + 2 * Real.log (1 + (‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ)) := by
  let z : ℂ := s + (j : ℂ) - 1
  let L : ℝ := Real.log (N : ℝ)
  let K : ℝ := ‖z‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hA : ‖z‖ ≤ K := by dsimp [K]; linarith
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hN)
  by_cases hL0 : L = 0
  · have hlog : Real.log (N : ℝ) = 0 := hL0
    simp [logMellinF, hlog]
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  let c : ℝ := min L (1 / K)
  have hcL : c ≤ L := min_le_left _ _
  have hcK : c ≤ 1 / K := min_le_right _ _
  have hcpos : 0 < c := lt_min hLpos (one_div_pos.mpr hK)
  have hint0 : IntervalIntegrable
      (fun u : ℝ => (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)) volume 0 c :=
    intervalIntegrable_one_sub_exp_div_small hK hcpos.le hA hcK
  have hint1 : IntervalIntegrable
      (fun u : ℝ => (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)) volume c L :=
    intervalIntegrable_one_sub_exp_div_large hz hcpos hcL
  have hint2 : IntervalIntegrable (fun u : ℝ => (2 : ℝ) / u) volume c L :=
    intervalIntegrable_two_div c L hcpos hcL
  have hsmall : ‖∫ u in (0 : ℝ)..c,
      (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤ 2 := by
    calc
      _ ≤ (2 * K) * |c - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro u hu
        rw [Set.uIoc_of_le hcpos.le] at hu
        exact norm_one_sub_exp_div_le_of_small hK hA hu.1 (hu.2.trans hcK)
      _ ≤ 2 := by
        rw [sub_zero, abs_of_nonneg hcpos.le]
        have hmul : K * c ≤ 1 := by
          calc K * c ≤ K * (1 / K) := mul_le_mul_of_nonneg_left hcK hK.le
            _ = 1 := by field_simp
        nlinarith
  unfold logMellinF
  change ‖∫ u in (0 : ℝ)..L,
      (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint1]
  by_cases hcL' : c < L
  · have hmin : c = min L (1 / K) := rfl
    have hc_eq : c = 1 / K := by
      rcases le_total L (1 / K) with h | h
      · have hcL_eq : c = L := by rw [hmin, min_eq_left h]
        exact absurd (hcL_eq ▸ hcL') (lt_irrefl L)
      · rw [hmin, min_eq_right h]
    have hbound : ‖∫ u in c..L,
        (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤
        ∫ u in c..L, (2 : ℝ) / u := by
      apply intervalIntegral.norm_integral_le_of_norm_le hcL'.le
      · exact Filter.Eventually.of_forall fun u hu =>
          norm_one_sub_exp_div_le_two_div hz (lt_trans hcpos hu.1)
      · exact hint2
    have hintegral : ∫ u in c..L, (2 : ℝ) / u = 2 * Real.log (L / c) := by
      calc ∫ u in c..L, (2 : ℝ) / u
          = ∫ u in c..L, (2 : ℝ) * (1 / u) := by
            congr 1; ext u; rw [mul_one_div]
        _ = 2 * ∫ u in c..L, 1 / u := intervalIntegral.integral_const_mul _ _
        _ = 2 * Real.log (L / c) := by
          rw [integral_one_div_of_pos hcpos hLpos]
    have hlog : Real.log (L / c) ≤ Real.log (1 + K * L) := by
      apply Real.log_le_log
      · positivity
      · have hc' : L / c = L * K := by
          rw [hc_eq]
          field_simp
        rw [hc']
        have hKL : 0 ≤ K * L := by positivity
        linarith
    have hlarge : ‖∫ u in c..L,
        (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ)‖ ≤
        2 * Real.log (1 + K * L) := by
      calc _ ≤ ∫ u in c..L, (2 : ℝ) / u := hbound
        _ = 2 * Real.log (L / c) := hintegral
        _ ≤ 2 * Real.log (1 + K * L) :=
          mul_le_mul_of_nonneg_left hlog (by norm_num)
    have hfinal : 2 + 2 * Real.log (1 + K * L)
        ≤ 2 + 2 * Real.log (1 + (‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ)) := le_rfl
    exact ((norm_add_le _ _).trans (add_le_add hsmall hlarge)).trans hfinal
  · have hcL2 : c = L := le_antisymm hcL (not_lt.mp hcL')
    have hint1' : ∫ u in c..L,
        (1 - Complex.exp (-z * (u : ℂ))) / (u : ℂ) = 0 := by
      rw [hcL2, intervalIntegral.integral_same]
    have hbound2 : (2 : ℝ) ≤ 2 + 2 * Real.log (1 + K * L) := by
      apply le_add_of_nonneg_right
      apply mul_nonneg (by norm_num)
      apply Real.log_nonneg
      have hKL : 0 ≤ K * L := by positivity
      linarith
    have hfinal : 2 + 2 * Real.log (1 + K * L)
        ≤ 2 + 2 * Real.log (1 + (‖s + (j : ℂ) - 1‖ + 1) * Real.log (N : ℝ)) := le_rfl
    rw [hint1', add_zero]
    exact (hsmall.trans hbound2).trans hfinal

end
