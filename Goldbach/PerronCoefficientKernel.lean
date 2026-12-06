import Goldbach.PerronExplicitCoefficients

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

set_option maxHeartbeats 800000

noncomputable def centeredCoeffPhi (M : ℕ) (s : ℂ) : ℂ :=
  dslope (fun z : ℂ => perronNum ((M : ℝ) + 1 / 2) z -
    perronNum ((M : ℝ) - 1 / 2) z) 0 s

noncomputable def centeredCoeffPhiDeriv (M : ℕ) (s : ℂ) : ℂ :=
  deriv (centeredCoeffPhi M) s

noncomputable def centeredCoeffPhiDerivExplicit (M : ℕ) (s : ℂ) : ℂ :=
  (((((M : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s
      * Complex.log (((M : ℝ) + 1 / 2 : ℝ) : ℂ)
    - (((M : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s
      * Complex.log (((M : ℝ) - 1 / 2 : ℝ) : ℂ)) * s
    - ((((M : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s
      - (((M : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s)) / s ^ 2

lemma differentiable_centeredCoeffPhi (M : ℕ) : Differentiable ℂ (centeredCoeffPhi M) := by
  unfold centeredCoeffPhi
  rw [← differentiableOn_univ, Complex.differentiableOn_dslope (s := Set.univ) univ_mem,
    differentiableOn_univ]
  exact (differentiable_perronNum _).sub (differentiable_perronNum _)

lemma continuous_centeredCoeffPhi (M : ℕ) : Continuous (centeredCoeffPhi M) :=
  (differentiable_centeredCoeffPhi M).continuous

lemma hasDerivAt_centeredCoeffPhi (M : ℕ) (hM : 2 ≤ M) {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (centeredCoeffPhi M) (centeredCoeffPhiDerivExplicit M s) s := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hp : (0 : ℝ) < (M : ℝ) + 1 / 2 := by linarith
  have hm : (0 : ℝ) < (M : ℝ) - 1 / 2 := by linarith
  have hA : HasDerivAt (fun z : ℂ => (((M : ℝ) + 1 / 2 : ℝ) : ℂ) ^ z)
      ((((M : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s
        * Complex.log (((M : ℝ) + 1 / 2 : ℝ) : ℂ)) s := by
    simpa using (hasDerivAt_id' (x := s)).const_cpow
      (c := (((M : ℝ) + 1 / 2 : ℝ) : ℂ)) (Or.inl (by exact_mod_cast hp.ne'))
  have hB : HasDerivAt (fun z : ℂ => (((M : ℝ) - 1 / 2 : ℝ) : ℂ) ^ z)
      ((((M : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s
        * Complex.log (((M : ℝ) - 1 / 2 : ℝ) : ℂ)) s := by
    simpa using (hasDerivAt_id' (x := s)).const_cpow
      (c := (((M : ℝ) - 1 / 2 : ℝ) : ℂ)) (Or.inl (by exact_mod_cast hm.ne'))
  have h := (hA.sub hB).div (hasDerivAt_id s) hs
  simp only [id_eq, Pi.sub_apply, mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hs] with z hz
  unfold centeredCoeffPhi
  rw [dslope_of_ne _ hz]
  simp only [slope, perronNum_zero, smul_eq_mul, vsub_eq_sub, sub_zero, sub_self]
  rw [perronNum_eq_cpow _ hp, perronNum_eq_cpow _ hm]
  simp only [Pi.sub_apply, Pi.div_apply, id_eq, div_eq_mul_inv, add_comm]
  ring

lemma centeredCoeffPhiDeriv_eq (M : ℕ) (hM : 2 ≤ M) {s : ℂ} (hs : s ≠ 0) :
    centeredCoeffPhiDeriv M s = centeredCoeffPhiDerivExplicit M s :=
  (hasDerivAt_centeredCoeffPhi M hM hs).deriv

lemma centeredCoeffPhi_eq_integral (M : ℕ) (hM : 2 ≤ M) {s : ℂ} (hs : s ≠ 0) :
    centeredCoeffPhi M s = ∫ u : ℝ in (-1 / 2)..(1 / 2),
      (((M : ℝ) + u : ℝ) : ℂ) ^ (s - 1) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hp : (0 : ℝ) < (M : ℝ) + 1 / 2 := by linarith
  have hm : (0 : ℝ) < (M : ℝ) - 1 / 2 := by linarith
  unfold centeredCoeffPhi
  rw [dslope_of_ne _ hs]
  simp only [slope, perronNum_zero, smul_eq_mul, vsub_eq_sub, sub_zero, sub_self]
  rw [perronNum_eq_cpow _ hp, perronNum_eq_cpow _ hm]
  simpa only [div_eq_mul_inv, mul_comm] using
    centeredPerronNum_div_eq_integral (M : ℝ) (by linarith) hs

lemma centeredCoeffPhi_one (M : ℕ) (hM : 2 ≤ M) :
    centeredCoeffPhi M 1 = 1 := by
  rw [centeredCoeffPhi_eq_integral M hM (by norm_num)]
  norm_num

lemma centeredCoeffPhi_two (M : ℕ) (hM : 2 ≤ M) :
    centeredCoeffPhi M 2 = (M : ℂ) := by
  rw [centeredCoeffPhi_eq_integral M hM (by norm_num)]
  have hMcont : Continuous (fun _ : ℝ => (M : ℂ)) := continuous_const
  have hid : Continuous (fun u : ℝ => (u : ℂ)) := Complex.continuous_ofReal
  have hsub : (2 : ℂ) - 1 = 1 := by norm_num
  simp only [hsub, Complex.cpow_one, Complex.ofReal_add, Complex.ofReal_natCast]
  rw [intervalIntegral.integral_add (hMcont.intervalIntegrable _ _)
    (hid.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_ofReal, integral_id]
  norm_num

lemma centeredCoeffPhiDeriv_eq_integral (M : ℕ) (hM : 2 ≤ M) {s : ℂ} (hs : s ≠ 0) :
    centeredCoeffPhiDeriv M s =
      ∫ u : ℝ in (-1 / 2)..(1 / 2),
        (((M : ℝ) + u : ℝ) : ℂ) ^ (s - 1) *
          Complex.log (((M : ℝ) + u : ℝ) : ℂ) := by
  let F : ℂ → ℝ → ℂ := fun z u => (((M : ℝ) + u : ℝ) : ℂ) ^ (z - 1)
  let F' : ℂ → ℝ → ℂ := fun z u =>
    (((M : ℝ) + u : ℝ) : ℂ) ^ (z - 1) * Complex.log (((M : ℝ) + u : ℝ) : ℂ)
  let A : ℝ := (M : ℝ) + 1 / 2
  let C : ℝ := A ^ (|s.re| + 2) * Real.log A
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hApos : 0 < A := by linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hpos : ∀ u ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), 0 < (M : ℝ) + u := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      norm_num [Set.uIcc] at hu
      exact Set.mem_Icc.mpr (by simpa [neg_div] using hu)
    linarith [hu'.1]
  have hcontF : ∀ z : ℂ, ContinuousOn (F z) (Set.uIcc (-1 / 2) (1 / 2)) := by
    intro z
    apply ContinuousOn.cpow_const (by fun_prop)
    intro u hu
    simpa [Complex.slitPlane] using hpos u hu
  have hcontF' : ∀ z : ℂ, ContinuousOn (F' z) (Set.uIcc (-1 / 2) (1 / 2)) := by
    intro z
    have hbase : ContinuousOn (fun u : ℝ => (M : ℝ) + u) (Set.uIcc (-1 / 2) (1 / 2)) := by
      fun_prop
    have hlog : ContinuousOn (fun u : ℝ => (Real.log ((M : ℝ) + u) : ℂ))
        (Set.uIcc (-1 / 2) (1 / 2)) :=
      Complex.continuous_ofReal.comp_continuousOn
        (hbase.log (fun u hu => ne_of_gt (hpos u hu)))
    have hlogc : ContinuousOn (fun u : ℝ => Complex.log (((M : ℝ) + u : ℝ) : ℂ))
        (Set.uIcc (-1 / 2) (1 / 2)) := by
      apply hlog.congr
      intro u hu
      exact (Complex.ofReal_log (hpos u hu).le).symm
    exact (hcontF z).mul hlogc
  have hderiv : ∀ (u : ℝ) (hu : u ∈ Set.uIoc (-1 / 2) (1 / 2)),
      ∀ z ∈ Metric.closedBall s 1, HasDerivAt (fun w => F w u) (F' z u) z := by
    intro u hu z hz
    have hu' : u ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2) := Set.uIoc_subset_uIcc hu
    have hne : (((M : ℝ) + u : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (hpos u hu'))
    have h := ((hasDerivAt_id' z).sub_const 1).const_cpow (c := (((M : ℝ) + u : ℝ) : ℂ))
      (Or.inl hne)
    simpa only [F, F', mul_one] using h
  have hbound : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
      ∀ z ∈ Metric.closedBall s 1, ‖F' z u‖ ≤ C := by
    intro u hu z hz
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      have hsub := Set.uIoc_subset_uIcc hu
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hsub
      exact hsub
    have hx : 0 < (M : ℝ) + u := by
      apply hpos u
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      exact hu'
    have hxA : (M : ℝ) + u ≤ A := by dsimp [A]; linarith [hu'.2]
    have hx1 : 1 ≤ (M : ℝ) + u := by linarith [hu'.1]
    have hzdist : ‖z - s‖ ≤ 1 := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have hzre : z.re ≤ s.re + 1 := by
      have hre := Complex.abs_re_le_norm (z - s)
      simp only [Complex.sub_re] at hre
      have hle : z.re - s.re ≤ |z.re - s.re| := le_abs_self _
      linarith
    have hzre_lower : s.re - 1 ≤ z.re := by
      have hre := Complex.abs_re_le_norm (z - s)
      simp only [Complex.sub_re] at hre
      have hle : -(z.re - s.re) ≤ |z.re - s.re| := neg_le_abs _
      linarith
    have heabs : |(z - 1).re| ≤ |s.re| + 2 := by
      rw [abs_le]
      simp only [Complex.sub_re, Complex.one_re]
      constructor
      · calc
          -(|s.re| + 2) = -|s.re| - 2 := by ring
          _ ≤ s.re - 2 := by linarith [neg_le_abs s.re]
          _ ≤ z.re - 1 := by linarith
      · calc
          z.re - 1 ≤ s.re := by linarith
          _ ≤ |s.re| := le_abs_self _
          _ ≤ |s.re| + 2 := by linarith
    have hpow : ((M : ℝ) + u) ^ (z - 1).re ≤ A ^ (|s.re| + 2) := by
      have hxpow : ((M : ℝ) + u) ^ (z - 1).re ≤ A ^ |(z - 1).re| := by
        by_cases he : 0 ≤ (z - 1).re
        · simpa only [abs_of_nonneg he] using Real.rpow_le_rpow hx.le hxA he
        · have hle : ((M : ℝ) + u) ^ (z - 1).re ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hx1 (le_of_not_ge he)
          exact hle.trans (Real.one_le_rpow hA (abs_nonneg _))
      exact hxpow.trans (Real.rpow_le_rpow_of_exponent_le hA heabs)
    have hlog : ‖Complex.log (((M : ℝ) + u : ℝ) : ℂ)‖ ≤ Real.log A := by
      rw [← Complex.ofReal_log hx.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hx1)]
      exact Real.log_le_log hx hxA
    dsimp [F', C]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    exact mul_le_mul hpow hlog (norm_nonneg _) (Real.rpow_nonneg hApos.le _)
  have hFmeas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc (-1 / 2) (1 / 2))) := by
    filter_upwards [] with z
    exact (hcontF z).mono Set.uIoc_subset_uIcc |>.aestronglyMeasurable measurableSet_uIoc
  have hFint : IntervalIntegrable (F s) volume (-1 / 2) (1 / 2) :=
    (hcontF s).intervalIntegrable
  have hF'meas : AEStronglyMeasurable (F' s) (volume.restrict (Set.uIoc (-1 / 2) (1 / 2))) :=
    (hcontF' s).mono Set.uIoc_subset_uIcc |>.aestronglyMeasurable measurableSet_uIoc
  have hCint : IntervalIntegrable (fun _ : ℝ => C) volume (-1 / 2) (1 / 2) :=
    continuous_const.intervalIntegrable _ _
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.closedBall s 1) (Metric.closedBall_mem_nhds s (by norm_num))
    hFmeas hFint hF'meas (Filter.Eventually.of_forall hbound) hCint
    (Filter.Eventually.of_forall fun u hu z hz => hderiv u hu z hz)
  have heq : (fun z : ℂ => ∫ u : ℝ in (-1 / 2)..(1 / 2), F z u) =ᶠ[𝓝 s]
      centeredCoeffPhi M := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact (centeredCoeffPhi_eq_integral M hM hz).symm
  exact (H.2.congr_of_eventuallyEq heq.symm).deriv

lemma abs_log_sub_log_le_of_lower {x y B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hB : 0 < B) (hBx : B ≤ x) (hBy : B ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / B := by
  rcases le_total x y with hxy | hyx
  · have hratio : 0 < y / x := div_pos hy hx
    have hlog := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div (ne_of_gt hy) (ne_of_gt hx)] at hlog
    have hdiv : y / x - 1 ≤ (y - x) / B := by
      rw [show y / x - 1 = (y - x) / x by field_simp]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hB hBx
    calc
      |Real.log x - Real.log y| = Real.log y - Real.log x := by
        simpa only [neg_sub] using
          abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx hxy))
      _ ≤ y / x - 1 := hlog
      _ ≤ (y - x) / B := hdiv
      _ = |x - y| / B := by rw [abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
  · have hratio : 0 < x / y := div_pos hx hy
    have hlog := Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)] at hlog
    have hdiv : x / y - 1 ≤ (x - y) / B := by
      rw [show x / y - 1 = (x - y) / y by field_simp]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hyx) hB hBy
    calc
      |Real.log x - Real.log y| = Real.log x - Real.log y :=
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx))
      _ ≤ x / y - 1 := hlog
      _ ≤ (x - y) / B := hdiv
      _ = |x - y| / B := by rw [abs_of_nonneg (sub_nonneg.mpr hyx)]

lemma centeredCoeffPhiDeriv_one_sub_log_norm_le (M : ℕ) (hM : 2 ≤ M) :
    ‖centeredCoeffPhiDeriv M 1 - (Real.log (M : ℝ) : ℂ)‖ ≤ 1 / (2 * ((M : ℝ) - 1 / 2)) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hB : 0 < (M : ℝ) - 1 / 2 := by linarith
  have hMpos : 0 < (M : ℝ) := by linarith
  rw [centeredCoeffPhiDeriv_eq_integral M hM (by norm_num)]
  simp only [sub_self, Complex.cpow_zero, one_mul]
  have hlogc : ContinuousOn (fun u : ℝ => Complex.log (((M : ℝ) + u : ℝ) : ℂ))
      (Set.uIcc (-1 / 2) (1 / 2)) := by
    have hbase : ContinuousOn (fun u : ℝ => (M : ℝ) + u) (Set.uIcc (-1 / 2) (1 / 2)) := by
      fun_prop
    have hpos : ∀ u ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), 0 < (M : ℝ) + u := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
      linarith [hu.1]
    have hlog := Complex.continuous_ofReal.comp_continuousOn
      (hbase.log (fun u hu => ne_of_gt (hpos u hu)))
    apply hlog.congr
    intro u hu
    exact (Complex.ofReal_log (hpos u hu).le).symm
  have hInt : (∫ u : ℝ in (-1 / 2)..(1 / 2), Complex.log (((M : ℝ) + u : ℝ) : ℂ)) -
      (Real.log (M : ℝ) : ℂ) =
      ∫ u : ℝ in (-1 / 2)..(1 / 2),
        (Complex.log (((M : ℝ) + u : ℝ) : ℂ) - (Real.log (M : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_sub hlogc.intervalIntegrable
      (continuous_const.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hInt]
  have hpoint : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
      ‖Complex.log (((M : ℝ) + u : ℝ) : ℂ) - (Real.log (M : ℝ) : ℂ)‖ ≤
        1 / (2 * ((M : ℝ) - 1 / 2)) := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      have hsub := Set.uIoc_subset_uIcc hu
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hsub
      exact hsub
    have hx : 0 < (M : ℝ) + u := by linarith [hu'.1]
    have hBx : (M : ℝ) - 1 / 2 ≤ (M : ℝ) + u := by linarith [hu'.1]
    have hBy : (M : ℝ) - 1 / 2 ≤ (M : ℝ) := by linarith
    have hlog := abs_log_sub_log_le_of_lower hx hMpos hB hBx hBy
    have habs : |(M : ℝ) + u - (M : ℝ)| ≤ 1 / 2 := by
      rw [add_sub_cancel_left, abs_le]
      constructor <;> linarith [hu'.1, hu'.2]
    have hle : |Real.log ((M : ℝ) + u) - Real.log (M : ℝ)| ≤
        1 / (2 * ((M : ℝ) - 1 / 2)) := by
      calc
        _ ≤ |(M : ℝ) + u - (M : ℝ)| / ((M : ℝ) - 1 / 2) := hlog
        _ ≤ (1 / 2) / ((M : ℝ) - 1 / 2) :=
          div_le_div_of_nonneg_right habs hB.le
        _ = 1 / (2 * ((M : ℝ) - 1 / 2)) := by field_simp
    rw [← Complex.ofReal_log hx.le,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hle
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  norm_num at h
  have h' : ‖∫ u : ℝ in (-1 / 2)..(1 / 2),
      Complex.log (((M : ℝ) + u : ℝ) : ℂ) - (Real.log (M : ℝ) : ℂ)‖ ≤
      ((M : ℝ) - 1 / 2)⁻¹ * (1 / 2) := by
    simpa [neg_div, Complex.ofReal_log hMpos.le] using h
  calc
    _ ≤ ((M : ℝ) - 1 / 2)⁻¹ * (1 / 2) := h'
    _ = 1 / (2 * ((M : ℝ) - 1 / 2)) := by field_simp

lemma centeredCoeffPhiDeriv_two_sub_norm_le (M : ℕ) (hM : 2 ≤ M) :
    ‖centeredCoeffPhiDeriv M 2 - (M : ℂ) * (Real.log (M : ℝ) : ℂ)‖ ≤
      1 + (1 / 2) * Real.log ((M : ℝ) + 1 / 2) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hB : 0 < (M : ℝ) - 1 / 2 := by linarith
  have hMpos : 0 < (M : ℝ) := by linarith
  rw [centeredCoeffPhiDeriv_eq_integral M hM (by norm_num)]
  simp only [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one]
  have hcont : ContinuousOn (fun u : ℝ =>
      (((M : ℝ) + u : ℝ) : ℂ) * Complex.log (((M : ℝ) + u : ℝ) : ℂ))
      (Set.uIcc (-1 / 2) (1 / 2)) := by
    have hbase : ContinuousOn (fun u : ℝ => (((M : ℝ) + u : ℝ) : ℂ))
        (Set.uIcc (-1 / 2) (1 / 2)) :=
      Complex.continuous_ofReal.comp_continuousOn (by fun_prop)
    have hlog : ContinuousOn (fun u : ℝ => Complex.log (((M : ℝ) + u : ℝ) : ℂ))
        (Set.uIcc (-1 / 2) (1 / 2)) := by
      have hpos : ∀ u ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), 0 < (M : ℝ) + u := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
        linarith [hu.1]
      have hreal := Complex.continuous_ofReal.comp_continuousOn
        ((by fun_prop : ContinuousOn (fun u : ℝ => (M : ℝ) + u)
          (Set.uIcc (-1 / 2) (1 / 2))).log (fun u hu => ne_of_gt (hpos u hu)))
      apply hreal.congr
      intro u hu
      exact (Complex.ofReal_log (hpos u hu).le).symm
    exact hbase.mul hlog
  have hInt : (∫ u : ℝ in (-1 / 2)..(1 / 2),
      (((M : ℝ) + u : ℝ) : ℂ) * Complex.log (((M : ℝ) + u : ℝ) : ℂ)) -
      (M : ℂ) * (Real.log (M : ℝ) : ℂ) =
      ∫ u : ℝ in (-1 / 2)..(1 / 2),
        ((((M : ℝ) + u : ℝ) : ℂ) * Complex.log (((M : ℝ) + u : ℝ) : ℂ) -
          (M : ℂ) * (Real.log (M : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable
      (continuous_const.intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [hInt]
  have hpoint : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
      ‖(((M : ℝ) + u : ℝ) : ℂ) * Complex.log (((M : ℝ) + u : ℝ) : ℂ) -
        (M : ℂ) * (Real.log (M : ℝ) : ℂ)‖ ≤
        1 + (1 / 2) * Real.log ((M : ℝ) + 1 / 2) := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      have hsub := Set.uIoc_subset_uIcc hu
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hsub
      exact hsub
    have hx : 0 < (M : ℝ) + u := by linarith [hu'.1]
    have hx1 : 1 ≤ (M : ℝ) + u := by linarith [hu'.1]
    have hBx : (M : ℝ) - 1 / 2 ≤ (M : ℝ) + u := by linarith [hu'.1]
    have hBy : (M : ℝ) - 1 / 2 ≤ (M : ℝ) := by linarith
    have hlog := abs_log_sub_log_le_of_lower hx hMpos hB hBx hBy
    have habs : |u| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hu'.1, hu'.2]
    have hMB : (M : ℝ) / ((M : ℝ) - 1 / 2) ≤ 2 := by
      apply (div_le_iff₀ hB).2
      linarith
    have hterm1 : |u| * |Real.log ((M : ℝ) + u)| ≤
        (1 / 2) * Real.log ((M : ℝ) + 1 / 2) := by
      have hlognonneg : 0 ≤ Real.log ((M : ℝ) + u) := Real.log_nonneg hx1
      rw [abs_of_nonneg hlognonneg]
      apply mul_le_mul habs _ (Real.log_nonneg hx1) (by norm_num)
      exact Real.log_le_log hx (by linarith [hu'.2])
    have hterm2 : (M : ℝ) * |Real.log ((M : ℝ) + u) - Real.log (M : ℝ)| ≤ 1 := by
      calc
        _ ≤ (M : ℝ) * (|(M : ℝ) + u - (M : ℝ)| / ((M : ℝ) - 1 / 2)) :=
          mul_le_mul_of_nonneg_left hlog hMpos.le
        _ = ((M : ℝ) / ((M : ℝ) - 1 / 2)) * |u| := by
          rw [add_sub_cancel_left]
          ring
        _ ≤ 2 * (1 / 2) := mul_le_mul hMB habs (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have heq : ((((M : ℝ) + u : ℝ) : ℂ) * Complex.log (((M : ℝ) + u : ℝ) : ℂ) -
        (M : ℂ) * (Real.log (M : ℝ) : ℂ)) =
        (((u * Real.log ((M : ℝ) + u) +
          (M : ℝ) * (Real.log ((M : ℝ) + u) - Real.log (M : ℝ)) : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log hx.le]
      push_cast
      ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    calc
      |u * Real.log ((M : ℝ) + u) +
          (M : ℝ) * (Real.log ((M : ℝ) + u) - Real.log (M : ℝ))|
          ≤ |u * Real.log ((M : ℝ) + u)| +
            |(M : ℝ) * (Real.log ((M : ℝ) + u) - Real.log (M : ℝ))| := abs_add_le _ _
      _ = |u| * |Real.log ((M : ℝ) + u)| +
          (M : ℝ) * |Real.log ((M : ℝ) + u) - Real.log (M : ℝ)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hMpos.le]
      _ ≤ _ := by linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  norm_num at h
  have h' : ‖∫ u : ℝ in (-1 / 2)..(1 / 2),
      (((M : ℝ) + u : ℝ) : ℂ) * Complex.log (((M : ℝ) + u : ℝ) : ℂ) -
        (M : ℂ) * (Real.log (M : ℝ) : ℂ)‖ ≤
      1 + (1 / 2) * Real.log ((M : ℝ) + 1 / 2) := by
    simpa [neg_div, Complex.ofReal_log hMpos.le] using h
  exact h'

lemma centeredCoeffPhi_norm_le_strip_nonzero (M : ℕ) (hM : 2 ≤ M) (s : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hs : s.re ≤ b) (hs0 : s ≠ 0) :
    ‖centeredCoeffPhi M s‖ ≤ ((M : ℝ) + 1 / 2) ^ b := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [centeredCoeffPhi_eq_integral M hM hs0]
  have hpoint : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
      ‖(((M : ℝ) + u : ℝ) : ℂ) ^ (s - 1)‖ ≤ ((M : ℝ) + 1 / 2) ^ b := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      have := Set.uIoc_subset_uIcc hu
      norm_num [Set.uIcc] at this
      exact Set.mem_Icc.mpr (by simpa [neg_div] using this)
    have hpos : 0 < (M : ℝ) + u := by linarith [hu'.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [Complex.sub_re, Complex.one_re]
    by_cases hre : s.re ≤ 1
    · have hpow : ((M : ℝ) + u) ^ (s.re - 1) ≤ 1 := by
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu'.1]) (by linarith)
      exact hpow.trans (Real.one_le_rpow (by linarith) (by linarith))
    · have hpow : ((M : ℝ) + u) ^ (s.re - 1) ≤
          ((M : ℝ) + 1 / 2) ^ b :=
        (Real.rpow_le_rpow
          (by linarith [hu'.1] : (0 : ℝ) ≤ (M : ℝ) + u)
          (by linarith [hu'.2] : (M : ℝ) + u ≤ (M : ℝ) + 1 / 2)
          (by linarith : (0 : ℝ) ≤ s.re - 1)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      exact hpow
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  norm_num at h
  simpa only [neg_div, Complex.ofReal_add, Complex.ofReal_natCast] using h

lemma centeredCoeffPhi_norm_le_high_im (M : ℕ) (hM : 2 ≤ M) {s : ℂ}
    (hs : s ≠ 0) {b : ℝ} (hb : 1 ≤ b) (hsb : s.re ≤ b) :
    ‖centeredCoeffPhi M s‖ ≤ 2 * ((M : ℝ) + 1 / 2) ^ b / ‖s‖ := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hApos : (0 : ℝ) < (M : ℝ) + 1 / 2 := by linarith
  have hBpos : (0 : ℝ) < (M : ℝ) - 1 / 2 := by linarith
  have hA1 : (1 : ℝ) ≤ (M : ℝ) + 1 / 2 := by linarith
  have hB1 : (1 : ℝ) ≤ (M : ℝ) - 1 / 2 := by linarith
  have hBA : (M : ℝ) - 1 / 2 ≤ (M : ℝ) + 1 / 2 := by linarith
  unfold centeredCoeffPhi
  rw [dslope_of_ne _ hs]
  simp only [slope, perronNum_zero, smul_eq_mul, vsub_eq_sub, sub_zero, sub_self]
  rw [perronNum_eq_cpow _ hApos, perronNum_eq_cpow _ hBpos]
  rw [show s⁻¹ * ((((M : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s -
      (((M : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s) =
      ((((M : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s -
        (((M : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s) / s by ring, norm_div]
  have hAnorm : ‖(((M : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s‖ =
      ((M : ℝ) + 1 / 2) ^ s.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos hApos s
  have hBnorm : ‖(((M : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s‖ =
      ((M : ℝ) - 1 / 2) ^ s.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos hBpos s
  calc
    ‖(((M : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s -
        (((M : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s‖ / ‖s‖ ≤
        (‖(((M : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s‖ +
          ‖(((M : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s‖) / ‖s‖ :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ (((M : ℝ) + 1 / 2) ^ b + ((M : ℝ) + 1 / 2) ^ b) / ‖s‖ := by
      rw [hAnorm, hBnorm]
      have hA : ((M : ℝ) + 1 / 2) ^ s.re ≤ ((M : ℝ) + 1 / 2) ^ b :=
        Real.rpow_le_rpow_of_exponent_le hA1 hsb
      have hB : ((M : ℝ) - 1 / 2) ^ s.re ≤ ((M : ℝ) + 1 / 2) ^ b :=
        (Real.rpow_le_rpow_of_exponent_le hB1 hsb).trans
          (Real.rpow_le_rpow hBpos.le hBA (by linarith))
      exact div_le_div_of_nonneg_right (add_le_add hA hB) (norm_nonneg _)
    _ = _ := by ring

lemma centeredCoeffPhi_norm_le_high_line (M : ℕ) (hM : 2 ≤ M) {x T : ℝ}
    (hT : 0 < T) {b : ℝ} (hb : 1 ≤ b) (hxb : x ≤ b) :
    ‖centeredCoeffPhi M ((x : ℂ) + T * Complex.I)‖ ≤
      2 * ((M : ℝ) + 1 / 2) ^ b / T := by
  have hs : (x : ℂ) + T * Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hnorm : T ≤ ‖(x : ℂ) + T * Complex.I‖ := by
    simpa [abs_of_pos hT] using
      Complex.abs_im_le_norm ((x : ℂ) + T * Complex.I)
  have h := centeredCoeffPhi_norm_le_high_im M hM hs hb (by simpa using hxb)
  exact h.trans (div_le_div_of_nonneg_left (by positivity) hT hnorm)

lemma centeredCoeffPhi_norm_le_high_line_abs (M : ℕ) (hM : 2 ≤ M) {x T : ℝ}
    (hT : T ≠ 0) {b : ℝ} (hb : 1 ≤ b) (hxb : x ≤ b) :
    ‖centeredCoeffPhi M ((x : ℂ) + T * Complex.I)‖ ≤
      2 * ((M : ℝ) + 1 / 2) ^ b / |T| := by
  have hs : (x : ℂ) + T * Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hT him
  have hnorm : |T| ≤ ‖(x : ℂ) + T * Complex.I‖ := by
    simpa [abs_of_nonneg (abs_nonneg T)] using
      Complex.abs_im_le_norm ((x : ℂ) + T * Complex.I)
  have h := centeredCoeffPhi_norm_le_high_im M hM hs hb (by simpa using hxb)
  exact h.trans (div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hT) hnorm)

lemma centeredCoeffPhi_horizSeg_norm_le_high_line (M : ℕ) (hM : 2 ≤ M)
    {x y T : ℝ} (hT : 0 < T) {b : ℝ} (hb : 1 ≤ b) (hxy : x ≤ y) (hyb : y ≤ b) :
    ‖horizSeg (centeredCoeffPhi M) T x y‖ ≤
      2 * ((M : ℝ) + 1 / 2) ^ b * (y - x) / T := by
  unfold horizSeg
  calc
    ‖∫ t : ℝ in x..y, centeredCoeffPhi M ((t : ℂ) + T * Complex.I)‖ ≤
        (2 * ((M : ℝ) + 1 / 2) ^ b / T) * |y - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht =>
        centeredCoeffPhi_norm_le_high_line M hM hT hb (by
          rw [Set.uIoc_of_le hxy] at ht
          exact ht.2.trans hyb))
    _ = _ := by
      rw [abs_of_nonneg (by linarith : 0 ≤ y - x)]
      ring

lemma centeredCoeffPhi_norm_le_strip (M : ℕ) (hM : 2 ≤ M) (s : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hs : s.re ≤ b) :
    ‖centeredCoeffPhi M s‖ ≤ ((M : ℝ) + 1 / 2) ^ b := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hbase : (1 : ℝ) ≤ (M : ℝ) + 1 / 2 := by linarith
  by_cases hs0 : s = 0
  · subst s
    have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n : ℕ => (((1 / (n + 1) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp hreal).mul_const Complex.I
    have hne : ∀ n : ℕ, ((((1 / (n + 1) : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
      intro n h
      have him := congrArg Complex.im h
      have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have him' : 1 / ((n : ℝ) + 1) = 0 := by
        simpa only [Complex.mul_im, Complex.I_im, mul_one, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] using him
      exact (ne_of_gt hpos) him'
    exact le_of_tendsto_of_tendsto
      (((continuous_centeredCoeffPhi M).norm.tendsto 0).comp hlim) tendsto_const_nhds
      (Filter.Eventually.of_forall (fun n =>
        centeredCoeffPhi_norm_le_strip_nonzero M hM _ b hb (by simp; linarith) (hne n)))
  · exact centeredCoeffPhi_norm_le_strip_nonzero M hM s b hb hs hs0

lemma centeredCoeffPhi_norm_le_strip_nonzero_sharp (M : ℕ) (hM : 2 ≤ M) (s : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hs : s.re ≤ b) (hs0 : s ≠ 0) :
    ‖centeredCoeffPhi M s‖ ≤ ((M : ℝ) + 1 / 2) ^ (b - 1) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  rw [centeredCoeffPhi_eq_integral M hM hs0]
  have hpoint : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
      ‖(((M : ℝ) + u : ℝ) : ℂ) ^ (s - 1)‖ ≤ ((M : ℝ) + 1 / 2) ^ (b - 1) := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      have := Set.uIoc_subset_uIcc hu
      norm_num [Set.uIcc] at this
      exact Set.mem_Icc.mpr (by simpa [neg_div] using this)
    have hpos : 0 < (M : ℝ) + u := by linarith [hu'.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [Complex.sub_re, Complex.one_re]
    by_cases hre : s.re ≤ 1
    · have hpow : ((M : ℝ) + u) ^ (s.re - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu'.1]) (by linarith)
      exact hpow.trans (Real.one_le_rpow (by linarith) (by linarith))
    · exact (Real.rpow_le_rpow
        (by linarith [hu'.1] : (0 : ℝ) ≤ (M : ℝ) + u)
        (by linarith [hu'.2] : (M : ℝ) + u ≤ (M : ℝ) + 1 / 2)
        (by linarith : (0 : ℝ) ≤ s.re - 1)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  norm_num at h
  simpa only [neg_div, Complex.ofReal_add, Complex.ofReal_natCast] using h

lemma centeredCoeffPhi_norm_le_strip_sharp (M : ℕ) (hM : 2 ≤ M) (s : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hs : s.re ≤ b) :
    ‖centeredCoeffPhi M s‖ ≤ ((M : ℝ) + 1 / 2) ^ (b - 1) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  by_cases hs0 : s = 0
  · subst s
    have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n : ℕ => (((1 / (n + 1) : ℝ) : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp hreal).mul_const Complex.I
    have hne : ∀ n : ℕ, ((((1 / (n + 1) : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
      intro n h
      have him := congrArg Complex.im h
      have hpos : 0 < 1 / (n + 1 : ℝ) := by positivity
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have him' : 1 / ((n : ℝ) + 1) = 0 := by
        simpa only [Complex.mul_im, Complex.I_im, mul_one, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] using him
      exact (ne_of_gt hpos) him'
    exact le_of_tendsto_of_tendsto
      (((continuous_centeredCoeffPhi M).norm.tendsto 0).comp hlim) tendsto_const_nhds
      (Filter.Eventually.of_forall (fun n =>
        centeredCoeffPhi_norm_le_strip_nonzero_sharp M hM _ b hb (by simp; linarith) (hne n)))
  · exact centeredCoeffPhi_norm_le_strip_nonzero_sharp M hM s b hb hs hs0

lemma centeredCoeffPhi_norm_le_left (M : ℕ) (hM : 2 ≤ M) (s : ℂ) (hs : s.re < 0) :
    ‖centeredCoeffPhi M s‖ ≤ (3 / 2 : ℝ) ^ (s.re - 1) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hs0 : s ≠ 0 := by intro h; subst s; simp at hs
  rw [centeredCoeffPhi_eq_integral M hM hs0]
  have hpoint : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
      ‖(((M : ℝ) + u : ℝ) : ℂ) ^ (s - 1)‖ ≤ (3 / 2 : ℝ) ^ (s.re - 1) := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      have := Set.uIoc_subset_uIcc hu
      norm_num [Set.uIcc] at this
      exact Set.mem_Icc.mpr (by simpa [neg_div] using this)
    have hpos : 0 < (M : ℝ) + u := by linarith [hu'.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [Complex.sub_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by linarith [hu'.1] : (3 / 2 : ℝ) ≤ (M : ℝ) + u) (by linarith)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  norm_num at h
  simpa only [neg_div, Complex.ofReal_add, Complex.ofReal_natCast] using h

lemma centeredCoeffPhi_norm_mul_le_strip (M : ℕ) (hM : 2 ≤ M) (c : ℂ)
    (s : ℂ) (b : ℝ) (hb : 1 ≤ b) (hs : s.re ≤ b) :
    ‖c * centeredCoeffPhi M s‖ ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ b := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (centeredCoeffPhi_norm_le_strip M hM s b hb hs) (norm_nonneg c)

lemma centeredCoeffPhi_norm_mul_le_left (M : ℕ) (hM : 2 ≤ M) (c : ℂ)
    (s : ℂ) (hs : s.re < 0) :
    ‖c * centeredCoeffPhi M s‖ ≤ ‖c‖ * (3 / 2 : ℝ) ^ (s.re - 1) := by
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (centeredCoeffPhi_norm_le_left M hM s hs) (norm_nonneg c)

lemma centeredCoeffPhi_horizSeg_pole_norm_le (M : ℕ) (c w : ℂ) (k : ℕ)
    (h a b : ℝ) (hb : 1 ≤ b) (hM : 2 ≤ M) (hk : 1 ≤ k)
    (hT : w.im ≠ h) (hab : a ≤ b) :
    ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k) h a b‖
      ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ b * (b - a) / |h - w.im| ^ k := by
  let C : ℝ := ‖c‖ * ((M : ℝ) + 1 / 2) ^ b
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : ∀ x ∈ uIcc a b,
      ‖c * centeredCoeffPhi M ((x : ℂ) + h * I)‖ ≤ C := by
    intro x hx
    have hxb : x ≤ b := by rw [Set.uIcc_of_le hab] at hx; exact hx.2
    exact centeredCoeffPhi_norm_mul_le_strip M hM c ((x : ℂ) + h * I) b hb
      (by simpa using hxb)
  have hpoint : ∀ x ∈ uIcc a b,
      ‖c * centeredCoeffPhi M ((x : ℂ) + h * I) /
        ((x : ℂ) + h * I - w) ^ k‖ ≤ C / |h - w.im| ^ k := by
    intro x hx
    have hden : 0 < |h - w.im| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hT))
    have him : ((x : ℂ) + h * I - w).im = h - w.im := by simp
    have habs : |h - w.im| ^ k ≤ ‖(x : ℂ) + h * I - w‖ ^ k := by
      apply pow_le_pow_left₀ (abs_nonneg _) _ k
      have := Complex.abs_im_le_norm ((x : ℂ) + h * I - w)
      simpa [him] using this
    calc
      ‖c * centeredCoeffPhi M ((x : ℂ) + h * I) /
          ((x : ℂ) + h * I - w) ^ k‖
          = ‖c * centeredCoeffPhi M ((x : ℂ) + h * I)‖ /
            ‖(x : ℂ) + h * I - w‖ ^ k := by rw [norm_div, norm_pow]
      _ ≤ C / ‖(x : ℂ) + h * I - w‖ ^ k :=
        div_le_div_of_nonneg_right (hg x hx) (pow_nonneg (norm_nonneg _) k)
      _ ≤ C / |h - w.im| ^ k := div_le_div_of_nonneg_left hC (pow_pos hden k) habs
  simp only [horizSeg]
  calc
    ‖∫ x : ℝ in a..b, c * centeredCoeffPhi M ((x : ℂ) + h * I) /
        ((x : ℂ) + h * I - w) ^ k‖
        ≤ ∫ x : ℝ in a..b, C / |h - w.im| ^ k :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Eventually.of_forall (fun x hx =>
          hpoint x (by rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self hx)))
        (continuous_const.intervalIntegrable a b)
    _ = C * (b - a) / |h - w.im| ^ k := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ = _ := by rfl

lemma centeredCoeffPhi_horizSeg_pole_norm_le_sharp (M : ℕ) (c w : ℂ) (k : ℕ)
    (h a b : ℝ) (hb : 1 ≤ b) (hM : 2 ≤ M) (hk : 1 ≤ k)
    (hT : w.im ≠ h) (hab : a ≤ b) :
    ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k) h a b‖
      ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b - a) / |h - w.im| ^ k := by
  let C : ℝ := ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : ∀ x ∈ uIcc a b,
      ‖c * centeredCoeffPhi M ((x : ℂ) + h * I)‖ ≤ C := by
    intro x hx
    have hxb : x ≤ b := by rw [Set.uIcc_of_le hab] at hx; exact hx.2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (centeredCoeffPhi_norm_le_strip_sharp M hM ((x : ℂ) + h * I) b hb
        (by simpa using hxb)) (norm_nonneg c)
  have hpoint : ∀ x ∈ uIcc a b,
      ‖c * centeredCoeffPhi M ((x : ℂ) + h * I) /
        ((x : ℂ) + h * I - w) ^ k‖ ≤ C / |h - w.im| ^ k := by
    intro x hx
    have hden : 0 < |h - w.im| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hT))
    have him : ((x : ℂ) + h * I - w).im = h - w.im := by simp
    have habs : |h - w.im| ^ k ≤ ‖(x : ℂ) + h * I - w‖ ^ k := by
      apply pow_le_pow_left₀ (abs_nonneg _) _ k
      have := Complex.abs_im_le_norm ((x : ℂ) + h * I - w)
      simpa [him] using this
    calc
      ‖c * centeredCoeffPhi M ((x : ℂ) + h * I) /
          ((x : ℂ) + h * I - w) ^ k‖
          = ‖c * centeredCoeffPhi M ((x : ℂ) + h * I)‖ /
            ‖(x : ℂ) + h * I - w‖ ^ k := by rw [norm_div, norm_pow]
      _ ≤ C / ‖(x : ℂ) + h * I - w‖ ^ k :=
        div_le_div_of_nonneg_right (hg x hx) (pow_nonneg (norm_nonneg _) k)
      _ ≤ C / |h - w.im| ^ k := div_le_div_of_nonneg_left hC (pow_pos hden k) habs
  simp only [horizSeg]
  calc
    ‖∫ x : ℝ in a..b, c * centeredCoeffPhi M ((x : ℂ) + h * I) /
        ((x : ℂ) + h * I - w) ^ k‖
        ≤ ∫ x : ℝ in a..b, C / |h - w.im| ^ k :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Eventually.of_forall (fun x hx =>
          hpoint x (by rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self hx)))
        (continuous_const.intervalIntegrable a b)
    _ = C * (b - a) / |h - w.im| ^ k := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ = _ := by rfl

lemma centeredCoeffPhi_horizSeg_pole_sqrt_left_norm_tendsto_zero (M : ℕ) (c w : ℂ)
    (k : ℕ) (b : ℝ) (hb : 1 ≤ b) (hM : 2 ≤ M) (hk : 1 ≤ k) (hk2 : k ≤ 2) :
    Tendsto (fun T : ℝ =>
      ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k)
        T (-Real.sqrt T) b‖ +
      ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k)
        (-T) (-Real.sqrt T) b‖) atTop (nhds 0) := by
  let C : ℝ := ‖c‖ * ((M : ℝ) + 1 / 2) ^ b
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlim : Tendsto (fun T : ℝ =>
      8 * C * (b + Real.sqrt T) / T ^ k) atTop (nhds 0) := by
    have hk0 : k ≠ 0 := by omega
    have hs : Tendsto (fun T : ℝ => 1 / Real.sqrt T) atTop (nhds 0) := by
      refine Real.tendsto_sqrt_atTop.inv_tendsto_atTop.congr' ?_
      filter_upwards [] with T
      change (Real.sqrt T)⁻¹ = 1 / Real.sqrt T
      exact (one_div _).symm
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have h1 : Tendsto (fun T : ℝ => b / T) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hh : Tendsto (fun T : ℝ => 8 * C * (b / T + 1 / Real.sqrt T))
          atTop (nhds 0) := by simpa using (h1.add hs).const_mul (8 * C)
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hsq : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
      have hTsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
      field_simp [hT.ne', hsq]
      nlinarith [hTsq]
    · have h1 : Tendsto (fun T : ℝ => b / T ^ 2) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num))
      have hi : Tendsto (fun T : ℝ => 1 / T) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun T : ℝ => (1 / Real.sqrt T) * (1 / T)) atTop (nhds 0) := by
        simpa using hs.mul hi
      have hh : Tendsto (fun T : ℝ => 8 * C * (b / T ^ 2 + (1 / Real.sqrt T) * (1 / T)))
          atTop (nhds 0) := by simpa using (h1.add h2).const_mul (8 * C)
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hsq : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
      have hTsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
      field_simp [hT.ne', hsq]
      nlinarith [hTsq]
  apply squeeze_zero' (Eventually.of_forall (fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ hlim
  filter_upwards [eventually_ge_atTop (max 4 (2 * |w.im|))] with T hT
  have hTpos : 0 < T := by linarith [le_max_left (4 : ℝ) (2 * |w.im|)]
  have hTim : 2 * |w.im| ≤ T := (le_max_right _ _).trans hT
  have hab : -Real.sqrt T ≤ b := by linarith [Real.sqrt_nonneg T]
  have htop : w.im ≠ T := by
    intro heq
    rw [heq] at hTim
    linarith [le_abs_self T]
  have hbottom : w.im ≠ -T := by
    intro heq
    rw [heq, abs_neg] at hTim
    linarith [le_abs_self T]
  have ht := centeredCoeffPhi_horizSeg_pole_norm_le M c w k T (-Real.sqrt T) b hb hM hk htop hab
  have hbt := centeredCoeffPhi_horizSeg_pole_norm_le M c w k (-T) (-Real.sqrt T) b hb hM hk hbottom hab
  have ht' : ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k)
      T (-Real.sqrt T) b‖ ≤ C * (b - -Real.sqrt T) / |T - w.im| ^ k := by
    simpa only [C] using ht
  have hbt' : ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k)
      (-T) (-Real.sqrt T) b‖ ≤ C * (b - -Real.sqrt T) / |-T - w.im| ^ k := by
    simpa only [C] using hbt
  have htd : T / 2 ≤ |T - w.im| := by
    have h1 : T - |w.im| ≤ T - w.im := by linarith [le_abs_self w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hbd : T / 2 ≤ |-T - w.im| := by
    rw [show -T - w.im = -(T + w.im) by ring, abs_neg]
    have h1 : T - |w.im| ≤ T + w.im := by linarith [neg_abs_le w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hterm : C * (b - -Real.sqrt T) / (T / 2) ^ k ≤
      4 * C * (b + Real.sqrt T) / T ^ k := by
    calc
      C * (b - -Real.sqrt T) / (T / 2) ^ k
          ≤ C * (b + Real.sqrt T) / (T / 2) ^ k := by
            apply div_le_div_of_nonneg_right _ (pow_nonneg (by positivity) k)
            nlinarith [mul_nonneg hC (Real.sqrt_nonneg T)]
      _ = (2 ^ k) * (C * (b + Real.sqrt T) / T ^ k) := by
        rw [div_pow]
        field_simp [hTpos.ne', pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ 4 * C * (b + Real.sqrt T) / T ^ k := by
        have hp : (2 : ℝ) ^ k ≤ 4 := by
          rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> norm_num
        simpa only [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_right hp
          (by positivity : 0 ≤ C * (b + Real.sqrt T) / T ^ k)
  calc
    _ ≤ C * (b - -Real.sqrt T) / (T / 2) ^ k +
        C * (b - -Real.sqrt T) / (T / 2) ^ k := by
          apply add_le_add
          · exact ht'.trans (div_le_div_of_nonneg_left
              (mul_nonneg hC (by simp only [sub_neg_eq_add]; linarith [Real.sqrt_nonneg T]))
              (pow_pos (by linarith) k)
              (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ T / 2) htd k))
          · exact hbt'.trans (div_le_div_of_nonneg_left
              (mul_nonneg hC (by simp only [sub_neg_eq_add]; linarith [Real.sqrt_nonneg T]))
              (pow_pos (by linarith) k)
              (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ T / 2) hbd k))
    _ ≤ 4 * C * (b + Real.sqrt T) / T ^ k + 4 * C * (b + Real.sqrt T) / T ^ k :=
      add_le_add hterm hterm
    _ = _ := by ring

lemma centeredCoeffPhi_horizSeg_pole_sqrt_left_top_norm_tendsto_zero (M : ℕ) (c w : ℂ)
    (k : ℕ) (b : ℝ) (hb : 1 ≤ b) (hM : 2 ≤ M) (hk : 1 ≤ k) (hk2 : k ≤ 2) :
    Tendsto (fun T : ℝ =>
      ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k)
        T (-Real.sqrt T) b‖) atTop (nhds 0) := by
  apply squeeze_zero (fun T => norm_nonneg _) _
    (centeredCoeffPhi_horizSeg_pole_sqrt_left_norm_tendsto_zero M c w k b hb hM hk hk2)
  intro T
  have hnonneg := norm_nonneg (horizSeg
    (fun s => c * centeredCoeffPhi M s / (s - w) ^ k) (-T) (-Real.sqrt T) b)
  linarith

lemma centeredCoeffPhi_horizSeg_pole_sqrt_left_bottom_norm_tendsto_zero (M : ℕ) (c w : ℂ)
    (k : ℕ) (b : ℝ) (hb : 1 ≤ b) (hM : 2 ≤ M) (hk : 1 ≤ k) (hk2 : k ≤ 2) :
    Tendsto (fun T : ℝ =>
      ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k)
        (-T) (-Real.sqrt T) b‖) atTop (nhds 0) := by
  apply squeeze_zero (fun T => norm_nonneg _) _
    (centeredCoeffPhi_horizSeg_pole_sqrt_left_norm_tendsto_zero M c w k b hb hM hk hk2)
  intro T
  have hnonneg := norm_nonneg (horizSeg
    (fun s => c * centeredCoeffPhi M s / (s - w) ^ k) T (-Real.sqrt T) b)
  linarith

lemma centeredCoeffPhi_horizSeg_pole_sqrt_left_top_tendsto_zero (M : ℕ) (c w : ℂ)
    (k : ℕ) (b : ℝ) (hb : 1 ≤ b) (hM : 2 ≤ M) (hk : 1 ≤ k) (hk2 : k ≤ 2) :
    Tendsto (fun T : ℝ =>
      horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k)
        T (-Real.sqrt T) b) atTop (nhds 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_zero_right] using
    centeredCoeffPhi_horizSeg_pole_sqrt_left_top_norm_tendsto_zero M c w k b hb hM hk hk2

lemma centeredCoeffPhi_horizSeg_pole_sqrt_left_bottom_tendsto_zero (M : ℕ) (c w : ℂ)
    (k : ℕ) (b : ℝ) (hb : 1 ≤ b) (hM : 2 ≤ M) (hk : 1 ≤ k) (hk2 : k ≤ 2) :
    Tendsto (fun T : ℝ =>
      horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k)
        (-T) (-Real.sqrt T) b) atTop (nhds 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_zero_right] using
    centeredCoeffPhi_horizSeg_pole_sqrt_left_bottom_norm_tendsto_zero M c w k b hb hM hk hk2

lemma centeredCoeffPhi_vertSeg_pole_left_norm_le_log (M : ℕ) (hM : 2 ≤ M)
    (c w : ℂ) (a T : ℝ) (hT : 0 ≤ T) (ha : a < 0) (hw : 0 ≤ w.re) (haw : a < w.re) :
    ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w)) a T‖
      ≤ 2 * (‖c‖ * (3 / 2 : ℝ) ^ (a - 1)) *
        (Real.log (1 + 2 * (T + |w.im|) / |w.re - a|)) := by
  let C : ℝ := ‖c‖ * (3 / 2 : ℝ) ^ (a - 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : ∀ t ∈ uIcc (-T) T,
      ‖c * centeredCoeffPhi M ((a : ℂ) + t * I)‖ ≤ C := by
    intro t ht
    have hh := centeredCoeffPhi_norm_mul_le_left M hM c ((a : ℂ) + t * I) (by simpa using ha)
    simpa only [C, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] using hh
  convert vertSeg_div_sub_norm_le_log (fun s => c * centeredCoeffPhi M s) w C a T
    (ne_of_lt haw) hT hC hg using 1 <;> dsimp [C] <;> ring

lemma centeredCoeffPhi_vertSeg_pole_sq_left_norm_le (M : ℕ) (hM : 2 ≤ M)
    (c w : ℂ) (a T : ℝ) (hT : 0 ≤ T) (ha : a < 0) (hw : 0 ≤ w.re) (haw : a < w.re) :
    ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) a T‖
      ≤ (‖c‖ * (3 / 2 : ℝ) ^ (a - 1)) * (Real.pi / |w.re - a|) := by
  let C : ℝ := ‖c‖ * (3 / 2 : ℝ) ^ (a - 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : ∀ t ∈ uIcc (-T) T,
      ‖c * centeredCoeffPhi M ((a : ℂ) + t * I)‖ ≤ C := by
    intro t ht
    have hh := centeredCoeffPhi_norm_mul_le_left M hM c ((a : ℂ) + t * I) (by simpa using ha)
    simpa only [C, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero] using hh
  exact vertSeg_div_sub_sq_norm_le (fun s => c * centeredCoeffPhi M s) w C a T
    (ne_of_lt haw) hT hC hg

lemma centeredCoeffPhi_vertSeg_pole_sqrt_left_norm_tendsto_zero (M : ℕ) (c w : ℂ)
    (k : ℕ) (hM : 2 ≤ M) (hk : k = 1 ∨ k = 2) (hw : 0 ≤ w.re) :
    Tendsto (fun T : ℝ =>
      ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k) (-Real.sqrt T) T‖)
      atTop (nhds 0) := by
  let A : ℝ := ‖c‖ * (2 / 3 : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hbase : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-Real.log (3 / 2 : ℝ) * x))
      atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log (3 / 2 : ℝ)) hlog
  rcases hk with rfl | rfl
  · have hlim : Tendsto (fun T : ℝ =>
        (2 * A * (1 + 4 * (1 + |w.im|))) *
          (Real.sqrt T ^ (1 : ℝ) * Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T)))
        atTop (nhds 0) := by
      simpa only [Function.comp_apply, Real.rpow_one, mul_zero] using
        (hbase.comp Real.tendsto_sqrt_atTop).const_mul (2 * A * (1 + 4 * (1 + |w.im|)))
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT1 : 1 ≤ T := hT
    have hTpos : 0 < T := by linarith
    have hspos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
    have hs1 : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT1
    have ha : -Real.sqrt T < 0 := by linarith
    have haw : -Real.sqrt T < w.re := by linarith
    have hb := centeredCoeffPhi_vertSeg_pole_left_norm_le_log M hM c w (-Real.sqrt T) T
      hTpos.le ha hw haw
    have hden : Real.sqrt T ≤ |w.re - (-Real.sqrt T)| := by
      rw [abs_of_pos (by linarith : 0 < w.re - (-Real.sqrt T))]
      linarith
    have hdenpos : 0 < |w.re - (-Real.sqrt T)| := lt_of_lt_of_le hspos hden
    have hratio : (T + |w.im|) / |w.re - (-Real.sqrt T)| ≤ (1 + |w.im|) * Real.sqrt T := by
      have him : |w.im| ≤ |w.im| * Real.sqrt T := by
        nlinarith [mul_nonneg (abs_nonneg w.im) (sub_nonneg.mpr hs1)]
      have hupper : T + |w.im| ≤ (1 + |w.im|) * (Real.sqrt T * Real.sqrt T) := by
        nlinarith [Real.sq_sqrt hTpos.le]
      calc
        (T + |w.im|) / |w.re - (-Real.sqrt T)|
            ≤ ((1 + |w.im|) * (Real.sqrt T * Real.sqrt T)) / Real.sqrt T := by
              apply div_le_div₀ (by positivity) hupper hspos hden
        _ = (1 + |w.im|) * Real.sqrt T := by
          field_simp [hspos.ne']
    have hq : 0 ≤ (T + |w.im|) / |w.re - (-Real.sqrt T)| :=
      div_nonneg (add_nonneg hTpos.le (abs_nonneg _)) (abs_nonneg _)
    have hlogle : Real.log (1 + 2 * ((T + |w.im|) / |w.re - (-Real.sqrt T)|))
        ≤ 1 + 4 * (1 + |w.im|) * Real.sqrt T := by
      have hnonneg : 0 ≤ 1 + 2 * ((T + |w.im|) / |w.re - (-Real.sqrt T)|) :=
        add_nonneg zero_le_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq)
      have hpos : 0 < 1 + 2 * ((T + |w.im|) / |w.re - (-Real.sqrt T)|) :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq)
      calc
        _ ≤ 1 + 2 * ((T + |w.im|) / |w.re - (-Real.sqrt T)|) - 1 :=
          Real.log_le_sub_one_of_pos hpos
        _ ≤ 1 + 2 * ((T + |w.im|) / |w.re - (-Real.sqrt T)|) := by linarith
        _ ≤ _ := by linarith
    have hb' : ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w)) (-Real.sqrt T) T‖
        ≤ 2 * (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) *
          Real.log (1 + 2 * ((T + |w.im|) / |w.re - (-Real.sqrt T)|)) := by
      simpa only [mul_div_assoc] using hb
    simp only [pow_one] at hb' ⊢
    apply hb'.trans
    have hr' : (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) =
        (2 / 3 : ℝ) * Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T) := by
      rw [show -Real.sqrt T - 1 = -1 + -Real.sqrt T by ring,
        Real.rpow_add (by norm_num) (-1) (-Real.sqrt T), Real.rpow_neg_one,
        Real.rpow_def_of_pos (by norm_num)]
      have hinv : (3 / 2 : ℝ)⁻¹ = 2 / 3 := by norm_num
      have harg : Real.log (3 / 2 : ℝ) * (-Real.sqrt T) =
          -Real.log (3 / 2 : ℝ) * Real.sqrt T := by
        simp only [mul_neg, neg_mul]
      rw [hinv, harg]
    have hcoeff : ‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) ≤
        A * Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T) := by
      rw [hr']
      dsimp [A]
      ring_nf
      rfl
    calc
      2 * (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) *
          Real.log (1 + 2 * ((T + |w.im|) / |w.re - (-Real.sqrt T)|))
          ≤ 2 * (A * Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T)) *
            (1 + 4 * (1 + |w.im|) * Real.sqrt T) := by
              calc
                _ = (2 * (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1))) *
                    Real.log (1 + 2 * ((T + |w.im|) / |w.re - (-Real.sqrt T)|)) := by ring
                _ ≤ (2 * (A * Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T))) *
                    Real.log (1 + 2 * ((T + |w.im|) / |w.re - (-Real.sqrt T)|)) :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hcoeff (by norm_num : (0 : ℝ) ≤ 2))
                        (Real.log_nonneg (by
                          linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq]))
                _ ≤ _ := mul_le_mul_of_nonneg_left hlogle (by positivity)
      _ ≤ (2 * A * (1 + 4 * (1 + |w.im|))) *
          (Real.sqrt T ^ (1 : ℝ) * Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T)) := by
            rw [Real.rpow_one]
            have hnonneg : 0 ≤ Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T) :=
              (Real.exp_pos _).le
            have h1 : 1 + 4 * (1 + |w.im|) * Real.sqrt T ≤
                (1 + 4 * (1 + |w.im|)) * Real.sqrt T := by nlinarith
            calc
              _ ≤ 2 * (A * Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T)) *
                  ((1 + 4 * (1 + |w.im|)) * Real.sqrt T) := by gcongr
              _ = _ := by ring
  · have hlim : Tendsto (fun T : ℝ =>
        (A * Real.pi) * ((1 / Real.sqrt T) *
          Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T))) atTop (nhds 0) := by
      have he : Tendsto (fun T : ℝ => Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T))
          atTop (nhds 0) := Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hlog)).mpr Real.tendsto_sqrt_atTop)
      have hi : Tendsto (fun T : ℝ => 1 / Real.sqrt T) atTop (nhds 0) := by
        refine Real.tendsto_sqrt_atTop.inv_tendsto_atTop.congr' ?_
        filter_upwards [] with T
        change (Real.sqrt T)⁻¹ = 1 / Real.sqrt T
        exact (one_div _).symm
      simpa using (hi.mul he).const_mul (A * Real.pi)
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTpos : 0 < T := by linarith
    have hspos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
    have ha : -Real.sqrt T < 0 := by linarith
    have haw : -Real.sqrt T < w.re := by linarith
    have hb := centeredCoeffPhi_vertSeg_pole_sq_left_norm_le M hM c w (-Real.sqrt T) T
      hTpos.le ha hw haw
    have hden : Real.sqrt T ≤ |w.re - (-Real.sqrt T)| := by
      rw [abs_of_pos (by linarith : 0 < w.re - (-Real.sqrt T))]
      linarith
    have hdenpos : 0 < |w.re - (-Real.sqrt T)| := lt_of_lt_of_le hspos hden
    apply hb.trans
    have hr' : (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) =
        (2 / 3 : ℝ) * Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T) := by
      rw [show -Real.sqrt T - 1 = -1 + -Real.sqrt T by ring,
        Real.rpow_add (by norm_num) (-1) (-Real.sqrt T), Real.rpow_neg_one,
        Real.rpow_def_of_pos (by norm_num)]
      have hinv : (3 / 2 : ℝ)⁻¹ = 2 / 3 := by norm_num
      have harg : Real.log (3 / 2 : ℝ) * (-Real.sqrt T) =
          -Real.log (3 / 2 : ℝ) * Real.sqrt T := by
        simp only [mul_neg, neg_mul]
      rw [hinv, harg]
    have hcoeff : ‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) ≤
        A * Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T) := by
      rw [hr']
      dsimp [A]
      ring_nf
      rfl
    calc
      (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) *
          (Real.pi / |w.re - (-Real.sqrt T)|)
          ≤ (A * Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T)) *
            (Real.pi / Real.sqrt T) :=
              mul_le_mul hcoeff (div_le_div_of_nonneg_left (by positivity) hspos hden)
                (by positivity) (by positivity)
      _ = (A * Real.pi) * ((1 / Real.sqrt T) *
          Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T)) := by ring

lemma centeredCoeffPhi_vertSeg_pole_sqrt_left_tendsto_zero (M : ℕ) (c w : ℂ)
    (k : ℕ) (hM : 2 ≤ M) (hk : k = 1 ∨ k = 2) (hw : 0 ≤ w.re) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k) (-Real.sqrt T) T)
      atTop (nhds 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_zero_right] using
    centeredCoeffPhi_vertSeg_pole_sqrt_left_norm_tendsto_zero M c w k hM hk hw

lemma continuous_centered_coeff_vertSeg_kernel_func (M : ℕ) (c w : ℂ) (k : ℕ)
    {a : ℝ} (ha : a ≠ w.re) :
    Continuous (fun t : ℝ => c * centeredCoeffPhi M ((a : ℂ) + t * I) /
      (((a : ℂ) + t * I) - w) ^ k) := by
  have hsw : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t hx
    apply ha
    have hre := congrArg Complex.re hx
    simpa using hre
  have hedge : Continuous (fun t : ℝ => (a : ℂ) + t * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  apply Continuous.div
  · exact continuous_const.mul ((continuous_centeredCoeffPhi M).comp hedge)
  · exact (hedge.sub continuous_const).pow k
  · intro t
    exact pow_ne_zero k (sub_ne_zero.mpr (hsw t))

lemma continuous_centered_coeff_vertSeg_kernel (M : ℕ) (c w : ℂ) (k : ℕ)
    {a : ℝ} (ha : a ≠ w.re) (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => c * centeredCoeffPhi M ((a : ℂ) + t * I) /
      (((a : ℂ) + t * I) - w) ^ k) volume (-T) T := by
  exact (continuous_centered_coeff_vertSeg_kernel_func M c w k ha).intervalIntegrable _ _

theorem centeredCoeffPhi_simple_pole_full_vertical (M : ℕ) (c w : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hM : 2 ≤ M) (hw : 0 ≤ w.re) (hwb : w.re < b) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => c * centeredCoeffPhi M s / (s - w)) b T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhi M w))) := by
  have hleft := centeredCoeffPhi_vertSeg_pole_sqrt_left_tendsto_zero M c w 1 hM (Or.inl rfl) hw
  have htop := centeredCoeffPhi_horizSeg_pole_sqrt_left_top_tendsto_zero M c w 1 b hb hM
    (by norm_num) (by norm_num)
  have hbottom := centeredCoeffPhi_horizSeg_pole_sqrt_left_bottom_tendsto_zero M c w 1 b hb hM
    (by norm_num) (by norm_num)
  have hsum : Tendsto (fun T : ℝ =>
      (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhi M w) -
        horizSeg (fun s => c * centeredCoeffPhi M s / (s - w)) (-T) (-Real.sqrt T) b +
        horizSeg (fun s => c * centeredCoeffPhi M s / (s - w)) T (-Real.sqrt T) b +
        vertSeg (fun s => c * centeredCoeffPhi M s / (s - w)) (-Real.sqrt T) T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhi M w))) := by
    simpa only [pow_one, add_zero, sub_zero] using
      (((tendsto_const_nhds
        (x := (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhi M w))).sub hbottom).add
        htop).add hleft
  refine Tendsto.congr' ?_ hsum
  filter_upwards [eventually_ge_atTop (max 1 (max |w.im| (-w.re)) + 1)] with T hT
  have hT1 : 1 ≤ T := by linarith [le_max_left (1 : ℝ) (max |w.im| (-w.re))]
  have hTim : |w.im| < T := by
    linarith [le_max_left |w.im| (-w.re), le_max_right (1 : ℝ) (max |w.im| (-w.re))]
  have hTre : -w.re < T := by
    linarith [le_max_right |w.im| (-w.re), le_max_right (1 : ℝ) (max |w.im| (-w.re))]
  have ha : -Real.sqrt T < w.re := by
    have hs := Real.sqrt_le_sqrt hT1
    have hs1 : 1 ≤ Real.sqrt T := by simpa using hs
    nlinarith
  have hT1' : -T < w.im := by linarith [neg_abs_le w.im]
  have hT2' : w.im < T := by linarith [le_abs_self w.im]
  have h := rectBoundary_div_sub_eq_two_pi_I_mul
    (fun s => c * centeredCoeffPhi M s) w ha hwb hT1' hT2'
    ((differentiable_centeredCoeffPhi M).const_mul c)
  simp only [rectBoundary] at h
  dsimp only [vertSeg, horizSeg] at h ⊢
  norm_num only [Complex.ofReal_neg] at h ⊢
  let B : ℂ := ∫ x : ℝ in -Real.sqrt T..b,
    c * centeredCoeffPhi M ((x : ℂ) + -(T : ℂ) * Complex.I) /
      ((x : ℂ) + -(T : ℂ) * Complex.I - w)
  let C : ℂ := ∫ x : ℝ in -Real.sqrt T..b,
    c * centeredCoeffPhi M ((x : ℂ) + (T : ℂ) * Complex.I) /
      ((x : ℂ) + (T : ℂ) * Complex.I - w)
  let D : ℂ := Complex.I • ∫ t : ℝ in -T..T,
    c * centeredCoeffPhi M ((b : ℂ) + (t : ℂ) * Complex.I) /
      ((b : ℂ) + (t : ℂ) * Complex.I - w)
  let E : ℂ := Complex.I • ∫ t : ℝ in -T..T,
    c * centeredCoeffPhi M (-(Real.sqrt T : ℂ) + (t : ℂ) * Complex.I) /
      (-(Real.sqrt T : ℂ) + (t : ℂ) * Complex.I - w)
  change ((B - C) + D - E) = _ at h
  change (_ - B + C + E) = D
  rw [← h]
  ring

theorem centeredCoeffPhi_double_pole_full_vertical (M : ℕ) (c w : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hM : 2 ≤ M) (hw : w ≠ 0) (hwr : 0 ≤ w.re) (hwb : w.re < b) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) b T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhiDeriv M w))) := by
  have hleft := centeredCoeffPhi_vertSeg_pole_sqrt_left_tendsto_zero M c w 2 hM (Or.inr rfl) hwr
  have htop := centeredCoeffPhi_horizSeg_pole_sqrt_left_top_tendsto_zero M c w 2 b hb hM
    (by norm_num) (by norm_num)
  have hbottom := centeredCoeffPhi_horizSeg_pole_sqrt_left_bottom_tendsto_zero M c w 2 b hb hM
    (by norm_num) (by norm_num)
  have hsum : Tendsto (fun T : ℝ =>
      (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhiDeriv M w) -
        horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) (-T) (-Real.sqrt T) b +
        horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) T (-Real.sqrt T) b +
        vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) (-Real.sqrt T) T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhiDeriv M w))) := by
    simpa only [add_zero, sub_zero] using
      (((tendsto_const_nhds
        (x := (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhiDeriv M w))).sub
        hbottom).add htop).add hleft
  refine Tendsto.congr' ?_ hsum
  filter_upwards [eventually_ge_atTop (max 1 (max |w.im| (-w.re)) + 1)] with T hT
  have hT1 : 1 ≤ T := by linarith [le_max_left (1 : ℝ) (max |w.im| (-w.re))]
  have hTim : |w.im| < T := by
    linarith [le_max_left |w.im| (-w.re), le_max_right (1 : ℝ) (max |w.im| (-w.re))]
  have hTre : -w.re < T := by
    linarith [le_max_right |w.im| (-w.re), le_max_right (1 : ℝ) (max |w.im| (-w.re))]
  have ha : -Real.sqrt T < w.re := by
    have hs := Real.sqrt_le_sqrt hT1
    have hs1 : 1 ≤ Real.sqrt T := by simpa using hs
    nlinarith
  have hT1' : -T < w.im := by linarith [neg_abs_le w.im]
  have hT2' : w.im < T := by linarith [le_abs_self w.im]
  have h := rectBoundary_div_sub_sq_eq_two_pi_I_mul_deriv
    (fun s => c * centeredCoeffPhi M s) w ha hwb hT1' hT2'
    ((differentiable_centeredCoeffPhi M).const_mul c)
  have hderiv : deriv (fun s => c * centeredCoeffPhi M s) w =
      c * centeredCoeffPhiDeriv M w := by
    simp only [centeredCoeffPhiDeriv, deriv_const_mul_field]
  rw [hderiv] at h
  simp only [rectBoundary] at h
  dsimp only [vertSeg, horizSeg] at h ⊢
  norm_num only [Complex.ofReal_neg] at h ⊢
  let B : ℂ := ∫ x : ℝ in -Real.sqrt T..b,
    c * centeredCoeffPhi M ((x : ℂ) + -(T : ℂ) * Complex.I) /
      ((x : ℂ) + -(T : ℂ) * Complex.I - w) ^ 2
  let C : ℂ := ∫ x : ℝ in -Real.sqrt T..b,
    c * centeredCoeffPhi M ((x : ℂ) + (T : ℂ) * Complex.I) /
      ((x : ℂ) + (T : ℂ) * Complex.I - w) ^ 2
  let D : ℂ := Complex.I • ∫ t : ℝ in -T..T,
    c * centeredCoeffPhi M ((b : ℂ) + (t : ℂ) * Complex.I) /
      ((b : ℂ) + (t : ℂ) * Complex.I - w) ^ 2
  let E : ℂ := Complex.I • ∫ t : ℝ in -T..T,
    c * centeredCoeffPhi M (-(Real.sqrt T : ℂ) + (t : ℂ) * Complex.I) /
      (-(Real.sqrt T : ℂ) + (t : ℂ) * Complex.I - w) ^ 2
  change ((B - C) + D - E) = _ at h
  change (_ - B + C + E) = D
  rw [← h]
  ring

theorem centeredVertSeg_explicitCoeff_tendsto (N M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        ((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) *
            centeredCoeffPhi M 2
          + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredCoeffPhiDeriv M 2
          + (g0 : ℂ) * centeredCoeffPhi M 1
          + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredCoeffPhiDeriv M 1))) := by
  let c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))
  let c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)
  let c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
  have h1 := centeredCoeffPhi_simple_pole_full_vertical M c1 2 3 (by norm_num) hM
    (by norm_num) (by norm_num)
  have h2 := centeredCoeffPhi_double_pole_full_vertical M c2 2 3 (by norm_num) hM
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := centeredCoeffPhi_simple_pole_full_vertical M (g0 : ℂ) 1 3 (by norm_num) hM
    (by norm_num) (by norm_num)
  have h4 := centeredCoeffPhi_double_pole_full_vertical M c4 1 3 (by norm_num) hM
    (by norm_num) (by norm_num) (by norm_num)
  have hsum := (((h1.add h2).add h3).add h4)
  have hsum' : Tendsto (fun T : ℝ =>
      vertSeg (fun s => c1 * centeredCoeffPhi M s / (s - 2)) 3 T +
        vertSeg (fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2) 3 T +
        vertSeg (fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1)) 3 T +
        vertSeg (fun s => c4 * centeredCoeffPhi M s / (s - 1) ^ 2) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        (c1 * centeredCoeffPhi M 2 + c2 * centeredCoeffPhiDeriv M 2
          + (g0 : ℂ) * centeredCoeffPhi M 1 + c4 * centeredCoeffPhiDeriv M 1))) := by
    convert hsum using 1 <;> ring
  refine Tendsto.congr' ?_ hsum'
  filter_upwards [] with T
  have hI1 := continuous_centered_coeff_vertSeg_kernel M c1 2 1 (a := 3) (by norm_num) T
  have hI2 := continuous_centered_coeff_vertSeg_kernel M c2 2 2 (a := 3) (by norm_num) T
  have hI3 := continuous_centered_coeff_vertSeg_kernel M (g0 : ℂ) 1 1 (a := 3) (by norm_num) T
  have hI4 := continuous_centered_coeff_vertSeg_kernel M c4 1 2 (a := 3) (by norm_num) T
  simp only [pow_one] at hI1 hI3
  have hcong : (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) =
      ((fun s => c1 * centeredCoeffPhi M s / (s - 2)) +
        (fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2)) +
        ((fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1)) +
          (fun s => c4 * centeredCoeffPhi M s / (s - 1) ^ 2)) := by
    funext s
    simp only [tildeD31_explicitPart, Pi.add_apply, add_mul, sub_mul,
      div_mul_eq_mul_div₀, div_eq_mul_inv, mul_inv, inv_pow]
    ring
  rw [hcong]
  symm
  change vertSeg (fun s =>
      (c1 * centeredCoeffPhi M s / (s - 2) +
        c2 * centeredCoeffPhi M s / (s - 2) ^ 2) +
      ((g0 : ℂ) * centeredCoeffPhi M s / (s - 1) +
        c4 * centeredCoeffPhi M s / (s - 1) ^ 2)) 3 T = _
  rw [vertSeg_add _ _ 3 T (hI1.add hI2) (hI3.add hI4),
    vertSeg_add _ _ 3 T hI1 hI2, vertSeg_add _ _ 3 T hI3 hI4]
  dsimp only [c1, c2, c4]
  ring

theorem centeredVertSeg_zeroLayer_tendsto (N M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
            centeredCoeffPhi M (1 + ρ))) := by
  have hsum : Tendsto (fun T : ℝ => ∑ ρ ∈ zetaZeros,
      vertSeg (fun s =>
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          centeredCoeffPhi M s / (s - (1 + ρ))) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
            centeredCoeffPhi M (1 + ρ))) := by
    simpa only [Finset.mul_sum] using
      tendsto_finsetSum zetaZeros (fun ρ hρ => by
        have hstrip := zetaZeros_strip ρ hρ
        have hre : 0 ≤ (1 + ρ).re := by
          simp only [Complex.add_re, Complex.one_re]
          linarith
        have hb : (1 + ρ).re < 3 := by
          simp only [Complex.add_re, Complex.one_re]
          linarith
        exact centeredCoeffPhi_simple_pole_full_vertical M
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (1 + ρ) 3
          (by norm_num) hM hre hb)
  refine Tendsto.congr' ?_ hsum
  filter_upwards [] with T
  have hcong : (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) =
      (fun s => ∑ ρ ∈ zetaZeros,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          centeredCoeffPhi M s / (s - (1 + ρ))) := by
    funext s
    simp only [tildeD31_zeroLayer, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [show s - 1 - ρ = s - (1 + ρ) by ring, div_mul_eq_mul_div₀]
  rw [hcong]
  symm
  apply vertSeg_finset_sum
  intro ρ hρ
  have hstrip := zetaZeros_strip ρ hρ
  simpa only [pow_one] using
    continuous_centered_coeff_vertSeg_kernel M
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (1 + ρ) 1 (a := 3)
      (by simp only [Complex.add_re, Complex.one_re]; linarith) T

theorem centeredVertSeg_rhoLayer_tendsto (N M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredCoeffPhi M ρ)) := by
  have hsum : Tendsto (fun T : ℝ => ∑ ρ ∈ zetaZeros,
      vertSeg (fun s => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredCoeffPhi M s / (s - ρ)) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredCoeffPhi M ρ)) := by
    simpa only [Finset.mul_sum] using
      tendsto_finsetSum zetaZeros (fun ρ hρ => by
        have hstrip := zetaZeros_strip ρ hρ
        exact centeredCoeffPhi_simple_pole_full_vertical M
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) ρ 3
          (by norm_num) hM hstrip.1.le (by linarith))
  refine Tendsto.congr' ?_ hsum
  filter_upwards [] with T
  have hcong : (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) =
      (fun s => ∑ ρ ∈ zetaZeros,
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
          centeredCoeffPhi M s / (s - ρ)) := by
    funext s
    simp only [tildeD31_rhoLayer, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [div_mul_eq_mul_div₀]
  rw [hcong]
  symm
  apply vertSeg_finset_sum
  intro ρ hρ
  have hstrip := zetaZeros_strip ρ hρ
  simpa only [pow_one] using
    continuous_centered_coeff_vertSeg_kernel M
      (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) ρ 1 (a := 3)
      (by linarith) T

theorem centeredVertSeg_tildeD31_tendsto (N M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        (((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) *
            centeredCoeffPhi M 2
          + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredCoeffPhiDeriv M 2
          + (g0 : ℂ) * centeredCoeffPhi M 1
          + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredCoeffPhiDeriv M 1)
        + (∑ ρ ∈ zetaZeros,
            ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
              centeredCoeffPhi M (1 + ρ))
        + (∑ ρ ∈ zetaZeros,
            (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredCoeffPhi M ρ)))) := by
  have h1 := centeredVertSeg_explicitCoeff_tendsto N M hM
  have h2 := centeredVertSeg_zeroLayer_tendsto N M hM
  have h3 := centeredVertSeg_rhoLayer_tendsto N M hM
  have hsum := (h1.add h2).add h3
  have hsum' : Tendsto (fun T : ℝ =>
      vertSeg (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) 3 T +
        vertSeg (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) 3 T +
        vertSeg (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        (((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) *
            centeredCoeffPhi M 2
          + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredCoeffPhiDeriv M 2
          + (g0 : ℂ) * centeredCoeffPhi M 1
          + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredCoeffPhiDeriv M 1)
        + (∑ ρ ∈ zetaZeros,
            ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
              centeredCoeffPhi M (1 + ρ))
        + (∑ ρ ∈ zetaZeros,
            (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredCoeffPhi M ρ)))) := by
    convert hsum using 1 <;> ring
  refine Tendsto.congr' ?_ hsum'
  filter_upwards [] with T
  let c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))
  let c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)
  let c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
  have hI1 := continuous_centered_coeff_vertSeg_kernel M c1 2 1 (a := 3) (by norm_num) T
  have hI2 := continuous_centered_coeff_vertSeg_kernel M c2 2 2 (a := 3) (by norm_num) T
  have hI3 := continuous_centered_coeff_vertSeg_kernel M (g0 : ℂ) 1 1 (a := 3) (by norm_num) T
  have hI4 := continuous_centered_coeff_vertSeg_kernel M c4 1 2 (a := 3) (by norm_num) T
  simp only [pow_one] at hI1 hI3
  have hIe : IntervalIntegrable (fun t : ℝ =>
      tildeD31_explicitPart N ((3 : ℂ) + t * Complex.I) *
        centeredCoeffPhi M ((3 : ℂ) + t * Complex.I)) volume (-T) T := by
    have hcongt : (fun t : ℝ =>
        tildeD31_explicitPart N ((3 : ℂ) + t * Complex.I) *
          centeredCoeffPhi M ((3 : ℂ) + t * Complex.I)) =
        (fun t : ℝ =>
          (c1 * centeredCoeffPhi M ((3 : ℂ) + t * Complex.I) /
              (((3 : ℂ) + t * Complex.I) - 2) +
            c2 * centeredCoeffPhi M ((3 : ℂ) + t * Complex.I) /
              (((3 : ℂ) + t * Complex.I) - 2) ^ 2) +
          ((g0 : ℂ) * centeredCoeffPhi M ((3 : ℂ) + t * Complex.I) /
              (((3 : ℂ) + t * Complex.I) - 1) +
            c4 * centeredCoeffPhi M ((3 : ℂ) + t * Complex.I) /
              (((3 : ℂ) + t * Complex.I) - 1) ^ 2)) := by
      funext t
      simp only [tildeD31_explicitPart, Pi.add_apply, add_mul, sub_mul,
        div_mul_eq_mul_div₀, div_eq_mul_inv, mul_inv, inv_pow]
      ring
    rw [hcongt]
    exact (hI1.add hI2).add (hI3.add hI4)
  have hIz : IntervalIntegrable (fun t : ℝ =>
      tildeD31_zeroLayer N ((3 : ℂ) + t * Complex.I) *
        centeredCoeffPhi M ((3 : ℂ) + t * Complex.I)) volume (-T) T := by
    have hcongt : (fun t : ℝ =>
        tildeD31_zeroLayer N ((3 : ℂ) + t * Complex.I) *
          centeredCoeffPhi M ((3 : ℂ) + t * Complex.I)) =
        (fun t : ℝ => ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
            centeredCoeffPhi M ((3 : ℂ) + t * Complex.I) /
              (((3 : ℂ) + t * Complex.I) - (1 + ρ))) := by
      funext t
      simp only [tildeD31_zeroLayer, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [show (3 : ℂ) + t * Complex.I - 1 - ρ =
        (3 : ℂ) + t * Complex.I - (1 + ρ) by ring, div_mul_eq_mul_div₀]
    rw [hcongt]
    apply Continuous.intervalIntegrable
    apply continuous_finset_sum
    intro ρ hρ
    have hstrip := zetaZeros_strip ρ hρ
    convert continuous_centered_coeff_vertSeg_kernel_func M
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (1 + ρ) 1 (a := 3)
      (by simp only [Complex.add_re, Complex.one_re]; linarith) using 1 <;> norm_num
  have hIr : IntervalIntegrable (fun t : ℝ =>
      tildeD31_rhoLayer N ((3 : ℂ) + t * Complex.I) *
        centeredCoeffPhi M ((3 : ℂ) + t * Complex.I)) volume (-T) T := by
    have hcongt : (fun t : ℝ =>
        tildeD31_rhoLayer N ((3 : ℂ) + t * Complex.I) *
          centeredCoeffPhi M ((3 : ℂ) + t * Complex.I)) =
        (fun t : ℝ => ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
            centeredCoeffPhi M ((3 : ℂ) + t * Complex.I) /
              (((3 : ℂ) + t * Complex.I) - ρ)) := by
      funext t
      simp only [tildeD31_rhoLayer, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [div_mul_eq_mul_div₀]
    rw [hcongt]
    apply Continuous.intervalIntegrable
    apply continuous_finset_sum
    intro ρ hρ
    have hstrip := zetaZeros_strip ρ hρ
    convert continuous_centered_coeff_vertSeg_kernel_func M
      (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) ρ 1 (a := 3)
      (by linarith) using 1 <;> norm_num
  have hcong : (fun s => tildeD31 N s * centeredCoeffPhi M s) =
      (fun s =>
        (tildeD31_explicitPart N s * centeredCoeffPhi M s +
          tildeD31_zeroLayer N s * centeredCoeffPhi M s) +
        tildeD31_rhoLayer N s * centeredCoeffPhi M s) := by
    funext s
    rw [tildeD31_layer_decomp]
    ring
  rw [hcong]
  symm
  change vertSeg (fun s =>
      (tildeD31_explicitPart N s * centeredCoeffPhi M s +
        tildeD31_zeroLayer N s * centeredCoeffPhi M s) +
      tildeD31_rhoLayer N s * centeredCoeffPhi M s) 3 T = _
  rw [vertSeg_add _ _ 3 T (hIe.add hIz) hIr, vertSeg_add _ _ 3 T hIe hIz]

noncomputable def centeredCoeffPhiResidue (N M : ℕ) : ℂ :=
  (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) *
      centeredCoeffPhi M 2
  + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredCoeffPhiDeriv M 2
  + (g0 : ℂ) * centeredCoeffPhi M 1
  + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredCoeffPhiDeriv M 1
  + (∑ ρ ∈ zetaZeros,
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * centeredCoeffPhi M (1 + ρ))
  + (∑ ρ ∈ zetaZeros,
      (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredCoeffPhi M ρ)

noncomputable def centeredCoeffSmoothingError (N M : ℕ) : ℂ :=
  centeredCoeffPhiResidue N M - epsilonMPole N M

lemma centeredCoeffSmoothingError_eq (N M : ℕ) (hM : 2 ≤ M) :
    centeredCoeffSmoothingError N M =
      ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) *
          (centeredCoeffPhiDeriv M 2 - (M : ℂ) * Complex.log (M : ℂ))
      + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) *
          (centeredCoeffPhiDeriv M 1 - Complex.log (M : ℂ))
      + (∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
            (centeredCoeffPhi M (1 + ρ) - (M : ℂ) ^ ρ))
      + (∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
            (centeredCoeffPhi M ρ - (M : ℂ) ^ (ρ - 1))) := by
  unfold centeredCoeffSmoothingError centeredCoeffPhiResidue epsilonMPole
  simp only [centeredCoeffPhi_one M hM, centeredCoeffPhi_two M hM, mul_one]
  simp_rw [div_eq_mul_inv, mul_inv]
  push_cast
  simp_rw [mul_sub]
  simp only [Finset.sum_sub_distrib]
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  ring

lemma centeredVertSeg_tildeD31_sub_pole_tendsto (N M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) 3 T -
        (2 * Real.pi * Complex.I : ℂ) * epsilonMPole N M)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * centeredCoeffSmoothingError N M)) := by
  have h := (centeredVertSeg_tildeD31_tendsto N M hM).sub_const
    ((2 * Real.pi * Complex.I : ℂ) * epsilonMPole N M)
  convert h using 1
  rw [centeredCoeffSmoothingError, centeredCoeffPhiResidue]
  ring

lemma centeredCoeffSmoothingError_norm_le (N M : ℕ) (hM : 2 ≤ M) :
    ‖centeredCoeffSmoothingError N M‖ ≤
      ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ *
          (1 + (1 / 2) * Real.log ((M : ℝ) + 1 / 2))
      + ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))‖ *
          (1 / (2 * ((M : ℝ) - 1 / 2)))
      + (∑ ρ ∈ zetaZeros,
          ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ *
            (2 * (2 * (M : ℝ)) ^ ρ.re))
      + (∑ ρ ∈ zetaZeros,
          ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ *
            (2 * ((M : ℝ) / 2) ^ (ρ.re - 1))) := by
  have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hD1 := centeredCoeffPhiDeriv_one_sub_log_norm_le M hM
  have hD2 := centeredCoeffPhiDeriv_two_sub_norm_le M hM
  rw [Complex.ofReal_log hMpos.le] at hD1 hD2
  have hA : ‖((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) *
        (centeredCoeffPhiDeriv M 2 - (M : ℂ) * Complex.log (M : ℂ))‖ ≤
      ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ *
        (1 + (1 / 2) * Real.log ((M : ℝ) + 1 / 2)) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hD2 (norm_nonneg _)
  have hB : ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) *
        (centeredCoeffPhiDeriv M 1 - Complex.log (M : ℂ))‖ ≤
      ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))‖ *
        (1 / (2 * ((M : ℝ) - 1 / 2))) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hD1 (norm_nonneg _)
  have hC : ‖∑ ρ ∈ zetaZeros,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          (centeredCoeffPhi M (1 + ρ) - (M : ℂ) ^ ρ)‖ ≤
      ∑ ρ ∈ zetaZeros,
        ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ *
          (2 * (2 * (M : ℝ)) ^ ρ.re) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro ρ hρ
    have hstrip := zetaZeros_strip ρ hρ
    have hs : (1 : ℝ) ≤ (1 + ρ).re := by
      simp only [Complex.add_re, Complex.one_re]
      linarith [hstrip.1]
    have hpoint := centered_cpow_integral_sub_norm_le_of_one_le_re
      (M : ℝ) hMr hs
    have hs0 : 1 + ρ ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      linarith [hstrip.1]
    rw [centeredCoeffPhi_eq_integral M hM hs0, norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using hpoint) (norm_nonneg _)
  have hD : ‖∑ ρ ∈ zetaZeros,
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
          (centeredCoeffPhi M ρ - (M : ℂ) ^ (ρ - 1))‖ ≤
      ∑ ρ ∈ zetaZeros,
        ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ *
          (2 * ((M : ℝ) / 2) ^ (ρ.re - 1)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro ρ hρ
    have hstrip := zetaZeros_strip ρ hρ
    have hs : ρ.re ≤ 1 := hstrip.2.le
    have hpoint := centered_cpow_integral_sub_norm_le_of_re_le_one
      (M : ℝ) hMr hs
    have hs0 : ρ ≠ 0 := by
      intro h
      rw [h] at hstrip
      exact (lt_irrefl (0 : ℝ)) hstrip.1
    rw [centeredCoeffPhi_eq_integral M hM hs0, norm_mul]
    exact mul_le_mul_of_nonneg_left hpoint (norm_nonneg _)
  rw [centeredCoeffSmoothingError_eq N M hM]
  have hAB := norm_add_le
    (((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) *
      (centeredCoeffPhiDeriv M 2 - (M : ℂ) * Complex.log (M : ℂ)))
    ((-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) *
      (centeredCoeffPhiDeriv M 1 - Complex.log (M : ℂ)))
  have hCD := norm_add_le
    (∑ ρ ∈ zetaZeros,
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        (centeredCoeffPhi M (1 + ρ) - (M : ℂ) ^ ρ))
    (∑ ρ ∈ zetaZeros,
      (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        (centeredCoeffPhi M ρ - (M : ℂ) ^ (ρ - 1)))
  have htotal := norm_add_le
    ((((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) *
        (centeredCoeffPhiDeriv M 2 - (M : ℂ) * Complex.log (M : ℂ))) +
      ((-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) *
        (centeredCoeffPhiDeriv M 1 - Complex.log (M : ℂ))))
    ((∑ ρ ∈ zetaZeros,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          (centeredCoeffPhi M (1 + ρ) - (M : ℂ) ^ ρ)) +
      (∑ ρ ∈ zetaZeros,
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
          (centeredCoeffPhi M ρ - (M : ℂ) ^ (ρ - 1))))
  calc
    _ = ‖(((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) *
          (centeredCoeffPhiDeriv M 2 - (M : ℂ) * Complex.log (M : ℂ)) +
        (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) *
          (centeredCoeffPhiDeriv M 1 - Complex.log (M : ℂ))) +
        ((∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
            (centeredCoeffPhi M (1 + ρ) - (M : ℂ) ^ ρ)) +
          (∑ ρ ∈ zetaZeros,
            (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
              (centeredCoeffPhi M ρ - (M : ℂ) ^ (ρ - 1))))‖ := by
      congr 1
      ring
    _ ≤ _ := htotal
    _ ≤ _ := add_le_add hAB hCD
    _ ≤ _ := add_le_add (add_le_add hA hB) (add_le_add hC hD)
    _ = _ := by ring

lemma centeredPerronVert_eq_vertSeg_of_pos (N M : ℕ) (hM : 2 ≤ M) {c : ℝ}
    (hc : 0 < c) (T : ℝ) :
    centeredPerronVert N M c T =
      vertSeg (fun s => D31 N s * centeredCoeffPhi M s) c T := by
  have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hApos : (0 : ℝ) < (M : ℝ) + 1 / 2 := by linarith
  have hBpos : (0 : ℝ) < (M : ℝ) - 1 / 2 := by linarith
  have hedge : Continuous (fun t : ℝ => (c : ℂ) + t * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hD : Continuous (fun t : ℝ => D31 N ((c : ℂ) + t * Complex.I)) :=
    (differentiable_D31 N).continuous.comp hedge
  have hcont (y : ℝ) : Continuous (fun t : ℝ =>
      D31 N ((c : ℂ) + t * Complex.I) * perronNum y ((c : ℂ) + t * Complex.I) /
        ((c : ℂ) + t * Complex.I)) := by
    apply Continuous.div
    · exact hD.mul ((continuous_perronNum y).comp hedge)
    · exact hedge
    · intro t h
      have hre : c = 0 := by simpa using congrArg Complex.re h
      linarith
  have hphi : ∀ t : ℝ, centeredCoeffPhi M ((c : ℂ) + t * Complex.I) =
      (perronNum ((M : ℝ) + 1 / 2) ((c : ℂ) + t * Complex.I) -
        perronNum ((M : ℝ) - 1 / 2) ((c : ℂ) + t * Complex.I)) /
          ((c : ℂ) + t * Complex.I) := by
    intro t
    have hs : (c : ℂ) + t * Complex.I ≠ 0 := by
      intro h
      have hre : c = 0 := by simpa using congrArg Complex.re h
      linarith
    unfold centeredCoeffPhi
    rw [dslope_of_ne _ hs]
    simp only [slope, perronNum_zero, smul_eq_mul, vsub_eq_sub, sub_zero, sub_self]
    rw [perronNum_eq_cpow _ hApos, perronNum_eq_cpow _ hBpos]
    ring
  have hcong : (fun t : ℝ =>
      D31 N ((c : ℂ) + t * Complex.I) *
        centeredCoeffPhi M ((c : ℂ) + t * Complex.I)) =
      (fun t : ℝ =>
        D31 N ((c : ℂ) + t * Complex.I) *
            perronNum ((M : ℝ) + 1 / 2) ((c : ℂ) + t * Complex.I) /
              ((c : ℂ) + t * Complex.I) -
          D31 N ((c : ℂ) + t * Complex.I) *
            perronNum ((M : ℝ) - 1 / 2) ((c : ℂ) + t * Complex.I) /
              ((c : ℂ) + t * Complex.I)) := by
    funext t
    rw [hphi t]
    ring
  unfold centeredPerronVert vertSeg
  change (I • ∫ t : ℝ in (-T)..T,
      D31 N ((c : ℂ) + t * Complex.I) *
          perronNum ((M : ℝ) + 1 / 2) ((c : ℂ) + t * Complex.I) /
            ((c : ℂ) + t * Complex.I)) -
      (I • ∫ t : ℝ in (-T)..T,
        D31 N ((c : ℂ) + t * Complex.I) *
          perronNum ((M : ℝ) - 1 / 2) ((c : ℂ) + t * Complex.I) /
            ((c : ℂ) + t * Complex.I)) =
    I • ∫ t : ℝ in (-T)..T,
      D31 N ((c : ℂ) + t * Complex.I) * centeredCoeffPhi M ((c : ℂ) + t * Complex.I)
  rw [hcong, intervalIntegral.integral_sub
    ((hcont ((M : ℝ) + 1 / 2)).intervalIntegrable _ _)
    ((hcont ((M : ℝ) - 1 / 2)).intervalIntegrable _ _)]
  simp only [smul_sub]

lemma centeredPerronVert_eq_vertSeg (N M : ℕ) (hM : 2 ≤ M) (T : ℝ) :
    centeredPerronVert N M 3 T =
      vertSeg (fun s => D31 N s * centeredCoeffPhi M s) 3 T := by
  exact centeredPerronVert_eq_vertSeg_of_pos N M hM (by norm_num) T

lemma centeredVertDifference_tendsto (N M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun T : ℝ =>
      centeredPerronVert N M 3 T -
        vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        (rConv N ((M : ℤ) - (N : ℤ)) - centeredCoeffPhiResidue N M))) := by
  have hD := centeredPerronVert_tendsto N M (by omega : 1 ≤ M) (by norm_num : (0 : ℝ) < 3)
  rw [← Finset.sum_filter] at hD
  rw [D31_diagonal_eq_rConv] at hD
  have hT := centeredVertSeg_tildeD31_tendsto N M hM
  have htarget : Tendsto (fun T : ℝ =>
      centeredPerronVert N M 3 T -
        vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * rConv N ((M : ℤ) - (N : ℤ)) -
        (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N M)) := hD.sub hT
  have htarget' : Tendsto (fun T : ℝ =>
      centeredPerronVert N M 3 T -
        vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        (rConv N ((M : ℤ) - (N : ℤ)) - centeredCoeffPhiResidue N M))) := by
    convert htarget using 1
    unfold centeredCoeffPhiResidue
    ring
  apply Tendsto.congr' ?_ htarget'
  filter_upwards [] with T
  rw [centeredPerronVert_eq_vertSeg N M hM T]

lemma centeredVertDifference_normalized_tendsto (N M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun T : ℝ => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (centeredPerronVert N M 3 T -
        vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) 3 T))
      atTop (𝓝 (rConv N ((M : ℤ) - (N : ℤ)) - centeredCoeffPhiResidue N M)) := by
  have hK : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
  have h := (centeredVertDifference_tendsto N M hM).const_mul
    (2 * Real.pi * Complex.I : ℂ)⁻¹
  convert h using 1
  rw [← mul_assoc, inv_mul_cancel₀ hK, one_mul]

lemma centeredCoeffPhi_pole_truncation_eq (M : ℕ) (hM : 2 ≤ M) (c w : ℂ)
    (k : ℕ) (hk : k = 1 ∨ k = 2) (b : ℝ) (hb : 1 ≤ b) (hw : 0 ≤ w.re)
    (hwb : w.re < b) (r : ℂ)
    (hr : (k = 1 ∧ r = c * centeredCoeffPhi M w) ∨
      (k = 2 ∧ w ≠ 0 ∧ r = c * centeredCoeffPhiDeriv M w))
    (T : ℝ) (hT1 : 1 ≤ T) (hTim : |w.im| < T) (hTre : -w.re < T) :
    vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k) b T =
      (2 * Real.pi * Complex.I : ℂ) * r -
        horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k) (-T) (-Real.sqrt T) b +
        horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k) T (-Real.sqrt T) b +
        vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ k) (-Real.sqrt T) T := by
  have ha : -Real.sqrt T < w.re := by
    have hs1 : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT1
    nlinarith
  have hT1' : -T < w.im := by linarith [neg_abs_le w.im]
  have hT2' : w.im < T := by linarith [le_abs_self w.im]
  have hrect : rectBoundary (fun s => c * centeredCoeffPhi M s / (s - w) ^ k)
      (-Real.sqrt T) b T = (2 * Real.pi * Complex.I : ℂ) * r := by
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, hw0, rfl⟩
    · simpa only [pow_one] using
        rectBoundary_div_sub_eq_two_pi_I_mul (fun s => c * centeredCoeffPhi M s) w ha hwb
          hT1' hT2' ((differentiable_centeredCoeffPhi M).const_mul c)
    · have h := rectBoundary_div_sub_sq_eq_two_pi_I_mul_deriv
        (fun s => c * centeredCoeffPhi M s) w ha hwb hT1' hT2'
        ((differentiable_centeredCoeffPhi M).const_mul c)
      have hderiv : deriv (fun s => c * centeredCoeffPhi M s) w =
          c * centeredCoeffPhiDeriv M w := by
        simp only [centeredCoeffPhiDeriv, deriv_const_mul_field]
      simpa only [hderiv] using h
  simp only [rectBoundary] at hrect
  dsimp only [vertSeg, horizSeg] at hrect ⊢
  norm_num only [Complex.ofReal_neg] at hrect ⊢
  let B : ℂ := ∫ x : ℝ in -Real.sqrt T..b,
    c * centeredCoeffPhi M ((x : ℂ) + -(T : ℂ) * Complex.I) /
      ((x : ℂ) + -(T : ℂ) * Complex.I - w) ^ k
  let C : ℂ := ∫ x : ℝ in -Real.sqrt T..b,
    c * centeredCoeffPhi M ((x : ℂ) + (T : ℂ) * Complex.I) /
      ((x : ℂ) + (T : ℂ) * Complex.I - w) ^ k
  let D : ℂ := Complex.I • ∫ t : ℝ in -T..T,
    c * centeredCoeffPhi M ((b : ℂ) + (t : ℂ) * Complex.I) /
      (((b : ℂ) + (t : ℂ) * Complex.I) - w) ^ k
  let E : ℂ := Complex.I • ∫ t : ℝ in -T..T,
    c * centeredCoeffPhi M (-(Real.sqrt T : ℂ) + (t : ℂ) * Complex.I) /
      ((-(Real.sqrt T : ℂ) + (t : ℂ) * Complex.I) - w) ^ k
  change ((B - C) + D - E) = _ at hrect
  change D = _ - B + C + E
  rw [← hrect]
  ring

lemma centeredCoeffPhi_simple_pole_truncation_norm_le (M : ℕ) (hM : 2 ≤ M)
    (c w : ℂ) (b : ℝ) (hb : 1 ≤ b) (hw : 0 ≤ w.re) (hwb : w.re < b)
    (T : ℝ) (hT1 : 1 ≤ T) (hTim : |w.im| < T) (hTre : -w.re < T) :
    ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w)) b T -
        (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhi M w)‖ ≤
      (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |-T - w.im| +
        ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |T - w.im|) +
      2 * (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) *
        Real.log (1 + 2 * (T + |w.im|) / |w.re - (-Real.sqrt T)|) := by
  have hTpos : 0 < T := by linarith
  have hspos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have ha : -Real.sqrt T < 0 := by linarith
  have haw : -Real.sqrt T < w.re := by
    have hs1 : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT1
    nlinarith
  have hab : -Real.sqrt T ≤ b := by linarith [Real.sqrt_nonneg T]
  have htop : w.im ≠ T := by linarith [le_abs_self w.im]
  have hbottom : w.im ≠ -T := by linarith [neg_abs_le w.im]
  have heq := centeredCoeffPhi_pole_truncation_eq M hM c w 1 (Or.inl rfl) b hb hw hwb
    (c * centeredCoeffPhi M w) (Or.inl ⟨rfl, rfl⟩) T hT1 hTim hTre
  simp only [pow_one] at heq
  have heq' : vertSeg (fun s => c * centeredCoeffPhi M s / (s - w)) b T -
        (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhi M w) =
      -(horizSeg (fun s => c * centeredCoeffPhi M s / (s - w)) (-T) (-Real.sqrt T) b) +
        horizSeg (fun s => c * centeredCoeffPhi M s / (s - w)) T (-Real.sqrt T) b +
        vertSeg (fun s => c * centeredCoeffPhi M s / (s - w)) (-Real.sqrt T) T := by
    rw [heq]
    ring
  rw [heq']
  have ht := centeredCoeffPhi_horizSeg_pole_norm_le_sharp M c w 1 T (-Real.sqrt T) b hb hM
    (by norm_num) htop hab
  have hbt := centeredCoeffPhi_horizSeg_pole_norm_le_sharp M c w 1 (-T) (-Real.sqrt T) b hb hM
    (by norm_num) hbottom hab
  have hl := centeredCoeffPhi_vertSeg_pole_left_norm_le_log M hM c w (-Real.sqrt T) T
    hTpos.le ha hw haw
  simp only [pow_one] at ht hbt
  have hleft : ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w)) (-Real.sqrt T) T‖ ≤
      2 * (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) *
        Real.log (1 + 2 * (T + |w.im|) / |w.re - (-Real.sqrt T)|) := by
    simpa only [pow_one, mul_div_assoc] using hl
  calc
    _ ≤ ‖-(horizSeg (fun s => c * centeredCoeffPhi M s / (s - w)) (-T)
          (-Real.sqrt T) b) + horizSeg (fun s => c * centeredCoeffPhi M s / (s - w))
            T (-Real.sqrt T) b‖ +
        ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w)) (-Real.sqrt T) T‖ :=
        norm_add_le _ _
    _ ≤ (‖-(horizSeg (fun s => c * centeredCoeffPhi M s / (s - w)) (-T)
          (-Real.sqrt T) b)‖ +
          ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w)) T (-Real.sqrt T) b‖) +
        ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w)) (-Real.sqrt T) T‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b - -Real.sqrt T) / |-T - w.im| +
        ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b - -Real.sqrt T) / |T - w.im|) +
        2 * (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) *
          Real.log (1 + 2 * (T + |w.im|) / |w.re - (-Real.sqrt T)|) := by
      simp only [norm_neg]
      exact add_le_add (add_le_add hbt ht) hleft
    _ = _ := by
      simp only [sub_neg_eq_add]

lemma centeredCoeffPhi_simple_pole_truncation_uniform (M : ℕ) (hM : 2 ≤ M)
    (c w : ℂ) (b : ℝ) (hb : 1 ≤ b) (hb3 : b ≤ 3) (hw : 0 ≤ w.re) (hwb : w.re < b)
    (T : ℝ) (hT4 : 4 ≤ T) (hTim : 2 * |w.im| ≤ T) (hTre : -w.re < T) :
    ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w)) b T -
        (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhi M w)‖ ≤
      16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
        8 * ‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * Real.sqrt T := by
  have hT1 : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hs1 : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT1
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hTpos.le
  have hC : 0 ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) := by positivity
  have hD : 0 ≤ ‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) := by positivity
  have hden1 : T / 2 ≤ |T - w.im| := by
    have h1 : T - |w.im| ≤ T - w.im := by linarith [le_abs_self w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hden2 : T / 2 ≤ |-T - w.im| := by
    rw [show -T - w.im = -(T + w.im) by ring, abs_neg]
    have h1 : T - |w.im| ≤ T + w.im := by linarith [neg_abs_le w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hlen : b + Real.sqrt T ≤ 4 * Real.sqrt T := by linarith
  have hratio4 : (4 * Real.sqrt T) / (T / 2) = 8 / Real.sqrt T := by
    rw [div_eq_div_iff (by positivity) hs.ne']
    nlinarith [hsq]
  have hratio4sq : (4 * Real.sqrt T) / ((T / 2) ^ 2) =
      16 / (Real.sqrt T) ^ 3 := by
    rw [div_eq_div_iff (by positivity) (pow_ne_zero 3 hs.ne')]
    nlinarith [hsq]
  have hterm1 : ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |T - w.im| ≤
      8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
    calc
      _ ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (4 * Real.sqrt T) / (T / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hlen hC) (by positivity) hden1
      _ = (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1)) *
          ((4 * Real.sqrt T) / (T / 2)) := by ring
      _ = 8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
        rw [hratio4]
        ring
  have hterm2 : ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |-T - w.im| ≤
      8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
    calc
      _ ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (4 * Real.sqrt T) / (T / 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hlen hC) (by positivity) hden2
      _ = (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1)) *
          ((4 * Real.sqrt T) / (T / 2)) := by ring
      _ = 8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T := by
        rw [hratio4]
        ring
  have hden : Real.sqrt T ≤ |w.re - (-Real.sqrt T)| := by
    rw [abs_of_pos (by linarith : 0 < w.re - (-Real.sqrt T))]
    linarith
  have hratio : (T + |w.im|) / |w.re - (-Real.sqrt T)| ≤ 2 * Real.sqrt T := by
    have hupper : T + |w.im| ≤ 2 * T := by linarith
    calc
      _ ≤ (2 * T) / |w.re - (-Real.sqrt T)| :=
        div_le_div_of_nonneg_right hupper (abs_nonneg _)
      _ ≤ (2 * T) / Real.sqrt T :=
        div_le_div_of_nonneg_left (by positivity) hs hden
      _ = _ := by
        calc
          2 * T / Real.sqrt T = 2 * (Real.sqrt T ^ 2) / Real.sqrt T :=
            congrArg (fun x : ℝ => 2 * x / Real.sqrt T) hsq.symm
          _ = _ := by
            rw [div_eq_iff hs.ne']
            ring
  have hlog : Real.log (1 + 2 * (T + |w.im|) / |w.re - (-Real.sqrt T)|) ≤
      4 * Real.sqrt T := by
    have hq : 0 ≤ (T + |w.im|) / |w.re - (-Real.sqrt T)| :=
      div_nonneg (add_nonneg hTpos.le (abs_nonneg _)) (abs_nonneg _)
    have hpos : 0 < 1 + 2 * ((T + |w.im|) / |w.re - (-Real.sqrt T)|) := by positivity
    simp only [mul_div_assoc]
    calc
      _ ≤ 1 + 2 * ((T + |w.im|) / |w.re - (-Real.sqrt T)|) - 1 :=
        Real.log_le_sub_one_of_pos hpos
      _ ≤ _ := by linarith
  have hleft : 2 * (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) *
      Real.log (1 + 2 * (T + |w.im|) / |w.re - (-Real.sqrt T)|) ≤
      8 * ‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * Real.sqrt T := by
    calc
      _ ≤ 2 * (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) * (4 * Real.sqrt T) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by ring
  have hbase := centeredCoeffPhi_simple_pole_truncation_norm_le M hM c w b hb hw hwb T
    hT1 (by linarith [le_abs_self w.im]) hTre
  apply hbase.trans
  calc
    _ ≤ (8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
        8 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T) +
        8 * ‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * Real.sqrt T :=
      add_le_add (add_le_add hterm2 hterm1) hleft
    _ = _ := by ring

lemma centeredCoeffPhi_double_pole_truncation_norm_le (M : ℕ) (hM : 2 ≤ M)
    (c w : ℂ) (hw0 : w ≠ 0) (b : ℝ) (hb : 1 ≤ b) (hw : 0 ≤ w.re) (hwb : w.re < b)
    (T : ℝ) (hT1 : 1 ≤ T) (hTim : |w.im| < T) (hTre : -w.re < T) :
    ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) b T -
        (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhiDeriv M w)‖ ≤
      (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |-T - w.im| ^ 2 +
        ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |T - w.im| ^ 2) +
      (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) *
        (Real.pi / |w.re - (-Real.sqrt T)|) := by
  have hTpos : 0 < T := by linarith
  have hspos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have ha : -Real.sqrt T < 0 := by linarith
  have haw : -Real.sqrt T < w.re := by
    have hs1 : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT1
    nlinarith
  have hab : -Real.sqrt T ≤ b := by linarith [Real.sqrt_nonneg T]
  have htop : w.im ≠ T := by linarith [le_abs_self w.im]
  have hbottom : w.im ≠ -T := by linarith [neg_abs_le w.im]
  have heq := centeredCoeffPhi_pole_truncation_eq M hM c w 2 (Or.inr rfl) b hb hw hwb
    (c * centeredCoeffPhiDeriv M w) (Or.inr ⟨rfl, hw0, rfl⟩) T hT1 hTim hTre
  have heq' : vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) b T -
        (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhiDeriv M w) =
      -(horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) (-T) (-Real.sqrt T) b) +
        horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) T (-Real.sqrt T) b +
        vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) (-Real.sqrt T) T := by
    rw [heq]
    ring
  rw [heq']
  have ht := centeredCoeffPhi_horizSeg_pole_norm_le_sharp M c w 2 T (-Real.sqrt T) b hb hM
    (by norm_num) htop hab
  have hbt := centeredCoeffPhi_horizSeg_pole_norm_le_sharp M c w 2 (-T) (-Real.sqrt T) b hb hM
    (by norm_num) hbottom hab
  have hl := centeredCoeffPhi_vertSeg_pole_sq_left_norm_le M hM c w (-Real.sqrt T) T
    hTpos.le ha hw haw
  calc
    _ ≤ ‖-(horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) (-T)
          (-Real.sqrt T) b) + horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2)
            T (-Real.sqrt T) b‖ +
        ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) (-Real.sqrt T) T‖ :=
        norm_add_le _ _
    _ ≤ (‖-(horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) (-T)
          (-Real.sqrt T) b)‖ +
          ‖horizSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) T (-Real.sqrt T) b‖) +
        ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) (-Real.sqrt T) T‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b - -Real.sqrt T) / |-T - w.im| ^ 2 +
        ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b - -Real.sqrt T) / |T - w.im| ^ 2) +
        (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) *
          (Real.pi / |w.re - (-Real.sqrt T)|) := by
      simp only [norm_neg]
      exact add_le_add (add_le_add hbt ht) hl
    _ = _ := by
      simp only [sub_neg_eq_add]

lemma centeredCoeffPhi_double_pole_truncation_uniform (M : ℕ) (hM : 2 ≤ M)
    (c w : ℂ) (hw0 : w ≠ 0) (b : ℝ) (hb : 1 ≤ b) (hb3 : b ≤ 3)
    (hw : 0 ≤ w.re) (hwb : w.re < b) (T : ℝ) (hT4 : 4 ≤ T)
    (hTim : 2 * |w.im| ≤ T) (hTre : -w.re < T) :
    ‖vertSeg (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) b T -
        (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhiDeriv M w)‖ ≤
      32 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 +
        ‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * (Real.pi / Real.sqrt T) := by
  have hT1 : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hs1 : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt hT1
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hTpos.le
  have hC : 0 ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) := by positivity
  have hden1 : T / 2 ≤ |T - w.im| := by
    have h1 : T - |w.im| ≤ T - w.im := by linarith [le_abs_self w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hden2 : T / 2 ≤ |-T - w.im| := by
    rw [show -T - w.im = -(T + w.im) by ring, abs_neg]
    have h1 : T - |w.im| ≤ T + w.im := by linarith [neg_abs_le w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hlen : b + Real.sqrt T ≤ 4 * Real.sqrt T := by linarith
  have hratio4sq : (4 * Real.sqrt T) / ((T / 2) ^ 2) =
      16 / (Real.sqrt T) ^ 3 := by
    rw [div_eq_div_iff (by positivity) (pow_ne_zero 3 hs.ne')]
    nlinarith [hsq]
  have hterm1 : ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |T - w.im| ^ 2 ≤
      16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 := by
    calc
      _ ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (4 * Real.sqrt T) / (T / 2) ^ 2 :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hlen hC) (by positivity)
          (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ T / 2) hden1 2)
      _ = (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1)) *
          ((4 * Real.sqrt T) / ((T / 2) ^ 2)) := by ring
      _ = 16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 := by
        rw [hratio4sq]
        ring
  have hterm2 : ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (b + Real.sqrt T) / |-T - w.im| ^ 2 ≤
      16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 := by
    calc
      _ ≤ ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) * (4 * Real.sqrt T) / (T / 2) ^ 2 :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hlen hC) (by positivity)
          (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ T / 2) hden2 2)
      _ = (‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1)) *
          ((4 * Real.sqrt T) / ((T / 2) ^ 2)) := by ring
      _ = 16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 := by
        rw [hratio4sq]
        ring
  have hden : Real.sqrt T ≤ |w.re - (-Real.sqrt T)| := by
    rw [abs_of_pos (by linarith : 0 < w.re - (-Real.sqrt T))]
    linarith
  have hleft : (‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) *
      (Real.pi / |w.re - (-Real.sqrt T)|) ≤
      ‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * (Real.pi / Real.sqrt T) := by
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) hs hden) (by positivity)
  have hbase := centeredCoeffPhi_double_pole_truncation_norm_le M hM c w hw0 b hb hw hwb T
    hT1 (by linarith [le_abs_self w.im]) hTre
  apply hbase.trans
  calc
    _ ≤ (16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 +
        16 * ‖c‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3) +
        ‖c‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * (Real.pi / Real.sqrt T) :=
      add_le_add (add_le_add hterm2 hterm1) hleft
    _ = _ := by ring

lemma continuous_centeredCoeffPhi_vertSeg_kernel (M : ℕ) (c w : ℂ) (k : ℕ)
    {a : ℝ} (ha : a ≠ w.re) (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => c * centeredCoeffPhi M ((a : ℂ) + t * I) /
      (((a : ℂ) + t * I) - w) ^ k) volume (-T) T := by
  have hsw : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t hx
    apply ha
    have hre := congrArg Complex.re hx
    simpa using hre
  have hedge : Continuous (fun t : ℝ => (a : ℂ) + t * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  apply Continuous.intervalIntegrable
  apply Continuous.div
  · exact continuous_const.mul ((continuous_centeredCoeffPhi M).comp hedge)
  · exact (hedge.sub continuous_const).pow k
  · intro t
    exact pow_ne_zero k (sub_ne_zero.mpr (hsw t))

lemma centeredCoeffPhi_pole_sum_truncation_eq {ι : Type*} (S : Finset ι)
    (M : ℕ) (hM : 2 ≤ M) (c w r : ι → ℂ) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (b : ℝ) (hb : 1 ≤ b) (hw : ∀ i ∈ S, 0 ≤ (w i).re)
    (hwb : ∀ i ∈ S, (w i).re < b)
    (hr : ∀ i ∈ S, (k = 1 ∧ r i = c i * centeredCoeffPhi M (w i)) ∨
      (k = 2 ∧ w i ≠ 0 ∧ r i = c i * centeredCoeffPhiDeriv M (w i)))
    (T : ℝ) (hT1 : 1 ≤ T) (hTim : ∀ i ∈ S, |(w i).im| < T)
    (hTre : ∀ i ∈ S, -(w i).re < T)
    (hi : ∀ i ∈ S, IntervalIntegrable
      (fun t : ℝ => c i * centeredCoeffPhi M ((b : ℂ) + t * I) /
        (((b : ℂ) + t * I) - w i) ^ k) volume (-T) T) :
    vertSeg (fun s => ∑ i ∈ S, c i * centeredCoeffPhi M s / (s - w i) ^ k) b T -
        (2 * Real.pi * Complex.I : ℂ) * (∑ i ∈ S, r i) =
      ∑ i ∈ S,
        (-horizSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ k)
            (-T) (-Real.sqrt T) b +
          horizSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ k)
            T (-Real.sqrt T) b +
          vertSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ k)
            (-Real.sqrt T) T) := by
  have heq (i : ι) (hiS : i ∈ S) :
      vertSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ k) b T -
          (2 * Real.pi * Complex.I : ℂ) * r i =
        -horizSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ k)
            (-T) (-Real.sqrt T) b +
          horizSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ k)
            T (-Real.sqrt T) b +
          vertSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ k)
            (-Real.sqrt T) T := by
    have h := centeredCoeffPhi_pole_truncation_eq M hM (c i) (w i) k hk b hb
      (hw i hiS) (hwb i hiS) (r i) (hr i hiS) T hT1 (hTim i hiS) (hTre i hiS)
    rw [h]
    ring
  have hsum : (∑ i ∈ S,
      (vertSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ k) b T -
        (2 * Real.pi * Complex.I : ℂ) * r i)) =
      ∑ i ∈ S,
        (-horizSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ k)
            (-T) (-Real.sqrt T) b +
          horizSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ k)
            T (-Real.sqrt T) b +
          vertSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ k)
            (-Real.sqrt T) T) := by
    exact Finset.sum_congr rfl heq
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [vertSeg_finset_sum S
    (fun i s => c i * centeredCoeffPhi M s / (s - w i) ^ k) b T hi]
  exact hsum

lemma centeredCoeffPhi_simple_pole_sum_truncation_uniform {ι : Type*} (S : Finset ι)
    (M : ℕ) (hM : 2 ≤ M) (c w r : ι → ℂ) (b : ℝ) (hb : 1 ≤ b) (hb3 : b ≤ 3)
    (hw : ∀ i ∈ S, 0 ≤ (w i).re) (hwb : ∀ i ∈ S, (w i).re < b)
    (hr : ∀ i ∈ S, r i = c i * centeredCoeffPhi M (w i))
    (T : ℝ) (hT4 : 4 ≤ T) (hTim : ∀ i ∈ S, 2 * |(w i).im| ≤ T)
    (hTre : ∀ i ∈ S, -(w i).re < T) :
    ‖vertSeg (fun s => ∑ i ∈ S, c i * centeredCoeffPhi M s / (s - w i)) b T -
        (2 * Real.pi * Complex.I : ℂ) * (∑ i ∈ S, r i)‖ ≤
      ∑ i ∈ S,
        (16 * ‖c i‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
          8 * ‖c i‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * Real.sqrt T) := by
  have hT1 : 1 ≤ T := by linarith
  have hstrict (i : ι) (hi : i ∈ S) : |(w i).im| < T := by
    have := hTim i hi
    linarith
  have heq := centeredCoeffPhi_pole_sum_truncation_eq S M hM c w r 1 (Or.inl rfl)
    b hb hw hwb (fun i hi => Or.inl ⟨rfl, hr i hi⟩) T hT1
    hstrict hTre
    (fun i hi => continuous_centeredCoeffPhi_vertSeg_kernel M (c i) (w i) 1
      (ne_of_gt (hwb i hi)) T)
  simp only [pow_one] at heq
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hp := centeredCoeffPhi_pole_truncation_eq M hM (c i) (w i) 1 (Or.inl rfl)
    b hb (hw i hi) (hwb i hi) (r i) (Or.inl ⟨rfl, hr i hi⟩) T hT1
    (hstrict i hi) (hTre i hi)
  simp only [pow_one] at hp
  have hp' : vertSeg (fun s => c i * centeredCoeffPhi M s / (s - w i)) b T -
        (2 * Real.pi * Complex.I : ℂ) * r i =
      (-horizSeg (fun s => c i * centeredCoeffPhi M s / (s - w i))
          (-T) (-Real.sqrt T) b +
        horizSeg (fun s => c i * centeredCoeffPhi M s / (s - w i))
          T (-Real.sqrt T) b) +
        vertSeg (fun s => c i * centeredCoeffPhi M s / (s - w i))
          (-Real.sqrt T) T := by
    rw [hp]
    abel
  rw [← hp', hr i hi]
  exact centeredCoeffPhi_simple_pole_truncation_uniform M hM (c i) (w i) b hb hb3
    (hw i hi) (hwb i hi) T hT4 (hTim i hi) (hTre i hi)

lemma centeredCoeffPhi_double_pole_sum_truncation_uniform {ι : Type*} (S : Finset ι)
    (M : ℕ) (hM : 2 ≤ M) (c w r : ι → ℂ) (b : ℝ) (hb : 1 ≤ b) (hb3 : b ≤ 3)
    (hw : ∀ i ∈ S, 0 ≤ (w i).re) (hwb : ∀ i ∈ S, (w i).re < b)
    (hw0 : ∀ i ∈ S, w i ≠ 0)
    (hr : ∀ i ∈ S, r i = c i * centeredCoeffPhiDeriv M (w i))
    (T : ℝ) (hT4 : 4 ≤ T) (hTim : ∀ i ∈ S, 2 * |(w i).im| ≤ T)
    (hTre : ∀ i ∈ S, -(w i).re < T) :
    ‖vertSeg (fun s => ∑ i ∈ S, c i * centeredCoeffPhi M s / (s - w i) ^ 2) b T -
        (2 * Real.pi * Complex.I : ℂ) * (∑ i ∈ S, r i)‖ ≤
      ∑ i ∈ S,
        (32 * ‖c i‖ * ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 +
          ‖c i‖ * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * (Real.pi / Real.sqrt T)) := by
  have hT1 : 1 ≤ T := by linarith
  have hstrict (i : ι) (hi : i ∈ S) : |(w i).im| < T := by
    have := hTim i hi
    linarith
  have heq := centeredCoeffPhi_pole_sum_truncation_eq S M hM c w r 2 (Or.inr rfl)
    b hb hw hwb (fun i hi => Or.inr ⟨rfl, hw0 i hi, hr i hi⟩) T hT1
    hstrict hTre
    (fun i hi => continuous_centeredCoeffPhi_vertSeg_kernel M (c i) (w i) 2
      (ne_of_gt (hwb i hi)) T)
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hp := centeredCoeffPhi_pole_truncation_eq M hM (c i) (w i) 2 (Or.inr rfl)
    b hb (hw i hi) (hwb i hi) (r i) (Or.inr ⟨rfl, hw0 i hi, hr i hi⟩) T hT1
    (hstrict i hi) (hTre i hi)
  have hp' : vertSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ 2) b T -
        (2 * Real.pi * Complex.I : ℂ) * r i =
      (-horizSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ 2)
          (-T) (-Real.sqrt T) b +
        horizSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ 2)
          T (-Real.sqrt T) b) +
        vertSeg (fun s => c i * centeredCoeffPhi M s / (s - w i) ^ 2)
          (-Real.sqrt T) T := by
    rw [hp]
    abel
  rw [← hp', hr i hi]
  exact centeredCoeffPhi_double_pole_truncation_uniform M hM (c i) (w i) (hw0 i hi)
    b hb hb3 (hw i hi) (hwb i hi) T hT4 (hTim i hi) (hTre i hi)

lemma centeredCoeffPhi_zeroLayer_truncation_uniform (N M : ℕ) (hM : 2 ≤ M)
    (b : ℝ) (hb2 : 2 ≤ b) (hb3 : b ≤ 3) (T : ℝ) (hT4 : 4 ≤ T)
    (hTim : ∀ ρ ∈ zetaZeros, 2 * |ρ.im| ≤ T) :
    ‖vertSeg (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) b T -
        (2 * Real.pi * Complex.I : ℂ) *
          (∑ ρ ∈ zetaZeros,
            ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
              centeredCoeffPhi M (1 + ρ))‖ ≤
      ∑ ρ ∈ zetaZeros,
        (16 * ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ *
            ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
          8 * ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ *
            (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * Real.sqrt T) := by
  have hw : ∀ ρ ∈ zetaZeros, 0 ≤ (1 + ρ).re := by
    intro ρ hρ
    have := (zetaZeros_strip ρ hρ).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hwb : ∀ ρ ∈ zetaZeros, (1 + ρ).re < b := by
    intro ρ hρ
    have hstrip := zetaZeros_strip ρ hρ
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hTre : ∀ ρ ∈ zetaZeros, -(1 + ρ).re < T := by
    intro ρ hρ
    have := hw ρ hρ
    linarith
  have hTim' : ∀ ρ ∈ zetaZeros, 2 * |(1 + ρ).im| ≤ T := by
    intro ρ hρ
    simpa using hTim ρ hρ
  have hcong : (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) =
      (fun s => ∑ ρ ∈ zetaZeros,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          centeredCoeffPhi M s / (s - (1 + ρ))) := by
    funext s
    simp only [tildeD31_zeroLayer, sub_sub, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ρ hρ
    ring
  rw [hcong]
  exact centeredCoeffPhi_simple_pole_sum_truncation_uniform zetaZeros M hM
      (fun ρ => (zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))
      (fun ρ => 1 + ρ)
      (fun ρ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredCoeffPhi M (1 + ρ))
      b (by linarith) hb3 hw hwb (fun _ _ => rfl) T hT4 hTim' hTre

lemma centeredCoeffPhi_rhoLayer_truncation_uniform (N M : ℕ) (hM : 2 ≤ M)
    (b : ℝ) (hb : 1 ≤ b) (hb3 : b ≤ 3) (T : ℝ) (hT4 : 4 ≤ T)
    (hTim : ∀ ρ ∈ zetaZeros, 2 * |ρ.im| ≤ T) :
    ‖vertSeg (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) b T -
        (2 * Real.pi * Complex.I : ℂ) *
          (∑ ρ ∈ zetaZeros,
            (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredCoeffPhi M ρ)‖ ≤
      ∑ ρ ∈ zetaZeros,
        (16 * ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ *
            ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
          8 * ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ *
            (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * Real.sqrt T) := by
  have hw : ∀ ρ ∈ zetaZeros, 0 ≤ ρ.re := fun ρ hρ => (zetaZeros_strip ρ hρ).1.le
  have hwb : ∀ ρ ∈ zetaZeros, ρ.re < b := by
    intro ρ hρ
    have := (zetaZeros_strip ρ hρ).2
    linarith
  have hTre : ∀ ρ ∈ zetaZeros, -ρ.re < T := by
    intro ρ hρ
    have := hw ρ hρ
    linarith
  have hcong : (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) =
      (fun s => ∑ ρ ∈ zetaZeros,
        (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
          centeredCoeffPhi M s / (s - ρ)) := by
    funext s
    simp only [tildeD31_rhoLayer, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ρ hρ
    ring
  rw [hcong]
  exact centeredCoeffPhi_simple_pole_sum_truncation_uniform zetaZeros M hM
    (fun ρ => -(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))
    (fun ρ => ρ)
    (fun ρ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredCoeffPhi M ρ)
    b hb hb3 hw hwb (fun _ _ => rfl) T hT4 hTim hTre

set_option maxHeartbeats 1600000 in
lemma centeredCoeffPhi_explicitPart_truncation_uniform (N M : ℕ) (hM : 2 ≤ M)
    (b : ℝ) (hb2 : 2 < b) (hb3 : b ≤ 3) (T : ℝ) (hT4 : 4 ≤ T) :
    ‖vertSeg (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) b T -
        (2 * Real.pi * Complex.I : ℂ) *
          ((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) *
              centeredCoeffPhi M 2 +
            ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredCoeffPhiDeriv M 2 +
            (g0 : ℂ) * centeredCoeffPhi M 1 +
            (-(constC3 : ℂ) * (M1U (paramP N : ℝ))) * centeredCoeffPhiDeriv M 1)‖ ≤
      16 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
          ‖(g0 : ℂ)‖) * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
      32 * (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
          ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) *
          ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 +
      8 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
          ‖(g0 : ℂ)‖) * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * Real.sqrt T +
      (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
          ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) *
        (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * (Real.pi / Real.sqrt T) := by
  let c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))
  let c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)
  let c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ))
  have hT1 : 1 ≤ T := by linarith
  have hTre2 : -(2 : ℂ).re < T := by norm_num; linarith
  have hTre1 : -(1 : ℂ).re < T := by norm_num; linarith
  have h1 := centeredCoeffPhi_simple_pole_truncation_uniform M hM c1 2 b
    (by linarith) hb3 (by norm_num) hb2 T hT4 (by norm_num; linarith) hTre2
  have h2 := centeredCoeffPhi_double_pole_truncation_uniform M hM c2 2 (by norm_num) b
    (by linarith) hb3 (by norm_num) hb2 T hT4 (by norm_num; linarith) hTre2
  have h3 := centeredCoeffPhi_simple_pole_truncation_uniform M hM (g0 : ℂ) 1 b
    (by linarith) hb3 (by norm_num) (by norm_num; linarith) T hT4 (by norm_num; linarith) hTre1
  have h4 := centeredCoeffPhi_double_pole_truncation_uniform M hM c4 1 (by norm_num) b
    (by linarith) hb3 (by norm_num) (by norm_num; linarith) T hT4 (by norm_num; linarith) hTre1
  have hI1 := continuous_centeredCoeffPhi_vertSeg_kernel M c1 2 1
    (ne_of_gt hb2) T
  have hI2 := continuous_centeredCoeffPhi_vertSeg_kernel M c2 2 2
    (ne_of_gt hb2) T
  have hI3 := continuous_centeredCoeffPhi_vertSeg_kernel M (g0 : ℂ) 1 1
    (ne_of_gt (by linarith : (1 : ℝ) < b)) T
  have hI4 := continuous_centeredCoeffPhi_vertSeg_kernel M c4 1 2
    (ne_of_gt (by linarith : (1 : ℝ) < b)) T
  simp only [pow_one] at hI1 hI3
  have hcong : (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) =
      ((fun s => c1 * centeredCoeffPhi M s / (s - 2)) +
        (fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2)) +
        ((fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1)) +
          (fun s => c4 * centeredCoeffPhi M s / (s - 1) ^ 2)) := by
    funext s
    simp only [tildeD31_explicitPart, Pi.add_apply, add_mul, sub_mul,
      div_mul_eq_mul_div₀, div_eq_mul_inv, mul_inv, inv_pow]
    ring
  rw [hcong]
  change ‖vertSeg (fun s =>
      (c1 * centeredCoeffPhi M s / (s - 2) +
        c2 * centeredCoeffPhi M s / (s - 2) ^ 2) +
        ((g0 : ℂ) * centeredCoeffPhi M s / (s - 1) +
          c4 * centeredCoeffPhi M s / (s - 1) ^ 2)) b T -
      (2 * Real.pi * Complex.I : ℂ) *
        (c1 * centeredCoeffPhi M 2 + c2 * centeredCoeffPhiDeriv M 2 +
          (g0 : ℂ) * centeredCoeffPhi M 1 + c4 * centeredCoeffPhiDeriv M 1)‖ ≤ _
  rw [vertSeg_add _ _ b T (hI1.add hI2) (hI3.add hI4),
    vertSeg_add _ _ b T hI1 hI2, vertSeg_add _ _ b T hI3 hI4]
  calc
    _ = ‖(vertSeg (fun s => c1 * centeredCoeffPhi M s / (s - 2)) b T -
            (2 * Real.pi * Complex.I : ℂ) * (c1 * centeredCoeffPhi M 2)) +
          (vertSeg (fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2) b T -
            (2 * Real.pi * Complex.I : ℂ) * (c2 * centeredCoeffPhiDeriv M 2)) +
          (vertSeg (fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1)) b T -
            (2 * Real.pi * Complex.I : ℂ) * ((g0 : ℂ) * centeredCoeffPhi M 1)) +
          (vertSeg (fun s => c4 * centeredCoeffPhi M s / (s - 1) ^ 2) b T -
            (2 * Real.pi * Complex.I : ℂ) * (c4 * centeredCoeffPhiDeriv M 1))‖ := by
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
    _ = _ := by dsimp only [c1, c2, c4]; ring

noncomputable def centeredCoeffPhiExplicitTruncationBound (N M : ℕ) (b T : ℝ) : ℝ :=
  16 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
      ‖(g0 : ℂ)‖) * ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
  32 * (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
      ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) *
        ((M : ℝ) + 1 / 2) ^ (b - 1) / (Real.sqrt T) ^ 3 +
  8 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
      ‖(g0 : ℂ)‖) * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * Real.sqrt T +
  (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
      ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) *
    (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * (Real.pi / Real.sqrt T)

noncomputable def centeredCoeffPhiZeroTruncationBound (N M : ℕ) (b T : ℝ) : ℝ :=
  ∑ ρ ∈ zetaZeros,
    (16 * ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ *
        ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
      8 * ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ *
        (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * Real.sqrt T)

noncomputable def centeredCoeffPhiRhoTruncationBound (N M : ℕ) (b T : ℝ) : ℝ :=
  ∑ ρ ∈ zetaZeros,
    (16 * ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ *
        ((M : ℝ) + 1 / 2) ^ (b - 1) / Real.sqrt T +
      8 * ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ *
        (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * Real.sqrt T)

noncomputable def centeredCoeffPhiTruncationBound (N M : ℕ) (b T : ℝ) : ℝ :=
  centeredCoeffPhiExplicitTruncationBound N M b T +
    centeredCoeffPhiZeroTruncationBound N M b T +
    centeredCoeffPhiRhoTruncationBound N M b T

set_option maxHeartbeats 2400000 in
lemma centeredCoeffPhi_tildeD31_truncation_uniform (N M : ℕ) (hM : 2 ≤ M)
    (b : ℝ) (hb2 : 2 < b) (hb3 : b ≤ 3) (T : ℝ) (hT4 : 4 ≤ T)
    (hTim : ∀ ρ ∈ zetaZeros, 2 * |ρ.im| ≤ T) :
    ‖vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) b T -
        (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N M‖ ≤
      centeredCoeffPhiTruncationBound N M b T := by
  let c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))
  let c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)
  let c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ))
  have hI1 := continuous_centered_coeff_vertSeg_kernel M c1 2 1
    (ne_of_gt hb2) T
  have hI2 := continuous_centered_coeff_vertSeg_kernel M c2 2 2
    (ne_of_gt hb2) T
  have hI3 := continuous_centered_coeff_vertSeg_kernel M (g0 : ℂ) 1 1
    (ne_of_gt (by linarith : (1 : ℝ) < b)) T
  have hI4 := continuous_centered_coeff_vertSeg_kernel M c4 1 2
    (ne_of_gt (by linarith : (1 : ℝ) < b)) T
  simp only [pow_one] at hI1 hI3
  have hIe : IntervalIntegrable (fun t : ℝ =>
      tildeD31_explicitPart N ((b : ℂ) + t * Complex.I) *
        centeredCoeffPhi M ((b : ℂ) + t * Complex.I)) volume (-T) T := by
    have hcongt : (fun t : ℝ =>
        tildeD31_explicitPart N ((b : ℂ) + t * Complex.I) *
          centeredCoeffPhi M ((b : ℂ) + t * Complex.I)) =
        (fun t : ℝ =>
          (c1 * centeredCoeffPhi M ((b : ℂ) + t * Complex.I) /
              (((b : ℂ) + t * Complex.I) - 2) +
            c2 * centeredCoeffPhi M ((b : ℂ) + t * Complex.I) /
              (((b : ℂ) + t * Complex.I) - 2) ^ 2) +
          ((g0 : ℂ) * centeredCoeffPhi M ((b : ℂ) + t * Complex.I) /
              (((b : ℂ) + t * Complex.I) - 1) +
            c4 * centeredCoeffPhi M ((b : ℂ) + t * Complex.I) /
              (((b : ℂ) + t * Complex.I) - 1) ^ 2)) := by
      funext t
      simp only [tildeD31_explicitPart, Pi.add_apply, add_mul, sub_mul,
        div_mul_eq_mul_div₀, div_eq_mul_inv, mul_inv, inv_pow]
      ring
    rw [hcongt]
    exact (hI1.add hI2).add (hI3.add hI4)
  have hIz : IntervalIntegrable (fun t : ℝ =>
      tildeD31_zeroLayer N ((b : ℂ) + t * Complex.I) *
        centeredCoeffPhi M ((b : ℂ) + t * Complex.I)) volume (-T) T := by
    have hcongt : (fun t : ℝ =>
        tildeD31_zeroLayer N ((b : ℂ) + t * Complex.I) *
          centeredCoeffPhi M ((b : ℂ) + t * Complex.I)) =
        (fun t : ℝ => ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
            centeredCoeffPhi M ((b : ℂ) + t * Complex.I) /
              (((b : ℂ) + t * Complex.I) - (1 + ρ))) := by
      funext t
      simp only [tildeD31_zeroLayer, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [show (b : ℂ) + t * Complex.I - 1 - ρ =
        (b : ℂ) + t * Complex.I - (1 + ρ) by ring, div_mul_eq_mul_div₀]
    rw [hcongt]
    apply Continuous.intervalIntegrable
    apply continuous_finset_sum
    intro ρ hρ
    have hstrip := zetaZeros_strip ρ hρ
    convert continuous_centered_coeff_vertSeg_kernel_func M
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (1 + ρ) 1 (a := b)
      (by simp only [Complex.add_re, Complex.one_re]; linarith) using 1 <;> norm_num
  have hIr : IntervalIntegrable (fun t : ℝ =>
      tildeD31_rhoLayer N ((b : ℂ) + t * Complex.I) *
        centeredCoeffPhi M ((b : ℂ) + t * Complex.I)) volume (-T) T := by
    have hcongt : (fun t : ℝ =>
        tildeD31_rhoLayer N ((b : ℂ) + t * Complex.I) *
          centeredCoeffPhi M ((b : ℂ) + t * Complex.I)) =
        (fun t : ℝ => ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
            centeredCoeffPhi M ((b : ℂ) + t * Complex.I) /
              (((b : ℂ) + t * Complex.I) - ρ)) := by
      funext t
      simp only [tildeD31_rhoLayer, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [div_mul_eq_mul_div₀]
    rw [hcongt]
    apply Continuous.intervalIntegrable
    apply continuous_finset_sum
    intro ρ hρ
    have hstrip := zetaZeros_strip ρ hρ
    convert continuous_centered_coeff_vertSeg_kernel_func M
      (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) ρ 1 (a := b)
      (by linarith) using 1 <;> norm_num
  have he : ‖vertSeg (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) b T -
        (2 * Real.pi * Complex.I : ℂ) *
          ((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) *
              centeredCoeffPhi M 2 +
            ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredCoeffPhiDeriv M 2 +
            (g0 : ℂ) * centeredCoeffPhi M 1 +
            (-(constC3 : ℂ) * (M1U (paramP N : ℝ))) * centeredCoeffPhiDeriv M 1)‖ ≤
      centeredCoeffPhiExplicitTruncationBound N M b T := by
    exact centeredCoeffPhi_explicitPart_truncation_uniform N M hM b hb2 hb3 T hT4
  have hz : ‖vertSeg (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) b T -
        (2 * Real.pi * Complex.I : ℂ) *
          (∑ ρ ∈ zetaZeros,
            ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
              centeredCoeffPhi M (1 + ρ))‖ ≤
      centeredCoeffPhiZeroTruncationBound N M b T := by
    exact centeredCoeffPhi_zeroLayer_truncation_uniform N M hM b (by linarith) hb3 T hT4 hTim
  have hr : ‖vertSeg (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) b T -
        (2 * Real.pi * Complex.I : ℂ) *
          (∑ ρ ∈ zetaZeros,
            (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredCoeffPhi M ρ)‖ ≤
      centeredCoeffPhiRhoTruncationBound N M b T := by
    exact centeredCoeffPhi_rhoLayer_truncation_uniform N M hM b (by linarith) hb3 T hT4 hTim
  have hcong : (fun s => tildeD31 N s * centeredCoeffPhi M s) =
      (fun s =>
        (tildeD31_explicitPart N s * centeredCoeffPhi M s +
          tildeD31_zeroLayer N s * centeredCoeffPhi M s) +
        tildeD31_rhoLayer N s * centeredCoeffPhi M s) := by
    funext s
    rw [tildeD31_layer_decomp]
    ring
  rw [hcong]
  change ‖vertSeg (fun s =>
      (tildeD31_explicitPart N s * centeredCoeffPhi M s +
        tildeD31_zeroLayer N s * centeredCoeffPhi M s) +
      tildeD31_rhoLayer N s * centeredCoeffPhi M s) b T -
      (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N M‖ ≤ _
  rw [vertSeg_add _ _ b T (hIe.add hIz) hIr, vertSeg_add _ _ b T hIe hIz]
  calc
    _ = ‖(vertSeg (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) b T -
            (2 * Real.pi * Complex.I : ℂ) *
              ((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) *
                  centeredCoeffPhi M 2 +
                ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredCoeffPhiDeriv M 2 +
                (g0 : ℂ) * centeredCoeffPhi M 1 +
                (-(constC3 : ℂ) * (M1U (paramP N : ℝ))) * centeredCoeffPhiDeriv M 1)) +
          (vertSeg (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) b T -
            (2 * Real.pi * Complex.I : ℂ) *
              (∑ ρ ∈ zetaZeros,
                ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
                  centeredCoeffPhi M (1 + ρ))) +
          (vertSeg (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) b T -
            (2 * Real.pi * Complex.I : ℂ) *
              (∑ ρ ∈ zetaZeros,
                (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredCoeffPhi M ρ))‖ := by
      congr 1
      unfold centeredCoeffPhiResidue
      ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add he hz)) hr)
    _ = _ := rfl

noncomputable def centeredCoeffPhiTruncationConstant : ℝ :=
  1 + (zetaZeros.card : ℝ) + |constC0| + |constC3| + |g0| +
    ∑ ρ ∈ zetaZeros, (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ + |constC3| * ‖(zetaZeroMult ρ : ℂ)‖)

lemma centeredCoeffPhiTruncationBound_eventually_le (N M : ℕ) (hM : 2 ≤ M)
    (hMU : ‖(M1U (paramP N : ℝ) : ℂ)‖ ≤ 1) (hL1 : 1 ≤ Real.log (N : ℝ))
    (b : ℝ) (hb2 : 2 ≤ b) (hb3 : b ≤ 3) (T : ℝ) (hT4 : 4 ≤ T) :
    centeredCoeffPhiTruncationBound N M b T ≤
      128 * centeredCoeffPhiTruncationConstant ^ 2 * ((M : ℝ) + 1 / 2) ^ (b - 1) /
          Real.sqrt T +
        128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * Real.sqrt T := by
  let A : ℝ := centeredCoeffPhiTruncationConstant
  have hsum0 : 0 ≤ ∑ ρ ∈ zetaZeros,
      (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ + |constC3| * ‖(zetaZeroMult ρ : ℂ)‖) := by
    positivity
  have hcard0 : (0 : ℝ) ≤ (zetaZeros.card : ℝ) := by positivity
  have habs0 : 0 ≤ |constC0| + |constC3| + |g0| := by positivity
  have hbase0 : 0 ≤ 1 + (zetaZeros.card : ℝ) + |constC0| + |constC3| + |g0| := by
    positivity
  have hAbase : 1 + |constC0| + |constC3| + |g0| ≤ A := by
    dsimp [A, centeredCoeffPhiTruncationConstant]
    linarith
  have hAsum : (∑ ρ ∈ zetaZeros,
      (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ + |constC3| * ‖(zetaZeroMult ρ : ℂ)‖)) ≤ A := by
    calc
      _ ≤ (1 + (zetaZeros.card : ℝ) + |constC0| + |constC3| + |g0|) +
          ∑ ρ ∈ zetaZeros,
            (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ + |constC3| * ‖(zetaZeroMult ρ : ℂ)‖) :=
        le_add_of_nonneg_left hbase0
      _ = A := by dsimp [A, centeredCoeffPhiTruncationConstant]
  have hA0 : 0 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hAcard : (zetaZeros.card : ℝ) ≤ A := by
    dsimp [A, centeredCoeffPhiTruncationConstant]
    linarith [hcard0, hsum0, abs_nonneg constC0, abs_nonneg constC3, abs_nonneg g0]
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hLcast : (1 : ℝ) ≤ |Real.log (N : ℝ)| := by
    rw [abs_of_pos hLpos]
    exact hL1
  have hc1 : ‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ ≤ A := by
    calc
      _ = ‖(M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)‖ := norm_neg _
      _ ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ) / (logN N : ℂ)‖ :=
        norm_add_le _ _
      _ ≤ 1 + |constC0| := by
        apply add_le_add hMU
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
        simpa [logN] using div_le_div_of_nonneg_left (abs_nonneg (constC0 : ℝ))
          (by norm_num : (0 : ℝ) < 1) hLcast
      _ ≤ A := by
        have h : 1 + |constC0| ≤ 1 + |constC0| + |constC3| + |g0| := by
          linarith [abs_nonneg constC3, abs_nonneg g0]
        exact h.trans hAbase
  have hc1base : ‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ ≤
      1 + |constC0| := by
    calc
      _ = ‖(M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)‖ := norm_neg _
      _ ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ) / (logN N : ℂ)‖ :=
        norm_add_le _ _
      _ ≤ 1 + |constC0| := by
        apply add_le_add hMU
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
        simpa [logN] using div_le_div_of_nonneg_left (abs_nonneg (constC0 : ℝ))
          (by norm_num : (0 : ℝ) < 1) hLcast
  have hc2 : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ ≤ 1 := by
    have hLnorm' : 0 < |Real.log (N : ℝ)| := by
      rw [abs_of_pos hLpos]
      exact hLpos
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
    have hMUnorm : |M1U (paramP N : ℝ)| ≤ 1 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      exact hMU
    change |M1U (paramP N : ℝ)| / |Real.log (N : ℝ)| ≤ 1
    apply (div_le_one hLnorm').mpr
    calc
      |M1U (paramP N : ℝ)| ≤ 1 := hMUnorm
      _ ≤ |Real.log (N : ℝ)| := hLcast
  have hc4 : ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖ ≤ |constC3| := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left hMU (abs_nonneg (constC3 : ℝ))
  have hg : ‖(g0 : ℂ)‖ = |g0| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hcs : ‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
      ‖(g0 : ℂ)‖ ≤ A := by
    rw [hg]
    calc
      _ ≤ 1 + |constC0| + |g0| := add_le_add hc1base le_rfl
      _ ≤ A := by linarith [abs_nonneg constC3]
  have hcd : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
      ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖ ≤ A := by
    calc
      _ ≤ 1 + |constC3| := add_le_add hc2 hc4
      _ ≤ A := by linarith [abs_nonneg constC0, abs_nonneg g0]
  have hρ : ∀ ρ ∈ zetaZeros, ρ ≠ 0 := by
    intro ρ hρ h0
    have hstrip := zetaZeros_strip ρ hρ
    rw [h0] at hstrip
    simp at hstrip
  have hz : (∑ ρ ∈ zetaZeros,
      ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖) ≤ A := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ + |constC3| * ‖(zetaZeroMult ρ : ℂ)‖) := by
        apply Finset.sum_le_sum
        intro ρ hmem
        have hρ0 := hρ ρ hmem
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        change ‖(zetaZeroMult ρ : ℂ)‖ / (|Real.log (N : ℝ)| * ‖ρ‖) ≤ _
        have hden : ‖ρ‖ ≤ |Real.log (N : ℝ)| * ‖ρ‖ := by
          nlinarith [norm_pos_iff.mpr hρ0]
        calc
          _ ≤ ‖(zetaZeroMult ρ : ℂ)‖ / (|Real.log (N : ℝ)| * ‖ρ‖) := le_rfl
          _ ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ :=
            div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr hρ0) hden
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      _ ≤ A := hAsum
  have hr : (∑ ρ ∈ zetaZeros, ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖) ≤ A := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ + |constC3| * ‖(zetaZeroMult ρ : ℂ)‖) := by
        apply Finset.sum_le_sum
        intro ρ hmem
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have hnon : 0 ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ := by positivity
        linarith
      _ ≤ A := hAsum
  let Q : ℝ := ((M : ℝ) + 1 / 2) ^ (b - 1)
  let S : ℝ := Real.sqrt T
  let E : ℝ := (3 / 2 : ℝ) ^ (-S - 1)
  have hT0 : 0 ≤ T := by linarith
  have hS0 : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hS2 : 2 ≤ S := by
    have hsq : S ^ 2 = T := Real.sq_sqrt hT0
    nlinarith
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg (by positivity) _
  have hE0 : 0 ≤ E := Real.rpow_nonneg (by norm_num) _
  have hE1 : E ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hS1 : 1 ≤ S := by linarith
  have hinvS : 1 / S ≤ 1 := (div_le_one hS0).mpr hS1
  have hinvS3 : 1 / S ^ 3 ≤ 1 / S := by
    have hS3 : S ≤ S ^ 3 := by
      calc
        S = S * 1 := by ring
        _ ≤ S * S ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hS0.le
        _ = S ^ 3 := by ring
    exact (div_le_div_iff₀ (by positivity) hS0).mpr (by simpa using hS3)
  have hpi : Real.pi ≤ 4 := by
    have h := Real.pi_lt_four
    linarith
  have hExp : centeredCoeffPhiExplicitTruncationBound N M b T ≤
      48 * A * Q / S + 12 * A * E * S := by
    unfold centeredCoeffPhiExplicitTruncationBound
    change 16 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
        ‖(g0 : ℂ)‖) * Q / S +
      32 * (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
        ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) * Q / S ^ 3 +
      8 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
        ‖(g0 : ℂ)‖) * E * S +
      (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
        ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) * E * (Real.pi / S) ≤ _
    have h1 := mul_le_mul_of_nonneg_right hcs (div_nonneg hQ0 hS0.le)
    have h2 := mul_le_mul_of_nonneg_right hcd (div_nonneg hQ0 (by positivity : 0 ≤ S ^ 3))
    have h3 := mul_le_mul_of_nonneg_right hcs (mul_nonneg hE0 hS0.le)
    have h4 := mul_le_mul_of_nonneg_right hcd (mul_nonneg hE0 (div_nonneg Real.pi_pos.le hS0.le))
    have h1' : 16 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
          ‖(g0 : ℂ)‖) * Q / S ≤ 16 * A * Q / S := by gcongr
    have h3' : 8 * (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ +
          ‖(g0 : ℂ)‖) * E * S ≤ 8 * A * E * S := by gcongr
    have h2' : 32 * (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
        ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) * Q / S ^ 3 ≤
        32 * A * Q / S := by
      calc
        _ ≤ 32 * A * Q / S ^ 3 := by gcongr
        _ ≤ 32 * A * Q / S := by
          have hh := mul_le_mul_of_nonneg_left hinvS3 (show 0 ≤ 32 * A * Q by positivity)
          simpa [div_eq_mul_inv, mul_assoc] using hh
    have h4' : (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ +
        ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) * E * (Real.pi / S) ≤
        4 * A * E * S := by
      calc
        _ ≤ A * E * (Real.pi / S) := by gcongr
        _ ≤ A * E * (4 / S) := by gcongr
        _ ≤ A * E * (4 * S) := by
          have hh : 4 / S ≤ 4 * S := by
            rw [div_le_iff₀ hS0]
            nlinarith [sq_nonneg (S - 1)]
          exact mul_le_mul_of_nonneg_left hh (mul_nonneg hA0 hE0)
        _ = _ := by ring
    calc
      _ ≤ 16 * A * Q / S +
          32 * A * Q / S + 8 * A * E * S + 4 * A * E * S :=
        add_le_add (add_le_add (add_le_add h1' h2') h3') h4'
      _ = 48 * A * Q / S + 12 * A * E * S := by ring
  have hZero : centeredCoeffPhiZeroTruncationBound N M b T ≤
      16 * A ^ 2 * Q / S + 8 * A ^ 2 * E * S := by
    unfold centeredCoeffPhiZeroTruncationBound
    calc
      _ ≤ ∑ ρ ∈ zetaZeros, (16 * A * Q / S + 8 * A * E * S) := by
        apply Finset.sum_le_sum
        intro ρ hmem
        have ha : ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ ≤ A :=
          (Finset.single_le_sum (f := fun i => ‖(zetaZeroMult i : ℂ) / ((logN N : ℂ) * i)‖)
            (fun i hi => norm_nonneg _) hmem).trans hz
        gcongr
      _ = (zetaZeros.card : ℝ) * (16 * A * Q / S + 8 * A * E * S) := by
        simp [nsmul_eq_mul]
        ring
      _ ≤ A * (16 * A * Q / S + 8 * A * E * S) :=
        mul_le_mul_of_nonneg_right hAcard (by positivity)
      _ = _ := by ring
  have hRho : centeredCoeffPhiRhoTruncationBound N M b T ≤
      16 * A ^ 2 * Q / S + 8 * A ^ 2 * E * S := by
    unfold centeredCoeffPhiRhoTruncationBound
    calc
      _ ≤ ∑ ρ ∈ zetaZeros, (16 * A * Q / S + 8 * A * E * S) := by
        apply Finset.sum_le_sum
        intro ρ hmem
        have ha : ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ ≤ A :=
          (Finset.single_le_sum (f := fun i => ‖-(constC3 : ℂ) * (zetaZeroMult i : ℂ)‖)
            (fun i hi => norm_nonneg _) hmem).trans hr
        gcongr
      _ = (zetaZeros.card : ℝ) * (16 * A * Q / S + 8 * A * E * S) := by
        simp [nsmul_eq_mul]
        ring
      _ ≤ A * (16 * A * Q / S + 8 * A * E * S) :=
        mul_le_mul_of_nonneg_right hAcard (by positivity)
      _ = _ := by ring
  have hA_sq : A ≤ A ^ 2 := by nlinarith
  have hExp2 : centeredCoeffPhiExplicitTruncationBound N M b T ≤
      48 * A ^ 2 * Q / S + 12 * A ^ 2 * E * S := by
    calc
      _ ≤ 48 * A * Q / S + 12 * A * E * S := hExp
      _ ≤ _ := by gcongr
  change centeredCoeffPhiExplicitTruncationBound N M b T +
      centeredCoeffPhiZeroTruncationBound N M b T +
      centeredCoeffPhiRhoTruncationBound N M b T ≤ 128 * A ^ 2 * Q / S + 128 * A ^ 2 * E * S
  calc
    _ ≤ (48 * A ^ 2 * Q / S + 12 * A ^ 2 * E * S) +
        (16 * A ^ 2 * Q / S + 8 * A ^ 2 * E * S) +
        (16 * A ^ 2 * Q / S + 8 * A ^ 2 * E * S) := add_le_add (add_le_add hExp2 hZero) hRho
    _ = 80 * A ^ 2 * Q / S + 28 * A ^ 2 * E * S := by ring
    _ ≤ 128 * A ^ 2 * Q / S + 128 * A ^ 2 * E * S := by gcongr <;> norm_num

lemma centeredCoeffPhiTruncationConstant_pos : 0 < centeredCoeffPhiTruncationConstant := by
  unfold centeredCoeffPhiTruncationConstant
  positivity

lemma rpow_three_halves_mul_sqrt_le_two {S : ℝ} (hS : 2 ≤ S) :
    (3 / 2 : ℝ) ^ (-S - 1) * S ≤ 2 := by
  have hbase : (1 : ℝ) ≤ 3 / 2 := by norm_num
  have hfloor : (Nat.floor S : ℝ) ≤ S := Nat.floor_le (by linarith)
  have hb := one_add_mul_le_pow (a := (1 / 2 : ℝ)) (by norm_num) (Nat.floor S)
  have hb' : 1 + (Nat.floor S : ℝ) * (1 / 2 : ℝ) ≤ (1 + (1 / 2 : ℝ)) ^ Nat.floor S := hb
  have hmono : (3 / 2 : ℝ) ^ (Nat.floor S : ℝ) ≤ (3 / 2 : ℝ) ^ S := by
    simpa only [Real.rpow_natCast] using
      (Real.rpow_le_rpow_of_exponent_le hbase hfloor)
  have hlower : S / 2 ≤ (3 / 2 : ℝ) ^ S := by
    calc
      S / 2 ≤ 1 + (Nat.floor S : ℝ) * (1 / 2 : ℝ) := by
        have := Nat.lt_floor_add_one S
        linarith
      _ ≤ (1 + (1 / 2 : ℝ)) ^ Nat.floor S := hb'
      _ = (3 / 2 : ℝ) ^ (Nat.floor S : ℝ) := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ S := hmono
  have hpowpos : 0 < (3 / 2 : ℝ) ^ S := Real.rpow_pos_of_pos (by norm_num) _
  have hE : (3 / 2 : ℝ) ^ (-S - 1) ≤ ((3 / 2 : ℝ) ^ S)⁻¹ := by
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
  have hinv : ((3 / 2 : ℝ) ^ S)⁻¹ ≤ 2 / S := by
    rw [← one_div, div_le_div_iff₀ hpowpos (by linarith)]
    nlinarith
  calc
    (3 / 2 : ℝ) ^ (-S - 1) * S ≤ ((3 / 2 : ℝ) ^ S)⁻¹ * S :=
      mul_le_mul_of_nonneg_right hE (by linarith)
    _ ≤ (2 / S) * S := mul_le_mul_of_nonneg_right hinv (by linarith)
    _ = 2 := by field_simp

lemma tendsto_log_natCast_div_self :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

lemma normalized_paper_bound_aux (A Q E S L n : ℝ) (hA : 0 < A) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 9 / 4 * n ^ 2) (hS : n ^ 2 ≤ S) (hS2 : 2 ≤ S)
    (hES : E * S ≤ 2) (hn : 0 < n) (hL : 0 < L) :
    (128 * A ^ 2 * Q / S + 128 * A ^ 2 * E * S) / (n / L) ≤
      544 * A ^ 2 * L / n := by
  have hS0 : 0 < S := by linarith
  have hfrac : Q / S ≤ 9 / 4 := by
    calc
      Q / S ≤ (9 / 4 * n ^ 2) / S := div_le_div_of_nonneg_right hQ hS0.le
      _ ≤ (9 / 4 * n ^ 2) / n ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hS
      _ = 9 / 4 := by field_simp
  have hLn : 0 ≤ L / n := by positivity
  calc
    (128 * A ^ 2 * Q / S + 128 * A ^ 2 * E * S) / (n / L) =
        128 * A ^ 2 * (Q / S) * (L / n) + 128 * A ^ 2 * (E * S) * (L / n) := by
      field_simp
    _ ≤ 128 * A ^ 2 * (9 / 4) * (L / n) + 128 * A ^ 2 * 2 * (L / n) := by
      gcongr
    _ = 544 * A ^ 2 * L / n := by ring

lemma paper_power_bounds_aux (N M : ℕ) (hN : 2 < N) (hM : 2 ≤ M) (hMN : M ≤ N)
    (heps0 : 0 ≤ perronEps N) (heps1 : perronEps N ≤ 1) :
    let b := 2 + perronEps N / 2
    let T := (N : ℝ) ^ (4 + perronEps N)
    (((M : ℝ) + 1 / 2) ^ (b - 1) ≤ 9 / 4 * (N : ℝ) ^ 2) ∧
      ((N : ℝ) ^ 2 ≤ Real.sqrt T) ∧ (2 ≤ Real.sqrt T) := by
  dsimp only
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hMR : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
  have hbase1 : (1 : ℝ) ≤ (M : ℝ) + 1 / 2 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hbaseN : (M : ℝ) + 1 / 2 ≤ 3 / 2 * (N : ℝ) := by linarith
  have hexp : (2 + perronEps N / 2) - 1 ≤ 2 := by linarith
  have hQ : ((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) ≤
      ((M : ℝ) + 1 / 2) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase1 hexp
  have hbase2 : ((M : ℝ) + 1 / 2) ^ (2 : ℝ) ≤ (3 / 2 * (N : ℝ)) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hbaseN (by norm_num)
  have hS : Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) =
      (N : ℝ) ^ ((4 + perronEps N) / 2) := by
    calc
      _ = ((N : ℝ) ^ (4 + perronEps N)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = (N : ℝ) ^ ((4 + perronEps N) * (1 / 2 : ℝ)) := (Real.rpow_mul hN0.le _ _).symm
      _ = _ := by congr 1; ring
  have hSge : (N : ℝ) ^ 2 ≤ Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) := by
    rw [hS]
    have hh : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ ((4 + perronEps N) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN1R (by linarith : (2 : ℝ) ≤ (4 + perronEps N) / 2)
    calc
      (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast N 2).symm
      _ ≤ _ := hh
  have hS2 : (2 : ℝ) ≤ Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    exact hN2.trans hSge
  have hQnat : ((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) ≤
      ((M : ℝ) + 1 / 2) ^ (2 : ℕ) := by
    calc
      _ ≤ ((M : ℝ) + 1 / 2) ^ (2 : ℝ) := hQ
      _ = _ := Real.rpow_natCast _ 2
  have hbase2nat : ((M : ℝ) + 1 / 2) ^ (2 : ℕ) ≤ (3 / 2 * (N : ℝ)) ^ (2 : ℕ) := by
    calc
      _ = ((M : ℝ) + 1 / 2) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ (3 / 2 * (N : ℝ)) ^ (2 : ℝ) := hbase2
      _ = _ := Real.rpow_natCast _ 2
  refine ⟨?_, hSge, hS2⟩
  calc
    _ ≤ ((M : ℝ) + 1 / 2) ^ 2 := hQnat
    _ ≤ (3 / 2 * (N : ℝ)) ^ 2 := hbase2nat
    _ = 9 / 4 * (N : ℝ) ^ 2 := by norm_num [mul_pow, div_pow]

lemma centeredCoeffPhiTruncationBound_paper_eventually :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 2 ≤ M →
      centeredCoeffPhiTruncationBound N M (2 + perronEps N / 2)
        ((N : ℝ) ^ (4 + perronEps N)) ≤
        128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) /
            Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) +
        128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (3 / 2 : ℝ) ^ (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) - 1) *
          Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hMlim : Tendsto (fun N : ℕ => M1U (paramP N : ℝ)) atTop (nhds 0) :=
    M1U_tendsto_zero_real.comp arcCutoff_tendsto_atTop
  have hMabs : Tendsto (fun N : ℕ => |M1U (paramP N : ℝ)|) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.norm_eq_abs, abs_zero] using
      (continuous_abs.tendsto (0 : ℝ)).comp hMlim
  filter_upwards [hLinf.eventually (eventually_ge_atTop (1 : ℝ)),
    hMabs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_perronEps_pos, eventually_perronEps_lt_one,
    eventually_gt_atTop (2 : ℕ)] with N hL1 hMsmall hepspos hepslt hN2
  intro M hM
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hMU : ‖(M1U (paramP N : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hMsmall.le
  have hN4 : (4 : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := by
    have hNsq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN4nat : (4 : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
      nlinarith [sq_nonneg ((N : ℝ) ^ 2 - 4)]
    calc
      (4 : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := hN4nat
      _ = (N : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast N 4).symm
  simpa only [mul_div_assoc] using
    (centeredCoeffPhiTruncationBound_eventually_le N M hM hMU hL1
      (2 + perronEps N / 2) (by linarith) (by linarith)
      ((N : ℝ) ^ (4 + perronEps N))
      (hN4.trans (Real.rpow_le_rpow_of_exponent_le hN1R
        (by linarith : (4 : ℝ) ≤ 4 + perronEps N))))

lemma zetaZeros_im_abs_le_trunc {ρ : ℂ} (hρ : ρ ∈ zetaZeros) :
    |ρ.im| ≤ zetaTruncRadius := by
  have hmem : ρ ∈ Goldbach.zetaZerosUpTo zetaTruncRadius := hρ
  have hbox := (Goldbach.mem_zetaZerosUpTo.mp hmem).2.2
  exact abs_le.mpr hbox

lemma eventually_zetaZeros_height_le {T : ℕ → ℝ}
    (hT : ∀ᶠ N : ℕ in atTop, 40 ≤ T N) :
    ∀ᶠ N : ℕ in atTop, ∀ ρ ∈ zetaZeros, 2 * |ρ.im| ≤ T N := by
  filter_upwards [hT] with N hN
  intro ρ hρ
  have h := zetaZeros_im_abs_le_trunc hρ
  dsimp [zetaTruncRadius] at h
  linarith

lemma centeredCoeffPhiTruncationBound_paper_normalized_eventually (M : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ N : ℕ in atTop, M ≤ N →
      centeredCoeffPhiTruncationBound N M (2 + perronEps N / 2)
          ((N : ℝ) ^ (4 + perronEps N)) / ((N : ℝ) / Real.log (N : ℝ)) ≤
        544 * centeredCoeffPhiTruncationConstant ^ 2 * (Real.log (N : ℝ) / (N : ℝ)) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop M, centeredCoeffPhiTruncationBound_paper_eventually,
    eventually_perronEps_pos, eventually_perronEps_lt_one,
    eventually_gt_atTop (2 : ℕ), hLinf.eventually (eventually_ge_atTop (1 : ℝ))]
    with N hMN hbound hepspos hepslt hN2 hL1
  intro _
  have hpow := paper_power_bounds_aux N M hN2 hM hMN.le hepspos.le hepslt.le
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < Real.log (N : ℝ) := by linarith
  have hden : 0 < (N : ℝ) / Real.log (N : ℝ) := div_pos hn hL
  have hES := rpow_three_halves_mul_sqrt_le_two hpow.2.2
  have hQ0 : 0 ≤ ((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) :=
    Real.rpow_nonneg (by positivity) _
  calc
    _ ≤ (128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) /
            Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) +
        128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (3 / 2 : ℝ) ^ (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) - 1) *
          Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) /
          ((N : ℝ) / Real.log (N : ℝ)) :=
      div_le_div_of_nonneg_right (hbound M hM) hden.le
    _ ≤ 544 * centeredCoeffPhiTruncationConstant ^ 2 * Real.log (N : ℝ) / (N : ℝ) := by
      simpa only [mul_div_assoc] using
        (normalized_paper_bound_aux centeredCoeffPhiTruncationConstant
          (((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1))
          ((3 / 2 : ℝ) ^ (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) - 1))
          (Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) (Real.log (N : ℝ)) (N : ℝ)
          centeredCoeffPhiTruncationConstant_pos hQ0 hpow.1 hpow.2.1 hpow.2.2 hES hn hL)
    _ = _ := by ring

theorem centeredCoeffPhi_tildeD31_truncation_tendsto_zero (M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun N : ℕ =>
      ‖vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) (2 + perronEps N / 2)
          ((N : ℝ) ^ (4 + perronEps N)) -
        (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N M‖ /
        ((N : ℝ) / Real.log (N : ℝ))) atTop (nhds 0) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hT40 : ∀ᶠ N : ℕ in atTop,
      40 ≤ (N : ℝ) ^ (4 + perronEps N) := by
    filter_upwards [eventually_gt_atTop (2 : ℕ), eventually_perronEps_pos]
      with N hN hepspos
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hNsq : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN4nat : (81 : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
      nlinarith [sq_nonneg ((N : ℝ) ^ 2 - 9)]
    calc
      (40 : ℝ) ≤ 81 := by norm_num
      _ ≤ (N : ℝ) ^ (4 : ℕ) := hN4nat
      _ = (N : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast N 4).symm
      _ ≤ (N : ℝ) ^ (4 + perronEps N) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hheight := eventually_zetaZeros_height_le hT40
  have hlim : Tendsto (fun N : ℕ =>
      544 * centeredCoeffPhiTruncationConstant ^ 2 * (Real.log (N : ℝ) / (N : ℝ)))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_log_natCast_div_self)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℕ),
      hLinf.eventually (eventually_ge_atTop (1 : ℝ))] with N hN hL
    exact div_nonneg (norm_nonneg _) (div_nonneg (Nat.cast_nonneg N) (by linarith))
  · filter_upwards [eventually_gt_atTop M,
      centeredCoeffPhiTruncationBound_paper_normalized_eventually M hM,
      centeredCoeffPhiTruncationBound_paper_eventually, hheight,
      eventually_perronEps_pos, eventually_perronEps_lt_one,
      eventually_gt_atTop (2 : ℕ), hLinf.eventually (eventually_ge_atTop (1 : ℝ))]
      with N hMN hnorm hbound hheight' hepspos hepslt hN2 hL1
    have hMNle : M ≤ N := Nat.le_of_lt hMN
    have hpow := paper_power_bounds_aux N M hN2 hM hMNle hepspos.le hepslt.le
    have hT0 : 0 ≤ (N : ℝ) ^ (4 + perronEps N) := Real.rpow_nonneg (by positivity) _
    have hT4 : (4 : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) := by
      have hsq := Real.sq_sqrt hT0
      nlinarith [hpow.2.2]
    have huniform := centeredCoeffPhi_tildeD31_truncation_uniform N M hM
      (2 + perronEps N / 2) (by linarith) (by linarith)
      ((N : ℝ) ^ (4 + perronEps N)) hT4 hheight'
    have hden : 0 < (N : ℝ) / Real.log (N : ℝ) := by
      apply div_pos
      · exact_mod_cast (by omega : 0 < N)
      · linarith
    calc
      _ ≤ centeredCoeffPhiTruncationBound N M (2 + perronEps N / 2)
          ((N : ℝ) ^ (4 + perronEps N)) / ((N : ℝ) / Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_right huniform hden.le
      _ ≤ _ := hnorm hMNle

end
