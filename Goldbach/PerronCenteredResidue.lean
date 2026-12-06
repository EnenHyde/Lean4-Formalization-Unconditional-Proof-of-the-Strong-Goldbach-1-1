import Goldbach.PerronCenteredEstimate

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

noncomputable def centeredResiduePhiDeriv (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
    (kappa N k : ℂ) *
      (((((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s
          * Complex.log (((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ)
        - (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s
          * Complex.log (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ)) * s
        - ((((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s
          - (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s)) / s ^ 2

lemma hasDerivAt_centeredResiduePhi (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (centeredResiduePhi N) (centeredResiduePhiDeriv N s) s := by
  have hfun : centeredResiduePhi N = fun s : ℂ =>
      ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N k : ℂ) *
          ((((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s
            - (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s) / s := by
    funext s
    unfold centeredResiduePhi
    rw [centeredPerronNum_eq_Icc, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
    have hM : 1 / 2 < (N : ℝ) + (k : ℝ) := by linarith
    rw [perronNum_eq_cpow _ (by linarith), perronNum_eq_cpow _ (by linarith)]
  rw [hfun]
  unfold centeredResiduePhiDeriv
  apply HasDerivAt.fun_sum
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  have hk1 : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
  have hM : 1 / 2 < (N : ℝ) + (k : ℝ) := by linarith
  have ha : 0 < (N : ℝ) + (k : ℝ) + 1 / 2 := by linarith
  have hb : 0 < (N : ℝ) + (k : ℝ) - 1 / 2 := by linarith
  have hA : HasDerivAt (fun z : ℂ => (((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ z)
      ((((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ s
        * Complex.log (((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ)) s := by
    simpa using (hasDerivAt_id' (x := s)).const_cpow
      (c := (((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ)) (Or.inl (by exact_mod_cast ha.ne'))
  have hB : HasDerivAt (fun z : ℂ => (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ) ^ z)
      ((((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ) ^ s
        * Complex.log (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ)) s := by
    simpa using (hasDerivAt_id' (x := s)).const_cpow
      (c := (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ)) (Or.inl (by exact_mod_cast hb.ne'))
  have h := (hA.sub hB).div (hasDerivAt_id s) hs
  simp only [id_eq, Pi.sub_apply, mul_one] at h
  have hEq : (fun z : ℂ => ((kappa N k : ℂ) *
      ((((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ z
        - (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ) ^ z)) / z) =
      (fun z => (kappa N k : ℂ) *
        ((((fun w : ℂ => (((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ w)
          - (fun w : ℂ => (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ) ^ w)) : ℂ → ℂ)
          / (id : ℂ → ℂ)) z) := by
    funext z
    simp [Pi.div_apply, Pi.sub_apply, id_eq, div_eq_mul_inv]
    ring
  have h' := (h.const_mul (kappa N k : ℂ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun z => congrFun hEq z))
  apply HasDerivAt.congr_deriv h'
  simp only [div_eq_mul_inv]
  ring

lemma hasDerivAt_centeredResiduePhiExt (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (centeredResiduePhiExt N) (centeredResiduePhiDeriv N s) s := by
  apply (hasDerivAt_centeredResiduePhi N hs).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hs] with z hz
  exact centeredResiduePhiExt_eq N hz

lemma deriv_centeredResiduePhiExt_eq (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    deriv (centeredResiduePhiExt N) s = centeredResiduePhiDeriv N s :=
  (hasDerivAt_centeredResiduePhiExt N hs).deriv

lemma differentiable_centeredResiduePhiExt (N : ℕ) :
    Differentiable ℂ (centeredResiduePhiExt N) := by
  have huniv : DifferentiableOn ℂ (centeredResiduePhiExt N) Set.univ := by
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (s := Set.univ) (c := (0 : ℂ)) (by simp)).mp
    constructor
    · intro z hz
      have hz0 : z ≠ 0 := by simpa using hz.2
      exact (differentiableAt_centeredResiduePhiExt N hz0).differentiableWithinAt
    · exact (continuous_centeredResiduePhiExt N).continuousAt
  intro s
  exact (huniv s (Set.mem_univ s)).differentiableAt (by simp)

theorem centeredResiduePhiExt_perron_residue (N : ℕ) (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => centeredResiduePhiExt N s / (s - w)) a b T =
      (2 * Real.pi * Complex.I : ℂ) * centeredResiduePhiExt N w :=
  rectBoundary_div_sub_eq_two_pi_I_mul (centeredResiduePhiExt N) w ha hb hT1 hT2
    (differentiable_centeredResiduePhiExt N)

theorem centeredResiduePhiExt_perron_residue_sq (N : ℕ) (w : ℂ) (hw : w ≠ 0)
    {a b T : ℝ} (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => centeredResiduePhiExt N s / (s - w) ^ 2) a b T =
      (2 * Real.pi * Complex.I : ℂ) * centeredResiduePhiDeriv N w := by
  rw [rectBoundary_div_sub_sq_eq_two_pi_I_mul_deriv (centeredResiduePhiExt N) w
    ha hb hT1 hT2 (differentiable_centeredResiduePhiExt N), deriv_centeredResiduePhiExt_eq N hw]

lemma differentiable_centeredResiduePhiExt_const_mul (N : ℕ) (c : ℂ) :
    Differentiable ℂ (fun s => c * centeredResiduePhiExt N s) :=
  (differentiable_centeredResiduePhiExt N).const_mul c

theorem centeredDoublePole_summand_residue (N : ℕ) (c w : ℂ) (hw : w ≠ 0)
    {a b T : ℝ} (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2) a b T =
      (2 * Real.pi * Complex.I : ℂ) * (c * centeredResiduePhiDeriv N w) := by
  rw [rectBoundary_div_sub_sq_eq_two_pi_I_mul_deriv
    (fun s => c * centeredResiduePhiExt N s) w ha hb hT1 hT2
    (differentiable_centeredResiduePhiExt_const_mul N c)]
  rw [deriv_const_mul c (differentiable_centeredResiduePhiExt N w),
    deriv_centeredResiduePhiExt_eq N hw]

theorem centeredSimplePole_summand_residue (N : ℕ) (c w : ℂ)
    {a b T : ℝ} (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => c * centeredResiduePhiExt N s / (s - w)) a b T =
      (2 * Real.pi * Complex.I : ℂ) * (c * centeredResiduePhiExt N w) :=
  rectBoundary_div_sub_eq_two_pi_I_mul
    (fun s => c * centeredResiduePhiExt N s) w ha hb hT1 hT2
    (differentiable_centeredResiduePhiExt_const_mul N c)

lemma centeredVertSeg_phi_pole_left_norm_le (N : ℕ) (c w : ℂ)
    (a T : ℝ) (hT : 0 < T) (hN : 2 ≤ N) (ha : a < 0) (haw : a < w.re) :
    ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) a T‖
      ≤ 8 * ‖c‖ * (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
        * T / (w.re - a) * (3 / 2 : ℝ) ^ (a - 1) := by
  let K : ℝ := ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|
  have hden : 0 < w.re - a := sub_pos.mpr haw
  have hpoint : ∀ t ∈ uIoc (-T) T,
      ‖c * centeredResiduePhiExt N ((a : ℂ) + t * I) / (((a : ℂ) + t * I) - w)‖
      ≤ (8 * ‖c‖ * K * T / (w.re - a) * (3 / 2 : ℝ) ^ (a - 1)) / (2 * T) := by
    intro t ht
    have hre : ((a : ℂ) + t * I).re = a := by simp
    have hphi := centeredResiduePhiExt_norm_le_left N hN ((a : ℂ) + t * I)
      (by rw [hre]; exact ha)
    have hphi' : ‖centeredResiduePhiExt N ((a : ℂ) + t * I)‖
        ≤ 4 * (3 / 2 : ℝ) ^ (a - 1) * K := by simpa only [hre, K] using hphi
    have hnorm : w.re - a ≤ ‖((a : ℂ) + t * I) - w‖ := by
      have h := Complex.abs_re_le_norm (((a : ℂ) + t * I) - w)
      have h' : |a - w.re| ≤ ‖((a : ℂ) + t * I) - w‖ := by simpa using h
      exact (le_abs_self (w.re - a)).trans (by simpa only [abs_sub_comm] using h')
    rw [norm_div, norm_mul]
    calc
      _ ≤ (‖c‖ * (4 * (3 / 2 : ℝ) ^ (a - 1) * K)) /
          ‖((a : ℂ) + t * I) - w‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hphi' (norm_nonneg c))
          (norm_nonneg _)
      _ ≤ (‖c‖ * (4 * (3 / 2 : ℝ) ^ (a - 1) * K)) / (w.re - a) :=
        div_le_div_of_nonneg_left (by positivity) hden hnorm
      _ = _ := by
        field_simp [hT.ne']
        ring
  have hcont : Continuous (fun t : ℝ =>
      c * centeredResiduePhiExt N ((a : ℂ) + t * I) / (((a : ℂ) + t * I) - w)) := by
    apply Continuous.div
    · exact continuous_const.mul
        ((continuous_centeredResiduePhiExt N).comp (by fun_prop))
    · fun_prop
    · intro t hz
      have hzre := congrArg Complex.re hz
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        mul_zero, mul_one, sub_zero, Complex.zero_re] at hzre
      linarith
  simp only [vertSeg, smul_eq_mul]
  calc
    ‖Complex.I * ∫ t : ℝ in (-T)..T,
        c * centeredResiduePhiExt N ((a : ℂ) + t * I) / (((a : ℂ) + t * I) - w)‖
        = ‖∫ t : ℝ in (-T)..T,
          c * centeredResiduePhiExt N ((a : ℂ) + t * I) / (((a : ℂ) + t * I) - w)‖ := by
            rw [norm_mul]; norm_num
    _ ≤ (2 * T) *
        ((8 * ‖c‖ * K * T / (w.re - a) * (3 / 2 : ℝ) ^ (a - 1)) / (2 * T)) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
      have hlen : |T - (-T)| = 2 * T := by
        rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)]
        ring
      rw [hlen] at h
      nlinarith
    _ = _ := by
      field_simp [hT.ne']
      ring

lemma centeredVertSeg_phi_pole_quadratic_left_norm_le (N : ℕ) (c w : ℂ)
    {T : ℝ} (hT : 1 ≤ T) (hN : 2 ≤ N) (hw : 0 ≤ w.re) :
    ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) (-T ^ 2) T‖
      ≤ 8 * ‖c‖ * (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
        * (T / T ^ 2) * (3 / 2 : ℝ) ^ (-T ^ 2 - 1) := by
  let A : ℝ := -T ^ 2
  let K : ℝ := ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|
  have hTpos : 0 < T := by linarith
  have hsqpos : 0 < T ^ 2 := sq_pos_of_pos hTpos
  have hAre : (A : ℂ).re = A := Complex.ofReal_re A
  have hA : A < 0 := by dsimp [A]; nlinarith [sq_nonneg T]
  have hden : 0 < |w.re - A| := by
    rw [abs_of_pos (by linarith : 0 < w.re - A)]
    dsimp [A]
    nlinarith [sq_nonneg T]
  change ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) A T‖ ≤
    8 * ‖c‖ * K * (T / T ^ 2) * (3 / 2 : ℝ) ^ (-T ^ 2 - 1)
  have hpoint : ∀ t ∈ uIoc (-T) T,
      ‖c * centeredResiduePhiExt N ((A : ℂ) + t * I) / (((A : ℂ) + t * I) - w)‖
      ≤ (8 * ‖c‖ * K * (T / T ^ 2) * (3 / 2 : ℝ) ^ (-T ^ 2 - 1)) / (2 * T) := by
    intro t ht
    have hre : ((A : ℂ) + t * I).re = A := by simp
    have hphi := centeredResiduePhiExt_norm_le_left N hN ((A : ℂ) + t * I)
      (by rw [hre]; exact hA)
    rw [hre] at hphi
    have hphi' : ‖centeredResiduePhiExt N ((A : ℂ) + t * I)‖
        ≤ 4 * (3 / 2 : ℝ) ^ (-T ^ 2 - 1) * K := by
      simpa only [A, K] using hphi
    have hnorm : |w.re - A| ≤ ‖((A : ℂ) + t * I) - w‖ := by
      have h := Complex.abs_re_le_norm (((A : ℂ) + t * I) - w)
      simpa [abs_sub_comm] using h
    have hT2 : T ^ 2 ≤ ‖((A : ℂ) + t * I) - w‖ := by
      have h := hnorm
      rw [abs_of_pos (by linarith : 0 < w.re - A)] at h
      have hle := le_abs_self (w.re - A)
      dsimp [A] at hle
      linarith
    rw [norm_div, norm_mul]
    calc
      _ ≤ (‖c‖ * (4 * (3 / 2 : ℝ) ^ (-T ^ 2 - 1) * K)) /
          ‖((A : ℂ) + t * I) - w‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hphi' (norm_nonneg c))
          (norm_nonneg _)
      _ ≤ (‖c‖ * (4 * (3 / 2 : ℝ) ^ (-T ^ 2 - 1) * K)) / T ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hsqpos hT2
      _ = _ := by field_simp [hTpos.ne']; ring
  have hcont : Continuous (fun t : ℝ =>
      c * centeredResiduePhiExt N ((A : ℂ) + t * I) / (((A : ℂ) + t * I) - w)) := by
    apply Continuous.div
    · exact continuous_const.mul
        ((continuous_centeredResiduePhiExt N).comp (by fun_prop))
    · fun_prop
    · intro t hz
      have hzre := congrArg Complex.re hz
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        mul_zero, mul_one, sub_zero, Complex.zero_re] at hzre
      have hwA : 0 < w.re - A := by linarith
      linarith
  simp only [vertSeg, smul_eq_mul]
  calc
    ‖Complex.I * ∫ t : ℝ in (-T)..T,
        c * centeredResiduePhiExt N ((A : ℂ) + t * I) / (((A : ℂ) + t * I) - w)‖
        = ‖∫ t : ℝ in (-T)..T,
          c * centeredResiduePhiExt N ((A : ℂ) + t * I) / (((A : ℂ) + t * I) - w)‖ := by
            rw [norm_mul]; norm_num
    _ ≤ (2 * T) *
        ((8 * ‖c‖ * K * (T / T ^ 2) * (3 / 2 : ℝ) ^ (-T ^ 2 - 1)) / (2 * T)) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
      have hlen : |T - (-T)| = 2 * T := by
        rw [abs_of_pos (by linarith : 0 < T - -T)]
        ring
      rw [hlen] at h
      nlinarith
    _ = _ := by field_simp [hTpos.ne']

lemma centeredVertSeg_phi_pole_quadratic_left_norm_tendsto_zero (N : ℕ) (c w : ℂ)
    (hN : 2 ≤ N) (hw : 0 ≤ w.re) :
    Tendsto (fun T : ℝ =>
      ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) (-T ^ 2) T‖)
      atTop (nhds 0) := by
  let K : ℝ := ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC : 0 ≤ 8 * ‖c‖ * K := by positivity
  have hexp : Tendsto (fun T : ℝ => Real.exp (Real.log (3 / 2 : ℝ) * (-T ^ 2)))
      atTop (nhds 0) := by
    apply Real.tendsto_exp_atBot.comp
    have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    have hr : -Real.log (3 / 2 : ℝ) < 0 := neg_lt_zero.mpr hlog
    simpa only [neg_mul, mul_neg] using (tendsto_const_mul_atBot_of_neg hr).mpr
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num))
  have hlim : Tendsto (fun T : ℝ =>
      (8 * ‖c‖ * K) * Real.exp (Real.log (3 / 2 : ℝ) * (-T ^ 2)))
      atTop (nhds 0) := by simpa using hexp.const_mul (8 * ‖c‖ * K)
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hTpos : 0 < T := by linarith
  have hbound := centeredVertSeg_phi_pole_quadratic_left_norm_le N c w hT hN hw
  change ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) (-T ^ 2) T‖
    ≤ 8 * ‖c‖ * K * (T / T ^ 2) * (3 / 2 : ℝ) ^ (-T ^ 2 - 1) at hbound
  apply hbound.trans
  have hratio : T / T ^ 2 ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hTpos)).mpr
    nlinarith
  have hp : (3 / 2 : ℝ) ^ (-T ^ 2 - 1) ≤ (3 / 2 : ℝ) ^ (-T ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc
    8 * ‖c‖ * K * (T / T ^ 2) * (3 / 2 : ℝ) ^ (-T ^ 2 - 1)
        ≤ (8 * ‖c‖ * K) * 1 * (3 / 2 : ℝ) ^ (-T ^ 2) := by
          gcongr
    _ ≤ (8 * ‖c‖ * K) * Real.exp (Real.log (3 / 2 : ℝ) * (-T ^ 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      simp only [mul_one]
      exact le_rfl

lemma centeredVertSeg_phi_pole_quadratic_left_tendsto_zero (N : ℕ) (c w : ℂ)
    (hN : 2 ≤ N) (hw : 0 ≤ w.re) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) (-T ^ 2) T)
      atTop (nhds 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_zero_right] using
    centeredVertSeg_phi_pole_quadratic_left_norm_tendsto_zero N c w hN hw

lemma centeredVertSeg_phi_pole_sqrt_left_norm_tendsto_zero (N : ℕ) (c w : ℂ)
    (hN : 2 ≤ N) (hw : 0 ≤ w.re) :
    Tendsto (fun T : ℝ =>
      ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) (-Real.sqrt T) T‖)
      atTop (nhds 0) := by
  let K : ℝ := ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hbase : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-Real.log (3 / 2 : ℝ) * x))
      atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log (3 / 2 : ℝ)) hlog
  have hlim : Tendsto (fun T : ℝ =>
      (8 * ‖c‖ * K) * (Real.sqrt T ^ (1 : ℝ) *
        Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T))) atTop (nhds 0) := by
    simpa only [Function.comp_apply, Real.rpow_one, mul_zero] using
      (hbase.comp Real.tendsto_sqrt_atTop).const_mul (8 * ‖c‖ * K)
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hTpos : 0 < T := by linarith
  have hspos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hbound := centeredVertSeg_phi_pole_left_norm_le N c w (-Real.sqrt T) T hTpos hN
    (by linarith) (by linarith)
  apply hbound.trans
  have hden : Real.sqrt T ≤ w.re - (-Real.sqrt T) := by linarith
  have hdenpos : 0 < w.re - (-Real.sqrt T) := by linarith
  calc
    8 * ‖c‖ * K * T / (w.re - (-Real.sqrt T)) * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)
        ≤ 8 * ‖c‖ * K * T / Real.sqrt T * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) := by
          gcongr
    _ = (8 * ‖c‖ * K) * Real.sqrt T * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) := by
          have hTsq : T = Real.sqrt T ^ 2 := (Real.sq_sqrt hTpos.le).symm
          nth_rewrite 1 [hTsq]
          field_simp [hspos.ne']
    _ ≤ (8 * ‖c‖ * K) * Real.sqrt T * (3 / 2 : ℝ) ^ (-Real.sqrt T) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2)
            (by linarith)
    _ = (8 * ‖c‖ * K) * (Real.sqrt T ^ (1 : ℝ) *
        Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T)) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          simp only [Real.rpow_one]
          ring_nf

lemma centeredVertSeg_phi_pole_sqrt_left_tendsto_zero (N : ℕ) (c w : ℂ)
    (hN : 2 ≤ N) (hw : 0 ≤ w.re) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) (-Real.sqrt T) T)
      atTop (nhds 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_zero_right] using
    centeredVertSeg_phi_pole_sqrt_left_norm_tendsto_zero N c w hN hw

theorem centeredR1_summand_residue (N : ℕ) (ρ : ℂ) {a b T : ℝ}
    (ha : a < (1 + ρ).re) (hb : (1 + ρ).re < b)
    (hT1 : -T < (1 + ρ).im) (hT2 : (1 + ρ).im < T) :
    rectBoundary (fun s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
      centeredResiduePhiExt N s / (s - (1 + ρ))) a b T =
      (2 * Real.pi * Complex.I : ℂ) *
        (((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          centeredResiduePhiExt N (1 + ρ)) :=
  centeredSimplePole_summand_residue N _ (1 + ρ) ha hb hT1 hT2

theorem centeredR1_eq_residue_sum (N : ℕ) {a b T : ℝ}
    (hstr : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    (∑ ρ ∈ zetaZeros, rectBoundary
      (fun s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredResiduePhiExt N s / (s - (1 + ρ))) a b T) =
      (2 * Real.pi * Complex.I : ℂ) *
        ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          centeredResiduePhiExt N (1 + ρ) := by
  have hterm : ∀ ρ ∈ zetaZeros,
      rectBoundary (fun s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredResiduePhiExt N s / (s - (1 + ρ))) a b T =
      (2 * Real.pi * Complex.I : ℂ) *
        (((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          centeredResiduePhiExt N (1 + ρ)) := by
    intro ρ hρ
    obtain ⟨h1, h2, h3, h4⟩ := hstr ρ hρ
    exact centeredR1_summand_residue N ρ h1 h2 h3 h4
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

lemma centeredResiduePhiDeriv_one (N : ℕ) :
    centeredResiduePhiDeriv N 1 =
      ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N k : ℂ) *
          ((((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ)
            * Complex.log (((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ)
            - (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ)
            * Complex.log (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ) - 1) := by
  unfold centeredResiduePhiDeriv
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Complex.cpow_one, one_pow, mul_one, div_one]
  congr 2
  push_cast
  ring

lemma centered_weight_two_sub_abs_le (M : ℝ) (hM : 2 ≤ M) :
    |(((M + 1 / 2) ^ 2 * Real.log (M + 1 / 2)
        - (M - 1 / 2) ^ 2 * Real.log (M - 1 / 2)) / 2 - M / 2)
        - M * Real.log M| ≤ 1 := by
  have hMpos : 0 < M := by linarith
  have hApos : 0 < M + 1 / 2 := by linarith
  have hBpos : 0 < M - 1 / 2 := by linarith
  have hAMpos : 0 < (M + 1 / 2) / M := div_pos hApos hMpos
  have hABpos : 0 < (M + 1 / 2) / (M - 1 / 2) := div_pos hApos hBpos
  have hlogAM : Real.log ((M + 1 / 2) / M) ≤ 1 / (2 * M) := by
    have h := Real.log_le_sub_one_of_pos hAMpos
    have heq : (M + 1 / 2) / M - 1 = 1 / (2 * M) := by field_simp; ring
    rwa [heq] at h
  have hlogAB : Real.log ((M + 1 / 2) / (M - 1 / 2)) ≤ 1 / (M - 1 / 2) := by
    have h := Real.log_le_sub_one_of_pos hABpos
    have h2M : M * 2 - 1 ≠ 0 := by nlinarith
    have heq : (M + 1 / 2) / (M - 1 / 2) - 1 = 1 / (M - 1 / 2) := by
      field_simp [hMpos.ne', h2M] <;> ring
    rwa [heq] at h
  have hx : 0 ≤ 1 / (2 * M) := by positivity
  have hxlt : 1 / (2 * M) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hlogAB_lower : 1 / M ≤ Real.log ((M + 1 / 2) / (M - 1 / 2)) := by
    have h := Real.sum_range_le_log_div hx hxlt 1
    norm_num only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, Nat.reduceMul,
      Nat.reduceAdd, pow_one, mul_one] at h
    have hid : (1 + 1 / (2 * M)) / (1 - 1 / (2 * M)) =
        (M + 1 / 2) / (M - 1 / 2) := by
      field_simp [hMpos.ne', hBpos.ne'] <;> ring
    rw [hid] at h
    simp only [div_one] at h
    calc
      1 / M = 2 * (1 / (2 * M)) := by ring
      _ ≤ 2 * (1 / 2 * Real.log ((M + 1 / 2) / (M - 1 / 2))) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = Real.log ((M + 1 / 2) / (M - 1 / 2)) := by ring
  have hdecomp :
      (((M + 1 / 2) ^ 2 * Real.log (M + 1 / 2)
        - (M - 1 / 2) ^ 2 * Real.log (M - 1 / 2)) / 2 - M / 2)
        - M * Real.log M =
      M * Real.log ((M + 1 / 2) / M)
        + (M - 1 / 2) ^ 2 / 2 * Real.log ((M + 1 / 2) / (M - 1 / 2)) - M / 2 := by
    rw [Real.log_div hApos.ne' hMpos.ne', Real.log_div hApos.ne' hBpos.ne']
    ring
  rw [hdecomp, abs_le]
  constructor
  · have h1 : 0 ≤ M * Real.log ((M + 1 / 2) / M) :=
      mul_nonneg hMpos.le (Real.log_nonneg (by
        rw [le_div_iff₀ hMpos]
        nlinarith))
    have h2 : (M - 1 / 2) ^ 2 / 2 * (1 / M) ≤
        (M - 1 / 2) ^ 2 / 2 * Real.log ((M + 1 / 2) / (M - 1 / 2)) :=
      mul_le_mul_of_nonneg_left hlogAB_lower (by positivity)
    have heq2 : (M - 1 / 2) ^ 2 / 2 * (1 / M) - M / 2 =
        -1 / 2 + 1 / (8 * M) := by field_simp [hMpos.ne'] <;> ring
    have hnonneg : 0 ≤ 1 / (8 * M) := by positivity
    linarith
  · have h1 : M * Real.log ((M + 1 / 2) / M) ≤ M * (1 / (2 * M)) :=
      mul_le_mul_of_nonneg_left hlogAM hMpos.le
    have h2 : (M - 1 / 2) ^ 2 / 2 * Real.log ((M + 1 / 2) / (M - 1 / 2)) ≤
        (M - 1 / 2) ^ 2 / 2 * (1 / (M - 1 / 2)) :=
      mul_le_mul_of_nonneg_left hlogAB (by positivity)
    have heq1 : M * (1 / (2 * M)) = 1 / 2 := by field_simp
    have heq2 : (M - 1 / 2) ^ 2 / 2 * (1 / (M - 1 / 2)) = (M - 1 / 2) / 2 := by
      field_simp <;> ring
    rw [heq1] at h1
    rw [heq2] at h2
    linarith

lemma centered_weight_one_sub_abs_le (M : ℝ) (hM : 2 ≤ M) :
    |((M + 1 / 2) * Real.log (M + 1 / 2)
      - (M - 1 / 2) * Real.log (M - 1 / 2) - 1) - Real.log M| ≤ 3 := by
  have hMpos : 0 < M := by linarith
  have hApos : 0 < M + 1 / 2 := by linarith
  have hBpos : 0 < M - 1 / 2 := by linarith
  have hAMpos : 0 < (M + 1 / 2) / M := div_pos hApos hMpos
  have hBMpos : 0 < (M - 1 / 2) / M := div_pos hBpos hMpos
  have hAMge : 1 ≤ (M + 1 / 2) / M := by
    rw [le_div_iff₀ hMpos]
    linarith
  have hBMle : (M - 1 / 2) / M ≤ 1 := by
    rw [div_le_one hMpos]
    linarith
  have hlogAM_abs : |Real.log ((M + 1 / 2) / M)| ≤ 1 / (2 * M) := by
    rw [abs_of_nonneg (Real.log_nonneg hAMge)]
    have h := Real.log_le_sub_one_of_pos hAMpos
    have heq : (M + 1 / 2) / M - 1 = 1 / (2 * M) := by field_simp; ring
    rwa [heq] at h
  have hlogBM_abs : |Real.log ((M - 1 / 2) / M)| ≤ 1 / (2 * (M - 1 / 2)) := by
    rw [abs_le]
    constructor
    · have h := Real.log_le_sub_one_of_pos (div_pos hMpos hBpos)
      rw [Real.log_div hMpos.ne' hBpos.ne'] at h
      have heq : M / (M - 1 / 2) - 1 = 1 / (2 * (M - 1 / 2)) := by
        have h2M : M * 2 - 1 ≠ 0 := by nlinarith
        field_simp [h2M] <;> ring
      rw [heq] at h
      have hdiv : Real.log M - Real.log (M - 1 / 2) = -Real.log ((M - 1 / 2) / M) := by
        rw [Real.log_div hBpos.ne' hMpos.ne']
        ring
      rw [hdiv] at h
      linarith
    · exact (Real.log_nonpos hBMpos.le hBMle).trans (by positivity)
  have hdecomp :
      ((M + 1 / 2) * Real.log (M + 1 / 2)
        - (M - 1 / 2) * Real.log (M - 1 / 2) - 1) - Real.log M =
      (M + 1 / 2) * Real.log ((M + 1 / 2) / M)
        - (M - 1 / 2) * Real.log ((M - 1 / 2) / M) - 1 := by
    rw [Real.log_div hApos.ne' hMpos.ne', Real.log_div hBpos.ne' hMpos.ne']
    linear_combination ((M + 1 / 2) - (M - 1 / 2) - 1) * Real.log M
  rw [hdecomp]
  calc
    |(M + 1 / 2) * Real.log ((M + 1 / 2) / M)
        - (M - 1 / 2) * Real.log ((M - 1 / 2) / M) - 1|
        ≤ |(M + 1 / 2) * Real.log ((M + 1 / 2) / M)
          - (M - 1 / 2) * Real.log ((M - 1 / 2) / M)| + |(1 : ℝ)| := abs_sub _ _
    _ = |(M + 1 / 2) * Real.log ((M + 1 / 2) / M)
          - (M - 1 / 2) * Real.log ((M - 1 / 2) / M)| + 1 := by norm_num
    _ ≤ (|(M + 1 / 2) * Real.log ((M + 1 / 2) / M)|
          + |(M - 1 / 2) * Real.log ((M - 1 / 2) / M)|) + 1 := by
      gcongr
      exact abs_sub _ _
    _ = ((M + 1 / 2) * |Real.log ((M + 1 / 2) / M)|
          + (M - 1 / 2) * |Real.log ((M - 1 / 2) / M)|) + 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hApos, abs_of_pos hBpos]
    _ ≤ ((M + 1 / 2) * (1 / (2 * M))
          + (M - 1 / 2) * (1 / (2 * (M - 1 / 2)))) + 1 := by
      gcongr
    _ = ((M + 1 / 2) / (2 * M) + 1 / 2) + 1 := by
      have h2M : M * 2 - 1 ≠ 0 := by nlinarith
      field_simp [h2M] <;> ring
    _ ≤ 3 := by
      have hle : (M + 1 / 2) / (2 * M) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith

lemma centeredResiduePhiDeriv_two (N : ℕ) :
    centeredResiduePhiDeriv N 2 =
      ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N k : ℂ) *
          (((((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ 2
              * Complex.log (((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ)
            - (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ) ^ 2
              * Complex.log (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ)) / 2
            - ((((N : ℝ) + (k : ℝ) : ℝ) : ℂ)) / 2) := by
  unfold centeredResiduePhiDeriv
  apply Finset.sum_congr rfl
  intro k hk
  simp only [OfNat.ofNat]
  norm_num [pow_two]
  ring

noncomputable def centeredWReal (N : ℕ) (k : ℤ) : ℝ :=
  ((((N : ℝ) + (k : ℝ) + 1 / 2) ^ 2 * Real.log ((N : ℝ) + (k : ℝ) + 1 / 2)
    - ((N : ℝ) + (k : ℝ) - 1 / 2) ^ 2 * Real.log ((N : ℝ) + (k : ℝ) - 1 / 2)) / 2
    - ((N : ℝ) + (k : ℝ)) / 2)

lemma centeredResiduePhiDeriv_two_eq_ofReal (N : ℕ) (hN : 2 ≤ N) :
    centeredResiduePhiDeriv N 2 =
      (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        kappa N k * centeredWReal N k : ℂ) := by
  rw [centeredResiduePhiDeriv_two]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hk1' : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hApos : 0 < (N : ℝ) + (k : ℝ) + 1 / 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    linarith
  have hBpos : 0 < (N : ℝ) + (k : ℝ) - 1 / 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    linarith
  unfold centeredWReal
  change (kappa N k : ℂ) *
      (((((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ) ^ 2
          * Complex.log (((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ)
        - (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ) ^ 2
          * Complex.log (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ)) / 2
        - ((((N : ℝ) + (k : ℝ) : ℝ) : ℂ)) / 2) = _
  have hlogA : Complex.log ((((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ)) =
      (Real.log ((N : ℝ) + (k : ℝ) + 1 / 2) : ℂ) :=
    (Complex.ofReal_log hApos.le).symm
  have hlogB : Complex.log ((((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ)) =
      (Real.log ((N : ℝ) + (k : ℝ) - 1 / 2) : ℂ) :=
    (Complex.ofReal_log hBpos.le).symm
  rw [hlogA, hlogB]
  push_cast
  ring

lemma centeredResiduePhiDeriv_two_sub_norm_le (N : ℕ) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredResiduePhiDeriv N 2 - residuePhiDeriv N 2‖
      ≤ 32 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
  rw [centeredResiduePhiDeriv_two_eq_ofReal N hN,
    residuePhiDeriv_two_eq_ofReal N (by omega)]
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N k * centeredWReal N k - kappa N k * wReal N k)|
        ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          |kappa N k * centeredWReal N k - kappa N k * wReal N k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have hk1' : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hM : 2 ≤ (N : ℝ) + (k : ℝ) := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [← mul_sub, abs_mul]
      have hw : |centeredWReal N k - wReal N k| ≤ 1 := by
        simpa only [centeredWReal, wReal] using centered_weight_two_sub_abs_le
          ((N : ℝ) + (k : ℝ)) hM
      simpa using mul_le_mul_of_nonneg_left hw (abs_nonneg (kappa N k))
    _ = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by simp
    _ ≤ 32 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
      simpa only [logN] using kappa_Icc_sum_le_two_P_log_sq N hN hP

lemma centeredPhiDeriv_two_norm_div_N_le (N : ℕ) (hP4 : paramP N ^ 4 ≤ (N : ℝ))
    (hN4 : 4 < N) :
    ‖centeredResiduePhiDeriv N 2‖ / (N : ℝ)
      ≤ 3 / (N : ℝ) ^ 2 + 35 * (Real.log (N : ℝ)) ^ 2 / paramP N
        + 32 * paramP N * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : 0 < paramP N := paramP_pos N
  have hdiff := centeredResiduePhiDeriv_two_sub_norm_le N hN2 (by
    have hstrict : 2 * paramP N * paramP N ≤ (N : ℝ) := by
      by_contra h
      have hge : (N : ℝ) ≤ 2 * paramP N * paramP N := by linarith
      have h1 : (N : ℝ) ^ 2 ≤ (2 * paramP N * paramP N) ^ 2 :=
        pow_le_pow_left₀ hNpos.le hge 2
      have h2 : (2 * paramP N * paramP N) ^ 2 = 4 * paramP N ^ 4 := by ring
      have hN4' : (4 : ℝ) < (N : ℝ) := by exact_mod_cast hN4
      nlinarith [h1, h2, hP4, hN4']
    simpa only [pow_two] using hstrict)
  have hdiffdiv : ‖centeredResiduePhiDeriv N 2 - residuePhiDeriv N 2‖ / (N : ℝ)
      ≤ 32 * paramP N * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) :=
    div_le_div_of_nonneg_right hdiff hNpos.le
  have htri : ‖centeredResiduePhiDeriv N 2‖
      ≤ ‖residuePhiDeriv N 2‖ + ‖centeredResiduePhiDeriv N 2 - residuePhiDeriv N 2‖ := by
    calc
      ‖centeredResiduePhiDeriv N 2‖ =
          ‖residuePhiDeriv N 2 + (centeredResiduePhiDeriv N 2 - residuePhiDeriv N 2)‖ := by
        congr 1
        ring
      _ ≤ ‖residuePhiDeriv N 2‖ +
          ‖centeredResiduePhiDeriv N 2 - residuePhiDeriv N 2‖ := norm_add_le _ _
  calc
    ‖centeredResiduePhiDeriv N 2‖ / (N : ℝ)
        ≤ (‖residuePhiDeriv N 2‖ +
          ‖centeredResiduePhiDeriv N 2 - residuePhiDeriv N 2‖) / (N : ℝ) :=
      div_le_div_of_nonneg_right htri hNpos.le
    _ = ‖residuePhiDeriv N 2‖ / (N : ℝ) +
          ‖centeredResiduePhiDeriv N 2 - residuePhiDeriv N 2‖ / (N : ℝ) := by ring
    _ ≤ (3 / (N : ℝ) ^ 2 + 35 * (Real.log (N : ℝ)) ^ 2 / paramP N)
          + 32 * paramP N * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) :=
      add_le_add (phiDeriv_two_norm_div_N_le N hP4 hN4) hdiffdiv
    _ = 3 / (N : ℝ) ^ 2 + 35 * (Real.log (N : ℝ)) ^ 2 / paramP N
          + 32 * paramP N * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by ring

lemma centeredPhiDeriv_two_norm_div_N_le_sharp (N : ℕ)
    (hP4 : paramP N ^ 4 ≤ (N : ℝ)) (hN4 : 4 < N) :
    ‖centeredResiduePhiDeriv N 2‖ / (N : ℝ)
      ≤ 3 / (N : ℝ) ^ 2 + 67 * (Real.log (N : ℝ)) ^ 2 / paramP N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : 0 < paramP N := paramP_pos N
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hP2 : paramP N ^ 2 ≤ (N : ℝ) := by
    have h : paramP N ^ 2 ≤ paramP N ^ 4 := by nlinarith [sq_nonneg (paramP N ^ 2 - 1)]
    exact h.trans hP4
  have hfrac : paramP N / (N : ℝ) ≤ 1 / paramP N := by
    rw [div_le_div_iff₀ hNpos hPpos]
    nlinarith
  have hterm : 32 * paramP N * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)
      ≤ 32 * (Real.log (N : ℝ)) ^ 2 / paramP N := by
    calc
      32 * paramP N * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)
          = (32 * (Real.log (N : ℝ)) ^ 2) * (paramP N / (N : ℝ)) := by ring
      _ ≤ (32 * (Real.log (N : ℝ)) ^ 2) * (1 / paramP N) :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 32 * (Real.log (N : ℝ)) ^ 2 / paramP N := by ring
  have h := centeredPhiDeriv_two_norm_div_N_le N hP4 hN4
  calc
    ‖centeredResiduePhiDeriv N 2‖ / (N : ℝ)
        ≤ 3 / (N : ℝ) ^ 2 + 35 * (Real.log (N : ℝ)) ^ 2 / paramP N
            + 32 * paramP N * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := h
    _ ≤ 3 / (N : ℝ) ^ 2 + 35 * (Real.log (N : ℝ)) ^ 2 / paramP N
            + 32 * (Real.log (N : ℝ)) ^ 2 / paramP N :=
      add_le_add le_rfl hterm
    _ = 3 / (N : ℝ) ^ 2 + 67 * (Real.log (N : ℝ)) ^ 2 / paramP N := by ring

noncomputable def centeredWOneReal (N : ℕ) (k : ℤ) : ℝ :=
  ((N : ℝ) + (k : ℝ) + 1 / 2) * Real.log ((N : ℝ) + (k : ℝ) + 1 / 2)
    - ((N : ℝ) + (k : ℝ) - 1 / 2) * Real.log ((N : ℝ) + (k : ℝ) - 1 / 2) - 1

lemma centeredResiduePhiDeriv_one_eq_ofReal (N : ℕ) (hN : 2 ≤ N) :
    centeredResiduePhiDeriv N 1 =
      (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        kappa N k * centeredWOneReal N k : ℂ) := by
  rw [centeredResiduePhiDeriv_one]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hk1' : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hApos : 0 < (N : ℝ) + (k : ℝ) + 1 / 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    linarith
  have hBpos : 0 < (N : ℝ) + (k : ℝ) - 1 / 2 := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    linarith
  unfold centeredWOneReal
  change (kappa N k : ℂ) *
      (((((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ)
          * Complex.log (((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ)
        - (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ)
          * Complex.log (((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ)) - 1) = _
  have hlogA : Complex.log ((((N : ℝ) + (k : ℝ) + 1 / 2 : ℝ) : ℂ)) =
      (Real.log ((N : ℝ) + (k : ℝ) + 1 / 2) : ℂ) :=
    (Complex.ofReal_log hApos.le).symm
  have hlogB : Complex.log ((((N : ℝ) + (k : ℝ) - 1 / 2 : ℝ) : ℂ)) =
      (Real.log ((N : ℝ) + (k : ℝ) - 1 / 2) : ℂ) :=
    (Complex.ofReal_log hBpos.le).symm
  rw [hlogA, hlogB]
  push_cast
  ring

lemma residuePhiDeriv_one_eq_ofReal (N : ℕ) (hN : 1 ≤ N) :
    residuePhiDeriv N 1 =
      (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        kappa N k * Real.log ((N : ℝ) + (k : ℝ)) : ℂ) := by
  unfold residuePhiDeriv
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hk1' : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hMpos : 0 < (N : ℝ) + (k : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    linarith
  have hcast : (N : ℂ) + (k : ℂ) = (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [show (1 : ℂ) - 1 = 0 by ring, cpow_zero, mul_one, hcast,
    Complex.ofReal_log hMpos.le]

lemma centeredResiduePhiDeriv_one_sub_norm_le (N : ℕ) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1‖
      ≤ 3 * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by
  rw [centeredResiduePhiDeriv_one_eq_ofReal N hN,
    residuePhiDeriv_one_eq_ofReal N (by omega)]
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← Finset.sum_sub_distrib]
  calc
    |∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N k * centeredWOneReal N k
          - kappa N k * Real.log ((N : ℝ) + (k : ℝ)))|
        ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          |kappa N k * centeredWOneReal N k
            - kappa N k * Real.log ((N : ℝ) + (k : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ 3 * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have hk1' : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hM : 2 ≤ (N : ℝ) + (k : ℝ) := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [← mul_sub, abs_mul]
      have hw : |centeredWOneReal N k - Real.log ((N : ℝ) + (k : ℝ))| ≤ 3 := by
        simpa only [centeredWOneReal] using centered_weight_one_sub_abs_le
          ((N : ℝ) + (k : ℝ)) hM
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hw (abs_nonneg (kappa N k))
    _ = 3 * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by
      rw [Finset.mul_sum]

lemma centeredResiduePhiDeriv_one_sub_norm_le_P (N : ℕ) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1‖
      ≤ 96 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
  have h := centeredResiduePhiDeriv_one_sub_norm_le N hN hP
  have hs : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
      ≤ 32 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
    simpa only [logN] using kappa_Icc_sum_le_two_P_log_sq N hN hP
  calc
    ‖centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1‖
        ≤ 3 * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := h
    _ ≤ 3 * (32 * paramP N * (Real.log (N : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = 96 * paramP N * (Real.log (N : ℝ)) ^ 2 := by ring

lemma centeredResiduePhiDeriv_one_norm_le (N : ℕ) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredResiduePhiDeriv N 1‖
      ≤ (Real.log (2 * (N : ℝ)) + 3)
        * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by
  have hdiff := centeredResiduePhiDeriv_one_sub_norm_le N hN hP
  have htri : ‖centeredResiduePhiDeriv N 1‖
      ≤ ‖residuePhiDeriv N 1‖ + ‖centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1‖ := by
    calc
      ‖centeredResiduePhiDeriv N 1‖ =
          ‖residuePhiDeriv N 1 + (centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1)‖ := by
        congr 1
        ring
      _ ≤ ‖residuePhiDeriv N 1‖ +
          ‖centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1‖ := norm_add_le _ _
  calc
    ‖centeredResiduePhiDeriv N 1‖
        ≤ ‖residuePhiDeriv N 1‖ + ‖centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1‖ := htri
    _ ≤ Real.log (2 * (N : ℝ)) *
          (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
        + 3 * (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|) :=
      add_le_add (residuePhiDeriv_one_norm_le N hN) (by linarith)
    _ = (Real.log (2 * (N : ℝ)) + 3)
          * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by ring

theorem centeredDoublePole_one_o_of_NL :
    Tendsto (fun N : ℕ =>
        ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredResiduePhiDeriv N 1‖
          / ((N : ℝ) / Real.log (N : ℝ))) atTop (nhds 0) := by
  have hmain : Tendsto (fun N : ℕ =>
      ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1‖
        / ((N : ℝ) / Real.log (N : ℝ))) atTop (nhds 0) := by
    simpa only [logN] using doublePole_one_o_of_NL
  have hg : Tendsto (fun N : ℕ => (96 * |constC3|) *
      (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ))) atTop (nhds 0) := by
    simpa using tendsto_paramP_log4_div_N.const_mul (96 * |constC3|)
  refine squeeze_zero_norm' (a := fun N : ℕ =>
    |constC3| * |M1U (paramP N)| * ‖residuePhiDeriv N 1‖
        / ((N : ℝ) / Real.log (N : ℝ))
      + (96 * |constC3|) * (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ))) ?_ ?_
  · have hP : Tendsto (fun N : ℕ => paramP N) atTop atTop := arcCutoff_tendsto_atTop
    have hM := M1U_tendsto_zero_real.comp hP
    have hM1b : ∀ᶠ N : ℕ in atTop, |M1U (paramP N)| ≤ 1 := by
      have h := hM.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      filter_upwards [h] with n hn
      have h2 : |M1U (paramP n)| < 1 := by
        have h3 : dist (M1U (paramP n)) 0 < 1 := Metric.mem_ball.mp hn
        rwa [Real.dist_eq, sub_zero] at h3
      exact le_of_lt h2
    filter_upwards [hM1b, eventually_gt_atTop (2 : ℕ), paramP_sq_le_eventually]
      with N hM1 hN hP2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hL1 : 1 ≤ Real.log (N : ℝ) := by
      have h2 : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast (by omega : 3 ≤ N))
      linarith [Real.log_three_gt_d9]
    have hPpos : 0 < paramP N := paramP_pos N
    have hden : 0 < (N : ℝ) / Real.log (N : ℝ) := div_pos hNpos hLpos
    have hdiff := centeredResiduePhiDeriv_one_sub_norm_le_P N (by omega) hP2
    have hcoef : ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))‖ ≤ |constC3| := by
      rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left hM1 (abs_nonneg (constC3 : ℝ))
    have hsplit :
        ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredResiduePhiDeriv N 1‖
          ≤ ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1‖
            + ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))‖
              * ‖centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1‖ := by
      calc
        _ = ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1
            + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))
              * (centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1)‖ := by
          congr 1
          ring
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := by
          simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          rfl
    have hfrac : |constC3| * (96 * paramP N * (Real.log (N : ℝ)) ^ 2)
          / ((N : ℝ) / Real.log (N : ℝ))
        ≤ (96 * |constC3|) * (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) := by
      rw [div_div_eq_mul_div]
      have hpow : Real.log (N : ℝ) ^ 3 ≤ Real.log (N : ℝ) ^ 4 :=
        pow_le_pow_right₀ hL1 (by norm_num)
      have hnonneg : 0 ≤ 96 * |constC3| * paramP N * Real.log (N : ℝ) ^ 3 / (N : ℝ) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ 96 * |constC3| * paramP N / (N : ℝ) by positivity)
      calc
        |constC3| * (96 * paramP N * Real.log (N : ℝ) ^ 2) * Real.log (N : ℝ) / (N : ℝ)
            = (96 * |constC3| * paramP N / (N : ℝ)) * Real.log (N : ℝ) ^ 3 := by ring
        _ ≤ (96 * |constC3| * paramP N / (N : ℝ)) * Real.log (N : ℝ) ^ 4 := hmul
        _ = (96 * |constC3|) * (paramP N * Real.log (N : ℝ) ^ 4 / (N : ℝ)) := by ring
    rw [Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg _) hden.le)]
    calc
      ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredResiduePhiDeriv N 1‖
          / ((N : ℝ) / Real.log (N : ℝ))
          ≤ (‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1‖
            + ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))‖
              * ‖centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1‖)
            / ((N : ℝ) / Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_right hsplit hden.le
      _ = ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1‖
            / ((N : ℝ) / Real.log (N : ℝ))
          + ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))‖
            * ‖centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1‖
            / ((N : ℝ) / Real.log (N : ℝ)) := by ring
      _ = |constC3| * |M1U (paramP N)| * ‖residuePhiDeriv N 1‖
            / ((N : ℝ) / Real.log (N : ℝ))
          + |constC3| * |M1U (paramP N)| * ‖centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1‖
            / ((N : ℝ) / Real.log (N : ℝ)) := by
        simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |constC3| * |M1U (paramP N)| * ‖residuePhiDeriv N 1‖
            / ((N : ℝ) / Real.log (N : ℝ))
          + |constC3| * (96 * paramP N * (Real.log (N : ℝ)) ^ 2)
            / ((N : ℝ) / Real.log (N : ℝ)) := by
        apply add_le_add le_rfl
        calc
          |constC3| * |M1U (paramP N)| * ‖centeredResiduePhiDeriv N 1 - residuePhiDeriv N 1‖
              / ((N : ℝ) / Real.log (N : ℝ))
              ≤ |constC3| * 1 * (96 * paramP N * (Real.log (N : ℝ)) ^ 2)
                / ((N : ℝ) / Real.log (N : ℝ)) := by
            gcongr
          _ = |constC3| * (96 * paramP N * (Real.log (N : ℝ)) ^ 2)
              / ((N : ℝ) / Real.log (N : ℝ)) := by ring
      _ ≤ |constC3| * |M1U (paramP N)| * ‖residuePhiDeriv N 1‖
            / ((N : ℝ) / Real.log (N : ℝ))
          + (96 * |constC3|) * (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) :=
        add_le_add_right hfrac _
  · simpa only [add_zero, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      using hmain.add hg

theorem centeredDoublePole_two_o_of_NL :
    Tendsto (fun N : ℕ =>
        ‖((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredResiduePhiDeriv N 2‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hP : Tendsto (fun N : ℕ => paramP N) atTop atTop := arcCutoff_tendsto_atTop
  have hM := M1U_tendsto_zero_real.comp hP
  have hM1b : ∀ᶠ N : ℕ in atTop, |M1U (paramP N)| ≤ 1 := by
    have h := hM.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [h] with n hn
    have h2 : |M1U (paramP n)| < 1 := by
      have h3 : dist (M1U (paramP n)) 0 < 1 := Metric.mem_ball.mp hn
      rwa [Real.dist_eq, sub_zero] at h3
    exact le_of_lt h2
  have hg1 : Tendsto (fun N : ℕ => 3 / (N : ℝ) ^ 2) atTop (nhds 0) := by
    have h3 : Tendsto (fun N : ℕ => 3 / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 3
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards with N
      exact div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 2)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [div_le_div_iff₀ (pow_pos hNpos 2) hNpos]
      nlinarith
  have hg2 : Tendsto (fun N : ℕ => 67 * (Real.log (N : ℝ)) ^ 2 / paramP N)
      atTop (nhds 0) := by
    have h := tendsto_logN_sq_div_paramP_zero.const_mul (67 : ℝ)
    simpa [logN, mul_div_assoc] using h
  have hg : Tendsto (fun N : ℕ =>
      3 / (N : ℝ) ^ 2 + 67 * (Real.log (N : ℝ)) ^ 2 / paramP N) atTop (nhds 0) := by
    simpa using hg1.add hg2
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hM1b, Goldbach.EvenMoment.eventually_paramP_pow4_le',
    eventually_gt_atTop (4 : ℕ)] with N hM1 hP4 hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden : (0 : ℝ) < (N : ℝ) / logN N := by unfold logN; exact div_pos hNpos hLpos
  have hcoef : ‖((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ))‖
      = |M1U (paramP N)| / Real.log (N : ℝ) := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [show |logN N| = Real.log (N : ℝ) by
      unfold logN; exact abs_of_nonneg (le_of_lt hLpos)]
  have hnorm : ‖((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredResiduePhiDeriv N 2‖
        / ((N : ℝ) / logN N)
      = |M1U (paramP N)| * (‖centeredResiduePhiDeriv N 2‖ / (N : ℝ)) := by
    rw [norm_mul, hcoef]
    unfold logN
    field_simp
  have hbound : ‖centeredResiduePhiDeriv N 2‖ / (N : ℝ)
      ≤ 3 / (N : ℝ) ^ 2 + 67 * (Real.log (N : ℝ)) ^ 2 / paramP N :=
    centeredPhiDeriv_two_norm_div_N_le_sharp N hP4 hN4
  have hnn : 0 ≤ ‖centeredResiduePhiDeriv N 2‖ / (N : ℝ) :=
    div_nonneg (norm_nonneg _) hNpos.le
  have hnonneg : 0 ≤ ‖((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ))
      * centeredResiduePhiDeriv N 2‖ / ((N : ℝ) / logN N) :=
    div_nonneg (norm_nonneg _) hden.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hnorm]
  calc |M1U (paramP N)| * (‖centeredResiduePhiDeriv N 2‖ / (N : ℝ))
      ≤ 1 * (‖centeredResiduePhiDeriv N 2‖ / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hM1 hnn
    _ = ‖centeredResiduePhiDeriv N 2‖ / (N : ℝ) := one_mul _
    _ ≤ 3 / (N : ℝ) ^ 2 + 67 * (Real.log (N : ℝ)) ^ 2 / paramP N := hbound

end
