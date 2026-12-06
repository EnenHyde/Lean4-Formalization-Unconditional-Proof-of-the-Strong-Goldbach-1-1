import Goldbach.PerronCenteredResidue
import Goldbach.PerronD31
import Goldbach.PerronCenteredContour

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

lemma centered_cpow_center_sub_norm_le (M : ℝ) (hM : 2 ≤ M)
    {r : ℂ} (hr : r.re ≤ 0) :
    ‖(((M + 1 / 2 : ℝ) : ℂ) ^ r - (M : ℂ) ^ r)‖ ≤ ‖r‖ * Real.log (M + 1 / 2) ∧
    ‖(((M - 1 / 2 : ℝ) : ℂ) ^ r - (M : ℂ) ^ r)‖ ≤ ‖r‖ * Real.log (M + 1 / 2) := by
  have hMp : 0 < M := by linarith
  have hbound : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ‖r * ((M + u : ℝ) : ℂ) ^ (r - 1)‖
        ≤ ‖r‖ * (2 * Real.log (M + 1 / 2)) := by
    intro u hu
    have hpos : 0 < M + u := by linarith [hu.1]
    have hle : M + u ≤ M + 1 / 2 := by linarith [hu.2]
    have hzne : ((M + u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [Complex.sub_re, Complex.one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg r)
    calc
      (M + u) ^ (r.re - 1)
          ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ M + u by linarith [hu.1]) (by linarith)
      _ ≤ 2 * Real.log (M + 1 / 2) := by
        have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
          (show (2 : ℝ) ≤ M + 1 / 2 by linarith)
        have htwo := Real.log_two_gt_d9
        linarith
  have hderiv : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun v : ℝ => ((M + v : ℝ) : ℂ) ^ r)
        (r * ((M + u : ℝ) : ℂ) ^ (r - 1)) u := by
    intro u hu
    have hpos : 0 < M + u := by linarith [hu.1]
    have hbase : HasDerivAt (fun v : ℝ => ((M + v : ℝ) : ℂ)) 1 u := by
      simpa using ((hasDerivAt_id u).const_add M).ofReal_comp
    have h0 : ((M + u : ℝ) : ℂ) ∈ Complex.slitPlane := by
      simpa [Complex.slitPlane] using hpos
    have hc := (hasDerivAt_id ((M + u : ℝ) : ℂ)).cpow_const (c := r) h0
    have h := hc.scomp u hbase
    apply h.congr_deriv
    simp only [id_eq, one_smul, mul_one]
  have hseg (a b : ℝ) (hab : a ≤ b) (ha : -1 / 2 ≤ a) (hb : b ≤ 1 / 2) :
      ‖((M + b : ℝ) : ℂ) ^ r - ((M + a : ℝ) : ℂ) ^ r‖
        ≤ (‖r‖ * (2 * Real.log (M + 1 / 2))) * (b - a) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment'
      (f' := fun u => r * ((M + u : ℝ) : ℂ) ^ (r - 1))
      (fun u hu => (hderiv u ⟨by linarith [hu.1], by linarith [hu.2]⟩).hasDerivWithinAt)
      (fun u hu => by
        have hpos : 0 < M + u := by linarith [ha, hu.1]
        simpa only [cpow_sub (x := ((M + u : ℝ) : ℂ)) r 1 (by exact_mod_cast hpos.ne'),
          cpow_one] using
          hbound u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      b ⟨hab, le_rfl⟩
  have hplus := hseg 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hminus := hseg (-1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
  constructor
  · convert hplus using 1 <;> norm_num <;> ring
  · rw [norm_sub_rev]
    convert hminus using 1 <;> norm_num <;> ring

lemma centered_cpow_sub_center_norm_le_local (M : ℝ) (hM : 2 ≤ M)
    {r : ℂ} (hr : r.re ≤ 1) {u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖((M + u : ℝ) : ℂ) ^ r - (M : ℂ) ^ r‖
      ≤ 2 * ‖r‖ * |u| * Real.log (M + 1 / 2) := by
  have hbound : ∀ v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ‖r * ((M + v : ℝ) : ℂ) ^ (r - 1)‖
        ≤ ‖r‖ * (2 * Real.log (M + 1 / 2)) := by
    intro v hv
    have hpos : 0 < M + v := by linarith [hv.1]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [Complex.sub_re, Complex.one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg r)
    calc
      (M + v) ^ (r.re - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ M + v by linarith [hv.1]) (by linarith)
      _ ≤ 2 * Real.log (M + 1 / 2) := by
        have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
          (show (2 : ℝ) ≤ M + 1 / 2 by linarith)
        have htwo := Real.log_two_gt_d9
        linarith
  have hderiv : ∀ v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun w : ℝ => ((M + w : ℝ) : ℂ) ^ r)
        (r * ((M + v : ℝ) : ℂ) ^ (r - 1)) v := by
    intro v hv
    have hpos : 0 < M + v := by linarith [hv.1]
    have hbase : HasDerivAt (fun w : ℝ => ((M + w : ℝ) : ℂ)) 1 v := by
      simpa using ((hasDerivAt_id v).const_add M).ofReal_comp
    have h0 : ((M + v : ℝ) : ℂ) ∈ Complex.slitPlane := by
      simpa [Complex.slitPlane] using hpos
    apply (((hasDerivAt_id ((M + v : ℝ) : ℂ)).cpow_const (c := r) h0).scomp v hbase).congr_deriv
    simp only [id_eq, one_smul, mul_one]
  by_cases hu0 : 0 ≤ u
  · have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := 0) (b := u)
      (f' := fun v => r * ((M + v : ℝ) : ℂ) ^ (r - 1))
      (fun v hv => (hderiv v ⟨by linarith [hv.1], by linarith [hv.2, hu.2]⟩).hasDerivWithinAt)
      (fun v hv => hbound v (by constructor <;> linarith [hv.1, hv.2, hu.2]))
      u ⟨hu0, le_rfl⟩
    rw [abs_of_nonneg hu0]
    convert h using 1 <;> ring
  · have hneg : u ≤ 0 := le_of_not_ge hu0
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := u) (b := 0)
      (f' := fun v => r * ((M + v : ℝ) : ℂ) ^ (r - 1))
      (fun v hv => (hderiv v ⟨by linarith [hv.1, hu.1], by linarith [hv.2]⟩).hasDerivWithinAt)
      (fun v hv => hbound v (by constructor <;> linarith [hv.1, hv.2, hu.1]))
      0 ⟨hneg, by linarith [hu.1]⟩
    rw [norm_sub_rev, abs_of_nonpos hneg]
    convert h using 1 <;> ring

lemma abs_log_center_sub_le (M : ℝ) (hM : 2 ≤ M) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    |Real.log (M + u) - Real.log M| ≤ |u| / (M - 1 / 2) := by
  have hden : 0 < M - 1 / 2 := by linarith
  have hbound : ∀ v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ‖((M + v)⁻¹ : ℝ)‖ ≤ (M - 1 / 2)⁻¹ := by
    intro v hv
    have hpos : 0 < M + v := by linarith [hv.1]
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    exact (inv_le_inv₀ (a := M + v) (b := M - 1 / 2) hpos (by linarith [hv.1])).mpr
      (by linarith [hv.1])
  have hderiv : ∀ v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun w : ℝ => Real.log (M + w)) ((M + v)⁻¹) v := by
    intro v hv
    have hpos : 0 < M + v := by linarith [hv.1]
    have h := (Real.hasDerivAt_log (ne_of_gt hpos)).comp v ((hasDerivAt_id v).const_add M)
    simpa only [Function.comp_def, mul_one] using h
  by_cases hu0 : 0 ≤ u
  · have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := 0) (b := u) (f' := fun v => (M + v)⁻¹)
      (fun v hv => (hderiv v ⟨by linarith [hv.1], by linarith [hv.2, hu.2]⟩).hasDerivWithinAt)
      (fun v hv => hbound v (by constructor <;> linarith [hv.1, hv.2, hu.2]))
      u ⟨hu0, le_rfl⟩
    rw [abs_of_nonneg hu0]
    simpa only [add_zero, sub_zero, zero_sub, Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using h
  · have hneg : u ≤ 0 := le_of_not_ge hu0
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := u) (b := 0) (f' := fun v => (M + v)⁻¹)
      (fun v hv => (hderiv v ⟨by linarith [hv.1, hu.1], by linarith [hv.2]⟩).hasDerivWithinAt)
      (fun v hv => hbound v (by constructor <;> linarith [hv.1, hv.2, hu.1]))
      0 ⟨hneg, by linarith [hu.1]⟩
    rw [abs_sub_comm, abs_of_nonpos hneg]
    simpa only [add_zero, sub_zero, zero_sub, Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using h

lemma centeredPhiSub_integrand_deriv_norm_le (M : ℝ) (hM : 2 ≤ M) (z : ℂ)
    (hz : z.re ≤ 9 / 4) {u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖((M + u : ℝ) : ℂ) ^ (z - 1) * Complex.log ((M + u : ℝ) : ℂ)
        - (M : ℂ) ^ (z - 1) * Complex.log (M : ℂ)‖
      ≤ 2 * (2 * M) ^ (5 / 4 : ℝ) * Real.log (2 * M) := by
  have hpos : 0 < M + u := by linarith [hu.1]
  have hMp : 0 < M := by linarith
  have hlog : ‖Complex.log ((M + u : ℝ) : ℂ)‖ ≤ Real.log (2 * M) := by
    rw [← Complex.ofReal_log hpos.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [hu.1]))]
    exact Real.log_le_log hpos (by linarith [hu.2])
  have hlogM : ‖Complex.log (M : ℂ)‖ ≤ Real.log (2 * M) := by
    rw [← Complex.ofReal_log hMp.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log hMp (by linarith)
  have hpow : ‖((M + u : ℝ) : ℂ) ^ (z - 1)‖ ≤ (2 * M) ^ (5 / 4 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [Complex.sub_re, Complex.one_re]
    calc
      (M + u) ^ (z.re - 1) ≤ (M + u) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hu.1]) (by linarith)
      _ ≤ (2 * M) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith [hu.2]) (by norm_num)
  have hpowM : ‖(M : ℂ) ^ (z - 1)‖ ≤ (2 * M) ^ (5 / 4 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hMp]
    simp only [Complex.sub_re, Complex.one_re]
    calc
      M ^ (z.re - 1) ≤ M ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 * M) ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow hMp.le (by linarith) (by norm_num)
  calc
    _ ≤ ‖((M + u : ℝ) : ℂ) ^ (z - 1) * Complex.log ((M + u : ℝ) : ℂ)‖
        + ‖(M : ℂ) ^ (z - 1) * Complex.log (M : ℂ)‖ := norm_sub_le _ _
    _ ≤ (2 * M) ^ (5 / 4 : ℝ) * Real.log (2 * M)
        + (2 * M) ^ (5 / 4 : ℝ) * Real.log (2 * M) := by
      simpa only [norm_mul] using add_le_add
        (mul_le_mul hpow hlog (norm_nonneg _) (by positivity))
        (mul_le_mul hpowM hlogM (norm_nonneg _) (by positivity))
    _ = 2 * (2 * M) ^ (5 / 4 : ℝ) * Real.log (2 * M) := by ring

lemma centeredPhiSub_integrand_deriv_norm_le_sharp (M : ℝ) (hM : 2 ≤ M) (z : ℂ)
    (hz : z.re ≤ 2) {u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖((M + u : ℝ) : ℂ) ^ (z - 1) * Complex.log ((M + u : ℝ) : ℂ)
        - (M : ℂ) ^ (z - 1) * Complex.log (M : ℂ)‖
      ≤ 4 * M * Real.log (2 * M) := by
  have hpos : 0 < M + u := by linarith [hu.1]
  have hMp : 0 < M := by linarith
  have hlog : ‖Complex.log ((M + u : ℝ) : ℂ)‖ ≤ Real.log (2 * M) := by
    rw [← Complex.ofReal_log hpos.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [hu.1]))]
    exact Real.log_le_log hpos (by linarith [hu.2])
  have hlogM : ‖Complex.log (M : ℂ)‖ ≤ Real.log (2 * M) := by
    rw [← Complex.ofReal_log hMp.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log hMp (by linarith)
  have hre : z.re - 1 ≤ 1 := by linarith
  have hpow : ‖((M + u : ℝ) : ℂ) ^ (z - 1)‖ ≤ 2 * M := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [Complex.sub_re, Complex.one_re]
    by_cases ha : 0 ≤ z.re - 1
    · calc
        (M + u) ^ (z.re - 1) ≤ (M + u) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hu.1]) hre
        _ = M + u := Real.rpow_one _
        _ ≤ 2 * M := by linarith [hu.2]
    · calc
        (M + u) ^ (z.re - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hu.1]) (le_of_not_ge ha)
        _ ≤ 2 * M := by linarith
  have hpowM : ‖(M : ℂ) ^ (z - 1)‖ ≤ 2 * M := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hMp]
    simp only [Complex.sub_re, Complex.one_re]
    by_cases ha : 0 ≤ z.re - 1
    · calc
        M ^ (z.re - 1) ≤ M ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hre
        _ = M := Real.rpow_one _
        _ ≤ 2 * M := by linarith
    · calc
        M ^ (z.re - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (le_of_not_ge ha)
        _ ≤ 2 * M := by linarith
  have hlog0 : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  calc
    _ ≤ ‖((M + u : ℝ) : ℂ) ^ (z - 1) * Complex.log ((M + u : ℝ) : ℂ)‖
        + ‖(M : ℂ) ^ (z - 1) * Complex.log (M : ℂ)‖ := norm_sub_le _ _
    _ ≤ (2 * M) * Real.log (2 * M) + (2 * M) * Real.log (2 * M) := by
      simpa only [norm_mul] using add_le_add
        (mul_le_mul hpow hlog (norm_nonneg _) (by linarith))
        (mul_le_mul hpowM hlogM (norm_nonneg _) (by linarith))
    _ = 4 * M * Real.log (2 * M) := by ring

lemma centeredPhiSub_deriv_norm_le (M : ℝ) (hM : 2 ≤ M) (s : ℂ)
    (hs : s.re ≤ 2) :
    ‖(∫ u : ℝ in (-1 / 2)..(1 / 2),
        (((M + u : ℝ) : ℂ) ^ (s - 1) * Complex.log ((M + u : ℝ) : ℂ)
          - (M : ℂ) ^ (s - 1) * Complex.log (M : ℂ)))‖
      ≤ 4 * M * Real.log (2 * M) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (C := 4 * M * Real.log (2 * M))
    (fun u hu => centeredPhiSub_integrand_deriv_norm_le_sharp M hM s hs (u := u) (by
      rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
      exact ⟨le_trans (by norm_num : (-1 / 2 : ℝ) ≤ -1 / 2) hu.1.le, hu.2⟩))
  norm_num [Complex.ofReal_add] at h ⊢
  exact h

set_option maxHeartbeats 800000 in
lemma centeredPhiSub_hasDerivAt (M : ℝ) (hM : 2 ≤ M) (s : ℂ) (hs : s.re ≤ 2) :
    HasDerivAt
      (fun z : ℂ => ∫ u : ℝ in (-1 / 2)..(1 / 2),
        (((M + u : ℝ) : ℂ) ^ (z - 1) - (M : ℂ) ^ (z - 1)))
      (∫ u : ℝ in (-1 / 2)..(1 / 2),
        (((M + u : ℝ) : ℂ) ^ (s - 1) * Complex.log ((M + u : ℝ) : ℂ)
          - (M : ℂ) ^ (s - 1) * Complex.log (M : ℂ))) s := by
  let F : ℂ → ℝ → ℂ := fun z u =>
    ((M + u : ℝ) : ℂ) ^ (z - 1) - (M : ℂ) ^ (z - 1)
  let F' : ℂ → ℝ → ℂ := fun z u =>
    ((M + u : ℝ) : ℂ) ^ (z - 1) * Complex.log ((M + u : ℝ) : ℂ)
      - (M : ℂ) ^ (z - 1) * Complex.log (M : ℂ)
  let C : ℝ := 2 * (2 * M) ^ (5 / 4 : ℝ) * Real.log (2 * M)
  have hioc : ∀ u : ℝ, u ∈ Set.uIoc (-1 / 2) (1 / 2) →
      u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hu
    exact ⟨le_trans (show (-1 / 2 : ℝ) ≤ -1 / 2 by norm_num) (le_of_lt hu.1), hu.2⟩
  have hbase : ContinuousOn (fun u : ℝ => ((M + u : ℝ) : ℂ))
      (Set.Icc (-1 / 2) (1 / 2)) := by fun_prop
  have hbase_slit : ∀ u : ℝ, u ∈ Set.Icc (-1 / 2) (1 / 2) →
      ((M + u : ℝ) : ℂ) ∈ Complex.slitPlane := by
    intro u hu
    rw [Complex.mem_slitPlane_iff]
    left
    simpa using (show 0 < M + u by linarith [hu.1])
  have hbase_ne : ∀ u : ℝ, u ∈ Set.Icc (-1 / 2) (1 / 2) →
      ((M + u : ℝ) : ℂ) ≠ 0 := by
    intro u hu
    have hp : 0 < M + u := by linarith [hu.1]
    exact_mod_cast hp.ne'
  have hpow : ∀ z : ℂ, ContinuousOn (fun u : ℝ => ((M + u : ℝ) : ℂ) ^ (z - 1))
      (Set.Icc (-1 / 2) (1 / 2)) := by
    intro z
    exact hbase.cpow_const (b := z - 1) hbase_slit
  have hlog : ContinuousOn (fun u : ℝ => Complex.log ((M + u : ℝ) : ℂ))
      (Set.Icc (-1 / 2) (1 / 2)) := hbase.clog hbase_slit
  have hcontIcc : ∀ z : ℂ, ContinuousOn (F z) (Set.Icc (-1 / 2) (1 / 2)) := by
    intro z
    exact (hpow z).sub continuousOn_const
  have hcont'Icc : ∀ z : ℂ, ContinuousOn (F' z) (Set.Icc (-1 / 2) (1 / 2)) := by
    intro z
    exact ((hpow z).mul hlog).sub continuousOn_const
  have hcont : ∀ z : ℂ, ContinuousOn (F z) (Set.uIoc (-1 / 2) (1 / 2)) := by
    intro z
    exact (hcontIcc z).mono hioc
  have hcont' : ∀ z : ℂ, ContinuousOn (F' z) (Set.uIoc (-1 / 2) (1 / 2)) := by
    intro z
    exact (hcont'Icc z).mono hioc
  have hderiv : ∀ z : ℂ, ∀ u : ℝ, u ∈ Set.uIoc (-1 / 2) (1 / 2) →
      HasDerivAt (fun w : ℂ => F w u) (F' z u) z := by
    intro z u hu
    have hpos : 0 < M + u := by linarith [(hioc u hu).1]
    have hMp : 0 < M := by linarith
    have hA := ((hasDerivAt_id' (x := z)).sub_const 1).const_cpow
      (c := ((M + u : ℝ) : ℂ)) (Or.inl (by exact_mod_cast hpos.ne'))
    have hB := ((hasDerivAt_id' (x := z)).sub_const 1).const_cpow
      (c := (M : ℂ)) (Or.inl (by exact_mod_cast hMp.ne'))
    convert hA.sub hB using 1
    · ext x y
      rfl
    · ext x y
      rfl
    · funext w
      rfl
    · simp [F']
  have hbound : ∀ z ∈ Metric.ball s (1 / 4 : ℝ), ∀ u ∈ Set.uIoc (-1 / 2) (1 / 2),
      ‖F' z u‖ ≤ C := by
    intro z hz u hu
    have hzre : z.re < s.re + 1 / 4 := by
      have hh := Complex.abs_re_le_norm (z - s)
      have hdist : ‖z - s‖ < 1 / 4 := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hz
      rw [Complex.sub_re] at hh
      linarith [(abs_le.mp hh).2]
    exact centeredPhiSub_integrand_deriv_norm_le M hM z (by linarith [hs]) (hioc u hu)
  have hmeas' : AEStronglyMeasurable (F' s) (volume.restrict (Set.uIoc (-1 / 2) (1 / 2))) :=
    (hcont' s).aestronglyMeasurable measurableSet_uIoc
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => C)
    (μ := volume) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1 / 4))
    (Eventually.of_forall (fun z => (hcont z).aestronglyMeasurable measurableSet_uIoc))
    ((hcontIcc s).intervalIntegrable_of_Icc (by norm_num))
    hmeas'
    (by filter_upwards [] with u hu x hx; exact hbound x hx u hu)
    (_root_.intervalIntegrable_const (μ := volume) (c := C)
      (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)))
    (by filter_upwards [] with u hu z hz; exact hderiv z u hu)
  exact h.2

lemma centeredResiduePhiDeriv_sub_eq_sum (N : ℕ) (hN : 2 ≤ N) {s : ℂ}
    (hs : s ≠ 0) (hsre : s.re ≤ 2) :
    centeredResiduePhiDeriv N s - residuePhiDeriv N s =
      ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N k : ℂ) *
          (∫ u : ℝ in (-1 / 2)..(1 / 2),
            ((((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1)
                * Complex.log (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ)
              - (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1)
                * Complex.log (((N : ℝ) + (k : ℝ) : ℝ) : ℂ))) := by
  let S : Finset ℤ := Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)
  let g : ℤ → ℂ → ℂ := fun k z => (kappa N k : ℂ) *
    (∫ u : ℝ in (-1 / 2)..(1 / 2),
      ((((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (z - 1)
        - (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (z - 1)))
  let g' : ℤ → ℂ := fun k => (kappa N k : ℂ) *
    (∫ u : ℝ in (-1 / 2)..(1 / 2),
      ((((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1)
          * Complex.log (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ)
        - (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1)
          * Complex.log (((N : ℝ) + (k : ℝ) : ℝ) : ℂ)))
  have hg : ∀ k ∈ S, HasDerivAt (g k) (g' k) s := by
    intro k hk
    have hM : 2 ≤ (N : ℝ) + (k : ℝ) := by
      have hk' := Finset.mem_Icc.mp hk
      exact_mod_cast (show (2 : ℤ) ≤ (N : ℤ) + k by omega)
    have h := (centeredPhiSub_hasDerivAt ((N : ℝ) + (k : ℝ)) hM s hsre
      ).const_mul (kappa N k : ℂ)
    simpa only [g, g', add_assoc] using h
  have hsum : HasDerivAt (fun z => ∑ k ∈ S, g k z) (∑ k ∈ S, g' k) s := by
    exact HasDerivAt.fun_sum hg
  have hsub := (hasDerivAt_centeredResiduePhi N hs).sub (hasDerivAt_residuePhi N s)
  have heq : (fun z => ∑ k ∈ S, g k z) =ᶠ[𝓝 s]
      (fun z => centeredResiduePhi N z - residuePhi N z) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    rw [centeredResiduePhi_sub_eq_sum N hz]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hM : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by
      exact_mod_cast (show (2 : ℤ) ≤ (N : ℤ) + k by omega)
    have hb : ContinuousOn
        (fun u : ℝ => (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ))
        (Set.Icc (-1 / 2) (1 / 2)) := by fun_prop
    have hc : ContinuousOn
        (fun u : ℝ => (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (z - 1))
        (Set.Icc (-1 / 2) (1 / 2)) := by
      apply hb.cpow_const
      intro u hu
      rw [Complex.mem_slitPlane_iff]
      left
      simpa using (show 0 < (N : ℝ) + (k : ℝ) + u by linarith [hu.1])
    have hi1 := hc.intervalIntegrable_of_Icc (μ := volume)
      (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    have hi2 : IntervalIntegrable
        (fun _ : ℝ => (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (z - 1)) volume
        (-1 / 2) (1 / 2) := _root_.intervalIntegrable_const (μ := volume)
    dsimp only [g]
    rw [intervalIntegral.integral_sub hi1 hi2]
    simp only [intervalIntegral.integral_const, Complex.real_smul]
    norm_num
  have hunique := (hsub.congr_of_eventuallyEq heq).unique hsum
  simpa only [g', S] using hunique

lemma centeredResiduePhiDeriv_sub_norm_le (N : ℕ) (hN : 2 ≤ N) {s : ℂ}
    (hs : s ≠ 0) (hsre : s.re ≤ 2) :
    ‖centeredResiduePhiDeriv N s - residuePhiDeriv N s‖ ≤
      (8 * (N : ℝ) * Real.log (4 * (N : ℝ))) *
        ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by
  let S : Finset ℤ := Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)
  let C : ℝ := 8 * (N : ℝ) * Real.log (4 * (N : ℝ))
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm : ∀ k ∈ S,
      ‖(kappa N k : ℂ) *
        (∫ u : ℝ in (-1 / 2)..(1 / 2),
          ((((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1)
              * Complex.log (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ)
            - (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1)
              * Complex.log (((N : ℝ) + (k : ℝ) : ℝ) : ℂ)))‖ ≤ C * |kappa N k| := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hM : 2 ≤ (N : ℝ) + (k : ℝ) := by
      exact_mod_cast (show (2 : ℤ) ≤ (N : ℤ) + k by omega)
    have hMle : (N : ℝ) + (k : ℝ) ≤ 2 * (N : ℝ) := by
      exact_mod_cast (show (N : ℤ) + k ≤ 2 * (N : ℤ) by omega)
    have hb := centeredPhiSub_deriv_norm_le ((N : ℝ) + (k : ℝ)) hM s hsre
    have hlog : Real.log (2 * ((N : ℝ) + (k : ℝ))) ≤ Real.log (4 * (N : ℝ)) :=
      Real.log_le_log (by linarith [hM])
        (by nlinarith [hMle])
    have hlog0 : 0 ≤ Real.log (2 * ((N : ℝ) + (k : ℝ))) :=
      Real.log_nonneg (by linarith [hM])
    have hb' : ‖(∫ u : ℝ in (-1 / 2)..(1 / 2),
        ((((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1)
            * Complex.log (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ)
          - (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1)
            * Complex.log (((N : ℝ) + (k : ℝ) : ℝ) : ℂ)))‖ ≤ C := by
      dsimp [C]
      calc
        _ ≤ 4 * ((N : ℝ) + (k : ℝ)) * Real.log (2 * ((N : ℝ) + (k : ℝ))) := hb
        _ ≤ 4 * (2 * (N : ℝ)) * Real.log (4 * (N : ℝ)) :=
          mul_le_mul (by nlinarith [hMle]) hlog hlog0 (by positivity)
        _ = _ := by ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |kappa N k| * _ ≤ |kappa N k| * C :=
        mul_le_mul_of_nonneg_left hb' (abs_nonneg _)
      _ = C * |kappa N k| := mul_comm _ _
  rw [centeredResiduePhiDeriv_sub_eq_sum N hN hs hsre]
  change ‖∑ k ∈ S, _‖ ≤ C * ∑ k ∈ S, |kappa N k|
  calc
    _ ≤ ∑ k ∈ S, ‖(kappa N k : ℂ) *
        (∫ u : ℝ in (-1 / 2)..(1 / 2),
          ((((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1)
              * Complex.log (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ)
            - (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1)
              * Complex.log (((N : ℝ) + (k : ℝ) : ℝ) : ℂ)))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S, C * |kappa N k| := Finset.sum_le_sum hterm
    _ = C * ∑ k ∈ S, |kappa N k| := by rw [Finset.mul_sum]

lemma centeredResiduePhiExt_sub_residuePhi_segment_norm_le (N : ℕ) (hN : 2 ≤ N)
    {ρ : ℂ} (hρ : ρ ∈ zetaZeros) :
    ‖centeredResiduePhiExt N (1 + ρ) - residuePhi N (1 + ρ)‖ ≤
      (8 * (N : ℝ) * Real.log (4 * (N : ℝ)) *
        ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|) * ‖ρ‖ := by
  let C : ℝ := 8 * (N : ℝ) * Real.log (4 * (N : ℝ)) *
    ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|
  let f : ℝ → ℂ := fun t => centeredResiduePhiExt N (1 + t * ρ) - residuePhi N (1 + t * ρ)
  let f' : ℝ → ℂ := fun t => ρ *
    (centeredResiduePhiDeriv N (1 + t * ρ) - residuePhiDeriv N (1 + t * ρ))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hre : (1 + t * ρ).re = 1 + t * ρ.re := by simp
    have hs0 : 1 + t * ρ ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      rw [hre] at hr
      simp only [Complex.zero_re] at hr
      have hρ' := zetaZeros_strip ρ hρ
      nlinarith [ht.1, hρ'.1]
    have hsre : (1 + t * ρ).re ≤ 2 := by
      rw [hre]
      have hρ' := zetaZeros_strip ρ hρ
      nlinarith [ht.2, hρ'.2]
    have hbase : HasDerivAt (fun x : ℝ => 1 + x * ρ) ρ t := by
      have hb : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      simpa using (hb.mul_const ρ).const_add 1
    have h := ((hasDerivAt_centeredResiduePhiExt N hs0).sub
      (hasDerivAt_residuePhi N (1 + t * ρ))).scomp t hbase
    convert h using 1
    · ext x y
      rfl
    · ext x y
      rfl
    · change ρ * (centeredResiduePhiDeriv N (1 + t * ρ) - residuePhiDeriv N (1 + t * ρ)) =
        ρ • (centeredResiduePhiDeriv N (1 + t * ρ) - residuePhiDeriv N (1 + t * ρ))
      rw [smul_eq_mul]
  have hbound : ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖f' t‖ ≤ ‖ρ‖ * C := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hre : (1 + t * ρ).re = 1 + t * ρ.re := by simp
    have hs0 : 1 + t * ρ ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      rw [hre] at hr
      simp only [Complex.zero_re] at hr
      have hρ' := zetaZeros_strip ρ hρ
      nlinarith [ht.1, hρ'.1]
    have hsre : (1 + t * ρ).re ≤ 2 := by
      rw [hre]
      have hρ' := zetaZeros_strip ρ hρ
      nlinarith [ht.2, hρ'.2]
    dsimp only [f']
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (centeredResiduePhiDeriv_sub_norm_le N hN hs0 hsre) (norm_nonneg ρ)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := (0 : ℝ)) (b := 1) (f' := f')
    (fun t ht => (hderiv t (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ⟨ht.1, ht.2⟩)).hasDerivWithinAt)
    (fun t ht => hbound t (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact ⟨ht.1, ht.2.le⟩)) 1 ⟨by norm_num, le_rfl⟩
  dsimp only [f] at h
  norm_num at h
  rw [centeredResiduePhiExt_one, sub_self, sub_zero] at h
  simpa only [C, mul_comm] using h

lemma centered_power_second_deriv_bound (M : ℝ) (hM : 2 ≤ M) (r : ℂ)
    (hr0 : r.re ≤ 1) :
    let f : ℝ → ℂ := fun u => ((M + u : ℝ) : ℂ) ^ r
    let f' : ℝ → ℂ := fun u => r * ((M + u : ℝ) : ℂ) ^ (r - 1)
    let f'' : ℝ → ℂ := fun u => r * (r - 1) * ((M + u : ℝ) : ℂ) ^ (r - 2)
    (∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt f (f' u) u) ∧
      (∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt f' (f'' u) u) ∧
      (∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖f'' u‖ ≤ ‖r‖ * ‖r - 1‖ / (M - 1 / 2)) := by
  intro f f' f''
  have hbase : ∀ u : ℝ, HasDerivAt (fun w : ℝ => ((M + w : ℝ) : ℂ)) 1 u := by
    intro u
    simpa using ((hasDerivAt_id u).const_add M).ofReal_comp
  have hderiv : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt f (f' u) u := by
    intro u hu
    have hpos : 0 < M + u := by linarith [hu.1]
    have h0 : ((M + u : ℝ) : ℂ) ∈ Complex.slitPlane := by
      simpa [Complex.slitPlane] using hpos
    simpa only [f, f', Function.comp_def, id_eq, one_smul, one_mul, mul_one,
      Complex.ofReal_add, mul_comm] using
      (((hasDerivAt_id ((M + u : ℝ) : ℂ)).cpow_const (c := r) h0).scomp u (hbase u))
  have hderiv' : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt f' (f'' u) u := by
    intro u hu
    have hpos : 0 < M + u := by linarith [hu.1]
    have h0 : ((M + u : ℝ) : ℂ) ∈ Complex.slitPlane := by
      simpa [Complex.slitPlane] using hpos
    have h := (((hasDerivAt_id ((M + u : ℝ) : ℂ)).cpow_const (c := r - 1) h0).scomp u
      (hbase u)).const_mul r
    have h' : HasDerivAt f'
        (r * ((r - 1) * ((M + u : ℝ) : ℂ) ^ (r - 1 - 1))) u := by
      simpa only [f', Function.comp_def, id_eq, one_smul, mul_one, Complex.ofReal_add] using h
    exact h'.congr_deriv (by simp only [f'', Complex.ofReal_add]; ring)
  refine ⟨hderiv, hderiv', ?_⟩
  intro u hu
  have hpos : 0 < M + u := by linarith [hu.1]
  have hge : 1 ≤ M + u := by linarith [hu.1]
  have hden : 0 < M - 1 / 2 := by linarith
  rw [show f'' u = r * (r - 1) * ((M + u : ℝ) : ℂ) ^ (r - 2) from rfl,
    norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  simp only [Complex.sub_re]
  have hpow : (M + u) ^ (r.re - 2) ≤ (M - 1 / 2)⁻¹ := by
    calc
      (M + u) ^ (r.re - 2) ≤ (M + u) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge (by linarith)
      _ = (M + u)⁻¹ := Real.rpow_neg_one _
      _ ≤ (M - 1 / 2)⁻¹ := (inv_le_inv₀ hpos hden).2 (by linarith [hu.1])
  calc
    ‖r‖ * ‖r - 1‖ * (M + u) ^ (r.re - 2)
        ≤ ‖r‖ * ‖r - 1‖ * (M - 1 / 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖r‖ * ‖r - 1‖ / (M - 1 / 2) := by ring

lemma centeredR1_sub_R1_norm_le (N : ℕ) (hN : 2 ≤ N) :
    ‖centeredR1 N - R1 N‖ ≤
      ((8 * (N : ℝ) * Real.log (4 * (N : ℝ)) *
        ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|) / logN N) *
        ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ := by
  let C : ℝ := 8 * (N : ℝ) * Real.log (4 * (N : ℝ)) *
    ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|
  have hL : 0 < logN N := logN_pos N (by omega)
  have hterm : ∀ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        (centeredResiduePhiExt N (1 + ρ) - residuePhi N (1 + ρ))‖
        ≤ (C / logN N) * ‖(zetaZeroMult ρ : ℂ)‖ := by
    intro ρ hρ
    have hρnorm : 0 < ‖ρ‖ := zetaZero_norm_pos hρ
    have hcoeff : ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ =
        ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) := by
      have hnorm : ‖(logN N : ℂ)‖ = logN N := by
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
      rw [norm_div, norm_mul, hnorm]
    rw [norm_mul, hcoeff]
    calc
      _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)) * (C * ‖ρ‖) :=
        mul_le_mul_of_nonneg_left
          (centeredResiduePhiExt_sub_residuePhi_segment_norm_le N hN hρ)
          (div_nonneg (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _)))
      _ = (C / logN N) * ‖(zetaZeroMult ρ : ℂ)‖ := by
        field_simp [ne_of_gt hL, ne_of_gt hρnorm]
        <;> ring
  unfold centeredR1 R1
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  change ‖∑ ρ ∈ zetaZeros, _‖ ≤ (C / logN N) * ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖
  calc
    _ ≤ ∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        (centeredResiduePhiExt N (1 + ρ) - residuePhi N (1 + ρ))‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ zetaZeros, (C / logN N) * ‖(zetaZeroMult ρ : ℂ)‖ :=
      Finset.sum_le_sum hterm
    _ = (C / logN N) * ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ := by
      rw [Finset.mul_sum]

lemma norm_centered_second_diff_le_of_deriv_le {f f' f'' : ℝ → ℂ} {C : ℝ}
    (hC : 0 ≤ C)
    (hf : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt f' (f'' u) u)
    (hbound : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖f'' u‖ ≤ C)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ‖f u + f (-u) - 2 • f 0‖ ≤ 2 * C * u ^ 2 := by
  let g : ℝ → ℂ := fun x => f x + f (-x) - 2 • f 0
  let g' : ℝ → ℂ := fun x => f' x - f' (-x)
  let g'' : ℝ → ℂ := fun x => f'' x + f'' (-x)
  have hpos (u : ℝ) (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2) : ‖g u‖ ≤ 2 * C * u ^ 2 := by
    have hmem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) u) :
        x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hnegmem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) u) :
        -x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hg : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (g' x) x := by
      intro x hx
      have h := ((hf x (hmem hx)).add ((hf (-x) (hnegmem hx)).scomp x (hasDerivAt_neg x))).sub_const
        (2 • f 0)
      simpa only [g, g', Function.comp_def, Pi.add_def, mul_neg, mul_one, neg_one_smul,
        sub_eq_add_neg] using h
    have hg' : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt g' (g'' x) x := by
      intro x hx
      have h := (hf' x (hmem hx)).sub ((hf' (-x) (hnegmem hx)).scomp x (hasDerivAt_neg x))
      simpa only [g', g'', Function.comp_def, Pi.sub_def, mul_neg, mul_one, neg_one_smul,
        sub_neg_eq_add] using h
    have hg'' : ∀ x ∈ Set.Icc (0 : ℝ) u, ‖g'' x‖ ≤ 2 * C := by
      intro x hx
      dsimp [g'']
      calc
        _ ≤ ‖f'' x‖ + ‖f'' (-x)‖ := norm_add_le _ _
        _ ≤ C + C := add_le_add (hbound x (hmem hx)) (hbound (-x) (hnegmem hx))
        _ = 2 * C := by ring
    have hfirst : ∀ x ∈ Set.Icc (0 : ℝ) u, ‖g' x‖ ≤ 2 * C * u := by
      intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hseg := norm_image_sub_le_of_norm_deriv_le_segment'
        (a := (0 : ℝ)) (b := x) (f' := g'')
        (fun t ht => (hg' t ⟨ht.1, le_trans ht.2 hx.2⟩).hasDerivWithinAt)
        (fun t ht => hg'' t ⟨ht.1, le_trans ht.2.le hx.2⟩)
        x ⟨hx0, le_rfl⟩
      have hg0 : g' 0 = 0 := by simp [g']
      rw [hg0, sub_zero] at hseg
      calc
        ‖g' x‖ ≤ 2 * C * (x - 0) := hseg
        _ ≤ 2 * C * u := mul_le_mul_of_nonneg_left (by simpa using hx.2) (by positivity)
    have hmain := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := (0 : ℝ)) (b := u) (f' := g')
      (fun x hx => (hg x hx).hasDerivWithinAt)
      (fun x hx => hfirst x ⟨hx.1, hx.2.le⟩)
      u ⟨hu0, le_rfl⟩
    have hg0 : g 0 = 0 := by simp only [g, neg_zero, two_smul]; abel
    rw [hg0, sub_zero] at hmain
    calc
      ‖g u‖ ≤ (2 * C * u) * (u - 0) := hmain
      _ = 2 * C * u ^ 2 := by ring
  by_cases hu0 : 0 ≤ u
  · exact hpos u hu0 hu.2
  · have hun : u ≤ 0 := le_of_not_ge hu0
    have hv0 : 0 ≤ -u := by linarith
    have hv2 : -u ≤ 1 / 2 := by linarith [hu.1]
    have h := hpos (-u) hv0 hv2
    have heq : g u = g (-u) := by
      dsimp [g]
      rw [neg_neg]
      abel
    change ‖g u‖ ≤ 2 * C * u ^ 2
    rw [heq]
    simpa only [neg_sq] using h

lemma centered_integral_second_order_norm_le {f f' f'' : ℝ → ℂ} {C : ℝ}
    (hC : 0 ≤ C)
    (hf : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), HasDerivAt f' (f'' u) u)
    (hbound : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖f'' u‖ ≤ C) :
    ‖∫ u : ℝ in (-1 / 2)..(1 / 2), f u - f 0‖ ≤ C / 12 := by
  have hcont : ContinuousOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    intro u hu
    exact (hf u hu).continuousAt.continuousWithinAt
  have hconst : Continuous (fun _ : ℝ => f 0) := continuous_const
  have hi : IntervalIntegrable (fun u => f u - f 0) MeasureTheory.volume (-1 / 2) (1 / 2) :=
    (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hcont).sub
      (hconst.intervalIntegrable (-1 / 2) (1 / 2))
  have hsym : (∫ u : ℝ in (-1 / 2)..(1 / 2), f u - f 0) =
      (∫ u : ℝ in (-1 / 2)..(1 / 2), f u + f (-u) - 2 • f 0) / 2 := by
    have hneg : (∫ u : ℝ in (-1 / 2)..(1 / 2), f (-u)) =
        ∫ u : ℝ in (-1 / 2)..(1 / 2), f u := by
      rw [intervalIntegral.integral_comp_neg]
      norm_num
    rw [show (fun u : ℝ => f u + f (-u) - 2 • f 0) =
        (fun u => (f u - f 0) + (f (-u) - f 0)) by
          funext u
          simp only [two_smul]
          abel]
    have hcontNeg : ContinuousOn (fun u => f (-u)) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
      apply hcont.comp continuous_neg.continuousOn
      intro u hu
      constructor <;> linarith [hu.1, hu.2]
    have hiNeg : IntervalIntegrable (fun u => f (-u) - f 0) MeasureTheory.volume (-1 / 2) (1 / 2) :=
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hcontNeg).sub
        (hconst.intervalIntegrable (-1 / 2) (1 / 2))
    have hsum := intervalIntegral.integral_add
      (f := fun u => f u - f 0) (g := fun u => f (-u) - f 0) hi hiNeg
    have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      (f := fun u => f (-u)) (g := fun _ => f 0)
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hcontNeg)
      (hconst.intervalIntegrable (-1 / 2) (1 / 2))
    rw [hsum, hsub, hneg]
    have hcint : (∫ _ : ℝ in (-1 / 2)..(1 / 2), f 0) = f 0 := by
      rw [intervalIntegral.integral_const]
      norm_num [Complex.real_smul]
    have hleft := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
      (f := f) (g := fun _ => f 0)
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hcont)
      (hconst.intervalIntegrable (-1 / 2) (1 / 2))
    rw [hleft, hcint]
    ring
  have hpoint : ∀ u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      ‖f u + f (-u) - 2 • f 0‖ ≤ 2 * C * u ^ 2 := by
    intro u hu
    exact norm_centered_second_diff_le_of_deriv_le hC hf hf' hbound ⟨hu.1.le, hu.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (f := fun u => f u + f (-u) - 2 • f 0) (g := fun u => 2 * C * u ^ 2)
    (by norm_num) (Filter.Eventually.of_forall hpoint)
    (((by fun_prop : Continuous (fun u : ℝ => 2 * C * u ^ 2)).intervalIntegrable
      (μ := MeasureTheory.volume) (-1 / 2) (1 / 2)))
  have heval : (∫ u : ℝ in (-1 / 2)..(1 / 2), 2 * C * u ^ 2) = C / 6 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  rw [heval] at h
  calc
    ‖∫ u : ℝ in (-1 / 2)..(1 / 2), f u - f 0‖ =
        ‖(∫ u : ℝ in (-1 / 2)..(1 / 2), f u + f (-u) - 2 • f 0) / 2‖ := by
      rw [hsym]
    _ ≤ (C / 6) / 2 := by
      rw [norm_div, norm_ofNat]
      exact div_le_div_of_nonneg_right h (by norm_num)
    _ = C / 12 := by ring

lemma centeredResiduePhiExt_sub_residuePhi_second_order_norm_le (N : ℕ) (hN : 2 ≤ N)
    {s : ℂ} (hs : s ≠ 0) (hs1 : 1 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖centeredResiduePhiExt N s - residuePhi N s‖ ≤
      (‖s - 1‖ * ‖s - 2‖ / 12) *
        ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          |kappa N k| / (((N : ℝ) + (k : ℝ)) - 1 / 2) := by
  rw [centeredResiduePhiExt_eq N hs, centeredResiduePhi_sub_eq_sum N hs]
  calc
    _ ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        ‖(kappa N k : ℂ) *
          ((∫ u : ℝ in (-1 / 2)..(1 / 2),
              (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1)) -
            (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        |kappa N k| * ((‖s - 1‖ * ‖s - 2‖ / 12) /
          (((N : ℝ) + (k : ℝ)) - 1 / 2)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk2 : (2 : ℤ) ≤ (N : ℤ) + k := by omega
      have hM : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by exact_mod_cast hk2
      have hden : 0 < ((N : ℝ) + (k : ℝ)) - 1 / 2 := by linarith
      have h := centered_power_second_deriv_bound ((N : ℝ) + (k : ℝ)) hM (s - 1)
        (by simp only [Complex.sub_re, Complex.one_re]; linarith)
      rcases h with ⟨hf, hf', hbound⟩
      have hbound' : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
          ‖(s - 1) * (s - 1 - 1) * (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1 - 2)‖
            ≤ ‖s - 1‖ * ‖s - 2‖ / (((N : ℝ) + (k : ℝ)) - 1 / 2) := by
        simpa only [show s - 1 - 1 = s - 2 by ring] using hbound
      have hC : 0 ≤ ‖s - 1‖ * ‖s - 2‖ / (((N : ℝ) + (k : ℝ)) - 1 / 2) := by
        positivity
      have hi := centered_integral_second_order_norm_le hC hf hf' hbound'
      have hi' : ‖∫ u : ℝ in (-1 / 2)..(1 / 2),
          (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1) -
            (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1)‖
          ≤ (‖s - 1‖ * ‖s - 2‖ / (((N : ℝ) + (k : ℝ)) - 1 / 2)) / 12 := by
        simpa only [add_zero] using hi
      have hcont : ContinuousOn (fun u : ℝ => (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1))
          (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
        intro u hu
        exact (hf u hu).continuousAt.continuousWithinAt
      have hif : IntervalIntegrable (fun u : ℝ =>
          (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1))
          MeasureTheory.volume (-1 / 2) (1 / 2) :=
        ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hcont
      have hic : IntervalIntegrable (fun _ : ℝ =>
          (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1))
          MeasureTheory.volume (-1 / 2) (1 / 2) :=
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) (1 / 2))
      have hcint : (∫ _ : ℝ in (-1 / 2)..(1 / 2),
          (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1)) =
          (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1) := by
        rw [intervalIntegral.integral_const]
        norm_num [Complex.real_smul]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hcint,
        ← intervalIntegral.integral_sub (μ := MeasureTheory.volume) hif hic]
      calc
        |kappa N k| * ‖∫ u : ℝ in (-1 / 2)..(1 / 2),
            (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1) -
              (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1)‖
            ≤ |kappa N k| * ((‖s - 1‖ * ‖s - 2‖ /
                (((N : ℝ) + (k : ℝ)) - 1 / 2)) / 12) :=
          mul_le_mul_of_nonneg_left hi' (abs_nonneg _)
        _ = _ := by ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

lemma sum_Icc_two_sub_N_eq (N : ℕ) (hN : 2 ≤ N) (f : ℤ → ℝ) :
    (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), f k) =
      f 0 + (∑ j ∈ Finset.range (N - 2), f (-((j + 1 : ℕ) : ℤ))) +
        ∑ j ∈ Finset.range N, f ((j + 1 : ℕ) : ℤ) := by
  have hlen : ((N : ℤ) + 1 - (2 - (N : ℤ))).toNat = 2 * N - 1 := by
    have h : (N : ℤ) + 1 - (2 - (N : ℤ)) = ((2 * N - 1 : ℕ) : ℤ) := by
      have hN' : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
      omega
    rw [h]
    norm_cast
  rw [Int.Icc_eq_finset_map, hlen, Finset.sum_map]
  simp only [Function.Embedding.trans_apply, addLeftEmbedding_apply, Nat.castEmbedding_apply,
    sub_eq_add_neg]
  rw [show (fun x : ℕ => f (2 + -(N : ℤ) + (x : ℤ))) =
      (fun x : ℕ => f ((x : ℤ) + 2 - (N : ℤ))) by
    funext x
    congr 1
    ring]
  change (∑ i ∈ Finset.range (2 * N - 1), f ((i : ℤ) + 2 - (N : ℤ))) = _
  rw [show 2 * N - 1 = (N - 1) + N by omega, Finset.sum_range_add]
  have hneg : (∑ i ∈ Finset.range (N - 1), f ((i : ℤ) + 2 - (N : ℤ))) =
      f 0 + ∑ j ∈ Finset.range (N - 2), f (-((j + 1 : ℕ) : ℤ)) := by
    rw [← Finset.sum_range_reflect (fun i : ℕ => f ((i : ℤ) + 2 - (N : ℤ))) (N - 1)]
    have hreflect : (∑ j ∈ Finset.range (N - 1),
        f (((N - 1 - 1 - j : ℕ) : ℤ) + 2 - (N : ℤ))) =
        ∑ j ∈ Finset.range (N - 1), f (-(j : ℤ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ N - 2 := by have := Finset.mem_range.mp hj; omega
      have hcast : ((N - 2 - j : ℕ) : ℤ) = (N - 2 : ℕ) - (j : ℤ) := by
        rw [Nat.cast_sub hj']
      rw [show N - 1 - 1 - j = N - 2 - j by omega, hcast]
      push_cast
      have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
      have hcastN : ((N - 2 : ℕ) : ℤ) = (N : ℤ) - 2 := by
        rw [Nat.cast_sub hN]
        norm_cast
      rw [hcastN]
      ring
    rw [hreflect, show N - 1 = (N - 2) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.cast_zero, neg_zero, Nat.cast_add, Nat.cast_one]
    rw [add_comm]
  have hpos : (∑ i ∈ Finset.range N, f (((N - 1 + i : ℕ) : ℤ) + 2 - (N : ℤ))) =
      ∑ j ∈ Finset.range N, f ((j + 1 : ℕ) : ℤ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    congr 1
    ring
  rw [hneg, hpos]

lemma sum_divisors_div_range_le (n : ℕ) :
    (∑ j ∈ Finset.range n, (divisorCount (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤
      (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by
  calc
    _ = ∑ j ∈ Finset.range n, ((j + 1).divisors.card : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [divisorCount_eq_card_divisors (j + 1) (by omega)]
    _ = ∑ d ∈ (Finset.range (n + 1)).filter (fun d => 0 < d),
        (d.divisors.card : ℝ) / (d : ℝ) :=
      (sum_filter_pos_eq n (fun d => (d.divisors.card : ℝ) / (d : ℝ))).symm
    _ ≤ _ := sum_tau_div_le n

lemma centered_weighted_kappa_sum_le (N : ℕ) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      |kappa N k| / (((N : ℝ) + (k : ℝ)) - 1 / 2)) ≤
      8 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
  let f : ℤ → ℝ := fun k =>
    |kappa N k| / (((N : ℝ) + (k : ℝ)) - 1 / 2)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : 0 < paramP N := paramP_pos N
  have hH1 : 1 ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
    have : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N)))
    linarith
  have hshift : ∀ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      f k ≤ 2 * |kappa N k| / ((N : ℝ) + (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk2 : (2 : ℤ) ≤ (N : ℤ) + k := by omega
    have hk2r : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by exact_mod_cast hk2
    have hden : 0 < ((N : ℝ) + (k : ℝ)) - 1 / 2 := by linarith
    have hnk : 0 < (N : ℝ) + (k : ℝ) := by linarith
    dsimp [f]
    rw [div_le_div_iff₀ hden hnk]
    field_simp [hnk.ne']
    nlinarith [abs_nonneg (kappa N k)]
  have hpt : ∀ j : ℕ, |kappa N ((j + 1 : ℕ) : ℤ)| ≤
      (paramP N * divisorCount (j + 1)) / (Real.pi * ((j + 1 : ℕ) : ℝ)) := by
    intro j
    have h := kappa_pointwise_bound N ((j + 1 : ℕ) : ℤ)
      (by exact_mod_cast (Nat.succ_ne_zero j)) hP
    have hnat : Int.natAbs ((j + 1 : ℕ) : ℤ) = j + 1 := by omega
    have habs : |(((j + 1 : ℕ) : ℤ) : ℝ)| = ((j + 1 : ℕ) : ℝ) := by
      rw [show (((j + 1 : ℕ) : ℤ) : ℝ) = ((j + 1 : ℕ) : ℝ) by norm_cast,
        abs_of_nonneg (by positivity)]
    rwa [hnat, habs] at h
  have hzero : f 0 ≤ 2 / (N : ℝ) := by
    calc
      f 0 ≤ 2 * |kappa N 0| / (N : ℝ) := by
        simpa only [f, Int.cast_zero, add_zero] using
          hshift 0 (by rw [Finset.mem_Icc]; constructor <;> omega)
      _ ≤ 2 * 1 / (N : ℝ) := by gcongr; exact kappa_zero_le_one N
      _ = 2 / (N : ℝ) := by ring
  have hpos : (∑ j ∈ Finset.range N, f ((j + 1 : ℕ) : ℤ)) ≤
      (2 * paramP N / (Real.pi * (N : ℝ))) *
        (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range N,
          (2 * paramP N / (Real.pi * (N : ℝ))) *
            ((divisorCount (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hk : ((j + 1 : ℕ) : ℤ) ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) := by
          rw [Finset.mem_Icc]
          have hj' := Finset.mem_range.mp hj
          exact ⟨by omega, by exact_mod_cast (by omega : j + 1 ≤ N)⟩
        calc
          f ((j + 1 : ℕ) : ℤ) ≤
              2 * |kappa N ((j + 1 : ℕ) : ℤ)| /
                ((N : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
            simpa only [Int.cast_natCast] using hshift ((j + 1 : ℕ) : ℤ) hk
          _ ≤ 2 * ((paramP N * divisorCount (j + 1)) /
                (Real.pi * ((j + 1 : ℕ) : ℝ))) /
                ((N : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
            gcongr
            exact hpt j
          _ = (2 * paramP N / Real.pi) *
                ((divisorCount (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
                (1 / ((N : ℝ) + ((j + 1 : ℕ) : ℝ))) := by
            field_simp
          _ ≤ (2 * paramP N / (Real.pi * (N : ℝ))) *
                ((divisorCount (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
            have hd0 : (0 : ℝ) ≤ divisorCount (j + 1) := Nat.cast_nonneg _
            have hc : 0 ≤ (2 * paramP N / Real.pi) *
                ((divisorCount (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by positivity
            calc
              _ ≤ (2 * paramP N / Real.pi) *
                    ((divisorCount (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
                    (1 / (N : ℝ)) := by
                have hinv : (1 : ℝ) / ((N : ℝ) + ((j + 1 : ℕ) : ℝ)) ≤
                    1 / (N : ℝ) :=
                  one_div_le_one_div_of_le hNpos (by push_cast; linarith)
                exact mul_le_mul_of_nonneg_left hinv hc
              _ = _ := by ring
      _ = _ := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_divisors_div_range_le N) (by positivity)
  have hrec : (∑ j ∈ Finset.range (N - 2),
      (1 : ℝ) / ((N : ℝ) - (j : ℝ) - 1)) ≤
      1 + Real.log ((N + 1 : ℕ) : ℝ) := by
    have heq : (∑ j ∈ Finset.range (N - 2),
        (1 : ℝ) / ((N : ℝ) - (j : ℝ) - 1)) =
        ∑ j ∈ Finset.range (N - 2), (1 : ℝ) / (((N - 1 - j : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ N - 3 := by have := Finset.mem_range.mp hj; omega
      have hc : ((N - 1 - j : ℕ) : ℝ) = (N : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ N - 1)]
        rw [Nat.cast_sub (by omega : 1 ≤ N)]
        push_cast
        ring
      rw [hc]
      ring
    have hrefl : (∑ j ∈ Finset.range (N - 2),
        (1 : ℝ) / (((N - 1 - j : ℕ) : ℝ))) =
        ∑ j ∈ Finset.range (N - 2), (1 : ℝ) / (((j + 2 : ℕ) : ℝ)) := by
      rw [← Finset.sum_range_reflect
        (fun m : ℕ => (1 : ℝ) / (((m + 2 : ℕ) : ℝ))) (N - 2)]
      apply Finset.sum_congr rfl
      intro j hj
      have hidx : N - 1 - j = N - 2 - 1 - j + 2 := by
        have := Finset.mem_range.mp hj
        omega
      rw [hidx]
    rw [heq, hrefl]
    calc
      _ ≤ ∑ m ∈ Finset.range (N - 2), (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast (by omega : m + 1 ≤ m + 2)
      _ ≤ ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          rw [Finset.mem_range] at hm ⊢
          omega
        · intro m hm hnot
          positivity
      _ ≤ _ := harmonic_le N
  have hneg : (∑ j ∈ Finset.range (N - 2), f (-((j + 1 : ℕ) : ℤ))) ≤
      (2 * paramP N / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (N - 2),
          (2 * paramP N / Real.pi) * (1 / ((N : ℝ) - ((j + 1 : ℕ) : ℝ))) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hk : (-((j + 1 : ℕ) : ℤ)) ∈
            Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) := by
          rw [Finset.mem_Icc]
          constructor <;> omega
        have hd : (divisorCount (j + 1) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
          rw [divisorCount_eq_card_divisors (j + 1) (by omega)]
          exact_mod_cast Nat.card_divisors_le_self (j + 1)
        have hden : (0 : ℝ) < (N : ℝ) - ((j + 1 : ℕ) : ℝ) := by
          have hcast : ((j + 1 : ℕ) : ℝ) < (N : ℝ) := by
            exact_mod_cast (by omega : j + 1 < N)
          linarith
        calc
          f (-((j + 1 : ℕ) : ℤ)) ≤
              2 * |kappa N (-((j + 1 : ℕ) : ℤ))| /
                ((N : ℝ) + ((-((j + 1 : ℕ) : ℤ) : ℝ))) := by
            simpa only [Int.cast_neg, Int.cast_natCast] using hshift _ hk
          _ = 2 * |kappa N ((j + 1 : ℕ) : ℤ)| /
                ((N : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
            rw [kappa_even]
            push_cast
            ring_nf
          _ ≤ 2 * ((paramP N * divisorCount (j + 1)) /
                (Real.pi * ((j + 1 : ℕ) : ℝ))) /
                ((N : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
            apply div_le_div_of_nonneg_right _ hden.le
            gcongr
            exact hpt j
          _ ≤ 2 * ((paramP N * ((j + 1 : ℕ) : ℝ)) /
                (Real.pi * ((j + 1 : ℕ) : ℝ))) /
                ((N : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
            gcongr
          _ = (2 * paramP N / Real.pi) *
                (1 / ((N : ℝ) - ((j + 1 : ℕ) : ℝ))) := by
            field_simp
      _ = (2 * paramP N / Real.pi) *
          ∑ j ∈ Finset.range (N - 2),
            (1 : ℝ) / ((N : ℝ) - ((j + 1 : ℕ) : ℝ)) := by rw [Finset.mul_sum]
      _ = (2 * paramP N / Real.pi) *
          ∑ j ∈ Finset.range (N - 2), (1 : ℝ) / ((N : ℝ) - (j : ℝ) - 1) := by
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        push_cast
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by positivity)
  rw [sum_Icc_two_sub_N_eq N hN f]
  have hHle : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))
    have hlog' : Real.log ((N : ℝ) + 1) ≤ (N : ℝ) := by simpa using hlog
    push_cast
    linarith
  have hterm0 : 2 / (N : ℝ) ≤ 2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
    have hNinv : (2 : ℝ) / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hNpos]
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hP1) (sub_nonneg.mpr hH1)]
  have hterm1 : (2 * paramP N / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ≤
      2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
    have hcoef : 2 * paramP N / Real.pi ≤ 2 * paramP N := by
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    exact mul_le_mul_of_nonneg_right hcoef (by linarith)
  have hterm2 : (2 * paramP N / (Real.pi * (N : ℝ))) *
      (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
      4 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
    have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hHnonneg : 0 ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by linarith
    have hHsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
        (2 * (N : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hHle) hHnonneg]
    calc
      _ ≤ (2 * paramP N / (2 * (N : ℝ))) *
          ((2 * (N : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ))) := by
        gcongr
      _ = 2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
        field_simp
      _ ≤ _ := by nlinarith [mul_nonneg (by linarith : 0 ≤ paramP N) hHnonneg]
  change f 0 + (∑ j ∈ Finset.range (N - 2), f (-((j + 1 : ℕ) : ℤ))) +
    (∑ j ∈ Finset.range N, f ((j + 1 : ℕ) : ℤ)) ≤ _
  nlinarith

lemma centeredR1_sub_R1_norm_le_second_order (N : ℕ) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    let D : ℝ := ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ * ‖ρ - 1‖
    ‖centeredR1 N - R1 N‖ ≤
      ((8 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ))) / (12 * logN N)) * D := by
  let D : ℝ := ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ * ‖ρ - 1‖
  let W : ℝ := ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
    |kappa N k| / (((N : ℝ) + (k : ℝ)) - 1 / 2)
  let C : ℝ := 8 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ))
  have hL : 0 < logN N := logN_pos N (by omega)
  have hW : W ≤ C := centered_weighted_kappa_sum_le N hN hP
  have hterm : ∀ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        (centeredResiduePhiExt N (1 + ρ) - residuePhi N (1 + ρ))‖
        ≤ (C / (12 * logN N)) * (‖(zetaZeroMult ρ : ℂ)‖ * ‖ρ - 1‖) := by
    intro ρ hρ
    have hρnorm : 0 < ‖ρ‖ := zetaZero_norm_pos hρ
    have hs : 1 + ρ ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      have hstrip := zetaZeros_strip ρ hρ
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      linarith [hstrip.1]
    have hs1 : 1 ≤ (1 + ρ).re := by
      simp only [Complex.add_re, Complex.one_re]
      linarith [(zetaZeros_strip ρ hρ).1]
    have hs2 : (1 + ρ).re ≤ 2 := by
      simp only [Complex.add_re, Complex.one_re]
      linarith [(zetaZeros_strip ρ hρ).2]
    have hk := centeredResiduePhiExt_sub_residuePhi_second_order_norm_le N hN hs hs1 hs2
    have hk' : ‖centeredResiduePhiExt N (1 + ρ) - residuePhi N (1 + ρ)‖ ≤
        (‖ρ‖ * ‖ρ - 1‖ / 12) * C := by
      simpa only [W, C, show 1 + ρ - 1 = ρ by ring,
        show 1 + ρ - 2 = ρ - 1 by ring] using
        (hk.trans (mul_le_mul_of_nonneg_left hW (by positivity)))
    have hcoeff : ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ =
        ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) := by
      have hnorm : ‖(logN N : ℂ)‖ = logN N := by
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
      rw [norm_div, norm_mul, hnorm]
    rw [norm_mul, hcoeff]
    calc
      _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)) *
          ((‖ρ‖ * ‖ρ - 1‖ / 12) * C) :=
        mul_le_mul_of_nonneg_left hk'
          (div_nonneg (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _)))
      _ = (C / (12 * logN N)) * (‖(zetaZeroMult ρ : ℂ)‖ * ‖ρ - 1‖) := by
        field_simp [ne_of_gt hL, ne_of_gt hρnorm]
        <;> ring
  change ‖centeredR1 N - R1 N‖ ≤ (C / (12 * logN N)) * D
  unfold centeredR1 R1
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  change ‖∑ ρ ∈ zetaZeros, _‖ ≤ _
  calc
    _ ≤ ∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        (centeredResiduePhiExt N (1 + ρ) - residuePhi N (1 + ρ))‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ zetaZeros, (C / (12 * logN N)) *
        (‖(zetaZeroMult ρ : ℂ)‖ * ‖ρ - 1‖) := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.mul_sum]

lemma centeredR1_sub_R1_norm_div_le_second_order (N : ℕ) (hN : 3 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    let D : ℝ := ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ * ‖ρ - 1‖
    ‖centeredR1 N - R1 N‖ / ((N : ℝ) / logN N) ≤
      (2 * D) * (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) := by
  let D : ℝ := ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ * ‖ρ - 1‖
  have hD : 0 ≤ D := Finset.sum_nonneg (fun ρ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
  have hLne : logN N ≠ 0 := ne_of_gt hLpos
  have hPnonneg : 0 ≤ paramP N := (paramP_pos N).le
  have hHle : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by
    have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := by
      apply Real.log_le_log (by positivity)
      push_cast
      nlinarith
    rw [Real.log_pow] at hlog
    norm_num at hlog
    have hlog' : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      simpa using hlog
    calc
      1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) + 2 * Real.log (N : ℝ) :=
        add_le_add hL1 hlog'
      _ = 3 * Real.log (N : ℝ) := by ring
  calc
    _ ≤ (((8 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ))) /
        (12 * logN N)) * D) / ((N : ℝ) / logN N) :=
      div_le_div_of_nonneg_right (centeredR1_sub_R1_norm_le_second_order N (by omega) hP) hden.le
    _ = ((2 / 3 : ℝ) * D) *
        (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) / (N : ℝ)) := by
      field_simp [ne_of_gt hNpos, hLne]
      <;> ring
    _ ≤ ((2 / 3 : ℝ) * D) *
        (paramP N * (3 * Real.log (N : ℝ)) / (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hD)
      apply div_le_div_of_nonneg_right _ hNpos.le
      exact mul_le_mul_of_nonneg_left hHle hPnonneg
    _ ≤ ((2 : ℝ) * D) *
        (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) := by
      have hlog4 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := by
        have hsq : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
        have hfour : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 4 := by
          calc
            (Real.log (N : ℝ)) ^ 2 = (Real.log (N : ℝ)) ^ 2 * 1 := by ring
            _ ≤ (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2)
                (sq_nonneg _)
            _ = (Real.log (N : ℝ)) ^ 4 := by ring
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hlog4 hPnonneg
      have hdiv := div_le_div_of_nonneg_right hmul hNpos.le
      calc
        _ ≤ ((2 / 3 : ℝ) * D) *
            (3 * (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hD)
          calc
            _ = 3 * (paramP N * Real.log (N : ℝ) / (N : ℝ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = _ := by ring

theorem centeredR1_sub_R1_o_of_NL :
    Tendsto (fun N : ℕ => ‖centeredR1 N - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  let D : ℝ := ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ * ‖ρ - 1‖
  have hg : Tendsto (fun N : ℕ => ((2 : ℝ) * D) *
      (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ))) atTop (nhds 0) := by
    simpa using tendsto_paramP_log4_div_N.const_mul ((2 : ℝ) * D)
  refine squeeze_zero_norm' (a := fun N : ℕ => ((2 : ℝ) * D) *
    (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ))) ?_ ?_
  · filter_upwards [eventually_gt_atTop (3 : ℕ), paramP_sq_le_eventually] with N hN hP
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hden : 0 ≤ (N : ℝ) / logN N := (div_pos hNpos hLpos).le
    simpa only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden)] using
      centeredR1_sub_R1_norm_div_le_second_order N (by omega) hP
  · exact hg

lemma centeredR1_sub_R1_norm_div_le (N : ℕ) (hN : 3 ≤ N)
    (hP2 : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredR1 N - R1 N‖ / ((N : ℝ) / logN N) ≤
      (1024 * paramP N * (Real.log (N : ℝ)) ^ 3) *
        ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hL : logN N = Real.log (N : ℝ) := rfl
  have hsum : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
      ≤ 32 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
    simpa only [hL] using kappa_Icc_sum_le_two_P_log_sq N (by omega) hP2
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h3 := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
      (show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
    linarith [Real.log_three_gt_d9]
  have hlog4 : Real.log (4 * (N : ℝ)) ≤ 4 * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hNpos.ne']
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at h4
    linarith
  have hb := centeredR1_sub_R1_norm_le N (by omega)
  calc
    _ ≤ ((8 * (N : ℝ) * Real.log (4 * (N : ℝ)) *
        ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|) / logN N) *
        (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖) / ((N : ℝ) / logN N) :=
      div_le_div_of_nonneg_right hb (div_pos hNpos hLpos).le
    _ = (8 * Real.log (4 * (N : ℝ)) *
        (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)) *
        (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖) := by
      field_simp [ne_of_gt hNpos, ne_of_gt hLpos]
    _ ≤ (8 * (4 * Real.log (N : ℝ)) *
        (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)) *
        (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖) := by
      gcongr
    _ ≤ (8 * (4 * Real.log (N : ℝ)) *
        (32 * paramP N * (Real.log (N : ℝ)) ^ 2)) *
        (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖) := by
      gcongr
    _ = _ := by ring

theorem centeredR1_target :
    Tendsto (fun N : ℕ => ‖centeredR1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hR := R1_target_unconditional
  have hd := centeredR1_sub_R1_o_of_NL
  refine squeeze_zero_norm' (a := fun N : ℕ =>
    ‖R1 N‖ / ((N : ℝ) / logN N) +
      ‖centeredR1 N - R1 N‖ / ((N : ℝ) / logN N)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden.le)]
    calc
      _ ≤ (‖R1 N‖ + ‖centeredR1 N - R1 N‖) / ((N : ℝ) / logN N) := by
        apply div_le_div_of_nonneg_right _ hden.le
        calc
          ‖centeredR1 N‖ = ‖R1 N + (centeredR1 N - R1 N)‖ := by
            congr 1
            abel
          _ ≤ _ := norm_add_le _ _
      _ = _ := by ring
  · simpa only [zero_add] using hR.add hd

theorem centeredTotalResidue_o_of_NL :
    Tendsto (fun N : ℕ =>
      ‖centeredExplicitResidue N + centeredRhoResidue N + centeredR1 N‖ /
        ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have h1 := centeredNonR1_residue_o_of_NL
  have h2 := centeredR1_target
  refine squeeze_zero_norm' (a := fun N : ℕ =>
    ‖centeredExplicitResidue N + centeredRhoResidue N‖ / ((N : ℝ) / logN N) +
      ‖centeredR1 N‖ / ((N : ℝ) / logN N)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden.le)]
    calc
      _ ≤ (‖centeredExplicitResidue N + centeredRhoResidue N‖ + ‖centeredR1 N‖) /
          ((N : ℝ) / logN N) := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact norm_add_le _ _
      _ = _ := by ring
  · simpa only [zero_add] using h1.add h2

end
