import Goldbach.PerronProductDecomposition
import Goldbach.PerronLogMellinDictionary

open Complex MeasureTheory
open scoped BigOperators

noncomputable section

def regLogNum (z : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (z - 1) - (t : ℂ) ^ (-1 : ℂ)

def regLogDen (t : ℝ) : ℂ := (Real.log (1 / t) : ℂ)

def regularizedLogKernel (z : ℂ) (t : ℝ) : ℂ :=
  dslope (regLogNum z) 1 t / dslope regLogDen 1 t

lemma regLogNum_one (z : ℂ) : regLogNum z 1 = 0 := by
  simp [regLogNum]

lemma regLogDen_one : regLogDen 1 = 0 := by simp [regLogDen]

lemma hasDerivAt_regLogDen_one : HasDerivAt regLogDen (-1 : ℂ) 1 := by
  have h : HasDerivAt (fun t : ℝ => Real.log (1 / t)) (-1 : ℝ) 1 := by
    convert (hasDerivAt_inv (by norm_num : (1 : ℝ) ≠ 0)).log (by norm_num) using 1 <;>
      norm_num
  change HasDerivAt (fun y : ℝ => (Real.log (1 / y) : ℂ)) (-1 : ℂ) 1
  simpa using h.ofReal_comp

lemma hasDerivAt_regLogNum_one (z : ℂ) :
    HasDerivAt (regLogNum z) (z : ℂ) 1 := by
  have hneg : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) (-1 : ℂ) 1 := by
    convert hasDerivAt_ofReal_cpow_const (x := (1 : ℝ)) (by norm_num)
      (r := (-1 : ℂ)) (by norm_num) using 1 <;> norm_num
  by_cases hz : z = 1
  · subst z
    have hzero : HasDerivAt (fun t : ℝ => (t : ℂ) ^ ((1 : ℂ) - 1)) (0 : ℂ) 1 := by
      simpa using (hasDerivAt_const (1 : ℝ) (1 : ℂ))
    have h := hzero.sub hneg
    have h' := h.congr_of_eventuallyEq (f₁ := regLogNum 1) (by
      filter_upwards [] with t
      simp [regLogNum])
    exact h'.congr_deriv (by norm_num)
  · have hpos : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (z - 1)) (z - 1 : ℂ) 1 := by
      convert hasDerivAt_ofReal_cpow_const (x := (1 : ℝ)) (by norm_num)
        (r := z - 1) (sub_ne_zero.mpr hz) using 1 <;> norm_num
    have h := hpos.sub hneg
    have h' := h.congr_of_eventuallyEq (f₁ := regLogNum z) (by
      filter_upwards [] with t
      simp [regLogNum])
    exact h'.congr_deriv (by ring)

lemma regularizedLogKernel_of_ne (z : ℂ) {t : ℝ} (htpos : 0 < t) (ht : t ≠ 1) :
    regularizedLogKernel z t =
      ((t : ℂ) ^ (z - 1) - (t : ℂ) ^ (-1 : ℂ)) / (Real.log (1 / t) : ℂ) := by
  unfold regularizedLogKernel
  rw [dslope_of_ne _ ht, dslope_of_ne _ ht, slope_def_module, slope_def_module]
  have h : t - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one htpos ht
  have hlogC : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast hlog
  have hC : ((t - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  have hC' : (-1 : ℂ) + (t : ℂ) ≠ 0 := by simpa [sub_eq_add_neg, add_comm] using hC
  simp [regLogNum, regLogDen, Complex.real_smul]
  field_simp [hC, hlogC]
  ring_nf
  field_simp [hC, hC']
  ring

lemma regularizedLogKernel_one (z : ℂ) : regularizedLogKernel z 1 = -z := by
  unfold regularizedLogKernel
  rw [dslope_same, dslope_same, (hasDerivAt_regLogNum_one z).deriv,
    hasDerivAt_regLogDen_one.deriv]
  norm_num [div_eq_mul_inv]

lemma continuousAt_regularizedLogKernel (z : ℂ) :
    ContinuousAt (regularizedLogKernel z) 1 := by
  exact (continuousAt_dslope_same.mpr (hasDerivAt_regLogNum_one z).differentiableAt).div
    (continuousAt_dslope_same.mpr hasDerivAt_regLogDen_one.differentiableAt)
    (by simp [dslope_same, hasDerivAt_regLogDen_one.deriv])

lemma continuousOn_regularizedLogKernel (z : ℂ) :
    ContinuousOn (regularizedLogKernel z) (Set.Ioi (0 : ℝ)) := by
  intro t ht
  by_cases ht1 : t = 1
  · subst t
    exact (continuousAt_regularizedLogKernel z).continuousWithinAt
  · have htpos : 0 < t := ht
    have hnum : ContinuousAt (dslope (regLogNum z) 1) t := by
      apply (continuousAt_dslope_of_ne ht1).mpr
      exact (Complex.continuousAt_ofReal_cpow_const t (z - 1)
        (Or.inr htpos.ne')).sub
        (Complex.continuousAt_ofReal_cpow_const t (-1) (Or.inr htpos.ne'))
    have hden : ContinuousAt (dslope regLogDen 1) t := by
      apply (continuousAt_dslope_of_ne ht1).mpr
      have hinv : ContinuousAt (fun x : ℝ => 1 / x) t :=
        continuousAt_const.div continuousAt_id htpos.ne'
      exact Complex.continuous_ofReal.continuousAt.comp
        (hinv.log (by simpa using htpos.ne'))
    have hdenne : dslope regLogDen 1 t ≠ 0 := by
      rw [dslope_of_ne _ ht1, slope_def_module]
      simp only [regLogDen, Complex.real_smul]
      push_cast
      norm_num only [Real.log_one, Complex.ofReal_zero, sub_zero]
      rw [Real.log_div one_ne_zero htpos.ne', Real.log_one]
      push_cast
      rw [zero_sub]
      apply mul_ne_zero
      · apply inv_ne_zero
        exact sub_ne_zero.mpr (by exact_mod_cast ht1)
      · exact neg_ne_zero.mpr (by exact_mod_cast
          Real.log_ne_zero_of_pos_of_ne_one htpos ht1)
    exact ((hnum.div hden hdenne).congr_of_eventuallyEq (by
      filter_upwards [] with x
      simp [regularizedLogKernel])).continuousWithinAt

lemma intervalIntegral_comp_mul_deriv_complex {a b : ℝ} {f f' : ℝ → ℝ}
    {g : ℝ → ℂ} (h : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x)
    (h' : ContinuousOn f' (Set.uIcc a b)) (hg : Continuous g) :
    (∫ x in a..b, (g ∘ f) x * (f' x : ℂ)) = ∫ u in f a..f b, g u := by
  have hf : ContinuousOn f (Set.uIcc a b) := fun x hx =>
    (h x hx).continuousAt.continuousWithinAt
  have hleft : ContinuousOn (fun x => (g ∘ f) x * (f' x : ℂ)) (Set.uIcc a b) :=
    (hg.comp_continuousOn hf).mul (Complex.continuous_ofReal.comp_continuousOn h')
  have hright : Continuous g := hg
  have hl : IntervalIntegrable (fun x => (g ∘ f) x * (f' x : ℂ)) volume a b :=
    hleft.intervalIntegrable
  have hr : IntervalIntegrable g volume (f a) (f b) :=
    hright.intervalIntegrable (f a) (f b)
  apply Complex.ext
  · change Complex.reCLM (∫ x in a..b, (g ∘ f) x * (f' x : ℂ)) =
      Complex.reCLM (∫ u in f a..f b, g u)
    rw [← Complex.reCLM.intervalIntegral_comp_comm hl,
      ← Complex.reCLM.intervalIntegral_comp_comm hr]
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact intervalIntegral.integral_comp_mul_deriv h h' (Complex.continuous_re.comp hg)
  · change Complex.imCLM (∫ x in a..b, (g ∘ f) x * (f' x : ℂ)) =
      Complex.imCLM (∫ u in f a..f b, g u)
    rw [← Complex.imCLM.intervalIntegral_comp_comm hl,
      ← Complex.imCLM.intervalIntegral_comp_comm hr]
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
    exact intervalIntegral.integral_comp_mul_deriv h h' (Complex.continuous_im.comp hg)

def regExpNum (z : ℂ) (u : ℝ) : ℂ := 1 - Complex.exp (-(z * (u : ℂ)))

def regLogExpKernel (z : ℂ) (u : ℝ) : ℂ := dslope (regExpNum z) 0 u

lemma hasDerivAt_regExpNum_zero (z : ℂ) : HasDerivAt (regExpNum z) z 0 := by
  have hlin : HasDerivAt (fun w : ℂ => -z * w) (-z) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-z)
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-z * w)) (-z) 0 := by
    simpa [Function.comp_def, neg_mul] using
      (Complex.hasDerivAt_exp (-z * (0 : ℂ))).comp 0 hlin
  have h := hexp.comp_ofReal.const_sub 1
  exact (h.congr_of_eventuallyEq (f₁ := regExpNum z) (by
    filter_upwards [] with u
    simp [regExpNum])).congr_deriv (by simp)

lemma regLogExpKernel_zero (z : ℂ) : regLogExpKernel z 0 = z := by
  simp [regLogExpKernel, (hasDerivAt_regExpNum_zero z).deriv]

lemma regLogExpKernel_of_ne (z : ℂ) {u : ℝ} (hu : u ≠ 0) :
    regLogExpKernel z u = (1 - Complex.exp (-(z * (u : ℂ)))) / (u : ℂ) := by
  simp [regLogExpKernel, dslope_of_ne _ hu, slope_def_module, regExpNum,
    Complex.real_smul, div_eq_mul_inv, mul_comm]

lemma continuous_regLogExpKernel (z : ℂ) : Continuous (regLogExpKernel z) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst u
    exact continuousAt_dslope_same.mpr (hasDerivAt_regExpNum_zero z).differentiableAt
  · exact (continuousAt_dslope_of_ne hu).mpr
      ((by unfold regExpNum; fun_prop : Continuous (regExpNum z)).continuousAt)
lemma ofReal_exp_cpow (u : ℝ) (w : ℂ) :
    ((Real.exp u : ℝ) : ℂ) ^ w = Complex.exp ((u : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_ne_zero u))]
  congr 1
  rw [← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]

lemma regularizedLogKernel_mul_neg_eq_regLogExpKernel (z : ℂ) {t : ℝ} (htpos : 0 < t) :
    regularizedLogKernel z t * (-(t : ℂ)) =
      regLogExpKernel z (Real.log (1 / t)) := by
  by_cases ht : t = 1
  · subst t
    simp [regularizedLogKernel_one, regLogExpKernel_zero]
  · set u := Real.log (1 / t)
    have hu : u ≠ 0 := by
      dsimp [u]
      exact Real.log_ne_zero_of_pos_of_ne_one (one_div_pos.mpr htpos)
        (by simpa using ht)
    have htexp : Real.exp (-u) = t := by
      dsimp [u]
      rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr htpos)]
      simp
    rw [regularizedLogKernel_of_ne z htpos ht, regLogExpKernel_of_ne z hu]
    change ((t : ℂ) ^ (z - 1) - (t : ℂ) ^ (-1 : ℂ)) / (u : ℂ) *
        (-(t : ℂ)) = (1 - Complex.exp (-(z * (u : ℂ)))) / (u : ℂ)
    rw [← htexp, ofReal_exp_cpow (-u) (z - 1), ofReal_exp_cpow (-u) (-1 : ℂ)]
    push_cast
    have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    have hneg : Complex.exp ((-(u : ℂ)) * (-1 : ℂ)) = Complex.exp (u : ℂ) := by
      congr 1
      ring
    have hexp : Complex.exp ((-(u : ℂ)) * (z - 1)) =
        Complex.exp (-(z * (u : ℂ))) * Complex.exp (u : ℂ) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hneg, hexp]
    have hmul : Complex.exp (u : ℂ) * Complex.exp (-(u : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      simp
    field_simp [huC, Complex.exp_ne_zero]
    calc
      -(Complex.exp (u : ℂ) *
          (Complex.exp (-(z * (u : ℂ))) - 1) * Complex.exp (-(u : ℂ))) =
          -(Complex.exp (u : ℂ) * Complex.exp (-(u : ℂ)) *
            (Complex.exp (-(z * (u : ℂ))) - 1)) := by ring
      _ = 1 - Complex.exp (-(z * (u : ℂ))) := by rw [hmul]; ring

lemma intervalIntegral_regularizedLogKernel (N : ℕ) (hN : 1 ≤ N) (z : ℂ) :
    (∫ t in (1 / (N : ℝ))..(1 : ℝ), regularizedLogKernel z t) =
      ∫ u in Real.log (N : ℝ)..(0 : ℝ), regLogExpKernel z u := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha : 1 / (N : ℝ) ≤ (1 : ℝ) := by
    exact (div_le_one (by positivity)).2 hNr
  have hderiv : ∀ x ∈ Set.uIcc (1 / (N : ℝ)) (1 : ℝ),
      HasDerivAt (fun y : ℝ => Real.log (1 / y)) (-1 / x) x := by
    intro x hx
    rw [Set.uIcc_of_le ha] at hx
    have hxpos : 0 < x := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hx.1
    convert (hasDerivAt_inv hxpos.ne').log (by positivity) using 1 <;>
      field_simp [hxpos.ne']
  have hderiv' : ContinuousOn (fun x : ℝ => -1 / x)
      (Set.uIcc (1 / (N : ℝ)) (1 : ℝ)) := by
    apply continuousOn_const.div continuousOn_id
    intro x hx
    rw [Set.uIcc_of_le ha] at hx
    exact (lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hx.1).ne'
  have hsub := intervalIntegral_comp_mul_deriv_complex hderiv hderiv'
    (continuous_regLogExpKernel z)
  have heq : ∀ x ∈ Set.uIcc (1 / (N : ℝ)) (1 : ℝ),
      regularizedLogKernel z x =
        regLogExpKernel z (Real.log (1 / x)) * ((-1 / x : ℝ) : ℂ) := by
    intro x hx
    rw [Set.uIcc_of_le ha] at hx
    have hx : 0 < x := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hx.1
    have h := regularizedLogKernel_mul_neg_eq_regLogExpKernel z hx
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    calc
      regularizedLogKernel z x =
          regularizedLogKernel z x * (-(x : ℂ)) * (-1 / (x : ℂ)) := by
        field_simp
      _ = regLogExpKernel z (Real.log (1 / x)) * ((-1 / x : ℝ) : ℂ) := by
        rw [h]
        push_cast
        ring
  calc
    (∫ t in (1 / (N : ℝ))..(1 : ℝ), regularizedLogKernel z t) =
        ∫ x in (1 / (N : ℝ))..(1 : ℝ),
          regLogExpKernel z (Real.log (1 / x)) * ((-1 / x : ℝ) : ℂ) :=
      intervalIntegral.integral_congr heq
    _ = ∫ u in Real.log (1 / (1 / (N : ℝ)))..Real.log (1 / (1 : ℝ)),
        regLogExpKernel z u := by simpa using hsub
    _ = ∫ u in Real.log (N : ℝ)..(0 : ℝ), regLogExpKernel z u := by
      rw [one_div_one_div]
      norm_num

lemma regLogExpKernel_eq_logMellin_integrand (j : ℕ) (s : ℂ) {u : ℝ}
    (hu : u ≠ 0) :
    regLogExpKernel (s + (j : ℂ) - 1) u =
      (1 - Complex.exp (-(s + (j : ℂ) - 1) * (u : ℂ))) / (u : ℂ) := by
  simpa only [neg_mul] using regLogExpKernel_of_ne (s + (j : ℂ) - 1) hu

lemma intervalIntegral_regularizedLogKernel_eq_logMellinF
    (N j : ℕ) (hN : 1 ≤ N) (s : ℂ) :
    (∫ t in (1 / (N : ℝ))..(1 : ℝ),
      regularizedLogKernel (s + (j : ℂ) - 1) t) = -logMellinF N j s := by
  rw [intervalIntegral_regularizedLogKernel N hN]
  have hae : (fun u : ℝ => regLogExpKernel (s + (j : ℂ) - 1) u) =ᵐ[volume]
      (fun u : ℝ =>
        (1 - Complex.exp (-(s + (j : ℂ) - 1) * (u : ℂ))) / (u : ℂ)) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with u hu
    exact regLogExpKernel_eq_logMellin_integrand j s hu
  rw [intervalIntegral.integral_congr_ae (hae.mono fun u hu _ => hu),
    intervalIntegral.integral_symm]
  rfl

end
