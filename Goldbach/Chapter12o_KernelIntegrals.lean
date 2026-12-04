import Mathlib

/-!
# Chapter 12o: kernel integrals for Theorem 12.2 (Lemma 10.9 / Corollary 10.10)

Self-contained real/complex analysis needed for the kernel values
`∫_{−Δ}^{Δ} vΦ_j e(−Nβ)dβ = j!N(1+o(1))` (paper Lemma 10.9, Cor. 10.10).

Current content:
* `cexp_neg_add_I_mul`: pointwise identity `cexp((−y+i)x) = e^{−yx}(cos x + i sin x)`;
* `integral_cexp_neg_add_I`: `∫_0^T e^{(−y+i)x}dx = (e^{(−y+i)T}−1)/(−y+i)`;
* `im_closed_form`: the imaginary part of that closed form;
* `integral_exp_neg_mul_sin`: `∫_0^T e^{−yx}sin x dx =
  (1 − e^{−yT}(cos T + y sin T))/(1+y²)` for `y > 0`.
-/

open scoped BigOperators
open MeasureTheory intervalIntegral

noncomputable section
/-- Pointwise: `cexp ((−y + i) x) = e^{-yx}(cos x + i sin x)`. -/
lemma cexp_neg_add_I_mul (y x : Real) :
    Complex.exp ((⟨-y, 1⟩ : Complex) * (x : Complex))
      = ((Real.exp (-(y*x)) * Real.cos x : Real) : Complex)
        + ((Real.exp (-(y*x)) * Real.sin x : Real) : Complex) * Complex.I := by
  have hc : (⟨-y, 1⟩ : Complex) = ((-y : Real) : Complex) + 1 * Complex.I := by
    apply Complex.ext <;> simp
  rw [hc]
  rw [show ((((-y : Real) : Complex) + 1 * Complex.I) * (x : Complex))
      = ((-(y*x) : Real) : Complex) + ((x : Real) : Complex) * Complex.I from by push_cast; ring]
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  push_cast
  ring

/-- Complex integral: `∫_0^T e^{(-y+i)x} dx = (e^{(-y+i)T} − 1)/(−y+i)`. -/
lemma integral_cexp_neg_add_I (T y : Real) :
    (∫ x in (0:Real)..T, Complex.exp ((⟨-y, 1⟩ : Complex) * (x : Complex)))
      = (Complex.exp ((⟨-y, 1⟩ : Complex) * (T : Complex)) - 1) / (⟨-y, 1⟩ : Complex) := by
  have hc : (⟨-y, 1⟩ : Complex) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  rw [integral_exp_mul_complex hc]
  simp

/-- Imaginary part of the closed form. -/
lemma im_closed_form (T y : Real) :
    (((Complex.exp ((⟨-y, 1⟩ : Complex) * (T : Complex)) - 1) / (⟨-y, 1⟩ : Complex))).im
      = (1 - Real.exp (-(y*T)) * (Real.cos T + y * Real.sin T)) / (1 + y^2) := by
  rw [cexp_neg_add_I_mul y T]
  have hden : ((1 : Real) + y^2) ≠ 0 := by positivity
  simp only [Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
  have hnorm : (-y) * (-y) + 1 * 1 = 1 + y^2 := by ring
  rw [hnorm]
  field_simp
  ring

/-- `∫_0^T e^{-yx} sin x dx = (1 − e^{-yT}(cos T + y sin T))/(1+y^2)` for `0 < y`. -/
lemma integral_exp_neg_mul_sin (T y : Real) (hy : 0 < y) :
    (∫ x in (0:Real)..T, Real.exp (-(y*x)) * Real.sin x)
      = (1 - Real.exp (-(y*T)) * (Real.cos T + y * Real.sin T)) / (1 + y^2) := by
  -- pointwise identity of integrands
  have hcongr : (∫ x in (0:Real)..T, Complex.exp ((⟨-y, 1⟩ : Complex) * (x : Complex)))
      = ∫ x in (0:Real)..T, (((Real.exp (-(y*x)) * Real.cos x : Real)) : Complex)
          + (((Real.exp (-(y*x)) * Real.sin x : Real)) : Complex) * Complex.I := by
    apply intervalIntegral.integral_congr
    intro x _
    exact cexp_neg_add_I_mul y x
  -- linearity
  have hcont1 : Continuous (fun x : Real => Real.exp (-(y*x)) * Real.cos x) := by fun_prop
  have hcont2 : Continuous (fun x : Real => Real.exp (-(y*x)) * Real.sin x) := by fun_prop
  have hlin : (∫ x in (0:Real)..T, (((Real.exp (-(y*x)) * Real.cos x : Real)) : Complex)
          + (((Real.exp (-(y*x)) * Real.sin x : Real)) : Complex) * Complex.I)
      = ((∫ x in (0:Real)..T, Real.exp (-(y*x)) * Real.cos x : Real) : Complex)
        + ((∫ x in (0:Real)..T, Real.exp (-(y*x)) * Real.sin x : Real) : Complex) * Complex.I := by
    rw [intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal]
    · exact (Complex.continuous_ofReal.comp hcont1).intervalIntegrable _ _
    · exact ((Complex.continuous_ofReal.comp hcont2).mul continuous_const).intervalIntegrable _ _
  have hcomplex := integral_cexp_neg_add_I T y
  have hkey : ((∫ x in (0:Real)..T, Real.exp (-(y*x)) * Real.cos x : Real) : Complex)
        + ((∫ x in (0:Real)..T, Real.exp (-(y*x)) * Real.sin x : Real) : Complex) * Complex.I
      = (Complex.exp ((⟨-y, 1⟩ : Complex) * (T : Complex)) - 1) / (⟨-y, 1⟩ : Complex) := by
    rw [← hlin, ← hcongr]
    exact hcomplex
  have him := congrArg Complex.im hkey
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, sub_zero, mul_one,
    Complex.ofReal_im] at him
  rw [im_closed_form T y] at him
  simpa using him

/-- `∫_0^M e^{−xy} dy = (1 − e^{−Mx})/x` for `x ≠ 0`. -/
lemma integral_exp_neg_mul_div (M x : Real) (hx : x ≠ 0) :
    (∫ y in (0:Real)..M, Real.exp (-(x*y))) = (1 - Real.exp (-(M*x)))/x := by
  have hcongr : (∫ y in (0:Real)..M, Real.exp (-(x*y)))
      = ∫ y in (0:Real)..M, Real.exp ((-x)*y) := by
    apply intervalIntegral.integral_congr
    intro y _
    apply congrArg Real.exp
    ring
  rw [hcongr]
  have hc : (-x) ≠ 0 := neg_ne_zero.mpr hx
  rw [intervalIntegral.integral_comp_mul_left (f := fun u : Real => Real.exp u) hc]
  rw [integral_exp]
  have h1 : (-x) * M = -(M*x) := by ring
  have h0 : (-x) * 0 = (0:Real) := by ring
  rw [h1, h0, Real.exp_zero]
  simp only [smul_eq_mul]
  field_simp
  ring

/-- Finite-rectangle Fubini for `sin x · e^{−xy}` (`T, M ≥ 0`). -/
lemma fubini_sin_exp (T M : Real) (hT : 0 ≤ T) (hM : 0 ≤ M) :
    (∫ x in (0:Real)..T, Real.sin x * ((1 - Real.exp (-(M*x)))/x))
      = ∫ y in (0:Real)..M, ∫ x in (0:Real)..T, Real.sin x * Real.exp (-(x*y)) := by
  have hcont : Continuous (Function.uncurry (fun x y : Real => Real.sin x * Real.exp (-(x*y)))) := by
    unfold Function.uncurry
    fun_prop
  have hcompact : IsCompact (Set.Icc (0:Real) T ×ˢ Set.Icc (0:Real) M) :=
    (isCompact_Icc (a := (0:Real)) (b := T)).prod (isCompact_Icc (a := (0:Real)) (b := M))
  have hint_icc : IntegrableOn (Function.uncurry (fun x y : Real => Real.sin x * Real.exp (-(x*y))))
      (Set.Icc (0:Real) T ×ˢ Set.Icc (0:Real) M) volume :=
    ContinuousOn.integrableOn_compact hcompact hcont.continuousOn
  have hsub : Set.uIoc (0:Real) T ×ˢ Set.uIoc (0:Real) M
      ⊆ Set.Icc (0:Real) T ×ˢ Set.Icc (0:Real) M := by
    rw [Set.uIoc_of_le hT, Set.uIoc_of_le hM]
    intro p hp
    exact ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
  have hint : IntegrableOn (Function.uncurry (fun x y : Real => Real.sin x * Real.exp (-(x*y))))
      (Set.uIoc (0:Real) T ×ˢ Set.uIoc (0:Real) M) volume :=
    hint_icc.mono_set hsub
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun x y : Real => Real.sin x * Real.exp (-(x*y))) hint
  rw [← hswap]
  apply intervalIntegral.integral_congr
  intro x _
  change Real.sin x * ((1 - Real.exp (-(M*x)))/x)
    = ∫ y in (0:Real)..M, Real.sin x * Real.exp (-(x*y))
  rw [intervalIntegral.integral_const_mul (Real.sin x) (fun y : Real => Real.exp (-(x*y)))]
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · rw [integral_exp_neg_mul_div M x hx0]

/-- Splitting the `y`-integral at fixed `M`. -/
lemma integral_split_M (T M : Real) :
    (∫ y in (0:Real)..M, (1 - Real.exp (-(y*T)) * (Real.cos T + y * Real.sin T))/(1+y^2))
      = (∫ y in (0:Real)..M, (1+y^2)⁻¹)
        - Real.cos T * (∫ y in (0:Real)..M, Real.exp (-(y*T))/(1+y^2))
        - Real.sin T * (∫ y in (0:Real)..M, y * Real.exp (-(y*T))/(1+y^2)) := by
  have hne : ∀ y : Real, (1+y^2) ≠ 0 := fun y => by positivity
  have hsq : Continuous (fun y : Real => 1 + y^2) := by fun_prop
  have hinv : Continuous (fun y : Real => (1+y^2)⁻¹) := hsq.inv₀ hne
  have hexp : Continuous (fun y : Real => Real.exp (-(y*T))) := by fun_prop
  have hcont1 : Continuous (fun y : Real => (1+y^2)⁻¹) := hinv
  have hcont2 : Continuous (fun y : Real => Real.exp (-(y*T))/(1+y^2)) := by
    rw [show (fun y : Real => Real.exp (-(y*T))/(1+y^2)) = fun y => Real.exp (-(y*T)) * (1+y^2)⁻¹ from by
      funext y; rw [div_eq_mul_inv]]
    exact hexp.mul hinv
  have hcont3 : Continuous (fun y : Real => y * Real.exp (-(y*T))/(1+y^2)) := by
    rw [show (fun y : Real => y * Real.exp (-(y*T))/(1+y^2)) = fun y => y * (Real.exp (-(y*T)) * (1+y^2)⁻¹) from by
      funext y; rw [div_eq_mul_inv]; ring]
    exact continuous_id.mul (hexp.mul hinv)
  have hi1 : IntervalIntegrable (fun y : Real => (1+y^2)⁻¹) volume (0:Real) M :=
    hcont1.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun y : Real => Real.exp (-(y*T))/(1+y^2)) volume (0:Real) M :=
    hcont2.intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun y : Real => y * Real.exp (-(y*T))/(1+y^2)) volume (0:Real) M :=
    hcont3.intervalIntegrable _ _
  have hsplit : (fun y : Real => (1 - Real.exp (-(y*T)) * (Real.cos T + y * Real.sin T))/(1+y^2))
      = fun y : Real => ((1+y^2)⁻¹ - Real.cos T * (Real.exp (-(y*T))/(1+y^2)))
          - Real.sin T * (y * Real.exp (-(y*T))/(1+y^2)) := by
    funext y
    field_simp
    ring
  rw [hsplit]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_sub]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · exact hi1
    · exact hi2.const_mul _
  · exact hi1.sub (hi2.const_mul _)
  · exact hi3.const_mul _

/-- Dominated convergence `M → ∞` on the left-hand side of the Fubini identity. -/
lemma tendsto_left (T : Real) (hT : 0 ≤ T) :
    Filter.Tendsto (fun M : Real => ∫ x in (0:Real)..T, Real.sin x * ((1 - Real.exp (-(M*x)))/x))
      Filter.atTop (nhds (∫ x in (0:Real)..T, Real.sin x / x)) := by
  have hbound : IntervalIntegrable (fun _ : Real => (1:Real)) volume (0:Real) T :=
    continuous_const.intervalIntegrable _ _
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := (0:Real)) (b := T) (f := fun x : Real => Real.sin x / x)
    (F := fun M x => Real.sin x * ((1 - Real.exp (-(M*x)))/x))
    (fun _ : Real => (1:Real)) ?_ ?_ hbound ?_
  · filter_upwards with M
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · exact Real.measurable_sin
    · apply Measurable.div
      · exact Measurable.sub measurable_const
          (Real.measurable_exp.comp ((measurable_const.mul measurable_id).neg))
      · exact measurable_id
  · filter_upwards [Filter.eventually_ge_atTop (0:Real)] with M hM
    apply Filter.Eventually.of_forall
    intro x hx
    rw [Set.uIoc_of_le hT] at hx
    have hxpos : (0:Real) < x := hx.1
    have hxnn : (0:Real) ≤ x := le_of_lt hxpos
    have hexp_le : Real.exp (-(M*x)) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have : (0:Real) ≤ M * x := mul_nonneg hM hxnn
      linarith
    have hexp_pos : (0:Real) < Real.exp (-(M*x)) := Real.exp_pos _
    have h1nn : (0:Real) ≤ 1 - Real.exp (-(M*x)) := by linarith
    have h1le : (1:Real) - Real.exp (-(M*x)) ≤ 1 := by linarith
    have hsinabs : |Real.sin x| ≤ x := by
      have h := Real.abs_sin_le_abs (x := x)
      rwa [abs_of_pos hxpos] at h
    have hquot : |(1 - Real.exp (-(M*x)))/x| ≤ 1/x := by
      rw [abs_div, abs_of_pos hxpos, abs_of_nonneg h1nn]
      exact div_le_div_of_nonneg_right h1le (le_of_lt hxpos)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.sin x| * |(1 - Real.exp (-(M*x)))/x| ≤ x * (1/x) := by
          apply mul_le_mul hsinabs hquot (abs_nonneg _) hxnn
      _ = 1 := by field_simp
  · apply Filter.Eventually.of_forall
    intro x hx
    rw [Set.uIoc_of_le hT] at hx
    have hxpos : (0:Real) < x := hx.1
    have hexp : Filter.Tendsto (fun M : Real => Real.exp (-(M*x))) Filter.atTop (nhds 0) := by
      have hMx : Filter.Tendsto (fun M : Real => M*x) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const hxpos Filter.tendsto_id
      have hneg : Filter.Tendsto (fun M : Real => -(M*x)) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_atBot.comp hMx
      exact Real.tendsto_exp_atBot.comp hneg
    have h1 : Filter.Tendsto (fun M : Real => 1 - Real.exp (-(M*x))) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    have hfun : (fun M : Real => Real.sin x * ((1 - Real.exp (-(M*x)))/x))
        = fun M : Real => (Real.sin x / x) * (1 - Real.exp (-(M*x))) := by
      funext M
      field_simp
    rw [hfun]
    have := h1.const_mul (Real.sin x / x)
    simpa using this

/-- `∫_0^M (1+y²)⁻¹ dy = arctan M → π/2`. -/
lemma tendsto_arctan_integral :
    Filter.Tendsto (fun M : Real => ∫ y in (0:Real)..M, (1+y^2)⁻¹)
      Filter.atTop (nhds (Real.pi/2)) := by
  have h : ∀ M : Real, (∫ y in (0:Real)..M, (1+y^2)⁻¹) = Real.arctan M - Real.arctan 0 := by
    intro M
    exact integral_inv_one_add_sq
  simp only [h, Real.arctan_zero, sub_zero]
  exact Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds

/-- Integrability of `e^{−yT}/(1+y²)` on `(0,∞)`. -/
lemma integrableOn_A (T : Real) (hT : 0 < T) :
    IntegrableOn (fun y : Real => Real.exp (-(y*T))/(1+y^2)) (Set.Ioi (0:Real)) volume := by
  have hg : IntegrableOn (fun y : Real => Real.exp ((-T)*y)) (Set.Ioi (0:Real)) volume :=
    integrableOn_exp_mul_Ioi (a := -T) (by linarith) 0
  have hg' : IntegrableOn (fun y : Real => Real.exp (-(y*T))) (Set.Ioi (0:Real)) volume := by
    convert hg using 1
    funext y
    ring_nf
  refine Integrable.mono' hg' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    apply Measurable.div
    · exact Real.measurable_exp.comp ((measurable_id.mul measurable_const).neg)
    · exact (by fun_prop : Measurable (fun y : Real => 1 + y^2))
  · filter_upwards [MeasureTheory.ae_restrict_mem (s := Set.Ioi (0:Real)) measurableSet_Ioi] with y hy
    have hypos : (0:Real) < y := hy
    have hden : (1:Real) ≤ 1 + y^2 := by nlinarith [sq_nonneg y]
    have hexpnn : (0:Real) ≤ Real.exp (-(y*T)) := Real.exp_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hexpnn,
      abs_of_pos (by linarith : (0:Real) < 1+y^2)]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hexpnn, hden, mul_le_mul_of_nonneg_left hden hexpnn]

/-- Integrability of `y e^{−yT}/(1+y²)` on `(0,∞)`. -/
lemma integrableOn_B (T : Real) (hT : 0 < T) :
    IntegrableOn (fun y : Real => y * Real.exp (-(y*T))/(1+y^2)) (Set.Ioi (0:Real)) volume := by
  have hg : IntegrableOn (fun y : Real => Real.exp ((-T)*y)) (Set.Ioi (0:Real)) volume :=
    integrableOn_exp_mul_Ioi (a := -T) (by linarith) 0
  have hexp'int : IntegrableOn (fun y : Real => Real.exp (-(y*T))) (Set.Ioi (0:Real)) volume := by
    convert hg using 1
    funext y
    ring_nf
  have hg' : IntegrableOn (fun y : Real => (1/2) * Real.exp (-(y*T))) (Set.Ioi (0:Real)) volume :=
    hexp'int.const_mul (1/2)
  refine Integrable.mono' hg' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    apply Measurable.div
    · exact measurable_id.mul (Real.measurable_exp.comp ((measurable_id.mul measurable_const).neg))
    · exact (by fun_prop : Measurable (fun y : Real => 1 + y^2))
  · filter_upwards [MeasureTheory.ae_restrict_mem (s := Set.Ioi (0:Real)) measurableSet_Ioi] with y hy
    have hypos : (0:Real) < y := hy
    have hden : (0:Real) < 1 + y^2 := by positivity
    have hexpnn : (0:Real) ≤ Real.exp (-(y*T)) := Real.exp_nonneg _
    have key : y/(1+y^2) ≤ 1/2 := by
      rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg (y-1)]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hypos, abs_of_nonneg hexpnn,
      abs_of_pos hden]
    have hkey' : y ≤ (1/2)*(1+y^2) := by
      rw [div_le_iff₀ hden] at key
      linarith
    rw [div_le_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_right hkey' hexpnn]

/-- `M → ∞` limit of the `A`-kernel. -/
lemma tendsto_A (T : Real) (hT : 0 < T) :
    Filter.Tendsto (fun M : Real => ∫ y in (0:Real)..M, Real.exp (-(y*T))/(1+y^2))
      Filter.atTop (nhds (∫ y in Set.Ioi (0:Real), Real.exp (-(y*T))/(1+y^2))) :=
  MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0:Real))
    (integrableOn_A T hT) Filter.tendsto_id

/-- `M → ∞` limit of the `B`-kernel. -/
lemma tendsto_B (T : Real) (hT : 0 < T) :
    Filter.Tendsto (fun M : Real => ∫ y in (0:Real)..M, y * Real.exp (-(y*T))/(1+y^2))
      Filter.atTop (nhds (∫ y in Set.Ioi (0:Real), y * Real.exp (-(y*T))/(1+y^2))) :=
  MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0:Real))
    (integrableOn_B T hT) Filter.tendsto_id

/-- Bridge: for `M ≥ 0`, the left integral equals the `y`-integral. -/
lemma bridge (T M : Real) (hT : 0 < T) (hM : 0 ≤ M) :
    (∫ x in (0:Real)..T, Real.sin x * ((1 - Real.exp (-(M*x)))/x))
      = ∫ y in (0:Real)..M, (1 - Real.exp (-(y*T)) * (Real.cos T + y * Real.sin T))/(1+y^2) := by
  rw [fubini_sin_exp T M (le_of_lt hT) hM]
  apply intervalIntegral.integral_congr_ae
  rw [Set.uIoc_of_le hM]
  apply Filter.Eventually.of_forall
  intro y hy
  have hypos : (0:Real) < y := hy.1
  have hcomm : (∫ x in (0:Real)..T, Real.sin x * Real.exp (-(x*y)))
      = ∫ x in (0:Real)..T, Real.exp (-(y*x)) * Real.sin x := by
    apply intervalIntegral.integral_congr
    intro x _
    change Real.sin x * Real.exp (-(x*y)) = Real.exp (-(y*x)) * Real.sin x
    rw [show -(x*y) = -(y*x) from by ring]
    ring
  rw [hcomm]
  exact integral_exp_neg_mul_sin T y hypos

/-- `A(T) = ∫_{y>0} e^{−yT}/(1+y²)`. -/
noncomputable def Adir (T : Real) : Real := ∫ y in Set.Ioi (0:Real), Real.exp (-(y*T))/(1+y^2)

/-- `B(T) = ∫_{y>0} y e^{−yT}/(1+y^2)`. -/
noncomputable def Bdir (T : Real) : Real := ∫ y in Set.Ioi (0:Real), y * Real.exp (-(y*T))/(1+y^2)

/-- The exact identity for the truncated Dirichlet integral. -/
theorem integral_sin_div_eq (T : Real) (hT : 0 < T) :
    (∫ x in (0:Real)..T, Real.sin x / x)
      = Real.pi/2 - Real.cos T * Adir T - Real.sin T * Bdir T := by
  have hleft := tendsto_left T (le_of_lt hT)
  have h1 := tendsto_arctan_integral
  have h2 := tendsto_A T hT
  have h3 := tendsto_B T hT
  have hlim1 : Filter.Tendsto
      (fun M : Real => ∫ y in (0:Real)..M,
        (1 - Real.exp (-(y*T)) * (Real.cos T + y * Real.sin T))/(1+y^2))
      Filter.atTop (nhds (Real.pi/2 - Real.cos T * Adir T - Real.sin T * Bdir T)) := by
    have h := (h1.sub (h2.const_mul (Real.cos T))).sub (h3.const_mul (Real.sin T))
    refine h.congr' ?_
    apply Filter.Eventually.of_forall
    intro M
    exact (integral_split_M T M).symm
  have hlim2 : Filter.Tendsto
      (fun M : Real => ∫ y in (0:Real)..M,
        (1 - Real.exp (-(y*T)) * (Real.cos T + y * Real.sin T))/(1+y^2))
      Filter.atTop (nhds (∫ x in (0:Real)..T, Real.sin x / x)) := by
    refine hleft.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0:Real)] with M hM
    exact bridge T M hT hM
  exact (tendsto_nhds_unique hlim1 hlim2).symm

lemma Adir_nonneg (T : Real) : 0 ≤ Adir T := by
  unfold Adir
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro y hy
  have hden : (0:Real) < 1 + y^2 := by positivity
  positivity

lemma Bdir_nonneg (T : Real) : 0 ≤ Bdir T := by
  unfold Bdir
  apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
  intro y hy
  have hden : (0:Real) < 1 + y^2 := by positivity
  have hexpnn : (0:Real) ≤ Real.exp (-(y*T)) := Real.exp_nonneg _
  have hypos : (0:Real) < y := hy
  positivity

lemma exp_Ioi_eq (T : Real) (hT : 0 < T) :
    (∫ y in Set.Ioi (0:Real), Real.exp (-(y*T))) = 1/T := by
  have h := integral_exp_mul_Ioi (a := -T) (by linarith) 0
  have hcongr : (∫ y in Set.Ioi (0:Real), Real.exp (-(y*T)))
      = ∫ y in Set.Ioi (0:Real), Real.exp ((-T)*y) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro y _
    change Real.exp (-(y*T)) = Real.exp ((-T)*y)
    rw [show (-T)*y = -(y*T) from by ring]
  rw [hcongr, h]
  field_simp
  norm_num

lemma Adir_le (T : Real) (hT : 0 < T) : Adir T ≤ 1/T := by
  unfold Adir
  have hint1 : IntegrableOn (fun y : Real => Real.exp (-(y*T))/(1+y^2)) (Set.Ioi (0:Real)) volume :=
    integrableOn_A T hT
  have hexpint : IntegrableOn (fun y : Real => Real.exp (-(y*T))) (Set.Ioi (0:Real)) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -T) (by linarith) 0
    refine h.congr_fun ?_ measurableSet_Ioi
    intro y _
    change Real.exp ((-T)*y) = Real.exp (-(y*T))
    rw [show (-T)*y = -(y*T) from by ring]
  have hmono := MeasureTheory.setIntegral_mono_on hint1 hexpint measurableSet_Ioi (fun y hy => ?_)
  · calc (∫ y in Set.Ioi (0:Real), Real.exp (-(y*T))/(1+y^2))
        ≤ ∫ y in Set.Ioi (0:Real), Real.exp (-(y*T)) := hmono
      _ = 1/T := exp_Ioi_eq T hT
  · have hden : (1:Real) ≤ 1 + y^2 := by nlinarith [sq_nonneg y]
    have hexpnn : (0:Real) ≤ Real.exp (-(y*T)) := Real.exp_nonneg _
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hexpnn, hden, mul_le_mul_of_nonneg_left hden hexpnn]

lemma Bdir_le (T : Real) (hT : 0 < T) : Bdir T ≤ 1/(2*T) := by
  unfold Bdir
  have hint1 : IntegrableOn (fun y : Real => y * Real.exp (-(y*T))/(1+y^2)) (Set.Ioi (0:Real)) volume :=
    integrableOn_B T hT
  have hexpint : IntegrableOn (fun y : Real => Real.exp (-(y*T))) (Set.Ioi (0:Real)) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -T) (by linarith) 0
    refine h.congr_fun ?_ measurableSet_Ioi
    intro y _
    change Real.exp ((-T)*y) = Real.exp (-(y*T))
    rw [show (-T)*y = -(y*T) from by ring]
  have hbase : IntegrableOn (fun y : Real => (1/2) * Real.exp (-(y*T))) (Set.Ioi (0:Real)) volume :=
    hexpint.const_mul (1/2)
  have hmono := MeasureTheory.setIntegral_mono_on hint1 hbase measurableSet_Ioi (fun y hy => ?_)
  · calc (∫ y in Set.Ioi (0:Real), y * Real.exp (-(y*T))/(1+y^2))
        ≤ ∫ y in Set.Ioi (0:Real), (1/2) * Real.exp (-(y*T)) := hmono
      _ = (1/2) * (∫ y in Set.Ioi (0:Real), Real.exp (-(y*T))) := by
          rw [MeasureTheory.integral_const_mul]
      _ = 1/(2*T) := by rw [exp_Ioi_eq T hT]; field_simp
  · have hypos : (0:Real) < y := hy
    have hden : (0:Real) < 1 + y^2 := by positivity
    have hexpnn : (0:Real) ≤ Real.exp (-(y*T)) := Real.exp_nonneg _
    have key : y/(1+y^2) ≤ 1/2 := by
      rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg (y-1)]
    have hkey' : y ≤ (1/2)*(1+y^2) := by
      rw [div_le_iff₀ hden] at key
      linarith
    rw [div_le_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_right hkey' hexpnn]

lemma tendsto_Adir : Filter.Tendsto Adir Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun T : Real => T⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  refine squeeze_zero_norm' (a := fun T : Real => T⁻¹) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0:Real)] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (Adir_nonneg T)]
    have h := Adir_le T hT
    simpa [one_div] using h
  · exact hinv

lemma tendsto_Bdir : Filter.Tendsto Bdir Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun T : Real => T⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have h2 := hinv.const_mul (1/2 : Real)
  refine squeeze_zero_norm' (a := fun T : Real => (1/2) * T⁻¹) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0:Real)] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (Bdir_nonneg T)]
    have h := Bdir_le T hT
    have : (1:Real)/(2*T) = (1/2) * T⁻¹ := by field_simp
    rw [this] at h
    exact h
  · simpa using h2

/-- **Dirichlet integral**: `∫_0^T sin x / x dx → π/2`. -/
theorem tendsto_dirichlet :
    Filter.Tendsto (fun T : Real => ∫ x in (0:Real)..T, Real.sin x / x)
      Filter.atTop (nhds (Real.pi/2)) := by
  have hinv : Filter.Tendsto (fun T : Real => T⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hcorr1 : Filter.Tendsto (fun T : Real => Real.cos T * Adir T) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun T : Real => T⁻¹) ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0:Real)] with T hT
      have h := Adir_le T hT
      have hcos : |Real.cos T| ≤ 1 := Real.abs_cos_le_one T
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Adir_nonneg T)]
      calc |Real.cos T| * Adir T ≤ 1 * Adir T :=
            mul_le_mul_of_nonneg_right hcos (Adir_nonneg T)
        _ = Adir T := one_mul _
        _ ≤ T⁻¹ := by simpa [one_div] using h
    · exact hinv
  have hcorr2 : Filter.Tendsto (fun T : Real => Real.sin T * Bdir T) Filter.atTop (nhds 0) := by
    have h2 := hinv.const_mul (1/2 : Real)
    refine squeeze_zero_norm' (a := fun T : Real => (1/2) * T⁻¹) ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0:Real)] with T hT
      have h := Bdir_le T hT
      have this : (1:Real)/(2*T) = (1/2) * T⁻¹ := by field_simp
      rw [this] at h
      have hsin : |Real.sin T| ≤ 1 := Real.abs_sin_le_one T
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Bdir_nonneg T)]
      calc |Real.sin T| * Bdir T ≤ 1 * Bdir T :=
            mul_le_mul_of_nonneg_right hsin (Bdir_nonneg T)
        _ = Bdir T := one_mul _
        _ ≤ (1/2) * T⁻¹ := h
    · simpa using h2
  have hlim : Filter.Tendsto
      (fun T : Real => Real.pi/2 - Real.cos T * Adir T - Real.sin T * Bdir T)
      Filter.atTop (nhds (Real.pi/2)) := by
    have h1 := (tendsto_const_nhds (x := (Real.pi/2 : Real))).sub hcorr1
    have h2 := h1.sub hcorr2
    simpa using h2
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0:Real)] with T hT
  exact (integral_sin_div_eq T hT).symm

/-- Main-term value: `∫_2^N log(N/t) dt = N − 2 log(N/2) − 2`. -/
lemma integral_log_ratio_main (N : Nat) (hN : 2 ≤ N) :
    (∫ t in (2:Real)..(N:Real), Real.log ((N:Real)/t))
      = (N:Real) - 2 * Real.log ((N:Real)/2) - 2 := by
  have hNpos : (0:Real) < (N:Real) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2:Real) ≤ (N:Real) := by exact_mod_cast hN
  have hlog_eq : ∀ t ∈ Set.uIcc (2:Real) (N:Real),
      Real.log ((N:Real)/t) = Real.log (N:Real) - Real.log t := by
    intro t ht
    rw [Set.uIcc_of_le hN2] at ht
    exact Real.log_div (ne_of_gt hNpos) (by linarith [ht.1] : t ≠ 0)
  rw [intervalIntegral.integral_congr hlog_eq]
  have hcontlog : IntervalIntegrable (fun t : Real => Real.log t) volume (2:Real) (N:Real) := by
    apply ContinuousOn.intervalIntegrable
    apply Real.continuousOn_log.mono
    intro t ht
    rw [Set.uIcc_of_le hN2] at ht
    exact Set.mem_compl_singleton_iff.mpr (by linarith [ht.1] : t ≠ 0)
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hcontlog]
  rw [integral_log, intervalIntegral.integral_const, smul_eq_mul]
  rw [Real.log_div (ne_of_gt hNpos) (by norm_num : (2:Real) ≠ 0)]
  ring

/-- One-sided sine-integral with a scale: `∫_0^A sin(a x)/x dx → π/2` for `a > 0`. -/
lemma tendsto_sin_mul_div (a : Real) (ha : 0 < a) :
    Filter.Tendsto (fun A : Real => ∫ x in (0:Real)..A, Real.sin (a*x)/x)
      Filter.atTop (nhds (Real.pi/2)) := by
  have harg : Filter.Tendsto (fun A : Real => a*A) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id
  have hconv : Filter.Tendsto (fun A : Real => ∫ u in (0:Real)..(a*A), Real.sin u/u)
      Filter.atTop (nhds (Real.pi/2)) :=
    tendsto_dirichlet.comp harg
  refine hconv.congr' ?_
  apply Filter.Eventually.of_forall
  intro A
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun u : Real => Real.sin u/u) (a := (0:Real)) (b := A) (c := a) (ne_of_gt ha)
  have h1 : (∫ x in (0:Real)..A, Real.sin (a*x)/x)
      = ∫ x in (0:Real)..A, a * (Real.sin (a*x)/(a*x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · field_simp
  change (∫ u in (0:Real)..(a*A), Real.sin u/u) = ∫ x in (0:Real)..A, Real.sin (a*x)/x
  rw [h1, intervalIntegral.integral_const_mul, hsub, smul_eq_mul, mul_zero]
  rw [show a * (a⁻¹ * (∫ x in (0:Real)..(a*A), Real.sin x/x))
      = ∫ x in (0:Real)..(a*A), Real.sin x/x from by
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul]]

/-- One-sided normalised sinc integral: `∫_0^A sin(2πΔx)/(πx) dx → 1/2`. -/
lemma tendsto_sinc_half (D : Real) (hD : 0 < D) :
    Filter.Tendsto (fun A : Real => ∫ x in (0:Real)..A, Real.sin (2*Real.pi*D*x)/(Real.pi*x))
      Filter.atTop (nhds (1/2)) := by
  have ha : 0 < 2*Real.pi*D := by positivity
  have h := (tendsto_sin_mul_div (2*Real.pi*D) ha).const_mul (1/Real.pi)
  have heq : ∀ A : Real, (1/Real.pi) * (∫ x in (0:Real)..A, Real.sin (2*Real.pi*D*x)/x)
      = ∫ x in (0:Real)..A, Real.sin (2*Real.pi*D*x)/(Real.pi*x) := by
    intro A
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have h' : Filter.Tendsto
      (fun A : Real => (1/Real.pi) * (∫ x in (0:Real)..A, Real.sin (2*Real.pi*D*x)/x))
      Filter.atTop (nhds ((1/Real.pi) * (Real.pi/2))) := h
  have h2 : Filter.Tendsto (fun A : Real => ∫ x in (0:Real)..A, Real.sin (2*Real.pi*D*x)/(Real.pi*x))
      Filter.atTop (nhds ((1/Real.pi) * (Real.pi/2))) := by
    refine h'.congr' ?_
    exact Filter.Eventually.of_forall (fun A => (heq A))
  have hval : Real.pi⁻¹ * (Real.pi/2) = (1/2 : Real) := by
    field_simp
  simpa [one_div, hval] using h2

/-- The sinc integrand is interval-integrable on every interval (bounded by `|c|/π`). -/
lemma intervalIntegrable_sinc (c a b : Real) :
    IntervalIntegrable (fun x : Real => Real.sin (c*x)/(Real.pi*x)) volume a b := by
  have hfin : volume (Set.uIoc a b) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.uIoc_subset_uIcc) (isCompact_uIcc.measure_lt_top)
  have hmeas : AEStronglyMeasurable (fun x : Real => Real.sin (c*x)/(Real.pi*x))
      (volume.restrict (Set.uIoc a b)) := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.div
    · exact Real.measurable_sin.comp (measurable_const.mul measurable_id)
    · exact measurable_const.mul measurable_id
  rw [intervalIntegrable_iff]
  refine MeasureTheory.IntegrableOn.of_bound hfin hmeas (|c|/Real.pi + 1) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with x hx
  have hπ : (0:Real) < Real.pi := Real.pi_pos
  rw [Real.norm_eq_abs, abs_div]
  by_cases hx0 : x = 0
  · subst hx0
    simp only [mul_zero, Real.sin_zero, zero_div, abs_zero]
    linarith [abs_nonneg c, div_nonneg (abs_nonneg c) (le_of_lt hπ)]
  · have hxpos : (0:Real) < |x| := abs_pos.mpr hx0
    have hsin : |Real.sin (c*x)| ≤ |c| * |x| := by
      have h := Real.abs_sin_le_abs (x := c*x)
      rwa [abs_mul] at h
    rw [abs_mul, abs_of_pos hπ]
    calc |Real.sin (c*x)| / (Real.pi * |x|)
        ≤ (|c| * |x|) / (Real.pi * |x|) := by
          apply div_le_div_of_nonneg_right hsin (by positivity)
      _ = |c|/Real.pi := by field_simp
      _ ≤ |c|/Real.pi + 1 := by linarith

/-- Two-sided normalised sinc integral: `∫_{-A}^{A} sin(2πΔx)/(πx) dx → 1`. -/
lemma tendsto_sinc_two_sided (D : Real) (hD : 0 < D) :
    Filter.Tendsto (fun A : Real => ∫ x in (-A)..A, Real.sin (2*Real.pi*D*x)/(Real.pi*x))
      Filter.atTop (nhds 1) := by
  have hone := tendsto_sinc_half D hD
  -- evenness
  have heven : ∀ x : Real, Real.sin (2*Real.pi*D*(-x))/(Real.pi*(-x))
      = Real.sin (2*Real.pi*D*x)/(Real.pi*x) := by
    intro x
    rw [show 2*Real.pi*D*(-x) = -(2*Real.pi*D*x) from by ring, Real.sin_neg]
    rw [show Real.pi*(-x) = -(Real.pi*x) from by ring]
    field_simp
  have hneg : ∀ A : Real, (∫ x in (-A)..(0:Real), Real.sin (2*Real.pi*D*x)/(Real.pi*x))
      = ∫ x in (0:Real)..A, Real.sin (2*Real.pi*D*x)/(Real.pi*x) := by
    intro A
    have h := intervalIntegral.integral_comp_neg
      (f := fun x : Real => Real.sin (2*Real.pi*D*x)/(Real.pi*x)) (a := (-A)) (b := (0:Real))
    rw [neg_zero, neg_neg] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x _
    exact (heven x).symm
  have hsplit : ∀ A : Real, (∫ x in (-A)..A, Real.sin (2*Real.pi*D*x)/(Real.pi*x))
      = 2 * (∫ x in (0:Real)..A, Real.sin (2*Real.pi*D*x)/(Real.pi*x)) := by
    intro A
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sinc (2*Real.pi*D) (-A) 0)
      (intervalIntegrable_sinc (2*Real.pi*D) 0 A)
    rw [hneg A] at hadd
    have h2 : (∫ x in (0:Real)..A, Real.sin (2*Real.pi*D*x)/(Real.pi*x))
        + (∫ x in (0:Real)..A, Real.sin (2*Real.pi*D*x)/(Real.pi*x))
        = 2 * (∫ x in (0:Real)..A, Real.sin (2*Real.pi*D*x)/(Real.pi*x)) := by ring
    rw [h2] at hadd
    exact hadd.symm
  have htwo : Filter.Tendsto
      (fun A : Real => 2 * (∫ x in (0:Real)..A, Real.sin (2*Real.pi*D*x)/(Real.pi*x)))
      Filter.atTop (nhds (2 * (1/2))) := hone.const_mul 2
  have hfin : (2 * (1/2) : Real) = 1 := by norm_num
  rw [hfin] at htwo
  refine htwo.congr' ?_
  exact Filter.Eventually.of_forall (fun A => (hsplit A).symm)

/-- The beta-integral of the exponential: `∫_{−Δ}^{Δ} e(βs)dβ = sin(2πΔs)/(πs)` for `s ≠ 0`. -/
lemma integral_exp_kernel (D s : Real) (hs : s ≠ 0) :
    (∫ β in (-D)..D, Complex.exp (2*Real.pi*Complex.I*s*(β:Complex)))
      = ((Real.sin (2*Real.pi*D*s)/(Real.pi*s) : Real) : Complex) := by
  have hpi : (0:Real) < Real.pi := Real.pi_pos
  set c : Complex := ((2*Real.pi*s : Real) : Complex) * Complex.I with hc_def
  have hc : c ≠ 0 := by
    intro h
    have him : c.im = 2*Real.pi*s := by simp [hc_def]
    rw [h] at him
    simp at him
    exact hs him
  have hcongr : (∫ β in (-D)..D, Complex.exp (2*Real.pi*Complex.I*s*(β:Complex)))
      = ∫ β in (-D)..D, Complex.exp (c * (β:Complex)) := by
    apply intervalIntegral.integral_congr
    intro β _
    congr 1
    simp only [hc_def]
    push_cast
    ring
  rw [hcongr]
  rw [integral_exp_mul_complex (a := (-D)) (b := D) (c := c) hc]
  have h1 : c * (D:Complex) = (((2*Real.pi*s*D : Real)) : Complex) * Complex.I := by
    simp only [hc_def]
    push_cast
    ring
  have hD : ((-D : Real) : Complex) = -(D : Complex) := by push_cast; ring
  have h2 : c * (-(D:Complex)) = (((-(2*Real.pi*s*D) : Real)) : Complex) * Complex.I := by
    simp only [hc_def]
    push_cast
    ring
  rw [hD, h1, h2]
  have he1 : Complex.exp ((((2*Real.pi*s*D : Real)) : Complex) * Complex.I)
      = ((Real.cos (2*Real.pi*s*D) : Real) : Complex)
        + ((Real.sin (2*Real.pi*s*D) : Real) : Complex) * Complex.I :=
    Complex.exp_ofReal_mul_I _
  have he2 : Complex.exp ((((-(2*Real.pi*s*D) : Real)) : Complex) * Complex.I)
      = ((Real.cos (-(2*Real.pi*s*D)) : Real) : Complex)
        + ((Real.sin (-(2*Real.pi*s*D)) : Real) : Complex) * Complex.I :=
    Complex.exp_ofReal_mul_I _
  rw [he1, he2]
  have hcos : Real.cos (-(2*Real.pi*s*D)) = Real.cos (2*Real.pi*s*D) := Real.cos_neg _
  have hsin : Real.sin (-(2*Real.pi*s*D)) = -Real.sin (2*Real.pi*s*D) := Real.sin_neg _
  rw [hcos, hsin]
  set θ : Real := 2*Real.pi*s*D with hθ
  have hnum : ((↑(Real.cos θ) + ↑(Real.sin θ)*Complex.I)
      - (↑(Real.cos θ) + ↑(-Real.sin θ)*Complex.I))
      = ((2:Complex) * ↑(Real.sin θ)) * Complex.I := by
    push_cast
    ring
  rw [hnum]
  rw [show c = ((2*Real.pi*s : Real):Complex) * Complex.I from hc_def.symm]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hb : ((2:Complex) * ↑(Real.sin θ)) * Complex.I / ((((2*Real.pi*s : Real)):Complex) * Complex.I)
      = ((2:Complex) * ↑(Real.sin θ)) / (((2*Real.pi*s : Real)):Complex) := by
    field_simp
  rw [hb]
  rw [show (2:Complex) * ↑(Real.sin θ) = ↑(2 * Real.sin θ) from by push_cast; ring]
  rw [← Complex.ofReal_div]
  rw [hθ]
  have harg : 2*Real.pi*s*D = 2*Real.pi*D*s := by ring
  rw [harg]
  field_simp

/-- Integration-by-parts bound for the sine integral: `|∫_a^b sin u/u du| ≤ 2/a` for `0 < a ≤ b`. -/
lemma abs_intervalIntegral_sin_div_le (a b : Real) (ha : 0 < a) (hab : a ≤ b) :
    |∫ u in a..b, Real.sin u / u| ≤ 2/a := by
  have hb : (0:Real) < b := lt_of_lt_of_le ha hab
  -- derivatives
  have hu : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (-Real.cos) (Real.sin t) t := by
    intro t _
    simpa using (Real.hasDerivAt_cos t).neg
  have hv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun t : Real => t⁻¹) (-(t^2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)
  have hu' : IntervalIntegrable (fun t : Real => Real.sin t) volume a b :=
    Real.continuous_sin.intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun t : Real => -(t^2)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun t : Real => t^2) (Set.uIcc a b))
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : (0:Real) < t := by linarith [ht.1]
    positivity
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := -Real.cos) (v := fun t : Real => t⁻¹)
    (u' := fun t : Real => Real.sin t) (v' := fun t : Real => -(t^2)⁻¹)
    hu hv hu' hv'
  -- rewrite the left-hand integrand
  have hcongr : (∫ t in a..b, Real.sin t * t⁻¹) = ∫ t in a..b, Real.sin t / t := by
    apply intervalIntegral.integral_congr
    intro t _
    show Real.sin t * t⁻¹ = Real.sin t / t
    rw [div_eq_mul_inv]
  rw [hcongr] at hibp
  simp only [Pi.neg_apply] at hibp
  -- bound: |[uv]| ≤ 1/b+1/a and |∫ cos t/t²| ≤ ∫ 1/t² = 1/a-1/b
  have hfirst : |(-Real.cos b) * b⁻¹ - (-Real.cos a) * a⁻¹| ≤ b⁻¹ + a⁻¹ := by
    have h1 : |(-Real.cos b) * b⁻¹| ≤ b⁻¹ := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hb)]
      calc |Real.cos b| * b⁻¹ ≤ 1 * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right (Real.abs_cos_le_one b) (by positivity)
        _ = b⁻¹ := one_mul _
    have h2 : |(-Real.cos a) * a⁻¹| ≤ a⁻¹ := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr ha)]
      calc |Real.cos a| * a⁻¹ ≤ 1 * a⁻¹ := by
            apply mul_le_mul_of_nonneg_right (Real.abs_cos_le_one a) (by positivity)
        _ = a⁻¹ := one_mul _
    calc |(-Real.cos b) * b⁻¹ - (-Real.cos a) * a⁻¹|
        ≤ |(-Real.cos b) * b⁻¹| + |(-Real.cos a) * a⁻¹| := abs_sub _ _
      _ ≤ b⁻¹ + a⁻¹ := add_le_add h1 h2
  -- integral bound on the cos part
  have hcosint : |∫ t in a..b, (-Real.cos t) * (-(t^2)⁻¹)| ≤ a⁻¹ - b⁻¹ := by
    have hbound : ∀ t ∈ Set.Icc a b, |(-Real.cos t) * (-(t^2)⁻¹)| ≤ (t^2)⁻¹ := by
      intro t ht
      have htpos : (0:Real) < t := by linarith [ht.1]
      rw [abs_mul, abs_neg, abs_neg, abs_of_pos (by positivity : (0:Real) < (t^2)⁻¹)]
      calc |Real.cos t| * (t^2)⁻¹ ≤ 1 * (t^2)⁻¹ := by
            apply mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (by positivity)
        _ = (t^2)⁻¹ := one_mul _
    have hcont : ContinuousOn (fun t : Real => (t^2)⁻¹) (Set.uIcc a b) := by
      apply ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun t : Real => t^2) (Set.uIcc a b))
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have htpos : (0:Real) < t := by linarith [ht.1]
      positivity
    have hintint : IntervalIntegrable (fun t : Real => (t^2)⁻¹) volume a b :=
      hcont.intervalIntegrable
    have hintabs : IntervalIntegrable (fun t : Real => |(-Real.cos t) * (-(t^2)⁻¹)|) volume a b := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.abs
      apply ContinuousOn.mul
      · exact Real.continuous_cos.neg.continuousOn
      · apply ContinuousOn.neg
        apply ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun t : Real => t^2) (Set.uIcc a b))
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        have htpos : (0:Real) < t := by linarith [ht.1]
        positivity
    have hmono := intervalIntegral.integral_mono_on hab hintabs hintint
      (fun t ht => hbound t ht)
    calc |∫ t in a..b, (-Real.cos t) * (-(t^2)⁻¹)|
        ≤ ∫ t in a..b, |(-Real.cos t) * (-(t^2)⁻¹)| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, (t^2)⁻¹ := hmono
      _ = a⁻¹ - b⁻¹ := by
          have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (-(fun t : Real => t⁻¹)) ((t^2)⁻¹) t := by
            intro t ht
            rw [Set.uIcc_of_le hab] at ht
            have h := hasDerivAt_inv (by linarith [ht.1] : t ≠ 0)
            have hneg := h.neg
            have hval : (-(-(t^2)⁻¹)) = (t^2)⁻¹ := by ring
            rw [hval] at hneg
            exact hneg
          have hcont2 : ContinuousOn (fun t : Real => (t^2)⁻¹) (Set.uIcc a b) := hcont
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable
          rw [this]
          simp only [Pi.neg_apply]
          field_simp
          ring
  -- combine
  have hmain : (∫ t in a..b, Real.sin t / t)
      = ((-Real.cos b) * b⁻¹ - (-Real.cos a) * a⁻¹)
          - ∫ t in a..b, (-Real.cos t) * (-(t^2)⁻¹) := by linarith [hibp]
  rw [hmain]
  calc |((-Real.cos b) * b⁻¹ - (-Real.cos a) * a⁻¹)
        - ∫ t in a..b, (-Real.cos t) * (-(t^2)⁻¹)|
      ≤ |(-Real.cos b) * b⁻¹ - (-Real.cos a) * a⁻¹|
          + |∫ t in a..b, (-Real.cos t) * (-(t^2)⁻¹)| := abs_sub _ _
    _ ≤ (b⁻¹ + a⁻¹) + (a⁻¹ - b⁻¹) := add_le_add hfirst hcosint
    _ = 2/a := by
        field_simp
        ring

/-- Tail bound for the sinc kernel: `|∫_x^A sin(2πD s)/(π s) ds| ≤ 1/(π² D x)` for `0 < x ≤ A`. -/
lemma abs_intervalIntegral_sinc_tail (D x A : Real) (hD : 0 < D) (hx : 0 < x) (hxA : x ≤ A) :
    |∫ s in x..A, Real.sin (2*Real.pi*D*s)/(Real.pi*s)| ≤ 1/(Real.pi^2 * D * x) := by
  have hpi : (0:Real) < Real.pi := Real.pi_pos
  have hc : (0:Real) < 2*Real.pi*D := by positivity
  have hcne : (2*Real.pi*D) ≠ 0 := ne_of_gt hc
  -- substitution u = (2 pi D) s
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun u : Real => Real.sin u / u) (a := x) (b := A) (c := 2*Real.pi*D) hcne
  -- pointwise factor: sin(c s)/(π s) = (c/π) * (sin(c s)/(c s))
  have hrewrite : (∫ s in x..A, Real.sin (2*Real.pi*D*s)/(Real.pi*s))
      = ((2*Real.pi*D)/Real.pi) * (∫ s in x..A, Real.sin ((2*Real.pi*D)*s)/((2*Real.pi*D)*s)) := by
    have hpt : ∀ s ∈ Set.uIcc x A,
        Real.sin (2*Real.pi*D*s)/(Real.pi*s)
          = ((2*Real.pi*D)/Real.pi) * (Real.sin ((2*Real.pi*D)*s)/((2*Real.pi*D)*s)) := by
      intro s hs
      rw [Set.uIcc_of_le hxA] at hs
      have hspos : (0:Real) < s := by linarith [hs.1]
      have hsne : s ≠ 0 := ne_of_gt hspos
      have hpne : (Real.pi : Real) ≠ 0 := Real.pi_ne_zero
      have hcne' : (2*Real.pi*D) ≠ 0 := hcne
      field_simp
    rw [show (∫ s in x..A, Real.sin (2*Real.pi*D*s)/(Real.pi*s))
        = ∫ s in x..A, ((2*Real.pi*D)/Real.pi) * (Real.sin ((2*Real.pi*D)*s)/((2*Real.pi*D)*s)) from
      intervalIntegral.integral_congr hpt]
    rw [intervalIntegral.integral_const_mul]
  -- evaluate via the sine-integral bound
  have hcx : (0:Real) < (2*Real.pi*D)*x := mul_pos hc hx
  have hcxA : (2*Real.pi*D)*x ≤ (2*Real.pi*D)*A :=
    mul_le_mul_of_nonneg_left hxA (le_of_lt hc)
  have hbound := abs_intervalIntegral_sin_div_le ((2*Real.pi*D)*x) ((2*Real.pi*D)*A) hcx hcxA
  rw [hrewrite, hsub, smul_eq_mul]
  -- the integrand simplifies: (c/π) * (c⁻¹ * I) = (1/π) * I
  have hsimp : ((2*Real.pi*D)/Real.pi) * ((2*Real.pi*D)⁻¹
      * (∫ u in (2*Real.pi*D)*x..(2*Real.pi*D)*A, Real.sin u/u))
      = (1/Real.pi) * (∫ u in (2*Real.pi*D)*x..(2*Real.pi*D)*A, Real.sin u/u) := by
    field_simp
  rw [hsimp]
  have hpne' : (0:Real) < 1/Real.pi := by positivity
  rw [abs_mul, abs_of_pos hpne']
  calc (1/Real.pi) * |∫ u in (2*Real.pi*D)*x..(2*Real.pi*D)*A, Real.sin u/u|
      ≤ (1/Real.pi) * (2/((2*Real.pi*D)*x)) := by
        apply mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 1/(Real.pi^2 * D * x) := by
        field_simp

/-- Interval concentration of the sinc kernel: for `0 < t < N`,
`∫_{t−N}^{t} K_Δ = 1 + O(1/(Δt)) + O(1/(Δ(N−t)))`. -/
lemma abs_sinc_interval_sub_one_le (D t N : Real) (hD : 0 < D) (ht : 0 < t) (htN : t < N) :
    |(∫ s in (t-N)..t, Real.sin (2*Real.pi*D*s)/(Real.pi*s)) - 1|
      ≤ 1/(Real.pi^2 * D * (N-t)) + 1/(Real.pi^2 * D * t) := by
  have hbpos : (0:Real) < N - t := by linarith
  have hpipos : (0:Real) < Real.pi := Real.pi_pos
  set f : Real → Real := fun s => Real.sin (2*Real.pi*D*s)/(Real.pi*s) with hf
  -- evenness of the sinc kernel
  have heven : ∀ s : Real, f (-s) = f s := by
    intro s
    simp only [hf]
    rw [show 2*Real.pi*D*(-s) = -(2*Real.pi*D*s) from by ring, Real.sin_neg]
    rw [show Real.pi*(-s) = -(Real.pi*s) from by ring]
    field_simp
  -- key estimate for a large symmetric truncation
  have key : ∀ A : Real, t ≤ A → N - t ≤ A →
      |(∫ s in (t-N)..t, f s) - 1|
        ≤ |(∫ s in (-A)..A, f s) - 1|
            + 1/(Real.pi^2 * D * (N-t)) + 1/(Real.pi^2 * D * t) := by
    intro A hAt hAN
    have hA1 : -A ≤ t - N := by linarith
    have hA2 : t - N ≤ t := by linarith
    have hA3 : t ≤ A := hAt
    have hint1 : IntervalIntegrable f volume (-A) (t-N) := intervalIntegrable_sinc (2*Real.pi*D) _ _
    have hint2 : IntervalIntegrable f volume (t-N) t := intervalIntegrable_sinc (2*Real.pi*D) _ _
    have hint3 : IntervalIntegrable f volume t A := intervalIntegrable_sinc (2*Real.pi*D) _ _
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sinc (2*Real.pi*D) (-A) t) hint3
    -- left tail = integral over [N-t, A] by evenness
    have hleft : (∫ s in (-A)..(t-N), f s) = ∫ s in (N-t)..A, f s := by
      have h := intervalIntegral.integral_comp_neg (f := f) (a := (-A)) (b := t-N)
      rw [neg_neg] at h
      -- h : ∫ x in -A..t-N, f (-x) = ∫ x in -(t-N)..A, f x
      have hfun : (∫ x in (-A)..(t-N), f (-x)) = ∫ x in (-A)..(t-N), f x := by
        apply intervalIntegral.integral_congr
        intro x _
        exact heven x
      rw [hfun] at h
      have harg : -(t-N) = N - t := by ring
      rwa [harg] at h
    -- tail bounds
    have hright_bound : |∫ s in t..A, f s| ≤ 1/(Real.pi^2 * D * t) :=
      abs_intervalIntegral_sinc_tail D t A hD ht hAt
    have hleft_bound : |∫ s in (-A)..(t-N), f s| ≤ 1/(Real.pi^2 * D * (N-t)) := by
      rw [hleft]
      have hNA : N - t ≤ A := hAN
      have := abs_intervalIntegral_sinc_tail D (N-t) A hD hbpos hNA
      exact this
    -- rearrange:  ib = itot - ia - ic
    have hsum1 : (∫ s in (-A)..(t-N), f s) + (∫ s in (t-N)..t, f s)
        = ∫ s in (-A)..t, f s := hadd1
    have hsum2 : (∫ s in (-A)..t, f s) + (∫ s in t..A, f s)
        = ∫ s in (-A)..A, f s := hadd2
    have htriple : (∫ s in (t-N)..t, f s)
        = (∫ s in (-A)..A, f s) - (∫ s in (-A)..(t-N), f s) - (∫ s in t..A, f s) := by
      linarith
    rw [htriple]
    have hsplit : ((∫ s in (-A)..A, f s) - (∫ s in (-A)..(t-N), f s) - (∫ s in t..A, f s)) - 1
        = ((∫ s in (-A)..A, f s) - 1) - (∫ s in (-A)..(t-N), f s) - (∫ s in t..A, f s) := by
      ring
    rw [hsplit]
    set IA : Real := ∫ s in (-A)..A, f s with hIA
    set IB : Real := ∫ s in (-A)..(t-N), f s with hIB
    set IC : Real := ∫ s in t..A, f s with hIC
    have hleft_bound' : |IB| ≤ 1/(Real.pi^2 * D * (N-t)) := by rw [hIB]; exact hleft_bound
    have hright_bound' : |IC| ≤ 1/(Real.pi^2 * D * t) := by rw [hIC]; exact hright_bound
    calc |(IA - 1) - IB - IC|
        ≤ |(IA - 1) - IB| + |IC| := abs_sub _ _
      _ ≤ (|IA - 1| + |IB|) + |IC| := by
          have h2 := abs_sub (IA - 1) IB
          linarith
      _ = |IA - 1| + |IB| + |IC| := by ring
      _ ≤ |IA - 1| + 1/(Real.pi^2 * D * (N-t)) + 1/(Real.pi^2 * D * t) := by
          linarith [hleft_bound', hright_bound']
  -- take A to infinity
  have hlim : Filter.Tendsto (fun A : Real => (∫ s in (-A)..A, f s) - 1) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun A : Real => ∫ s in (-A)..A, f s) Filter.atTop (nhds 1) := by
      simpa only [hf] using tendsto_sinc_two_sided D hD
    have := h1.sub (tendsto_const_nhds (x := (1:Real)))
    simpa using this
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  have hev : ∀ᶠ A : Real in Filter.atTop, |(∫ s in (-A)..A, f s) - 1| ≤ ε := by
    have hball : Metric.ball (0:Real) ε ∈ nhds (0:Real) := Metric.ball_mem_nhds _ hε
    have h := hlim.eventually hball
    filter_upwards [h] with A hA
    rw [Real.dist_eq, sub_zero] at hA
    exact le_of_lt hA
  have hge : ∀ᶠ A : Real in Filter.atTop, max t (N-t) ≤ A := Filter.eventually_ge_atTop _
  obtain ⟨A, hAev, hAge⟩ := (hev.and hge).exists
  have hAt : t ≤ A := le_trans (le_max_left _ _) hAge
  have hAN : N - t ≤ A := le_trans (le_max_right _ _) hAge
  have hkey := key A hAt hAN
  linarith [hkey, hAev]

/-- Derivative of `t ↦ log N − log t` on `t > 0`. -/
lemma hasDerivAt_log_sub (N t : Real) (ht : 0 < t) :
    HasDerivAt (fun s : Real => Real.log N - Real.log s) (-(t⁻¹)) t := by
  have hconst : HasDerivAt (fun _ : Real => Real.log N) 0 t := hasDerivAt_const t _
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt ht)
  have h := hconst.sub hlog
  have hfun : ((fun _ : Real => Real.log N) - Real.log)
      = fun s : Real => Real.log N - Real.log s := rfl
  rw [hfun] at h
  rw [zero_sub] at h
  exact h

/-- The antiderivative of `(ℓ t)²` where `ℓ t = log N − log t`. -/
lemma hasDerivAt_antideriv_log_sq (N t : Real) (ht : 0 < t) :
    HasDerivAt (fun s : Real => s * ((Real.log N - Real.log s)^2 + 2*(Real.log N - Real.log s) + 2))
      ((Real.log N - Real.log t)^2) t := by
  have hLd := hasDerivAt_log_sub N t ht
  have hL2 : HasDerivAt (fun s : Real => (Real.log N - Real.log s)^2)
      (2*(Real.log N - Real.log t)^1 * (-(t⁻¹))) t := hLd.pow 2
  have h2L : HasDerivAt (fun s : Real => 2*(Real.log N - Real.log s)) (2 * (-(t⁻¹))) t :=
    HasDerivAt.const_mul (2:Real) hLd
  have hc : HasDerivAt (fun _ : Real => (2:Real)) 0 t := hasDerivAt_const t 2
  have hsum : HasDerivAt
      (fun s : Real => (Real.log N - Real.log s)^2 + 2*(Real.log N - Real.log s) + 2)
      (2*(Real.log N - Real.log t)^1 * (-(t⁻¹)) + 2*(-(t⁻¹)) + 0) t :=
    (hL2.add h2L).add hc
  have hid : HasDerivAt (fun s : Real => s) 1 t := hasDerivAt_id t
  have hG := hid.mul hsum
  have hval : (1 * ((Real.log N - Real.log t)^2 + 2*(Real.log N - Real.log t) + 2)
      + t * (2*(Real.log N - Real.log t)^1 * (-(t⁻¹)) + 2*(-(t⁻¹)) + 0))
      = (Real.log N - Real.log t)^2 := by
    have htne : t ≠ 0 := ne_of_gt ht
    field_simp
    ring
  rwa [hval] at hG

/-- Main-term value: `∫_2^N log²(N/t) dt = 2N − 2log²(N/2) − 4log(N/2) − 4`. -/
lemma integral_log_sq_ratio_main (N : Nat) (hN : 2 ≤ N) :
    (∫ t in (2:Real)..(N:Real), (Real.log ((N:Real)/t))^2)
      = 2*(N:Real) - 2*(Real.log ((N:Real)/2))^2 - 4*Real.log ((N:Real)/2) - 4 := by
  have hNpos : (0:Real) < (N:Real) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2:Real) ≤ (N:Real) := by exact_mod_cast hN
  have hNne : (N:Real) ≠ 0 := ne_of_gt hNpos
  -- rewrite the integrand
  have hcongr : (∫ t in (2:Real)..(N:Real), (Real.log ((N:Real)/t))^2)
      = ∫ t in (2:Real)..(N:Real), (Real.log (N:Real) - Real.log t)^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hN2] at ht
    have htpos : (0:Real) < t := by linarith [ht.1]
    show (Real.log ((N:Real)/t))^2 = (Real.log (N:Real) - Real.log t)^2
    rw [Real.log_div hNne (ne_of_gt htpos)]
  -- continuity of the derivative
  have hcont : ContinuousOn (fun t : Real => (Real.log (N:Real) - Real.log t)^2)
      (Set.uIcc (2:Real) (N:Real)) := by
    apply ContinuousOn.pow
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.log continuousOn_id
    intro t ht
    rw [Set.uIcc_of_le hN2] at ht
    exact ne_of_gt (by linarith [ht.1] : (0:Real) < t)
  -- derivative hypothesis
  have hderiv : ∀ t ∈ Set.uIcc (2:Real) (N:Real),
      HasDerivAt (fun s : Real => s * ((Real.log (N:Real) - Real.log s)^2
        + 2*(Real.log (N:Real) - Real.log s) + 2))
        ((Real.log (N:Real) - Real.log t)^2) t := by
    intro t ht
    rw [Set.uIcc_of_le hN2] at ht
    exact hasDerivAt_antideriv_log_sq (N:Real) t (by linarith [ht.1])
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hcongr, hFTC]
  -- evaluate at the endpoints
  have hfN : (N:Real) * ((Real.log (N:Real) - Real.log (N:Real))^2
      + 2*(Real.log (N:Real) - Real.log (N:Real)) + 2) = 2*(N:Real) := by
    rw [sub_self]
    ring
  have hf2 : (2:Real) * ((Real.log (N:Real) - Real.log 2)^2
      + 2*(Real.log (N:Real) - Real.log 2) + 2)
      = 2*(Real.log ((N:Real)/2))^2 + 4*Real.log ((N:Real)/2) + 4 := by
    rw [show Real.log (N:Real) - Real.log 2 = Real.log ((N:Real)/2) from by
      rw [Real.log_div hNne (by norm_num : (2:Real) ≠ 0)]]
    ring
  rw [hfN, hf2]
  ring
