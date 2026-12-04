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
