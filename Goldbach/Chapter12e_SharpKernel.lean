import Goldbach.Chapter16b_MajorArcDecomp
import Goldbach.Chapter12d_MainTerm

/-!
# Chapter 12e: Exact kernel integral (first step of the original Lemma 10.6)

`v(β) = (e(Nβ)−1)/(2πiβ)` ⟹
`v²e(−Nβ) = (e(Nβ)−2+e(−Nβ))/(−4π²β²) = (2cos(2πNβ)−2)/(−4π²β²) = sin²(πNβ)/(π²β²)`.
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.SharpKernel

/-- `e(x) + e(−x) = 2cos(2πx)` (complex identity). -/
lemma e_add_e_neg (x : ℝ) : e x + e (-x) = ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, e_re, Complex.ofReal_re]
    rw [show Real.cos (2 * Real.pi * (-x)) = Real.cos (2 * Real.pi * x) from by
      rw [show 2 * Real.pi * (-x) = -(2 * Real.pi * x) from by ring, Real.cos_neg]]
    ring
  · simp only [Complex.add_im, e_im, Complex.ofReal_im]
    rw [show Real.sin (2 * Real.pi * (-x)) = -Real.sin (2 * Real.pi * x) from by
      rw [show 2 * Real.pi * (-x) = -(2 * Real.pi * x) from by ring, Real.sin_neg]]
    ring

/-- `2cos(2θ) − 2 = −4 sin²θ`. -/
lemma cos_two_mul_sub_two (θ : ℝ) : 2 * Real.cos (2 * θ) - 2 = -4 * Real.sin θ ^ 2 := by
  have h := Real.cos_two_mul θ
  nlinarith [h, Real.sin_sq_add_cos_sq θ]

/-- **Core algebraic identity** (first step of Lemma 10.6): `v(β)²e(−Nβ) = (sin(πNβ)/(πβ))²`. -/
theorem v_sq_e_eq_sin_sq (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    v N β * v N β * e (-(N:ℝ)*β)
      = (((Real.sin (Real.pi * ((N:ℝ) * β)) / (Real.pi * β)) ^ 2 : ℝ) : ℂ) := by
  set A : ℂ := e ((N:ℝ) * β) with hA
  have hA0 : A ≠ 0 := by rw [hA]; exact e_ne_zero _
  have hAinv : A⁻¹ = e (-((N:ℝ) * β)) := by
    rw [hA]; exact (e_inv ((N:ℝ) * β)).symm
  have hv : v N β = (A - 1) / (2 * Real.pi * Complex.I * β) := by
    rw [v_explicit N β hβ, hA]
  have hden : (2 * Real.pi * Complex.I * β : ℂ) ≠ 0 := by
    have h2pi : ((2 : ℂ) * (Real.pi : ℂ)) ≠ 0 := by
      rw [show ((2:ℂ) * (Real.pi:ℂ)) = ((2 * Real.pi : ℝ) : ℂ) from by push_cast; ring]
      exact_mod_cast (by positivity : (2:ℝ) * Real.pi ≠ 0)
    have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
    have h1 : (2 * Real.pi * Complex.I * β : ℂ) = ((2:ℂ) * (Real.pi:ℂ)) * Complex.I * (β:ℂ) := by
      push_cast; ring
    rw [h1]
    exact mul_ne_zero (mul_ne_zero h2pi Complex.I_ne_zero) hβc
  have hd2 : (2 * Real.pi * Complex.I * β : ℂ)^2 = ((-4 : ℂ) * (Real.pi:ℂ)^2 * (β:ℂ)^2) := by
    have h1 : (2 * Real.pi * Complex.I * β : ℂ) = ((2:ℂ) * (Real.pi:ℂ)) * Complex.I * (β:ℂ) := by
      push_cast; ring
    rw [h1]
    have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
    calc (((2:ℂ) * (Real.pi:ℂ)) * Complex.I * (β:ℂ))^2
        = ((2:ℂ)*(Real.pi:ℂ))^2 * Complex.I^2 * (β:ℂ)^2 := by ring
      _ = ((2:ℂ)*(Real.pi:ℂ))^2 * (-1) * (β:ℂ)^2 := by rw [hI2]
      _ = ((-4 : ℂ) * (Real.pi:ℂ)^2 * (β:ℂ)^2) := by ring
  -- key: `(A−1)²A⁻¹ = A − 2 + A⁻¹`
  have hkey : (A - 1) * (A - 1) * A⁻¹ = A - 2 + A⁻¹ := by
    field_simp [hA0]
    ring
  -- computation
  have h1 : v N β * v N β * e (-(N:ℝ)*β) = (A - 2 + A⁻¹) / ((-4 : ℂ) * (Real.pi:ℂ)^2 * (β:ℂ)^2) := by
    rw [hv]
    have he : e (-(N:ℝ)*β) = A⁻¹ := by
      rw [hAinv, show -((N:ℝ)*β) = -(N:ℝ)*β from by ring]
    rw [he]
    calc ((A - 1) / (2 * Real.pi * Complex.I * β)) * ((A - 1) / (2 * Real.pi * Complex.I * β)) * A⁻¹
        = ((A - 1) * (A - 1) * A⁻¹) / ((2 * Real.pi * Complex.I * β)^2) := by
          field_simp [hden]
      _ = (A - 2 + A⁻¹) / ((2 * Real.pi * Complex.I * β)^2) := by rw [hkey]
      _ = (A - 2 + A⁻¹) / ((-4 : ℂ) * (Real.pi:ℂ)^2 * (β:ℂ)^2) := by rw [hd2]
  rw [h1]
  -- `A + A⁻¹ = 2cos(2πNβ)`
  have hsum : A + A⁻¹ = ((2 * Real.cos (2 * Real.pi * ((N:ℝ) * β)) : ℝ) : ℂ) := by
    rw [hAinv, hA]
    exact e_add_e_neg ((N:ℝ) * β)
  have h2 : A - 2 + A⁻¹ = ((-4 * Real.sin (Real.pi * ((N:ℝ) * β)) ^ 2 : ℝ) : ℂ) := by
    have h3 : A - 2 + A⁻¹ = (A + A⁻¹) - 2 := by ring
    rw [h3, hsum]
    have h4 := cos_two_mul_sub_two (Real.pi * ((N:ℝ) * β))
    have h5 : ((2 * Real.cos (2 * Real.pi * ((N:ℝ) * β)) : ℝ) : ℂ) - 2
        = (((2 * Real.cos (2 * (Real.pi * ((N:ℝ) * β))) - 2 : ℝ)) : ℂ) := by
      push_cast
      congr 1
      ring
    rw [h5]
    rw [show ((2 * Real.cos (2 * (Real.pi * ((N:ℝ) * β))) - 2 : ℝ)) = (-4 * Real.sin (Real.pi * ((N:ℝ) * β)) ^ 2) from h4]
  rw [h2]
  have hSR : ((-4 * Real.sin (Real.pi * ((N:ℝ) * β)) ^ 2 : ℝ) : ℂ)
      = -(4 * ((Real.sin (Real.pi * ((N:ℝ) * β)) : ℂ))^2) := by push_cast; ring
  rw [hSR]
  have hPR : ((-4 : ℂ) * (Real.pi:ℂ)^2 * (β:ℂ)^2) = -(4 * (((Real.pi:ℂ) * (β:ℂ)))^2) := by ring
  rw [hPR, neg_div_neg_eq]
  have hleft : (4 * ((Real.sin (Real.pi * ((N:ℝ) * β)) : ℂ))^2) / (4 * (((Real.pi:ℂ) * (β:ℂ)))^2)
      = ((Real.sin (Real.pi * ((N:ℝ) * β)) : ℂ))^2 / (((Real.pi:ℂ) * (β:ℂ))^2) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
    have hP : (((Real.pi:ℂ) * (β:ℂ))^2) ≠ 0 := pow_ne_zero 2 (mul_ne_zero hpi hβc)
    have h4 : (4:ℂ) ≠ 0 := by norm_num
    field_simp
  rw [hleft]
  have hright : (((Real.sin (Real.pi * ((N:ℝ) * β)) / (Real.pi * β)) ^ 2 : ℝ) : ℂ)
      = ((Real.sin (Real.pi * ((N:ℝ) * β)) : ℂ))^2 / (((Real.pi:ℂ) * (β:ℂ))^2) := by
    push_cast
    rw [div_pow]
  rw [hright]

end Goldbach.SharpKernel
