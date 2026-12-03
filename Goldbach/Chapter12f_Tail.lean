import Goldbach.Chapter12e_SharpKernel
import Goldbach.Chapter16_LaplaceMellin
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Chapter 12f: Second step of the exact kernel integral (original Lemma 10.6 / 10.8)

From Ch12e: `v²e(−Nβ) = (sin(πNβ)/(πβ))²`. This file proves the tail expansion
$$\int_\Delta^\infty \frac{\sin^2(\pi N\beta)}{\pi^2\beta^2}d\beta
  =\frac{1}{2\pi^2\Delta}+O\Big(\frac{1}{N\Delta^2}\Big),$$
hence (Lemma 10.6)
$$\int_{-\Delta}^{\Delta}v^2e=N-\frac{1}{\pi^2\Delta}+O\Big(\frac{1}{N\Delta^2}\Big)$$
(using Ch16 `integral_v_sq_e_eq : ∫_ℝ v²e = N`).

**Key**: using $\sin^2x=(1-\cos2x)/2$ to convert $\pi/2$ (Dirichlet integral, missing in mathlib)
cancel — `∫_Δ^∞ β^{-2} = 1/Δ` cancels exactly with `1/(2π²Δ)` (see step 2 of the proof),
leaving only the integration-by-parts estimate for the `cos` term.
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter
open scoped Topology

noncomputable section

namespace Goldbach.Tail

/-- `(sin(πNβ)/(πβ))² = (1−cos(2πNβ))/(2π²β²)` (real identity). -/
lemma sin_div_pi_sq_eq (N : ℕ) (β : ℝ) :
    (Real.sin (Real.pi * ((N:ℝ) * β)) / (Real.pi * β)) ^ 2
      = (1 - Real.cos (2 * Real.pi * ((N:ℝ) * β))) / (2 * Real.pi^2 * β^2) := by
  have hsin : Real.sin (Real.pi * ((N:ℝ) * β)) ^ 2
      = (1 - Real.cos (2 * (Real.pi * ((N:ℝ) * β)))) / 2 := by
    rw [Real.cos_two_mul, Real.sin_sq]
    ring
  rw [div_pow, hsin]
  have h2 : (2 * (Real.pi * ((N:ℝ) * β))) = 2 * Real.pi * ((N:ℝ) * β) := by ring
  rw [h2]
  ring
/-- `∫_Δ^∞ β⁻² = 1/Δ` (`β ^ (-2:ℝ)`). -/
lemma integral_Ioi_rpow_neg_two (Δ : ℝ) (hΔ : 0 < Δ) :
    ∫ β in Set.Ioi Δ, β ^ (-2 : ℝ) = Δ⁻¹ := by
  have h := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hΔ
  rw [show (-2 + 1 : ℝ) = -1 from by norm_num] at h
  rw [show Δ ^ (-1 : ℝ) = Δ⁻¹ from Real.rpow_neg_one Δ] at h
  simpa using h

/-- `∫_Δ^∞ β⁻³ = 1/(2Δ²)` (`β ^ (-3:ℝ)`). -/
lemma integral_Ioi_rpow_neg_three (Δ : ℝ) (hΔ : 0 < Δ) :
    ∫ β in Set.Ioi Δ, β ^ (-3 : ℝ) = 1/(2*Δ^2) := by
  have h := integral_Ioi_rpow_of_lt (a := (-3 : ℝ)) (by norm_num) hΔ
  rw [show (-3 + 1 : ℝ) = -2 from by norm_num] at h
  rw [show Δ ^ (-2:ℝ) = (Δ^2)⁻¹ from by
    rw [show (-2:ℝ) = -(2:ℝ) from by norm_num, Real.rpow_neg (le_of_lt hΔ)]
    norm_num] at h
  rw [show (-(Δ^2)⁻¹ / (-2)) = 1/(2*Δ^2) from by field_simp] at h
  exact h

/-- `β ↦ β^{-k}` is integrable on `Ioi Δ` (k ≥ 2). -/
lemma integrableOn_Ioi_rpow_neg (k : ℕ) (hk : 2 ≤ k) (Δ : ℝ) (hΔ : 0 < Δ) :
    IntegrableOn (fun β : ℝ => β ^ (-(k:ℝ))) (Set.Ioi Δ) := by
  apply integrableOn_Ioi_rpow_of_lt
  · have : (1:ℝ) < (k:ℝ) := by exact_mod_cast hk
    linarith
  · exact hΔ

lemma integrableOn_cos_div_sq (a Δ : ℝ) (hΔ : 0 < Δ) :
    IntegrableOn (fun β : ℝ => Real.cos (a*β)/β^2) (Set.Ioi Δ) := by
  have hbase : IntegrableOn (fun β : ℝ => β ^ (-2:ℝ)) (Set.Ioi Δ) :=
    Goldbach.Tail.integrableOn_Ioi_rpow_neg 2 le_rfl Δ hΔ
  refine Integrable.mono' hbase ?_ ?_
  · have hcont : ContinuousOn (fun x : ℝ => Real.cos (a*x)/x^2) (Set.Ioi Δ) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hΔ (le_of_lt hx)
      exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le hΔ (le_of_lt hx)
    have hxpow : x ^ (-2:ℝ) = (x^2)⁻¹ := by
      rw [show (-2:ℝ) = -(2:ℝ) from by norm_num, Real.rpow_neg (le_of_lt hxpos)]
      norm_num
    rw [hxpow]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < x^2)]
    have hcos : |Real.cos (a*x)| ≤ 1 := Real.abs_cos_le_one _
    calc |Real.cos (a*x)| / x^2 ≤ 1 / x^2 := div_le_div_of_nonneg_right hcos (by positivity)
      _ = (x^2)⁻¹ := one_div _

lemma integrableOn_sin_div_cube (a Δ : ℝ) (hΔ : 0 < Δ) :
    IntegrableOn (fun β : ℝ => Real.sin (a*β)/β^3) (Set.Ioi Δ) := by
  have hbase : IntegrableOn (fun β : ℝ => β ^ (-3:ℝ)) (Set.Ioi Δ) :=
    Goldbach.Tail.integrableOn_Ioi_rpow_neg 3 (by norm_num) Δ hΔ
  refine Integrable.mono' hbase ?_ ?_
  · have hcont : ContinuousOn (fun x : ℝ => Real.sin (a*x)/x^3) (Set.Ioi Δ) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hΔ (le_of_lt hx)
      exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le hΔ (le_of_lt hx)
    have hxpow : x ^ (-3:ℝ) = (x^3)⁻¹ := by
      rw [show (-3:ℝ) = -(3:ℝ) from by norm_num, Real.rpow_neg (le_of_lt hxpos)]
      norm_num
    rw [hxpow]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < x^3)]
    have hsin : |Real.sin (a*x)| ≤ 1 := Real.abs_sin_le_one _
    calc |Real.sin (a*x)| / x^3 ≤ 1 / x^3 := div_le_div_of_nonneg_right hsin (by positivity)
      _ = (x^3)⁻¹ := one_div _

lemma hasDerivAt_sin_div_sq (a : ℝ) (ha : 0 < a) (β : ℝ) (hβ : β ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.sin (a*x)/(a*x^2))
      (Real.cos (a*β)/β^2 - 2*Real.sin (a*β)/(a*β^3)) β := by
  have hβ2 : β^2 ≠ 0 := pow_ne_zero 2 hβ
  have ha' : a ≠ 0 := ne_of_gt ha
  have h1 : HasDerivAt (fun x : ℝ => Real.sin (a*x)) (Real.cos (a*β) * a) β :=
    (Real.hasDerivAt_sin (a*β)).comp β (hasDerivAt_const_mul (x := β) a)
  have h2 : HasDerivAt (fun x : ℝ => a*x^2) (a * (2*β)) β := by
    simpa using ((hasDerivAt_pow 2 β).const_mul a)
  have hne : a * β^2 ≠ 0 := mul_ne_zero ha' hβ2
  have hdiv := h1.div h2 (by simpa [pow_two] using hne)
  have hval : (Real.cos (a*β) * a * (a*β^2) - Real.sin (a*β) * (a*(2*β))) / (a*β^2)^2
      = Real.cos (a*β)/β^2 - 2*Real.sin (a*β)/(a*β^3) := by
    have hβ3 : β^3 ≠ 0 := pow_ne_zero 3 hβ
    field_simp
  rw [hval] at hdiv
  exact hdiv

lemma tendsto_sin_div_sq_zero (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => Real.sin (a*x)/(a*x^2)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ => (a⁻¹) * (x^2)⁻¹) atTop (𝓝 0) := by
    have h3 := (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num))).const_mul (a⁻¹)
    simpa [one_div] using h3
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < a*x^2)]
  have hsin : |Real.sin (a*x)| ≤ 1 := Real.abs_sin_le_one _
  calc |Real.sin (a*x)| / (a*x^2) ≤ 1 / (a*x^2) := div_le_div_of_nonneg_right hsin (by positivity)
    _ = (a⁻¹) * (x^2)⁻¹ := by field_simp
/-- FTC-2 integration by parts: `∫_Δ^∞ cos(aβ)/β² = −sin(aΔ)/(aΔ²) + (2/a)∫_Δ^∞ sin(aβ)/β³`. -/
lemma integral_Ioi_cos_div_sq_eq (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    (∫ β in Set.Ioi Δ, Real.cos (a*β)/β^2)
      = -Real.sin (a*Δ)/(a*Δ^2) + (2/a) * (∫ β in Set.Ioi Δ, Real.sin (a*β)/β^3) := by
  have hint_cos : IntegrableOn (fun x : ℝ => Real.cos (a*x)/x^2) (Set.Ioi Δ) :=
    integrableOn_cos_div_sq a Δ hΔ
  have hint_sin : IntegrableOn (fun x : ℝ => Real.sin (a*x)/x^3) (Set.Ioi Δ) :=
    integrableOn_sin_div_cube a Δ hΔ
  have hf'int : IntegrableOn (fun x : ℝ => Real.cos (a*x)/x^2 - 2*Real.sin (a*x)/(a*x^3)) (Set.Ioi Δ) := by
    have heq : (fun x : ℝ => Real.cos (a*x)/x^2 - 2*Real.sin (a*x)/(a*x^3))
        = (fun x : ℝ => Real.cos (a*x)/x^2 - (2/a) * (Real.sin (a*x)/x^3)) := by
      funext x; field_simp
    rw [heq]
    exact hint_cos.sub (hint_sin.const_mul (2/a))
  have hderiv : ∀ x ∈ Set.Ici Δ,
      HasDerivAt (fun x : ℝ => Real.sin (a*x)/(a*x^2))
        (Real.cos (a*x)/x^2 - 2*Real.sin (a*x)/(a*x^3)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hΔ hx
    exact hasDerivAt_sin_div_sq a ha x (ne_of_gt hxpos)
  have hkey := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'int (tendsto_sin_div_sq_zero a ha)
  have hval : (∫ β in Set.Ioi Δ, (Real.cos (a*β)/β^2 - 2*Real.sin (a*β)/(a*β^3)))
      = -Real.sin (a*Δ)/(a*Δ^2) := by
    rw [hkey]
    ring
  have hsplit : (∫ β in Set.Ioi Δ, (Real.cos (a*β)/β^2 - 2*Real.sin (a*β)/(a*β^3)))
      = (∫ β in Set.Ioi Δ, Real.cos (a*β)/β^2)
        - (2/a) * (∫ β in Set.Ioi Δ, Real.sin (a*β)/β^3) := by
    have heq : (fun x : ℝ => Real.cos (a*x)/x^2 - 2*Real.sin (a*x)/(a*x^3))
        = (fun x : ℝ => Real.cos (a*x)/x^2 - (2/a) * (Real.sin (a*x)/x^3)) := by
      funext x; field_simp
    rw [heq, integral_sub hint_cos (hint_sin.const_mul (2/a)), integral_const_mul]
  rw [hsplit] at hval
  linear_combination hval
/-- Upper bound for the tail cos term: `|∫_Δ^∞ cos(aβ)/β²| ≤ 2/(aΔ²)`. -/
lemma abs_integral_Ioi_cos_div_sq_le (a Δ : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    |∫ β in Set.Ioi Δ, Real.cos (a*β)/β^2| ≤ 2/(a*Δ^2) := by
  have hident := integral_Ioi_cos_div_sq_eq a Δ ha hΔ
  have hint_sin : IntegrableOn (fun x : ℝ => Real.sin (a*x)/x^3) (Set.Ioi Δ) :=
    integrableOn_sin_div_cube a Δ hΔ
  have hbase3 : IntegrableOn (fun β : ℝ => β ^ (-3:ℝ)) (Set.Ioi Δ) :=
    Goldbach.Tail.integrableOn_Ioi_rpow_neg 3 (by norm_num) Δ hΔ
  -- |sin(aβ)/β³| is integrable
  have habs_int : IntegrableOn (fun β : ℝ => |Real.sin (a*β)/β^3|) (Set.Ioi Δ) := by
    refine Integrable.mono' hbase3 ?_ ?_
    · exact hint_sin.abs.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxpos : 0 < x := lt_of_lt_of_le hΔ (le_of_lt hx)
      have hxpow : x ^ (-3:ℝ) = (x^3)⁻¹ := by
        rw [show (-3:ℝ) = -(3:ℝ) from by norm_num, Real.rpow_neg (le_of_lt hxpos)]
        norm_num
      rw [hxpow, Real.norm_eq_abs, abs_abs]
      calc |Real.sin (a*x) / x^3| ≤ 1 / x^3 := by
            rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < x^3)]
            exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
        _ = (x^3)⁻¹ := one_div _
  -- ∫|sin/β³| ≤ ∫β^{-3}
  have hle : ∫ β in Set.Ioi Δ, |Real.sin (a*β)/β^3| ≤ ∫ β in Set.Ioi Δ, β ^ (-3:ℝ) := by
    apply MeasureTheory.setIntegral_mono_on habs_int hbase3 measurableSet_Ioi
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hΔ (le_of_lt hx)
    have hxpow : x ^ (-3:ℝ) = (x^3)⁻¹ := by
      rw [show (-3:ℝ) = -(3:ℝ) from by norm_num, Real.rpow_neg (le_of_lt hxpos)]
      norm_num
    rw [hxpow]
    calc |Real.sin (a*x) / x^3| ≤ 1 / x^3 := by
          rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < x^3)]
          exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      _ = (x^3)⁻¹ := one_div _
  have hsin_bound : |∫ β in Set.Ioi Δ, Real.sin (a*β)/β^3| ≤ 1/(2*Δ^2) := by
    calc |∫ β in Set.Ioi Δ, Real.sin (a*β)/β^3|
        ≤ ∫ β in Set.Ioi Δ, |Real.sin (a*β)/β^3| := by
          simpa using MeasureTheory.abs_integral_le_integral_abs
            (μ := volume.restrict (Set.Ioi Δ))
            (f := fun β : ℝ => Real.sin (a*β)/β^3)
      _ ≤ ∫ β in Set.Ioi Δ, β ^ (-3:ℝ) := hle
      _ = 1/(2*Δ^2) := Goldbach.Tail.integral_Ioi_rpow_neg_three Δ hΔ
  -- combine
  rw [hident]
  have h1 : |Real.sin (a*Δ)/(a*Δ^2)| ≤ 1/(a*Δ^2) := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < a*Δ^2)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have h2 : |(2/a) * (∫ β in Set.Ioi Δ, Real.sin (a*β)/β^3)| ≤ (2/a) * (1/(2*Δ^2)) := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2/a)]
    exact mul_le_mul_of_nonneg_left hsin_bound (by positivity)
  rw [show (-Real.sin (a*Δ)/(a*Δ^2) + 2/a * (∫ β in Set.Ioi Δ, Real.sin (a*β)/β^3))
      = -(Real.sin (a*Δ)/(a*Δ^2)) + (2/a) * (∫ β in Set.Ioi Δ, Real.sin (a*β)/β^3) from by ring]
  calc |-(Real.sin (a*Δ)/(a*Δ^2)) + (2/a) * (∫ β in Set.Ioi Δ, Real.sin (a*β)/β^3)|
      ≤ |-(Real.sin (a*Δ)/(a*Δ^2))| + |(2/a) * (∫ β in Set.Ioi Δ, Real.sin (a*β)/β^3)| :=
        abs_add_le _ _
    _ = |Real.sin (a*Δ)/(a*Δ^2)| + |(2/a) * (∫ β in Set.Ioi Δ, Real.sin (a*β)/β^3)| := by rw [abs_neg]
    _ ≤ 1/(a*Δ^2) + (2/a) * (1/(2*Δ^2)) := add_le_add h1 h2
    _ = 2/(a*Δ^2) := by field_simp; norm_num

/-- `v²e` is even: `f(−β) = f(β)`. -/
lemma v_sq_e_even (N : ℕ) (β : ℝ) :
    v N (-β) * v N (-β) * e (-(N:ℝ)*(-β)) = v N β * v N β * e (-(N:ℝ)*β) := by
  by_cases hβ : β = 0
  · subst hβ
    simp
  · have hβ' : -β ≠ 0 := neg_ne_zero.mpr hβ
    rw [Goldbach.SharpKernel.v_sq_e_eq_sin_sq N (-β) hβ',
        Goldbach.SharpKernel.v_sq_e_eq_sin_sq N β hβ]
    congr 2
    have h1 : Real.pi * ((N:ℝ) * (-β)) = -(Real.pi * ((N:ℝ) * β)) := by ring
    have h2 : Real.pi * (-β) = -(Real.pi * β) := by ring
    rw [h1, h2, Real.sin_neg]
    field_simp

/-- Real kernel: `∫_Δ^∞ (sin(πNβ)/(πβ))² dβ = (1/(2π²))(1/Δ − ∫_Δ^∞ cos(2πNβ)/β²)`. -/
lemma integral_Ioi_sin_sq_div (N : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) :
    (∫ β in Set.Ioi Δ, (Real.sin (Real.pi * ((N:ℝ) * β)) / (Real.pi * β))^2)
      = (1/(2*Real.pi^2)) * (Δ⁻¹ - ∫ β in Set.Ioi Δ, Real.cos (2*Real.pi*(N:ℝ)*β)/β^2) := by
  -- rewrite pointwise as (1−cos)/(2π²β²)
  have hpt : ∀ β ∈ Set.Ioi Δ, (Real.sin (Real.pi * ((N:ℝ) * β)) / (Real.pi * β))^2
      = (1 - Real.cos (2 * Real.pi * ((N:ℝ) * β))) / (2 * Real.pi^2 * β^2) :=
    fun β _ => sin_div_pi_sq_eq N β
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  -- split into (1/(2π²))·(∫β^{-2} − ∫cos/β²)
  have hfun : ∀ β ∈ Set.Ioi Δ, (1 - Real.cos (2 * Real.pi * ((N:ℝ) * β))) / (2 * Real.pi^2 * β^2)
      = (1/(2*Real.pi^2)) * (β ^ (-2:ℝ) - Real.cos (2 * Real.pi * ((N:ℝ) * β)) * β ^ (-2:ℝ)) := by
    intro β hβ
    have hβpos : 0 < β := lt_of_lt_of_le hΔ (le_of_lt hβ)
    have hxpow : β ^ (-2:ℝ) = (β^2)⁻¹ := by
      rw [show (-2:ℝ) = -(2:ℝ) from by norm_num, Real.rpow_neg (le_of_lt hβpos)]
      norm_num
    rw [hxpow]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  rw [integral_const_mul]
  congr 1
  -- ∫(β^{-2} − cos·β^{-2}) = ∫β^{-2} − ∫cos·β^{-2}
  have hbase2 : IntegrableOn (fun β : ℝ => β ^ (-2:ℝ)) (Set.Ioi Δ) :=
    integrableOn_Ioi_rpow_neg 2 le_rfl Δ hΔ
  have hcos_int : IntegrableOn (fun β : ℝ => Real.cos (2 * Real.pi * ((N:ℝ) * β)) * β ^ (-2:ℝ)) (Set.Ioi Δ) := by
    have := integrableOn_cos_div_sq (2*Real.pi*(N:ℝ)) Δ hΔ
    refine this.congr_fun ?_ measurableSet_Ioi
    intro β hβ
    have hβpos : 0 < β := lt_of_lt_of_le hΔ (le_of_lt hβ)
    have hxpow : β ^ (-2:ℝ) = (β^2)⁻¹ := by
      rw [show (-2:ℝ) = -(2:ℝ) from by norm_num, Real.rpow_neg (le_of_lt hβpos)]
      norm_num
    beta_reduce
    rw [hxpow, div_eq_mul_inv]
    rw [show 2 * Real.pi * ↑N * β = 2 * Real.pi * (↑N * β) from by ring]
  rw [integral_sub hbase2 hcos_int]
  congr 1
  · exact integral_Ioi_rpow_neg_two Δ hΔ
  · -- ∫ cos(2πNβ)/β² = ∫ cos(2πNβ)·β^{-2}
    apply setIntegral_congr_fun measurableSet_Ioi
    intro β hβ
    have hβpos : 0 < β := lt_of_lt_of_le hΔ (le_of_lt hβ)
    have hxpow : β ^ (-2:ℝ) = (β^2)⁻¹ := by
      rw [show (-2:ℝ) = -(2:ℝ) from by norm_num, Real.rpow_neg (le_of_lt hβpos)]
      norm_num
    beta_reduce
    rw [hxpow, div_eq_mul_inv]
    rw [show 2 * Real.pi * ↑N * β = 2 * Real.pi * (↑N * β) from by ring]

/-- **Exact value of `∫_Δ^∞ v²e`** (the Fejér-truncated main term in complex form). -/
lemma integral_Ioi_v_sq_e_eq (N : ℕ) (Δ : ℝ) (hΔ : 0 < Δ) :
    ∫ β in Set.Ioi Δ, v N β * v N β * e (-(N:ℝ)*β)
      = ((1/(2*Real.pi^2) * (Δ⁻¹ - ∫ β in Set.Ioi Δ, Real.cos (2*Real.pi*(N:ℝ)*β)/β^2) : ℝ) : ℂ) := by
  -- pointwise on Ioi Δ, replace a complex number by the ofReal of a real one
  have hpt : ∀ β ∈ Set.Ioi Δ, v N β * v N β * e (-(N:ℝ)*β)
      = (((Real.sin (Real.pi * ((N:ℝ) * β)) / (Real.pi * β))^2 : ℝ) : ℂ) := by
    intro β hβ
    have hβpos : 0 < β := lt_of_lt_of_le hΔ (le_of_lt hβ)
    exact Goldbach.SharpKernel.v_sq_e_eq_sin_sq N β (ne_of_gt hβpos)
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  rw [show (∫ β in Set.Ioi Δ, (((Real.sin (Real.pi * ((N:ℝ) * β)) / (Real.pi * β))^2 : ℝ) : ℂ))
      = ((∫ β in Set.Ioi Δ, (Real.sin (Real.pi * ((N:ℝ) * β)) / (Real.pi * β))^2 : ℝ) : ℂ) from
    integral_ofReal]
  rw [integral_Ioi_sin_sq_div N Δ hΔ]

set_option maxHeartbeats 1600000 in
/-- Bound for `∫_Δ^∞ cos(2πNβ)/β² dβ` (N ≥ 1). -/
lemma abs_cos_integral_le (N : ℕ) (hN : 1 ≤ N) (Δ : ℝ) (hΔ : 0 < Δ) :
    |∫ β in Set.Ioi Δ, Real.cos (2 * Real.pi * ((N:ℝ) * β)) / β^2| ≤ 1/(Real.pi * (N:ℝ) * Δ^2) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have ha : (0:ℝ) < 2 * Real.pi * (N:ℝ) := by positivity
  have h := abs_integral_Ioi_cos_div_sq_le (2 * Real.pi * (N:ℝ)) Δ ha hΔ
  have hconv : (∫ β in Set.Ioi Δ, Real.cos ((2 * Real.pi * (N:ℝ)) * β) / β^2)
      = ∫ β in Set.Ioi Δ, Real.cos (2 * Real.pi * ((N:ℝ) * β)) / β^2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro β _
    beta_reduce
    rw [show (2 * Real.pi * (N:ℝ)) * β = 2 * Real.pi * ((N:ℝ) * β) from by ring]
  rw [hconv] at h
  have h2 : 2 / ((2 * Real.pi * (N:ℝ)) * Δ^2) = 1/(Real.pi * (N:ℝ) * Δ^2) := by
    field_simp
  linarith [h, h2]

set_option maxHeartbeats 1600000 in
/-- Deviation bound between `∫_Δ^∞ v²e` and `1/(2π²Δ)`. -/
lemma norm_integral_Ioi_v_sq_e_sub_le (N : ℕ) (hN : 1 ≤ N) (Δ : ℝ) (hΔ : 0 < Δ) :
    ‖(∫ β in Set.Ioi Δ, v N β * v N β * e (-(N:ℝ)*β)) - ((1/(2*Real.pi^2*Δ) : ℝ) : ℂ)‖
      ≤ (1/(2*Real.pi^2)) * (1/(Real.pi * (N:ℝ) * Δ^2)) := by
  have hval := integral_Ioi_v_sq_e_eq N Δ hΔ
  have hc := abs_cos_integral_le N hN Δ hΔ
  have hsub : (∫ β in Set.Ioi Δ, v N β * v N β * e (-(N:ℝ)*β)) - ((1/(2*Real.pi^2*Δ) : ℝ) : ℂ)
      = (((-(1/(2*Real.pi^2) * (∫ β in Set.Ioi Δ, Real.cos (2 * Real.pi * ((N:ℝ) * β)) / β^2)) : ℝ)) : ℂ) := by
    rw [hval]
    push_cast
    field_simp
    ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 1/(2*Real.pi^2))]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

set_option maxHeartbeats 2400000 in
/-- **Lemma 10.6 (Fejér truncation)**:
`∫_{−Δ}^{Δ} v²e(−Nβ) = N − 1/(π²Δ) + O(1/(NΔ²))`, with explicit constant `1/π³`. -/
theorem v_sq_e_truncation (N : ℕ) (hN : 1 ≤ N) (Δ : ℝ) (hΔ : 0 < Δ) :
    ‖(∫ β in (-Δ)..Δ, v N β * v N β * e (-(N:ℝ)*β)) - (N:ℂ) + ((1/(Real.pi^2*Δ) : ℝ) : ℂ)‖
      ≤ ((1/(Real.pi^3 * (N:ℝ) * Δ^2) : ℝ)) := by
  set f : ℝ → ℂ := fun β => v N β * v N β * e (-(N:ℝ)*β) with hf
  have hint_all : Integrable f := by rw [hf]; exact integrable_v_sq_e N
  have hint_Iic : IntegrableOn f (Set.Iic Δ) := hint_all.integrableOn
  have hint_Ioi : IntegrableOn f (Set.Ioi Δ) := hint_all.integrableOn
  have hint_Iic' : IntegrableOn f (Set.Iic (-Δ)) := hint_all.integrableOn
  have hint_Ioc : IntegrableOn f (Set.Ioc (-Δ) Δ) := hint_all.integrableOn
  -- A. whole line = Iic Δ + Ioi Δ = N
  have hA : (∫ β in Set.Iic Δ, f β) + (∫ β in Set.Ioi Δ, f β) = (N:ℂ) := by
    rw [intervalIntegral.integral_Iic_add_Ioi hint_Iic hint_Ioi]
    rw [hf]
    exact integral_v_sq_e_eq N
  -- B. Iic Δ = Iic(−Δ) ⊔ Ioc(−Δ) Δ
  have hunion : Set.Iic Δ = Set.Iic (-Δ) ∪ Set.Ioc (-Δ) Δ := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro h
      by_cases h1 : x ≤ -Δ
      · exact Or.inl h1
      · exact Or.inr ⟨not_le.mp h1, h⟩
    · rintro (h | ⟨_, h⟩)
      · exact le_trans h (by linarith)
      · exact h
  have hB : (∫ β in Set.Iic Δ, f β) = (∫ β in Set.Iic (-Δ), f β) + (∫ β in Set.Ioc (-Δ) Δ, f β) := by
    rw [hunion, setIntegral_union]
    · rw [Set.disjoint_left]
      intro x hx hx'
      exact (not_lt.mpr hx) hx'.1
    · exact measurableSet_Ioc
    · exact hint_Iic'
    · exact hint_Ioc
  -- C. symmetry: ∫_{Iic(−Δ)} = ∫_{Ioi Δ}
  have hC : (∫ β in Set.Iic (-Δ), f β) = (∫ β in Set.Ioi Δ, f β) := by
    have h1 := integral_comp_neg_Iic (-Δ) f
    rw [show -(-Δ) = Δ from by ring] at h1
    rw [← h1]
    apply setIntegral_congr_fun measurableSet_Iic
    intro x _
    exact (v_sq_e_even N x).symm
  -- D. interval integral = Ioc integral
  have hD : (∫ β in (-Δ)..Δ, f β) = (∫ β in Set.Ioc (-Δ) Δ, f β) :=
    intervalIntegral.integral_of_le (by linarith)
  -- E. whole-line decomposition
  have hfull : (∫ β in (-Δ)..Δ, f β) = (N:ℂ) - 2 * (∫ β in Set.Ioi Δ, f β) := by
    rw [hD]
    have h2 : (∫ β in Set.Iic Δ, f β) = (∫ β in Set.Ioi Δ, f β) + (∫ β in Set.Ioc (-Δ) Δ, f β) := by
      rw [hB, hC]
    linear_combination hA - h2
  -- F. assembling the bound
  have hE := norm_integral_Ioi_v_sq_e_sub_le N hN Δ hΔ
  rw [hfull]
  have hgoal : ((N:ℂ) - 2 * (∫ β in Set.Ioi Δ, f β)) - (N:ℂ) + ((1/(Real.pi^2*Δ) : ℝ) : ℂ)
      = -2 * ((∫ β in Set.Ioi Δ, f β) - ((1/(2*Real.pi^2*Δ) : ℝ) : ℂ)) := by
    push_cast
    field_simp
    ring
  rw [hgoal, norm_mul]
  have hnorm2 : ‖(-2:ℂ)‖ = 2 := by norm_num
  rw [hnorm2]
  calc (2:ℝ) * ‖(∫ β in Set.Ioi Δ, f β) - ((1/(2*Real.pi^2*Δ) : ℝ) : ℂ)‖
      ≤ 2 * ((1/(2*Real.pi^2)) * (1/(Real.pi * (N:ℝ) * Δ^2))) := by
        apply mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = 1/(Real.pi^3 * (N:ℝ) * Δ^2) := by
        field_simp
set_option maxHeartbeats 1600000 in
/-- **Equation (12.3)** (Lemma 10.6 at `Δ = Δ_q`):
`∫_{−Δ_q}^{Δ_q}v²e(−Nβ) = N − qQ/π² + O(q²Q²/N)`, with explicit constant. -/
theorem kernel_integral_error (N q : ℕ) (hN : 1 ≤ N) (hq : 1 ≤ q) :
    ‖(∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))
        - (N:ℂ) + (((q:ℝ) * paramQ N / Real.pi^2 : ℝ) : ℂ)‖
      ≤ (((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ))) := by
  have hq0 : 0 < q := hq
  have hΔ : 0 < paramDelta N q := paramDelta_pos N q (by omega) hq0
  have hmain := v_sq_e_truncation N hN (paramDelta N q) hΔ
  -- convert 1/(π²Δ) and 1/(π³NΔ²)
  have hΔval : paramDelta N q = 1/((q:ℝ) * paramQ N) := rfl
  have h1 : (1/(Real.pi^2 * paramDelta N q) : ℝ) = (q:ℝ) * paramQ N / Real.pi^2 := by
    rw [hΔval]; field_simp
  have h2 : (1/(Real.pi^3 * (N:ℝ) * (paramDelta N q)^2) : ℝ) = ((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ)) := by
    rw [hΔval]; field_simp
  rw [h1, h2] at hmain
  exact hmain

end Goldbach.Tail
