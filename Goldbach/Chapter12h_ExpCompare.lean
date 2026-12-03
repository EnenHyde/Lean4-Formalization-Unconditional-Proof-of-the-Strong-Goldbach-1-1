import Goldbach.Chapter12g_MainTermSharp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Chapter 12h: Exponent comparison lemma (the "exponent comparison" of original §7 (v) / §12.1)

The original only has the sentence `5L^{1/4} ≪ L^{1/3}(log L)^{-1/3}`. This file makes it rigorous:
$$\forall c>0,\ A\ge0:\quad
  \exp\Big(5(\log x)^{1/4}+A\log\log x\Big)
  \le \exp\Big(c\,\frac{(\log x)^{1/3}}{(\log\log x)^{1/3}}\Big)$$
For sufficiently large `x` (eventually in the ℝ sense; to pass to ℕ use `Filter.Tendsto.eventually` + `tendsto_natCast_atTop_atTop`).
Key tool: mathlib's `isLittleO_log_rpow_rpow_atTop` (for any r, s>0: `(log x)^r = o(x^s)`).
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter
open scoped Topology

noncomputable section

namespace Goldbach.ExpCompare

/-- `(log x)^{1/3} / x^{1/12} → 0`. -/
lemma tendsto_log_rpow_one_third_div :
    Tendsto (fun x : ℝ => (Real.log x) ^ ((1:ℝ)/3) / x ^ ((1:ℝ)/12)) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop ((1:ℝ)/3) (by norm_num : (0:ℝ) < 1/12)).tendsto_div_nhds_zero

/-- `(log x)^{4/3} / x^{1/3} → 0`. -/
lemma tendsto_log_rpow_four_third_div :
    Tendsto (fun x : ℝ => (Real.log x) ^ ((4:ℝ)/3) / x ^ ((1:ℝ)/3)) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop ((4:ℝ)/3) (by norm_num : (0:ℝ) < 1/3)).tendsto_div_nhds_zero

/-- **Exponent comparison lemma** (real eventual form). -/
lemma exp_five_quarter_decay (c : ℝ) (hc : 0 < c) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (5 * (Real.log x) ^ ((1:ℝ)/4) + A * Real.log (Real.log x))
        ≤ Real.exp (c * (Real.log x) ^ ((1:ℝ)/3)
            * (Real.log (Real.log x)) ^ (-(1:ℝ)/3)) := by
  -- F(x) → 0
  have hF : Tendsto (fun x : ℝ =>
      5 * ((Real.log x) ^ ((1:ℝ)/3) / x ^ ((1:ℝ)/12))
        + A * ((Real.log x) ^ ((4:ℝ)/3) / x ^ ((1:ℝ)/3))) atTop (𝓝 0) := by
    have h := tendsto_log_rpow_one_third_div.const_mul (5:ℝ)
    have h2 := tendsto_log_rpow_four_third_div.const_mul A
    simpa [mul_add, add_mul] using h.add h2
  have hmem : Set.Iic c ∈ 𝓝 (0:ℝ) := Iic_mem_nhds (by linarith : (0:ℝ) < c)
  have hev : ∀ᶠ x : ℝ in atTop,
      5 * ((Real.log x) ^ ((1:ℝ)/3) / x ^ ((1:ℝ)/12))
        + A * ((Real.log x) ^ ((4:ℝ)/3) / x ^ ((1:ℝ)/3)) ≤ c :=
    hF.eventually hmem
  -- compose the eventual estimate with `log x`
  have hev2 : ∀ᶠ x : ℝ in atTop,
      5 * ((Real.log (Real.log x)) ^ ((1:ℝ)/3) / (Real.log x) ^ ((1:ℝ)/12))
        + A * ((Real.log (Real.log x)) ^ ((4:ℝ)/3) / (Real.log x) ^ ((1:ℝ)/3)) ≤ c :=
    Real.tendsto_log_atTop.eventually hev
  filter_upwards [hev2, eventually_gt_atTop (100:ℝ)] with x hx hx100
  -- L := log x
  set L := Real.log x with hL
  have hL1 : (1:ℝ) < L := by
    rw [hL, Real.lt_log_iff_exp_lt (by linarith : (0:ℝ) < x)]
    calc Real.exp 1 < 3 := Real.exp_one_lt_three
      _ ≤ x := by linarith
  have hLpos : 0 < L := by linarith
  have hlogLpos : 0 < Real.log L := Real.log_pos hL1
  -- main work: derive the exponential inequality from F(L) ≤ c
  have hmain : 5 * L ^ ((1:ℝ)/4) + A * Real.log L
      ≤ c * L ^ ((1:ℝ)/3) / (Real.log L) ^ ((1:ℝ)/3) := by
    have hL13 : (0:ℝ) < L ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos hLpos _
    have hlog13 : (0:ℝ) < (Real.log L) ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos hlogLpos _
    -- multiply both sides by L^{1/3}
    have hmul := mul_le_mul_of_nonneg_right hx hL13.le
    -- simplify the left-hand side
    have e1 : 5 * ((Real.log L) ^ ((1:ℝ)/3) / L ^ ((1:ℝ)/12)) * L ^ ((1:ℝ)/3)
        = 5 * L ^ ((1:ℝ)/4) * (Real.log L) ^ ((1:ℝ)/3) := by
      have hLq : L ^ ((1:ℝ)/4) = L ^ ((1:ℝ)/3) / L ^ ((1:ℝ)/12) := by
        rw [← Real.rpow_sub hLpos]
        norm_num
      rw [hLq]; ring
    have e2 : A * ((Real.log L) ^ ((4:ℝ)/3) / L ^ ((1:ℝ)/3)) * L ^ ((1:ℝ)/3)
        = A * (Real.log L) ^ ((4:ℝ)/3) := by
      field_simp
    have hlog43 : (Real.log L) ^ ((4:ℝ)/3) = Real.log L * (Real.log L) ^ ((1:ℝ)/3) := by
      rw [show (4:ℝ)/3 = 1 + (1:ℝ)/3 from by norm_num, Real.rpow_add hlogLpos, Real.rpow_one]
    have hsum : 5 * L ^ ((1:ℝ)/4) * (Real.log L) ^ ((1:ℝ)/3)
          + A * (Real.log L) ^ ((4:ℝ)/3)
        ≤ c * L ^ ((1:ℝ)/3) := by
      calc 5 * L ^ ((1:ℝ)/4) * (Real.log L) ^ ((1:ℝ)/3)
            + A * (Real.log L) ^ ((4:ℝ)/3)
          = 5 * ((Real.log L) ^ ((1:ℝ)/3) / L ^ ((1:ℝ)/12)) * L ^ ((1:ℝ)/3)
            + A * ((Real.log L) ^ ((4:ℝ)/3) / L ^ ((1:ℝ)/3)) * L ^ ((1:ℝ)/3) := by
              rw [e1, e2]
        _ = (5 * ((Real.log L) ^ ((1:ℝ)/3) / L ^ ((1:ℝ)/12))
              + A * ((Real.log L) ^ ((4:ℝ)/3) / L ^ ((1:ℝ)/3))) * L ^ ((1:ℝ)/3) := by ring
        _ ≤ c * L ^ ((1:ℝ)/3) := hmul
    rw [hlog43] at hsum
    have hfactor : 5 * L ^ ((1:ℝ)/4) * (Real.log L) ^ ((1:ℝ)/3)
        + A * (Real.log L * (Real.log L) ^ ((1:ℝ)/3))
        = (5 * L ^ ((1:ℝ)/4) + A * Real.log L) * (Real.log L) ^ ((1:ℝ)/3) := by ring
    rw [hfactor] at hsum
    rw [le_div_iff₀ hlog13]
    exact hsum
  -- exponential inequality
  apply Real.exp_le_exp.mpr
  have hneg : (Real.log L) ^ (-(1:ℝ)/3) = 1 / (Real.log L) ^ ((1:ℝ)/3) := by
    rw [show (-(1:ℝ)/3) = -((1:ℝ)/3) from by ring, Real.rpow_neg (le_of_lt hlogLpos), inv_eq_one_div]
  rw [hneg, hL]
  rw [mul_one_div]
  exact hmain

end Goldbach.ExpCompare
