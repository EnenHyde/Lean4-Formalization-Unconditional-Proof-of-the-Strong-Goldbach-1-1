import Goldbach.Chapter20b_TypeITargets
import Goldbach.Chapter21_Synthesis
import Goldbach.Chapter13_CoefficientCancellation
import Goldbach.Chapter5_WeightedSubstitution

/-!
# Chapter 22: Final Assembly (original Thm 21.3 / §21.2)

This file is the **final assembly**: it combines the major arcs (Thm 13.5/13.1, proved) plus the minor arcs (Thm 21.1/21.2, Ch20b)
and the `E₂` bound (proved) into the main theorem.

Dependencies:
- `coefficient_cancellation` (Ch13, proved)
- `Vmin_target` / `Cmin_o_bound` (Ch20b, unproved targets)
- `E2int_norm_le` + `cancellation_first_two_orders` (Ch5/Ch20b, proved)
- `singularSeries_ge_two_C2` (Ch20b, proved)

Note: Ch20b depends on Ch21, so this file must come after both (a new file); it cannot live inside Ch21.
-/

open scoped BigOperators
open Complex Classical Filter Asymptotics MeasureTheory

noncomputable section

/-- Final assembly (original Thm 21.3 / §21.2): `R(N) > 0` for all sufficiently large even `N`.

`R = [2I_𝔐/L − C_𝔐/L²] + 2V_𝔪/L + C_𝔪/L² + E₂`, with the main term `𝔖N/L²` positive and dominant. -/
theorem strong_goldbach_main_assembly :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → 0 < goldbachReps N := by
  set c := twinPrimeConst with hcdef
  have hcpos : 0 < c := twin_prime_constant_pos
  -- (1) major-arc coefficient cancellation (Thm 13.1, proved): ‖A − B‖ ≤ (1/4)·‖B‖
  have hcoef : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      ‖2 * Imin (minorArcs N) N / (logN N : ℂ) - Cmin (minorArcs N) N / ((logN N : ℂ)^2)
        - ((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)‖
      ≤ (1/4) * ‖((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)‖ :=
    (Asymptotics.isLittleO_iff.mp coefficient_cancellation) (show (0:ℝ) < 1/4 by norm_num)
  have hcoef' : ∀ᶠ N : ℕ in Filter.atTop, Even N →
      ‖2 * Imin (minorArcs N) N / (logN N : ℂ) - Cmin (minorArcs N) N / ((logN N : ℂ)^2)
        - ((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)‖
      ≤ (1/4) * ‖((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)‖ := by
    have h := (Filter.eventually_inf_principal).mp hcoef
    simpa using h
  -- (2) Vmin (Thm 21.1, unproved target)
  have hv : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Vmin (majorArcs N) N‖ ≤ (c/16) * ((N:ℝ)/logN N) := by
    have h := Vmin_target.eventually (eventually_le_nhds (show (0:ℝ) < c/16 by positivity))
    filter_upwards [h, eventually_gt_atTop 2] with N hN hN2
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNL : (0:ℝ) < (N:ℝ)/logN N := by positivity
    rw [div_le_iff₀ hNL] at hN
    linarith
  -- (3) Cmin (Thm 21.2, unproved target)
  have hcmin : ∀ᶠ N : ℕ in Filter.atTop,
      ‖Cmin (majorArcs N) N‖ ≤ (c/16) * (N:ℝ) := by
    have h := Cmin_target.eventually (eventually_le_nhds (show (0:ℝ) < c/16 by positivity))
    filter_upwards [h, eventually_gt_atTop 2] with N hN hN2
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [div_le_iff₀ hNpos] at hN
    linarith
  -- (4) E₂ bound (E2int_norm_le + cancellation_first_two_orders)
  have he2 : ∀ᶠ N : ℕ in Filter.atTop,
      ‖E2int N‖ ≤ (c/16) * ((N:ℝ)/(logN N)^2) := by
    obtain ⟨C, x0, hC, hbound⟩ := cancellation_first_two_orders 0
    have hlog : Filter.Tendsto (fun N : ℕ => logN N) Filter.atTop Filter.atTop := by
      have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      simpa [logN, Function.comp_def] using h
    have hinv : Filter.Tendsto (fun N : ℕ => (logN N)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hlog
    have h2 : Filter.Tendsto (fun N : ℕ => 2 / logN N) Filter.atTop (nhds 0) := by
      have h := hinv.const_mul 2
      simpa [div_eq_mul_inv] using h
    have h3 : Filter.Tendsto (fun N : ℕ => C / (logN N)^2) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun N : ℕ => ((logN N)⁻¹)^2) Filter.atTop (nhds 0) := by
        simpa using hinv.pow 2
      have h := hsq.const_mul C
      simpa [div_eq_mul_inv, mul_pow] using h
    have hsmall : Filter.Tendsto (fun N : ℕ => 2 / logN N + C / (logN N)^2)
        Filter.atTop (nhds 0) := by
      have h := h2.add h3
      have h0 : (0:ℝ) + 0 = 0 := by ring
      rwa [h0] at h
    have hsmall' : ∀ᶠ N : ℕ in Filter.atTop, 2 / logN N + C / (logN N)^2 ≤ c/16 :=
      hsmall.eventually (eventually_le_nhds (show (0:ℝ) < c/16 by positivity))
    filter_upwards [hsmall', Filter.eventually_ge_atTop (Nat.ceil x0), eventually_gt_atTop 2]
      with N hNsmall hNx0 hN2
    have hNx0' : x0 ≤ (N:ℝ) := le_trans (Nat.le_ceil x0) (by exact_mod_cast hNx0)
    have hb := hbound (N:ℝ) hNx0'
    have hb' : |L2normSq (ES N) - 2 * (N:ℝ) / (logN N) ^ 3|
        ≤ C * ((N:ℝ) / (logN N) ^ 4) := by
      simpa [abs_of_nonneg (by positivity : (0:ℝ) ≤ (N:ℝ) / (logN N) ^ 4)] using hb
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hL4 : (0:ℝ) < (logN N)^4 := pow_pos hLpos 4
    have hL2 : (0:ℝ) < (logN N)^2 := pow_pos hLpos 2
    have hNL : (0:ℝ) < (N:ℝ)/(logN N)^2 := div_pos hNpos hL2
    have hL : L2normSq (ES N)
        ≤ 2 * (N:ℝ) / (logN N)^3 + C * ((N:ℝ) / (logN N)^4) := by
      have h := (abs_le.mp hb').2
      linarith [h]
    have hrhs : 2 * (N:ℝ) / (logN N)^3 + C * ((N:ℝ) / (logN N)^4)
        = ((N:ℝ)/(logN N)^2) * (2 / logN N + C / (logN N)^2) := by
      field_simp
      try ring
    calc ‖E2int N‖ ≤ L2normSq (ES N) := E2int_norm_le N
      _ ≤ 2 * (N:ℝ) / (logN N)^3 + C * ((N:ℝ) / (logN N)^4) := hL
      _ = ((N:ℝ)/(logN N)^2) * (2 / logN N + C / (logN N)^2) := hrhs
      _ ≤ ((N:ℝ)/(logN N)^2) * (c/16) :=
          mul_le_mul_of_nonneg_left hNsmall hNL.le
      _ = (c/16) * ((N:ℝ)/(logN N)^2) := by ring
  -- (5) combine
  have hmain : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      (0:ℝ) < (goldbachReps N : ℝ) := by
    rw [Filter.eventually_inf_principal]
    filter_upwards [hcoef', hv, hcmin, he2, eventually_ge_atTop 3]
      with N hNcoef hNv hNcm hNe2 hN3 hEven
    have hN1 : 1 < N := by omega
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNLsq : (0:ℝ) < (N:ℝ)/(logN N)^2 := div_pos hNpos (sq_pos_of_pos hLpos)
    have hS : 2*c ≤ singularSeries N := singularSeries_ge_two_C2 N hEven
    set B : ℝ := singularSeries N * (N:ℝ)/(logN N)^2 with hBdef
    have hBnn : 0 ≤ B := by
      rw [hBdef]
      apply div_nonneg
      · exact mul_nonneg (by linarith [hS, hcpos]) (le_of_lt hNpos)
      · positivity
    have hBge : 2*c * ((N:ℝ)/(logN N)^2) ≤ B := by
      rw [hBdef]
      have h := mul_le_mul_of_nonneg_right hS (le_of_lt hNLsq)
      have h2 : singularSeries N * ((N:ℝ)/(logN N)^2) = singularSeries N * (N:ℝ)/(logN N)^2 := by ring
      linarith [h, h2]
    have hBeq : ‖((B:ℝ):ℂ)‖ = B := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hBnn]
    have hR := major_arc_conclusion N hN1
    have hRe : (goldbachReps N : ℝ) =
        (2 * Imin (minorArcs N) N / (logN N : ℂ) - Cmin (minorArcs N) N / ((logN N : ℂ)^2)
          + 2 * Vmin (majorArcs N) N / (logN N : ℂ) + Cmin (majorArcs N) N / ((logN N : ℂ)^2)
          + E2int N).re := by
      have := congrArg Complex.re hR
      simpa using this
    rw [hRe]
    set A : ℂ := 2 * Imin (minorArcs N) N / (logN N : ℂ) - Cmin (minorArcs N) N / ((logN N : ℂ)^2) with hAdef
    set VV : ℂ := 2 * Vmin (majorArcs N) N / (logN N : ℂ) with hVVdef
    set CC : ℂ := Cmin (majorArcs N) N / ((logN N : ℂ)^2) with hCCdef
    set EE : ℂ := E2int N with hEEdef
    have hsplit : (A + VV + CC + EE).re = A.re + VV.re + CC.re + EE.re := by simp [Complex.add_re]
    rw [hsplit]
    -- lower bound for Re
    have hlow : A.re ≥ B - ‖A - ((B:ℝ):ℂ)‖ := by
      have h := Complex.re_le_norm (-(A - ((B:ℝ):ℂ)))
      simp only [Complex.neg_re, norm_neg, Complex.sub_re, Complex.ofReal_re] at h
      linarith
    have hVlow : VV.re ≥ -‖VV‖ := by
      have h := Complex.re_le_norm (-VV)
      simp only [Complex.neg_re, norm_neg] at h
      linarith
    have hClow : CC.re ≥ -‖CC‖ := by
      have h := Complex.re_le_norm (-CC)
      simp only [Complex.neg_re, norm_neg] at h
      linarith
    have hElow : EE.re ≥ -‖EE‖ := by
      have h := Complex.re_le_norm (-EE)
      simp only [Complex.neg_re, norm_neg] at h
      linarith
    -- upper bounds for each term
    have hAb : ‖A - ((B:ℝ):ℂ)‖ ≤ (1/4) * B := by
      rw [hAdef, hBdef]
      have h := hNcoef hEven
      rw [hBeq] at h
      exact h
    have hVb : ‖VV‖ ≤ (c/8) * ((N:ℝ)/(logN N)^2) := by
      rw [hVVdef, norm_div]
      have hlog : ‖(logN N : ℂ)‖ = logN N := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
      rw [hlog]
      have h2 : ‖(2:ℂ) * Vmin (majorArcs N) N‖ ≤ 2 * ‖Vmin (majorArcs N) N‖ := by
        rw [norm_mul, Complex.norm_two]
      have h3 : 2 * ((c/16) * ((N:ℝ)/logN N)) / logN N = (c/8) * ((N:ℝ)/(logN N)^2) := by
        field_simp
        ring
      rw [← h3]
      calc ‖(2:ℂ) * Vmin (majorArcs N) N‖ / logN N
          ≤ (2 * ‖Vmin (majorArcs N) N‖) / logN N := by
            apply div_le_div_of_nonneg_right h2 (le_of_lt hLpos)
        _ ≤ (2 * ((c/16) * ((N:ℝ)/logN N))) / logN N := by
            apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNv (by norm_num)) (le_of_lt hLpos)
    have hCb : ‖CC‖ ≤ (c/16) * ((N:ℝ)/(logN N)^2) := by
      rw [hCCdef, norm_div]
      have hlog2 : ‖((logN N : ℂ)^2)‖ = (logN N)^2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
      rw [hlog2]
      have h3 : (c/16) * (N:ℝ) / (logN N)^2 = (c/16) * ((N:ℝ)/(logN N)^2) := by ring
      rw [← h3]
      exact div_le_div_of_nonneg_right hNcm (by positivity)
    have hEb : ‖EE‖ ≤ (c/16) * ((N:ℝ)/(logN N)^2) := by rw [hEEdef]; exact hNe2
    -- conclusion
    have hfinal : (goldbachReps N : ℝ) ≥ (5*c/4) * ((N:ℝ)/(logN N)^2) := by
      have h1 : A.re ≥ B - (1/4) * B := by linarith [hlow, hAb]
      have h2 : VV.re ≥ -((c/8) * ((N:ℝ)/(logN N)^2)) := by linarith [hVlow, hVb]
      have h3 : CC.re ≥ -((c/16) * ((N:ℝ)/(logN N)^2)) := by linarith [hClow, hCb]
      have h4 : EE.re ≥ -((c/16) * ((N:ℝ)/(logN N)^2)) := by linarith [hElow, hEb]
      have hB4 : B - (1/4) * B = (3/4) * B := by ring
      nlinarith [h1, h2, h3, h4, hBge, hNLsq, hcpos]
    have hpos : 0 < (5*c/4) * ((N:ℝ)/(logN N)^2) := by positivity
    linarith
  -- (6) wrap up
  rw [Filter.eventually_inf_principal] at hmain
  rw [Filter.eventually_atTop] at hmain
  obtain ⟨N₀, hN₀⟩ := hmain
  exact ⟨N₀, fun N hN hEven => by
    have h := hN₀ N hN hEven
    exact_mod_cast h⟩

end
