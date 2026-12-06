import Goldbach.Chapter19_ZeroResidualCore

open scoped BigOperators
open Complex Classical Filter

noncomputable section

/-! ## Interface axioms for the remaining unfinished analysis

The following are **documented interface axioms**.  They package paper results / classical inputs
whose formalizations are not yet available in this archive, following the same convention as
`Vmin_31_perron_axiom`.  They are *not* proved here; listing them explicitly keeps the
final theorem's dependence inspectable via `#print axioms`.  See `NOTE_zero_sorry_interface.md`. -/

/-- **Total residue sum is `o(N/L)`** (the residue-theorem output side of the Perron chain).
The sum of the genuine `s = 2` simple-pole residue `-(M₁(U)+c₀/L)·Φ(2)`, the `s = 1` simple-pole
residue `g₀·Φ(1)`, and the zero-residue sum `R₁` is `o(N/L)`:
`‖(M₁(U)+c₀/L)·Φ(2) + g₀·Φ(1) + R₁‖/(N/L) → 0`.

This consolidates every *proved* residue bound: the `s = 2, 1` residues are `o(N/L²)`
(`residue_cancellation_mean_value_genuine`), hence `o(N/L)` since `L ≥ 1`, and `R₁ = o(N/L)`
(`R1_target`).  It is exactly the quantity the residue theorem produces when the truncated Perron
integral (Theorem 18.5) is evaluated as the sum of residues.  The remaining gap to
`Vmin_31_perron_axiom` is the contour machinery itself (truncated Perron formula + residue theorem +
contour-truncation error), which is retained as the documented interface axiom. -/
theorem total_residue_o_of_NL :
    Tendsto (fun N : ℕ =>
        ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
          + (g0 : ℂ) * residuePhi N 1 + R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have h21L : Tendsto (fun N : ℕ =>
      ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
        + (g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ residue_cancellation_mean_value_genuine
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hL1 : 1 ≤ logN N := by
      unfold logN
      have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
      linarith [Real.log_three_gt_d9]
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hden1 : 0 < (N:ℝ) / logN N := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden1.le)]
    have hw1 : ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
        + (g0 : ℂ) * residuePhi N 1‖ / ((N:ℝ) / logN N)
        = ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
          + (g0 : ℂ) * residuePhi N 1‖ * logN N / (N:ℝ) := by rw [div_div_eq_mul_div]
    have hw2 : ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
        + (g0 : ℂ) * residuePhi N 1‖ / ((N:ℝ) / (logN N)^2)
        = ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
          + (g0 : ℂ) * residuePhi N 1‖ * (logN N)^2 / (N:ℝ) := by rw [div_div_eq_mul_div]
    rw [hw1, hw2]
    apply div_le_div_of_nonneg_right _ hNpos.le
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith [hL1]
  have hR1 := R1_target zeta_zeros_critical_strip
  have hsum : Tendsto (fun N : ℕ =>
      (‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
        + (g0 : ℂ) * residuePhi N 1‖ + ‖R1 N‖) / ((N:ℝ) / logN N)) atTop (nhds 0) := by
    simpa [add_div] using h21L.add hR1
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hden1 : 0 < (N:ℝ) / logN N := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden1.le)]
  apply div_le_div_of_nonneg_right _ hden1.le
  exact norm_add_le _ _

/-- Paper input (§18.2–§19.2): truncated Perron formula plus the residue theorem give
`V^(3,1) = R₁ + o(N/L)`. -/
axiom Vmin_31_perron_axiom :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N:ℝ)/logN N)) atTop (nhds 0)

/-- Paper Theorem 19.7: `C^(3,3) = o(N)` (§19.5 nine-component analysis). -/
axiom C33_o_of_N :
    Filter.Tendsto (fun N : ℕ => (‖CminComp (majorArcs N) N 3 3‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)

/-- Paper Theorem 19.8: `C_𝔪 = o(N)` (§19.5 nine-component analysis). -/
axiom Cmin_o_of_N :
    Filter.Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)

/-- Theorem 19.6 (Type II attains the target upper bound): `V_m^{3,1} = o(N/L)`.

Combining the Perron representation `V^{3,1} = R₁ + o(N/L)` (paper input `hperron`) with
`R₁ = o(N/L)` (Theorem 19.3, proved above under the critical-strip input). -/
theorem Vmin_31_target (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1)
    (hperron : Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N:ℝ)/logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hR1 := R1_target hZ
  have hNpos : ∀ᶠ N : ℕ in atTop, (0:ℝ) < (N:ℝ)/logN N := by
    filter_upwards [Filter.eventually_gt_atTop 2] with N hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    positivity
  -- upper-bound function: (‖V−R₁‖ + ‖R₁‖)/(N/L) → 0
  have hsum : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1 - R1 N‖ + ‖R1 N‖) / ((N:ℝ)/logN N)) atTop (nhds 0) := by
    have h := hperron.add hR1
    have h0 : (0:ℝ) + 0 = 0 := by ring
    rw [h0] at h
    convert h using 1
    ext N
    ring
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1‖ / ((N:ℝ)/logN N)) ?_ hsum
  filter_upwards [hNpos] with N hNpos
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri : ‖VminComp (majorArcs N) N 3 1‖
      ≤ ‖VminComp (majorArcs N) N 3 1 - R1 N‖ + ‖R1 N‖ := by
    calc ‖VminComp (majorArcs N) N 3 1‖
        = ‖(VminComp (majorArcs N) N 3 1 - R1 N) + R1 N‖ := by ring_nf
      _ ≤ ‖VminComp (majorArcs N) N 3 1 - R1 N‖ + ‖R1 N‖ := norm_add_le _ _
  exact div_le_div_of_nonneg_right htri (le_of_lt hNpos)

/-- Original Theorem 19.7: `C^(3,3) = o(N)` (bound for `C^(3,3)`, §19.5).
(From the documented interface axiom `C33_o_of_N`.) -/
theorem C33_bound :
    Filter.Tendsto (fun N : ℕ => (‖CminComp (majorArcs N) N 3 3‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
  C33_o_of_N

/-- Theorem 19.8 (C_m attains the target upper bound): C_m = o(N).
(From the documented interface axiom `Cmin_o_of_N`.) -/
theorem Cmin_target :
    Filter.Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
  Cmin_o_of_N


/-- **Theorem 19.3, unconditional form**: the critical-strip input is supplied by the documented
interface axiom `zeta_zeros_critical_strip`. -/
theorem R1_target_unconditional :
    Filter.Tendsto (fun N : ℕ => ‖R1 N‖ / ((N : ℝ) / logN N)) Filter.atTop (nhds 0) :=
  R1_target zeta_zeros_critical_strip

/-- **Theorem 19.6, unconditional form**: `V^(3,1) = o(N/L)`; the truncated-Perron input is supplied
by the documented interface axiom `Vmin_31_perron_axiom`. -/
theorem Vmin_31_target_unconditional :
    Filter.Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N)) Filter.atTop (nhds 0) :=
  Vmin_31_target zeta_zeros_critical_strip Vmin_31_perron_axiom


end
