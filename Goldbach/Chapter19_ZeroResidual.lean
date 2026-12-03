import Goldbach.Definitions
import Goldbach.Chapter17_Ramanujan
import Goldbach.Chapter18_PoleCancellation

/-!
# Chapter 19: Joint Estimation of the Zero Residues (§19.1–19.5)

§19.1 Pointwise bound for Φ (Lemma 19.1)
§19.2 Bounds for the residues R₁, R₂ (Theorems 19.3, 19.4)
§19.3 Contour truncation error (Theorem 19.5)
§19.4 Complementary bound for Type II (Theorem 19.6)
§19.5 Bound for C^{(3,3)} (Theorem 19.8)
-/

open scoped BigOperators
open Complex Classical Filter

noncomputable section

/-- `R₁ = Σ_{ρ∈zetaZeros} (m_ρ/(Lρ))·Φ(1+ρ)`: the residue sum of original (19.6).
`Φ` is Ch18's `residuePhi`, and `m_ρ` is `zetaZeroMult`. -/
noncomputable def R1 (N : ℕ) : ℂ :=
  ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N (1 + ρ)

/-- Perron representation of original Theorem 19.5 / (19.6) (Lean bridge):
`V^(3,1) = R₁ + o(N/L)`, i.e. `‖V^(3,1) − R₁‖ / (N/L) → 0`.
(Links Ch14's integral `VminComp` with Ch18's `tildeD31`/`residuePhi`.) -/
theorem Vmin_31_perron_representation :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N:ℝ)/logN N)) atTop (nhds 0) := by
  sorry

/-- Original Theorem 19.3: `R₁ = o(N/L)` (Vinogradov–Korobov zero-free region + bounded zero sum). -/
theorem R1_target :
    Tendsto (fun N : ℕ => ‖R1 N‖ / ((N:ℝ)/logN N)) atTop (nhds 0) := by
  sorry

/-- Theorem 19.6 (Type II attains the target upper bound): V_m^{(3,1)} = o(N/L).

Combining `V^(3,1) = R₁ + o(N/L)` (Perron representation) with `R₁ = o(N/L)` (Thm 19.3). -/
theorem Vmin_31_target :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hperron := Vmin_31_perron_representation
  have hR1 := R1_target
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

/-- Original Theorem 19.7: `C^(3,3) = o(N)` (bound for `C^(3,3)`, §19.5). -/
theorem C33_bound :
    Filter.Tendsto (fun N : ℕ => (‖CminComp (majorArcs N) N 3 3‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  sorry

/-- Theorem 19.8 (C_m attains the target upper bound): C_m = o(N). -/
theorem Cmin_target :
    Filter.Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  sorry

end
