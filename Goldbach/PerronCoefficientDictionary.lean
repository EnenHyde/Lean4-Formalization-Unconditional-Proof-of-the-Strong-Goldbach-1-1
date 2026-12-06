import Goldbach.Chapter18_PoleCancellation

open scoped BigOperators
open Complex Classical Filter

noncomputable section

/-- Proposition 18.4b, first-class coefficient dictionary, including the single boundary coefficient. -/
noncomputable def truncatedPowerCoeff (N M : ℕ) (a : ℝ) : ℂ :=
  (M : ℂ) ^ ((a - 1 : ℝ) : ℂ) - if M = N then (N : ℂ) ^ (a : ℂ) else 0

lemma truncatedPowerCoeff_of_ne (N M : ℕ) (a : ℝ) (h : M ≠ N) :
    truncatedPowerCoeff N M a = (M : ℂ) ^ ((a - 1 : ℝ) : ℂ) := by
  simp [truncatedPowerCoeff, h]

lemma truncatedPowerCoeff_self (N : ℕ) (a : ℝ) :
    truncatedPowerCoeff N N a =
      (N : ℂ) ^ ((a - 1 : ℝ) : ℂ) - (N : ℂ) ^ (a : ℂ) := by
  simp [truncatedPowerCoeff]

lemma norm_truncatedPowerCoeff_le (N M : ℕ) (a : ℝ) (hM : 0 < M) :
    ‖truncatedPowerCoeff N M a‖ ≤
      (M : ℝ) ^ (a - 1) + if M = N then (N : ℝ) ^ a else 0 := by
  unfold truncatedPowerCoeff
  calc
    ‖(M : ℂ) ^ ((a - 1 : ℝ) : ℂ) - if M = N then (N : ℂ) ^ (a : ℂ) else 0‖ ≤
        ‖(M : ℂ) ^ ((a - 1 : ℝ) : ℂ)‖ +
          ‖if M = N then (N : ℂ) ^ (a : ℂ) else 0‖ := norm_sub_le _ _
    _ = (M : ℝ) ^ (a - 1) + if M = N then (N : ℝ) ^ a else 0 := by
      rw [Complex.norm_natCast_cpow_of_pos hM]
      split_ifs with h
      · subst M
        rw [Complex.norm_natCast_cpow_of_pos hM]
        simp
      · simp

lemma norm_truncatedPowerCoeff_le_two_mul_rpow (N M : ℕ) (a : ℝ)
    (hM : 1 ≤ M) :
    ‖truncatedPowerCoeff N M a‖ ≤ 2 * (M : ℝ) ^ a := by
  have hMpos : 0 < M := by omega
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hmain : (M : ℝ) ^ (a - 1) ≤ (M : ℝ) ^ a :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hboundary : (if M = N then (N : ℝ) ^ a else 0) ≤ (M : ℝ) ^ a := by
    split_ifs with h
    · subst M
      exact le_rfl
    · simpa using (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ)) a)
  have h := norm_truncatedPowerCoeff_le N M a hMpos
  linarith

lemma norm_truncatedPowerCoeff_le_two_mul_rpow_one_sub (N M : ℕ) (δ : ℝ)
    (hM : 1 ≤ M) :
    ‖truncatedPowerCoeff N M (1 - δ)‖ ≤ 2 * (M : ℝ) ^ (1 - δ) := by
  exact norm_truncatedPowerCoeff_le_two_mul_rpow N M (1 - δ) hM

lemma truncatedPowerCoeff_mellin_dictionary (N : ℕ) (a : ℝ) (s : ℂ)
    (hs : a < s.re) :
    ∫ t in ((N : ℝ)⁻¹)..1, ((t : ℝ) : ℂ) ^ (s - 1 - (a : ℂ)) =
      (1 - (N : ℂ) ^ ((a : ℂ) - s)) / (s - (a : ℂ)) :=
  mellin_dictionary_power_interval N a s hs

end
