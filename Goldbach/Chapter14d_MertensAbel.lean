/-
Chapter 14d: Mertens bound (from the classical axiom) for the `Λ₃` prefix-sum evaluation.

Lemma 14.10 (`Σ_{n≤X} Λ₃(n) = −M₁(U)X log X + O(X)`) is evaluated through discrete Abel summation of
Möbius weights (`moebius_sum_abel` in Chapter 15).  This file extracts from `pnt_effective` the
Mertens bound in the ℕ-indexed shape needed there.
-/
import Goldbach.Chapter15_TypeIEstimate

open Finset
open scoped BigOperators

noncomputable section

namespace Goldbach

/-! ## Mertens bound extracted from the classical axiom `pnt_effective`

Lemma 14.10 needs the Mertens-type bound `M(x) = O(x e^{−c√log x})` in the `ℕ`-indexed form used by
the discrete Abel summation `moebius_sum_abel`.  This file extracts it once from the classical input
`pnt_effective` and records the two immediate corollaries used later. -/

/-- Extraction of the effective Mertens bound from `pnt_effective`. -/
theorem exists_mertensM_bound :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : ℝ, x₀ ≤ x → |mertensM x| ≤ C * (x * Real.exp (-c * Real.sqrt (Real.log x))) := by
  obtain ⟨c, hc, _hψ, _hθ, hM⟩ := pnt_effective
  unfold BigO at hM
  obtain ⟨C, x₀, hC, hM⟩ := hM
  refine ⟨c, C, max x₀ 1, hc, hC, fun x hx => ?_⟩
  have hx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have h := hM x hx₀
  have hexp : |Real.exp (-c * Real.sqrt (Real.log x))| = Real.exp (-c * Real.sqrt (Real.log x)) :=
    abs_of_pos (Real.exp_pos _)
  have hxabs : |x| = x := abs_of_nonneg (by linarith)
  rw [show |x * Real.exp (-c * Real.sqrt (Real.log x))|
      = |x| * |Real.exp (-c * Real.sqrt (Real.log x))| from abs_mul _ _,
    hexp, hxabs] at h
  exact h

/-- The Mertens bound along natural numbers, in the form used by `moebius_sum_abel`. -/
theorem eventually_mertensM_abs_le :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, x₀ ≤ (n : ℝ) →
      |mertensM (n : ℝ)| ≤ C * ((n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) := by
  obtain ⟨c, C, x₀, hc, hC, hM⟩ := exists_mertensM_bound
  exact ⟨c, C, x₀, hc, hC, fun n => hM (n : ℝ)⟩

/-- Normalized form: `|M(n)|/n ≤ C e^{−c√log n}` for `n ≥ x₀`. -/
theorem eventually_mertensM_div_abs_le :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → x₀ ≤ (n : ℝ) →
      |mertensM (n : ℝ)| / (n : ℝ)
        ≤ C * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by
  obtain ⟨c, C, x₀, hc, hC, hM⟩ := exists_mertensM_bound
  refine ⟨c, C, max x₀ 1, hc, hC, fun n hn1 hx => ?_⟩
  have hxn : x₀ ≤ (n : ℝ) := le_trans (le_max_left _ _) hx
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h := hM (n : ℝ) hxn
  rw [div_le_iff₀ hnpos]
  calc |mertensM (n : ℝ)| ≤ C * ((n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) := h
    _ = (C * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) * (n : ℝ) := by ring

end Goldbach
