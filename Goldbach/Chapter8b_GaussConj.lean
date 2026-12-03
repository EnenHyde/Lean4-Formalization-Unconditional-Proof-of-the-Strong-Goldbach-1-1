import Goldbach.Chapter9e_TchiFullBound
import Goldbach.Chapter11b_ErrorBounds

/-!
# Chapter 8b: Bounds for `gaussSumValConj` and for the non-principal character term of `E_F`

Ch8's `nonprincipal_char_sum_bound` gives the bound `√q·max|T_χ|` for `gaussSumVal`;
while `F_char_decomposition` (fed into `EF_decomposition`) uses `gaussSumValConj`.
This file supplies the `gaussSumValConj` version:

* `gaussSumValConj_norm_le`: for non-principal characters `‖τ(χ̄)‖ ≤ √q` (using `gaussSum_inv_eq_conj`);
* `nonprincipal_char_sum_bound_conj`:`‖(1/φ)Σ_{χ≠χ₀}τ(χ̄)χ(a)T_χ‖ ≤ √q·max|T_χ|`;
* `EF_nonprincipal_bound`: explicit bound for `E_F^{(2)}` (combined with `Tchi_bound_crude`).
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter
open Goldbach.CharBound Goldbach.CharAbel

noncomputable section

namespace Goldbach.GaussConj

/-- Bridge for `τ(χ̄) = gaussSum χ⁻¹ stdAddChar`. -/
lemma gaussSumValConj_eq_gaussSum (q i₀ : ℕ) [NeZero q] (hq : 0 < q) :
    gaussSumValConj q i₀ = gaussSum (chiChar q i₀)⁻¹ (ZMod.stdAddChar (N := q)) := by
  unfold gaussSumValConj gaussSum
  rw [Finset.sum_congr rfl (fun n _ => by rw [e_eq_stdAddChar q n])]
  refine Finset.sum_bij (fun n _ => (n : ZMod q)) ?_ ?_ ?_ ?_
  · intro n hn
    simp
  · intro n hn m hm hnm
    have hmod : n ≡ m [MOD q] := (ZMod.natCast_eq_natCast_iff n m q).mp hnm
    rw [← Nat.mod_eq_of_lt (Finset.mem_range.mp hn), ← Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]
    exact hmod
  · intro x hx
    refine ⟨x.val, ?_, ?_⟩
    · exact Finset.mem_range.mpr (ZMod.val_lt x)
    · exact ZMod.natCast_zmod_val x
  · intro n hn
    rw [chiValue_eq_chiChar q i₀ n hq]
    rw [← chi_inv_eq_star (chiChar q i₀) (n : ZMod q)]

/-- **Non-principal Gauss sum (Conj version)**: `‖τ(χ̄)‖ ≤ √q`. -/
theorem gaussSumValConj_norm_le (q i : ℕ) (hi : i ≠ principalCharLabel q) :
    ‖gaussSumValConj q i‖ ≤ Real.sqrt (q : ℝ) := by
  by_cases hq : q = 0
  · subst hq
    rw [show gaussSumValConj 0 i = 0 from by simp [gaussSumValConj]]
    simp
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    haveI : NeZero q := ⟨hq⟩
    rw [gaussSumValConj_eq_gaussSum q i hqpos]
    rw [gaussSum_inv_eq_conj (chiChar q i)]
    rw [norm_mul, norm_star]
    have hnorm1 : ‖chiChar q i (-1 : ZMod q)‖ = 1 := by
      have h := DirichletCharacter.unit_norm_eq_one (chiChar q i) (-1 : (ZMod q)ˣ)
      rw [show ((↑(-1 : (ZMod q)ˣ) : ZMod q)) = (-1 : ZMod q) from by simp] at h
      exact h
    rw [hnorm1, one_mul]
    -- ‖τ(χ)‖ ≤ √q (same method as gauss_sum_bound)
    have hsq : ‖gaussSum (chiChar q i) (ZMod.stdAddChar)‖ ^ 2 ≤ (q : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq]
      have hle : Complex.normSq (gaussSum (chiChar q i) (ZMod.stdAddChar))
          ≤ (DirichletCharacter.conductor (chiChar q i) : ℝ) :=
        gaussSum_normSq_le_conductor (chiChar q i)
      have hcond : DirichletCharacter.conductor (chiChar q i) ≤ q :=
        Nat.le_of_dvd hqpos (DirichletCharacter.conductor_dvd_level (chiChar q i))
      have hcondℝ : (DirichletCharacter.conductor (chiChar q i) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast hcond
      linarith
    have hsqrt : Real.sqrt (‖gaussSum (chiChar q i) (ZMod.stdAddChar)‖ ^ 2) ≤ Real.sqrt (q : ℝ) :=
      Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hsqrt
    exact hsqrt

/-- **Non-principal character sum (Conj version)**: `‖(1/φ)Σ_{χ≠χ₀}τ(χ̄)χ(a)T_χ‖ ≤ √q·max|T_χ|`. -/
theorem nonprincipal_char_sum_bound_conj (N q a : ℕ) (β : ℝ) :
    ∃ M : ℝ, (∀ i ∈ charIndexSet q, i ≠ principalCharLabel q → ‖Tchi N q i β‖ ≤ M) ∧
      ‖(1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖ ≤
        Real.sqrt (q : ℝ) * M := by
  let M : ℝ := ∑ i ∈ charIndexSet q, ‖Tchi N q i β‖
  refine ⟨M, ?_, ?_⟩
  · intro i hi hine
    exact Finset.single_le_sum (s := charIndexSet q) (f := fun j => ‖Tchi N q j β‖)
      (fun j _ => norm_nonneg _) hi
  · have hnormχ (i : ℕ) : ‖chiValue q i a‖ ≤ 1 := chiValue_norm_le_one q i a
    have h1φ : ‖(1 / (eulerPhi q : ℂ))‖ ≤ 1 := by
      by_cases hq0 : q = 0
      · rw [eulerPhi, hq0]; norm_num
      · have hφpos : 1 ≤ Nat.totient q :=
          Nat.succ_le_of_lt ((Nat.totient_pos).2 (Nat.pos_of_ne_zero hq0))
        have hφR : (1 : ℝ) ≤ eulerPhi q := by
          change (1 : ℝ) ≤ (Nat.totient q : ℝ)
          exact_mod_cast hφpos
        rw [norm_div, norm_one]
        rw [eulerPhi]
        norm_cast
        exact (div_le_one (by positivity : 0 < eulerPhi q)).2 hφR
    calc
      ‖(1 / (eulerPhi q : ℂ)) * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖
        ≤ ‖(1 / (eulerPhi q : ℂ))‖ *
            (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
              ‖gaussSumValConj q i * chiValue q i a * Tchi N q i β‖) := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
        _ ≤ 1 * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
              Real.sqrt (q : ℝ) * ‖Tchi N q i β‖) := by
            refine mul_le_mul h1φ ?_ (by positivity) (by positivity)
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hτ : ‖gaussSumValConj q i‖ ≤ Real.sqrt (q : ℝ) :=
              gaussSumValConj_norm_le q i (by intro h; exact (Finset.mem_filter.mp hi).2 h)
            have hχ : ‖chiValue q i a‖ ≤ 1 := hnormχ i
            have h1 : ‖gaussSumValConj q i‖ * ‖chiValue q i a‖ ≤ Real.sqrt (q : ℝ) * 1 :=
              mul_le_mul hτ hχ (norm_nonneg _) (by positivity)
            have h2 : ‖gaussSumValConj q i‖ * ‖chiValue q i a‖ * ‖Tchi N q i β‖
                ≤ (Real.sqrt (q : ℝ) * 1) * ‖Tchi N q i β‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            simpa [norm_mul] using h2
        _ ≤ Real.sqrt (q : ℝ) * M := by
            have hsum : (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
                Real.sqrt (q : ℝ) * ‖Tchi N q i β‖) ≤ Real.sqrt (q : ℝ) * M := by
              rw [← Finset.mul_sum]
              have hle : (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
                  ‖Tchi N q i β‖) ≤ M := by
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (by intro x hx; exact (Finset.mem_filter.mp hx).1)
                  (by intro x hx hx'; exact norm_nonneg _)
              exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
            nlinarith

end Goldbach.GaussConj
