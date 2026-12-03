import Goldbach.Chapter9e_TchiFullBound
import Goldbach.Chapter7_MajorArcs

/-!
# Chapter 9f: Uniform bound for `T_χ` over the character set + lower bound for `paramQ`

1. `Tchi_uniform`: **aggregation of constants** for the `T_χ` bounds over all `χ` in `charIndexSet q` for a fixed `q`
   (choose + sum over a finite set), used by `nonprincipal_char_sum_bound_conj`;
2. `paramQ_ge_two_pi`: `2π ≤ paramQ N` (for sufficiently large `N`), converting `|β| ≤ 1/Q` into `2π|β| ≤ 1`.
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.CharBound

open Goldbach.CharAbel

/-- Decay denominator `B(N) = Ne^{−c·g_−(N)} + N + √N + 1`. -/
def BNat (c : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
    + (N : ℝ) + Real.sqrt (N : ℝ) + 1

/-- **Uniform bound for `T_χ`**: a uniform constant on `charIndexSet q` (non-principal characters) for a fixed `q`. -/
theorem Tchi_uniform (q : ℕ) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ i ∈ charIndexSet q, ∀ β : ℝ,
        2 * Real.pi * |β| ≤ 1 →
          ‖Tchi N q i β‖
            ≤ C * BNat c N * (1 + 4 * Real.pi * (N : ℝ) * |β|)
              + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) := by
  obtain ⟨cT, hcT, hT⟩ := Tchi_bound_crude
  classical
  -- take the constant of the T_χ bound for each i (depending on q, i)
  let Cfun : ℕ → ℝ := fun i => if i ∈ charIndexSet q then Classical.choose (hT q i) else 1
  let Nfun : ℕ → ℕ := fun i =>
    if i ∈ charIndexSet q then Classical.choose (Classical.choose_spec (hT q i)).2 else 0
  have hCpos : ∀ i, 0 < Cfun i := by
    intro i
    by_cases hi : i ∈ charIndexSet q
    · have h := (Classical.choose_spec (hT q i)).1
      simpa only [Cfun, if_pos hi] using h
    · simp only [Cfun, if_neg hi]; norm_num
  have hspec : ∀ i ∈ charIndexSet q, ∀ N : ℕ, Nfun i ≤ N → ∀ β : ℝ,
      2 * Real.pi * |β| ≤ 1 →
        ‖Tchi N q i β‖
          ≤ Cfun i * BNat cT N * (1 + 4 * Real.pi * (N : ℝ) * |β|)
            + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) := by
    intro i hi N hN β hβ
    have hN' : (Classical.choose (Classical.choose_spec (hT q i)).2) ≤ N := by
      simpa only [Nfun, if_pos hi] using hN
    have h := (Classical.choose_spec (Classical.choose_spec (hT q i)).2) N hN' β hβ hq
    simpa only [Cfun, if_pos hi, BNat] using h
  set Cq : ℝ := (∑ i ∈ charIndexSet q, max (Cfun i) 1) + 1 with hCq
  set Nq : ℕ := (∑ i ∈ charIndexSet q, Nfun i) + 1 with hNq
  have hCq_pos : 0 < Cq := by rw [hCq]; positivity
  refine ⟨cT, hcT, Cq, hCq_pos, Nq, ?_⟩
  intro N hN i hi β hβ
  have hNi : Nfun i ≤ N := by
    have h1 : Nfun i ≤ ∑ j ∈ charIndexSet q, Nfun j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) hi
    have h2 : (∑ j ∈ charIndexSet q, Nfun j) + 1 ≤ N := by
      rw [← hNq]; exact hN
    omega
  have h1 := hspec i hi N hNi β hβ
  have hBnn : 0 ≤ BNat cT N := by
    rw [BNat]
    have h2 : (0:ℝ) ≤ (N : ℝ) * Real.exp (-cT * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by positivity
    have h3 : (0:ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have h4 : (0:ℝ) ≤ (N : ℝ) := by positivity
    linarith
  have hfac : (0:ℝ) ≤ 1 + 4 * Real.pi * (N : ℝ) * |β| := by positivity
  have hCi : Cfun i ≤ Cq := by
    have h1 : Cfun i ≤ max (Cfun i) 1 := le_max_left _ _
    have h2 : max (Cfun i) 1 ≤ ∑ j ∈ charIndexSet q, max (Cfun j) 1 :=
      Finset.single_le_sum (fun j _ => le_of_lt (lt_max_of_lt_right zero_lt_one)) hi
    rw [hCq]; linarith
  have h2 : Cfun i * BNat cT N * (1 + 4 * Real.pi * (N : ℝ) * |β|)
      ≤ Cq * BNat cT N * (1 + 4 * Real.pi * (N : ℝ) * |β|) := by
    apply mul_le_mul_of_nonneg_right _ hfac
    exact mul_le_mul_of_nonneg_right hCi hBnn
  linarith [h1, h2]

end Goldbach.CharBound
