/-
Chapter 14c: Prefix sums of `Λ₃` — counting lemmas for Lemma 14.10.

Backbone of the analytic core behind Prop. 18.1/18.2 and the difference-term dictionary
(Prop. 18.4b): the prefix sum of `Λ₃` is rewritten as a double sum
`Σ_{d>U} Σ_{e>V} μ(d)Λ(e)⌊X/(de)⌋`.  This file contains the elementary multiplicity counts; the
asymptotic evaluation (Lemma 14.10, `= −M₁(U)X log X + O(X)`) is built on top of them.
-/
import Goldbach.Chapter17_Ramanujan

open Finset
open scoped BigOperators

noncomputable section

namespace Goldbach

/-! ## Counting lemmas for the `Λ₃` prefix sum (Lemma 14.10 backbone)

These are the elementary multiplicity counts needed to rewrite the prefix sum of `Λ₃` as a double sum
`Σ_{d>U} Σ_{e>V} μ(d)Λ(e)⌊X/(de)⌋`; they are independent of any analytic input. -/

/-- Indicator form over `m ∈ {0, …, Y}`: `Σ_{m=0}^{Y} [e ∣ m]·c = (Y/e + 1)·c`. -/
lemma sum_ite_dvd_range_succ_cast (Y e : ℕ) (he : 0 < e) (c : ℝ) :
    (∑ m ∈ Finset.range (Y + 1), (if e ∣ m then c else 0)) = (((Y / e + 1 : ℕ)) : ℝ) * c := by
  rw [Finset.sum_range_succ']
  have h := Goldbach.EvenMoment.sum_ite_dvd_succ Y e he c
  rw [h, if_pos (Nat.dvd_zero e)]
  push_cast
  ring

/-- Indicator form over `m ∈ {1, …, Y}`: `Σ_{m=1}^{Y} [e ∣ m]·c = ⌊Y/e⌋·c`. -/
lemma sum_ite_dvd_range_one_cast (Y e : ℕ) (he : 0 < e) (c : ℝ) :
    (∑ m ∈ (Finset.range (Y + 1)).filter (fun m => 0 < m), (if e ∣ m then c else 0))
      = (((Y / e : ℕ)) : ℝ) * c := by
  have hsplit : (Finset.range (Y + 1)).filter (fun m => 0 < m)
      = (Finset.range (Y + 1)).erase 0 := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    omega
  rw [hsplit]
  have hsplit2 : (∑ a ∈ (Finset.range (Y + 1)).erase 0, (if e ∣ a then c else 0))
      = (∑ a ∈ Finset.range (Y + 1), (if e ∣ a then c else 0))
        - (if e ∣ 0 then c else 0) := by
    rw [Finset.sum_erase_eq_sub (by simp : (0:ℕ) ∈ Finset.range (Y + 1))]
  rw [hsplit2, sum_ite_dvd_range_succ_cast Y e he c, if_pos (Nat.dvd_zero e)]
  have hcast : ((Y / e + 1 : ℕ) : ℝ) = ((Y / e : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  rw [hcast]
  ring

/-- `⌊⌊Y/d⌋/e⌋ = ⌊Y/(de)⌋` in indicator-sum form. -/
lemma sum_ite_dvd_range_div_cast (Y d e : ℕ) (_hd : 0 < d) (he : 0 < e) (c : ℝ) :
    (∑ m ∈ (Finset.range (Y / d + 1)).filter (fun m => 0 < m), (if e ∣ m then c else 0))
      = (((Y / (d * e) : ℕ)) : ℝ) * c := by
  rw [sum_ite_dvd_range_one_cast (Y / d) e he c, Nat.div_div_eq_div_mul]

end Goldbach
