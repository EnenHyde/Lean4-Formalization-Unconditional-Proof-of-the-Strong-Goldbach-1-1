import Goldbach.Definitions
import Goldbach.Chapter7_MajorArcs

/-! ## Chapter 13a: Major-arc measure/integral utilities (shared by Ch13 and Ch16, avoiding the Ch16 → Ch13 cycle) -/

open scoped BigOperators
open Complex
open Classical

noncomputable section
/-! ## Measure-theory setup: `integral01`(intervalIntegral) ↔ `setIntegral` bridge -/

/-- `integral01 f = ∫ x in [0,1], f x` (interval integral → set integral). -/
lemma integral01_eq_setIntegral (f : ℝ → ℂ) :
    integral01 f = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  unfold integral01
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]

/-! ## Major-arc measurability (Ch17 already has `majorArcs_measurable`, localized placeholder here) -/

/-- `majorArcs N` is measurable (finite union of closed-interval preimages). -/
lemma measurableSet_majorArcs (N : ℕ) : MeasurableSet (majorArcs N) := by
  have hmajArc : ∀ q a : ℕ, MeasurableSet (majorArc N q a) := by
    intro q a
    unfold majorArc distToInteger
    measurability
  rw [show majorArcs N = Set.iUnion (fun p : ℕ × ℕ =>
      (if 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ arcCutoff N ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 then majorArc N p.1 p.2 else ∅)) from by
    ext x
    simp [majorArcs, majorArc, paramDelta, paramQ, arcScale, arcHalfWidth]
    aesop]
  exact MeasurableSet.iUnion (fun p : ℕ × ℕ => by
    by_cases h : 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ arcCutoff N ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1
    · rw [if_pos h]
      exact hmajArc p.1 p.2
    · rw [if_neg h]
      exact MeasurableSet.empty)

/-! ## Integral splitting: full circle = major arcs + minor arcs -/

/-- The complement in the full circle of the major arcs equals the minor arcs (set level). -/
lemma Icc_diff_minorArcs_eq_majorArcs (N : ℕ) :
    Set.Icc (0 : ℝ) 1 \ minorArcs N = majorArcs N := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hxIcc, hxnm⟩
    by_contra hxm
    exact hxnm (by rw [minorArcs]; exact ⟨hxIcc, hxm⟩)
  · intro hx
    refine ⟨⟨hx.1, hx.2.1⟩, ?_⟩
    intro h
    rw [minorArcs] at h
    exact h.2 hx

end
