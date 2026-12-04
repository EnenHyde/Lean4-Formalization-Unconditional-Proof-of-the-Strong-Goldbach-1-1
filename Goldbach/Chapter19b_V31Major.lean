import Goldbach.PerronD31
import Goldbach.Chapter12n_VminMajor

/-!
# Chapter 19b: component-level major-arc analysis of `V^(3,1)`

This module develops the component-level inputs needed to replace the interface axiom
`Vmin_31_perron_axiom` by a theorem: majors arc decomposition of `∫ F3·E1·e(-Nα)` over
`majorArcs N`, the central-arc interval form, and (later) the main-term/remainder analysis
ported from `Chapter12n_VminMajor`.
-/

open Goldbach

/-- `F3` is 1-periodic. -/
lemma F3_periodic (N : ℕ) (α : ℝ) : F3 N (α + 1) = F3 N α := by
  unfold F3
  apply Finset.sum_congr rfl
  intro n hn
  rw [Goldbach.VminMajor.e_shift_nat]