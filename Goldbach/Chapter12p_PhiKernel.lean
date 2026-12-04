import Goldbach.Chapter14_Vaughan
import Goldbach.Chapter12o_KernelIntegrals

/-!
# Chapter 12p: `v`·`Phi_j` kernel integrals for Theorem 12.2

Towards paper Lemma 10.9 / Corollary 10.10 in the form
`∫_{−Δ}^{Δ} vΦ_j e(−Nβ) dβ = j!N(1+o(1))`,
following the route: expand `v` and `Φ_j` as interval integrals, apply Fubini
(`MeasureTheory.intervalIntegral_intervalIntegral_swap`), reduce the `β`-integral to the sinc kernel
`K_Δ` of `Goldbach/Chapter12o_KernelIntegrals.lean`, and use its normalisation/tail/concentration
estimates.

This file currently provides:
* `volume_uIoc_prod_lt_top`: finiteness of the rectangle `uIoc (−Δ) Δ × uIoc 0 N`
  (the integrability side condition for the two-dimensional Fubini swaps).
-/

open scoped BigOperators
open MeasureTheory intervalIntegral
open Complex

noncomputable section

lemma uIoc_subset_uIcc_abs (D : Real) :
    Set.uIoc (-D) D ⊆ Set.uIcc (-(|D|+1)) (|D|+1) := by
  have hle : -(|D|+1) ≤ |D|+1 := by linarith [abs_nonneg D]
  have h1 : -D ∈ Set.uIcc (-(|D|+1)) (|D|+1) := by
    rw [Set.uIcc_of_le hle]
    constructor
    · linarith [le_abs_self D]
    · linarith [neg_le_abs D]
  have h2 : D ∈ Set.uIcc (-(|D|+1)) (|D|+1) := by
    rw [Set.uIcc_of_le hle]
    constructor
    · linarith [neg_abs_le D]
    · linarith [le_abs_self D]
  exact subset_trans Set.uIoc_subset_uIcc (Set.uIcc_subset_uIcc h1 h2)

lemma uIoc_subset_uIcc_N (N : Real) (hN : 0 ≤ N) :
    Set.uIoc (0:Real) N ⊆ Set.uIcc (-1) (N+1) := by
  have hle : (-1:Real) ≤ N+1 := by linarith
  have h1 : (0:Real) ∈ Set.uIcc (-1) (N+1) := by
    rw [Set.uIcc_of_le hle]; constructor <;> linarith
  have h2 : N ∈ Set.uIcc (-1) (N+1) := by
    rw [Set.uIcc_of_le hle]; constructor <;> linarith
  exact subset_trans Set.uIoc_subset_uIcc (Set.uIcc_subset_uIcc h1 h2)

lemma test_prod_finite (Delta N : Real) (hN : 0 ≤ N) :
    volume (Set.uIoc (-Delta) Delta ×ˢ Set.uIoc (0:Real) N) < (⊤ : ENNReal) := by
  exact lt_of_le_of_lt (measure_mono (Set.prod_mono (uIoc_subset_uIcc_abs Delta) (uIoc_subset_uIcc_N N hN)))
    ((isCompact_uIcc.prod isCompact_uIcc).measure_lt_top)
/-- Finiteness of the rectangle `uIoc (−Δ) Δ × uIoc 0 N` (for `N ≥ 0`). -/
lemma volume_uIoc_prod_lt_top (Delta N : Real) (hN : 0 ≤ N) :
    volume (Set.uIoc (-Delta) Delta ×ˢ Set.uIoc (0:Real) N) < (⊤ : ENNReal) :=
  lt_of_le_of_lt
    (measure_mono (Set.prod_mono (uIoc_subset_uIcc_abs Delta) (uIoc_subset_uIcc_N N hN)))
    ((isCompact_uIcc.prod isCompact_uIcc).measure_lt_top)
