import Goldbach.Chapter19b_V31Major

/-!
# Chapter 19c: the `(3,1)` difference term -- pole layer and smooth layer

Paper §18.4b / Theorem 19.6 bookkeeping for the difference `D_{3,1} - tilde D_{3,1}`:
the diagonal D31 coefficient splits as `convDiag = epsilonMPole + smoothDiffCoeff + zeroResidueCoeff`,
where `epsilonMPole` is the pole-layer formula (paper L2450) and `smoothDiffCoeff` is the remaining
strict-remainder ("dictionary") layer.  This file records the resulting decomposition

  `V^(3,1) - R1 = sum_k kappa(k) * epsilonMPole_{N+k} + sum_k kappa(k) * smoothDiffCoeff_{N+k}`

and the reduction of the Type-II interface axiom to the two κ-weighted layers.
-/

open Complex MeasureTheory Filter Set
open scoped Real Topology BigOperators
open Goldbach

noncomputable section

namespace Goldbach

/-- Coefficient-side zero residue: `Z(M) = Σ_ρ (m_ρ/(Lρ))·M^ρ` (the `s = ρ` residue of the model
`tildeD31`, evaluated as a coefficient, matching `R1`'s termwise form). -/
noncomputable def zeroResidueCoeff (N : ℕ) (M : ℕ) : ℂ :=
  ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ

/-- The smooth-layer coefficient of the difference `D31 − tildeD31`: by definition
`convDiag = ε^{pole} + ε^{smooth} + Z`. -/
noncomputable def smoothDiffCoeff (N M : ℕ) : ℂ :=
  convDiag N M - zeroResidueCoeff N M - epsilonMPole N M

/-- `zeroResidueCoeff` at the index `N + j` in the `(N + j)^ρ` form. -/
lemma zeroResidueCoeff_toNat (N : ℕ) (j : ℤ) (h : (0 : ℤ) ≤ (N : ℤ) + j) :
    zeroResidueCoeff N ((N : ℤ) + j).toNat
      = ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * ((N : ℂ) + (j : ℂ)) ^ ρ := by
  unfold zeroResidueCoeff
  have hcast : ((((N : ℤ) + j).toNat : ℕ) : ℂ) = (N : ℂ) + (j : ℂ) := by
    have h3 : ((((N : ℤ) + j).toNat : ℕ) : ℤ) = (N : ℤ) + j := Int.toNat_of_nonneg h
    have h4 : ((((N : ℤ) + j).toNat : ℕ) : ℂ) = ((((N : ℤ) + j).toNat : ℕ) : ℤ) := by push_cast; ring
    rw [h4, h3]; push_cast; ring
  rw [hcast]

/-- **Decomposition of `V31 - R1` into pole layer and smooth layer** (paper (18.4b) bookkeeping):
`V31 - R1 = Σ_k κ(k)·ε^{pole}_{N+k} + Σ_k κ(k)·ε^{smooth}_{N+k}`. -/
theorem V31_sub_R1_eq_pole_add_smooth (N : ℕ) (hN : 2 ≤ N) :
    V31 N - R1 N
      = (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat))
        + (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)) := by
  rw [V31_sub_R1_eq_sum_convDiag N hN, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Icc] at hj
  have hnonneg : (0 : ℤ) ≤ (N : ℤ) + j := by omega
  have hZ := zeroResidueCoeff_toNat N j hnonneg
  have hdecomp : convDiag N (((N : ℤ) + j).toNat)
      - (∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * ((N : ℂ) + (j : ℂ)) ^ ρ)
      = epsilonMPole N (((N : ℤ) + j).toNat) + smoothDiffCoeff N (((N : ℤ) + j).toNat) := by
    rw [← hZ]
    unfold smoothDiffCoeff
    ring
  rw [hdecomp]
  ring

/-- **Reduction of the Type-II (`(3,1)`) axiom to pole layer + smooth layer.**  If both κ-weighted
difference sums are `o(N/L)`, then `V^{3,1} - R₁ = o(N/L)`, i.e. the interface axiom
`Vmin_31_perron_axiom` holds.  The pole-layer sum is computable in terms of `Φ(2)`, `Φ(1)`,
`Φ'(2)`, `Φ'(1)` and the zero sums; the smooth-layer sum is the strict-remainder dictionary
(Prop. 18.4b). -/
theorem Vmin_31_of_pole_and_smooth
    (hpole : Tendsto (fun N : ℕ =>
        ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (hsmooth : Tendsto (fun N : ℕ =>
        ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖V31 N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hsum : Tendsto (fun N : ℕ =>
      ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N)
        + ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    simpa using hpole.add hsmooth
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hden : (0 : ℝ) < (N : ℝ) / logN N := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      positivity
    exact div_nonneg (norm_nonneg _) hden.le
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hden : (0 : ℝ) < (N : ℝ) / logN N := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      positivity
    rw [V31_sub_R1_eq_pole_add_smooth N (by omega)]
    have h1 : ‖(∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat))
        + (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat))‖
        ≤ ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖
          + ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ :=
      norm_add_le _ _
    calc ‖(∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat))
        + (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat))‖
          / ((N : ℝ) / logN N)
        ≤ (‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
              (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖
            + ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
              (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖)
            / ((N : ℝ) / logN N) := by
          apply div_le_div_of_nonneg_right h1 hden.le
      _ = ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
              (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N)
            + ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
              (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖
              / ((N : ℝ) / logN N) := by ring

end Goldbach
