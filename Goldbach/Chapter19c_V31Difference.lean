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


/-- Cast of the `toNat` index to `ℂ`. -/
lemma cast_toNat_add (N : ℕ) (j : ℤ) (h : (0 : ℤ) ≤ (N : ℤ) + j) :
    ((((N : ℤ) + j).toNat : ℕ) : ℂ) = (N : ℂ) + (j : ℂ) := by
  have h3 : ((((N : ℤ) + j).toNat : ℕ) : ℤ) = (N : ℤ) + j := Int.toNat_of_nonneg h
  have h4 : ((((N : ℤ) + j).toNat : ℕ) : ℂ) = ((((N : ℤ) + j).toNat : ℕ) : ℤ) := by push_cast; ring
  rw [h4, h3]; push_cast; ring

/-- **Expansion of the pole-layer κ-sum** (paper (18.4b) pole layer, original L2448–L2450). -/
theorem sum_kappa_epsilonMPole_eq (N : ℕ) :
    (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat))
      = -((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
        + ((M1U (paramP N) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2
        - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * residuePhiDeriv N 1
        + (g0 : ℂ) * residuePhi N 1
        + R1 N
        - (constC3 : ℂ) * ∑ ρ ∈ zetaZeros, (zetaZeroMult ρ : ℂ) * residuePhi N ρ := by
  let s : Finset ℤ := Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)
  let A : ℂ := (M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)
  let B : ℂ := (M1U (paramP N) : ℂ) / (logN N : ℂ)
  let C : ℂ := (constC3 : ℂ) * (M1U (paramP N) : ℂ)
  let f1 : ℤ → ℂ := fun j => -A * ((kappa N j : ℂ) * ((N : ℂ) + (j : ℂ)))
  let f2 : ℤ → ℂ := fun j => B * ((kappa N j : ℂ) * ((N : ℂ) + (j : ℂ)) * Complex.log ((N : ℂ) + (j : ℂ)))
  let f3 : ℤ → ℂ := fun j => -C * ((kappa N j : ℂ) * Complex.log ((N : ℂ) + (j : ℂ)))
  let f4 : ℤ → ℂ := fun j => (g0 : ℂ) * (kappa N j : ℂ)
  let f5 : ℤ → ℂ := fun j => (kappa N j : ℂ) * ∑ ρ ∈ zetaZeros,
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * ((N : ℂ) + (j : ℂ)) ^ ρ
  let f6 : ℤ → ℂ := fun j => -((kappa N j : ℂ) * ∑ ρ ∈ zetaZeros,
      (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1))
  have hcast : ∀ j ∈ s, ((((N : ℤ) + j).toNat : ℕ) : ℂ) = (N : ℂ) + (j : ℂ) := by
    intro j hj
    rw [show s = Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) from rfl] at hj
    rw [Finset.mem_Icc] at hj
    exact cast_toNat_add N j (by omega)
  have hpt : ∀ j ∈ s, (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)
      = f1 j + f2 j + f3 j + f4 j + f5 j + f6 j := by
    intro j hj
    have hc := hcast j hj
    simp only [f1, f2, f3, f4, f5, f6, A, B, C]
    unfold epsilonMPole
    rw [hc]
    ring
  have p1 : (∑ j ∈ s, f1 j) = -A * residuePhi N 2 := by
    simp only [f1]
    rw [residuePhi_two_eq_kappa_sum, ← Finset.mul_sum]
  have p2 : (∑ j ∈ s, f2 j) = B * residuePhiDeriv N 2 := by
    simp only [f2]
    rw [← Finset.mul_sum]
    congr 1
    unfold residuePhiDeriv
    rw [show (2 : ℂ) - 1 = 1 by ring]
    simp only [Complex.cpow_one]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have p3 : (∑ j ∈ s, f3 j) = -C * residuePhiDeriv N 1 := by
    simp only [f3]
    rw [show s = Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) from rfl]
    unfold residuePhiDeriv
    rw [show (1 : ℂ) - 1 = 0 by ring]
    simp only [Complex.cpow_zero, mul_one]
    rw [← Finset.mul_sum]
  have p4 : (∑ j ∈ s, f4 j) = (g0 : ℂ) * residuePhi N 1 := by
    simp only [f4]
    rw [residuePhi_one_eq_kappa_sum, ← Finset.mul_sum]
  have p5 : (∑ j ∈ s, f5 j) = R1 N := by
    simp only [f5]
    rw [R1_eq_kappa_swapped]
  have p6' : (∑ j ∈ s, (kappa N j : ℂ) * ∑ ρ ∈ zetaZeros,
        (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1))
      = (constC3 : ℂ) * ∑ ρ ∈ zetaZeros, (zetaZeroMult ρ : ℂ) * residuePhi N ρ := by
    rw [show (∑ j ∈ s, (kappa N j : ℂ) * ∑ ρ ∈ zetaZeros,
          (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1))
        = ∑ ρ ∈ zetaZeros, ∑ j ∈ s, (kappa N j : ℂ)
            * ((constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1)) from by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have inner : (∑ j ∈ s, (kappa N j : ℂ)
          * ((constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1)))
        = (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * residuePhi N ρ := by
      rw [show s = Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) from rfl]
      have hcongr : (∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N j : ℂ)
            * ((constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1)))
          = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
              ((constC3 : ℂ) * (zetaZeroMult ρ : ℂ))
                * ((kappa N j : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1)) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      rw [hcongr, ← Finset.mul_sum]
      rw [show residuePhi N ρ
          = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
              (kappa N j : ℂ) * ((N : ℂ) + (j : ℂ)) ^ (ρ - 1) from rfl]
    rw [inner]
    ring
  have p6 : (∑ j ∈ s, f6 j) = -((constC3 : ℂ) * ∑ ρ ∈ zetaZeros,
      (zetaZeroMult ρ : ℂ) * residuePhi N ρ) := by
    simp only [f6]
    rw [Finset.sum_neg_distrib, p6']
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib]
  rw [p1, p2, p3, p4, p5, p6]
  simp only [A, B, C]
  ring

/-- `M1U(paramP N) → 0`. -/
lemma tendsto_M1U_paramP : Tendsto (fun N : ℕ => M1U (paramP N)) atTop (nhds 0) := by
  have hP : Tendsto (fun N : ℕ => paramP N) atTop atTop := arcCutoff_tendsto_atTop
  exact M1U_tendsto_zero_real.comp hP

/-- Eventually `|M1U(paramP N)| ≤ 1`. -/
lemma eventually_abs_M1U_paramP_le_one :
    ∀ᶠ N : ℕ in atTop, |M1U (paramP N)| ≤ 1 := by
  have h := (tendsto_M1U_paramP.norm).eventually
    (eventually_le_nhds (by norm_num : ‖(0:ℝ)‖ < 1))
  filter_upwards [h] with N hN
  simpa [Real.norm_eq_abs] using hN

/-- `log N → ∞`. -/
lemma tendsto_logN_atTop : Tendsto (fun N : ℕ => logN N) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℝ => Real.log x) atTop atTop := Real.tendsto_log_atTop
  have h3 : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop := h2.comp h1
  simpa [logN] using h3

/-- `log N / paramP N → 0`. -/
lemma tendsto_logN_div_paramP : Tendsto (fun N : ℕ => logN N / paramP N) atTop (nhds 0) := by
  have h2 : Tendsto (fun N : ℕ => (logN N) ^ 2 / paramP N) atTop (nhds 0) :=
    tendsto_logN_sq_div_paramP_zero
  have heq : ∀ᶠ N : ℕ in atTop, logN N / paramP N = ((logN N) ^ 2 / paramP N) / logN N := by
    filter_upwards [Filter.eventually_gt_atTop 1] with N hN
    have hLne : logN N ≠ 0 := by
      have h : 0 < logN N := by
        unfold logN
        exact Real.log_pos (by exact_mod_cast hN)
      exact ne_of_gt h
    field_simp
  have hdiv : Tendsto (fun N : ℕ => ((logN N) ^ 2 / paramP N) / logN N) atTop (nhds 0) := by
    have := h2.div_atTop tendsto_logN_atTop
    simpa using this
  exact hdiv.congr' (heq.mono (fun N h => h.symm))

/-- Eventually `log(2N) ≤ 4·log N`. -/
lemma eventually_log_two_mul_le (N : ℕ) (hN : 3 ≤ N) :
    Real.log (2 * (N:ℝ)) ≤ 4 * logN N := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1 : (1:ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hsplit : Real.log (2 * (N:ℝ)) = Real.log 2 + logN N := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hNpos)]
    rfl
  have h2 : Real.log 2 ≤ logN N := by
    unfold logN
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
  linarith

/-- Eventually `‖Φ'(1)‖ ≤ 1000·paramP·L³`. -/
lemma eventually_residuePhiDeriv_one_norm_le :
    ∀ᶠ N : ℕ in atTop, ‖residuePhiDeriv N 1‖ ≤ 1000 * paramP N * (logN N) ^ 3 := by
  filter_upwards [Goldbach.EvenMoment.eventually_paramP_pow4_le', paramP_sq_le_eventually,
    Filter.eventually_gt_atTop 4] with N hP4 hP2 hN4
  have hN2 : 2 ≤ N := by omega
  have hP1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1 : (1:ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hlog2 := eventually_log_two_mul_le N (by omega)
  have hlogN1 : Real.log ((N+1:ℕ):ℝ) ≤ 4 * logN N := by
    have hle : Real.log ((N+1:ℕ):ℝ) ≤ Real.log (2 * (N:ℝ)) := by
      apply Real.log_le_log (by positivity)
      have : ((N+1:ℕ):ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (by omega : N+1 ≤ 2*N)
      linarith
    linarith
  have hsum := sum_abs_kappa_Icc_le N hP2
  have hsq : (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2 ≤ 25 * (logN N) ^ 2 := by
    have hlogN1nn : (0:ℝ) ≤ Real.log ((N+1:ℕ):ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N+1))
    have h1' : (1 + Real.log ((N+1:ℕ):ℝ)) ≤ 5 * logN N := by linarith
    have h2' : (0:ℝ) ≤ 1 + Real.log ((N+1:ℕ):ℝ) := by linarith
    nlinarith [h1', h2', hL1]
  have h1 := residuePhiDeriv_one_norm_le N hN2
  have hsum' : (∑ k ∈ Finset.Icc (2 - (N:ℤ)) (N:ℤ), |kappa N k|)
      ≤ 100 * paramP N * (logN N) ^ 2 := by
    set x : ℝ := paramP N * (2 / Real.pi) * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2 with hx
    have hsum_le : (∑ k ∈ Finset.Icc (2 - (N:ℤ)) (N:ℤ), |kappa N k|) ≤ 1 + x := by
      refine hsum.trans (le_of_eq ?_)
      rw [hx]
    have hx_le : x ≤ 25 * (paramP N * (logN N) ^ 2) := by
      rw [hx]
      have h2pi : (2 / Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Real.pi_gt_three]
      have hP_coef : paramP N * (2 / Real.pi) ≤ paramP N :=
        mul_le_of_le_one_right hPpos.le h2pi
      have hstep : paramP N * (2 / Real.pi) * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2
          ≤ paramP N * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hP_coef (by positivity)
      refine hstep.trans ?_
      calc paramP N * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2
          ≤ paramP N * (25 * (logN N) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hPpos.le
        _ = 25 * (paramP N * (logN N) ^ 2) := by ring
    have hone : (1:ℝ) ≤ paramP N * (logN N) ^ 2 := by
      have hsq1 : (1:ℝ) ≤ (logN N) ^ 2 := by nlinarith [hL1]
      nlinarith [hP1, hsq1, hPpos]
    have hq0 : (0:ℝ) ≤ paramP N * (logN N) ^ 2 := by positivity
    linarith [hsum_le, hx_le, hone, hq0]
  calc ‖residuePhiDeriv N 1‖
      ≤ Real.log (2 * (N:ℝ)) * ∑ k ∈ Finset.Icc (2 - (N:ℤ)) (N:ℤ), |kappa N k| := h1
    _ ≤ (4 * logN N) * (100 * paramP N * (logN N) ^ 2) := by
        apply mul_le_mul hlog2 hsum' (by positivity) (by positivity)
    _ = 400 * paramP N * (logN N) ^ 3 := by ring
    _ ≤ 1000 * paramP N * (logN N) ^ 3 := by
        have h2 : (0:ℝ) ≤ paramP N * (logN N) ^ 3 := by positivity
        nlinarith

/-- Eventually `paramP N ≤ N`. -/
lemma eventually_paramP_le_N : ∀ᶠ N : ℕ in atTop, paramP N ≤ (N : ℝ) := by
  have h := tendsto_paramP_log4_div_N.eventually
    (isOpen_Iio.mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [h, Filter.eventually_gt_atTop 2] with N hN hN2
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hL1 : (1:ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hle := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hL4 : (1:ℝ) ≤ (logN N) ^ 4 := one_le_pow₀ hL1
  have hPL : paramP N * (logN N) ^ 4 < (N : ℝ) := by
    rw [div_lt_one hNpos] at hN
    exact hN
  have hle : paramP N * 1 ≤ paramP N * (logN N) ^ 4 :=
    mul_le_mul_of_nonneg_left hL4 hPpos.le
  linarith

/-- Eventually `log(2N) ≤ 4·log N` (`N ≥ 2`). -/
lemma log_two_mul_le (N : ℕ) (hN : 3 ≤ N) : Real.log (2 * (N:ℝ)) ≤ 4 * logN N := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1 : (1:ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hsplit : Real.log (2 * (N:ℝ)) = Real.log 2 + logN N := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hNpos)]
    rfl
  have h2 : Real.log 2 ≤ logN N := by
    unfold logN
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
  linarith

/-- Eventually `‖Φ'(2)‖ ≤ 1000·N·L²/P`. -/
lemma eventually_residuePhiDeriv_two_norm_le :
    ∀ᶠ N : ℕ in atTop,
      ‖residuePhiDeriv N 2‖ ≤ 1000 * (N : ℝ) * (logN N) ^ 2 / paramP N := by
  filter_upwards [Goldbach.EvenMoment.eventually_paramP_pow4_le', paramP_sq_le_eventually,
    Filter.eventually_gt_atTop 4, eventually_paramP_le_N] with N hP4 hP2 hN4 hPle
  have hN2 : 2 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1 : (1:ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
    have hle := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hmain := residuePhiDeriv_two_norm_le N hP4 hN4
  have hlogN1 : Real.log ((N+1:ℕ):ℝ) ≤ 4 * logN N := by
    have hle : Real.log ((N+1:ℕ):ℝ) ≤ Real.log (2 * (N:ℝ)) := by
      apply Real.log_le_log (by positivity)
      have : ((N+1:ℕ):ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (by omega : N+1 ≤ 2*N)
      linarith
    linarith [log_two_mul_le N (by omega)]
  have hlogN1nn : (0:ℝ) ≤ Real.log ((N+1:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N+1))
  have hR : (0:ℝ) < (N:ℝ) * (logN N) ^ 2 / paramP N := by
    have : (0:ℝ) < (logN N) ^ 2 := by positivity
    positivity
  have ht1 : 3 / (N:ℝ) ≤ (N:ℝ) * (logN N) ^ 2 / paramP N := by
    rw [div_le_div_iff₀ hNpos hPpos]
    have hN3R : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hNL : (3:ℝ) ≤ (N:ℝ) * (logN N) ^ 2 := by nlinarith [hL1, hN3R]
    nlinarith [hPle, hNL, hNpos, hPpos]
  have ht2 : 10 * (N:ℝ) * logN N / paramP N
      ≤ 10 * ((N:ℝ) * (logN N) ^ 2 / paramP N) := by
    have hL2 : logN N ≤ (logN N) ^ 2 := by nlinarith [hL1]
    have hPp : (0:ℝ) ≤ paramP N := le_of_lt hPpos
    have hNN : (0:ℝ) ≤ (N:ℝ) := le_of_lt hNpos
    calc 10 * (N:ℝ) * logN N / paramP N
        = 10 * ((N:ℝ) * logN N) / paramP N := by ring
      _ ≤ 10 * ((N:ℝ) * (logN N) ^ 2) / paramP N := by
          apply div_le_div_of_nonneg_right _ hPp
          nlinarith [hL2, hNN]
      _ = 10 * ((N:ℝ) * (logN N) ^ 2 / paramP N) := by ring
  have ht3 : (5 / 2) * logN N * (2 * paramQ N * (1 + Real.log ((N+1:ℕ):ℝ))
        + 4 * (N:ℝ) / paramP N)
      ≤ 35 * ((N:ℝ) * (logN N) ^ 2 / paramP N) := by
    have hQ : paramQ N = (N:ℝ) / paramP N := rfl
    rw [hQ]
    have h1log : 1 + Real.log ((N+1:ℕ):ℝ) ≤ 5 * logN N := by linarith
    have hkey : (5 / 2) * logN N * (2 * ((N:ℝ) / paramP N) * (1 + Real.log ((N+1:ℕ):ℝ))
          + 4 * (N:ℝ) / paramP N)
        = 5 * logN N * ((N:ℝ) / paramP N) * (1 + Real.log ((N+1:ℕ):ℝ))
          + 10 * ((N:ℝ) / paramP N) * logN N := by ring
    rw [hkey]
    have hb1 : 5 * logN N * ((N:ℝ) / paramP N) * (1 + Real.log ((N+1:ℕ):ℝ))
        ≤ 5 * logN N * ((N:ℝ) / paramP N) * (5 * logN N) := by
      apply mul_le_mul_of_nonneg_left h1log
      positivity
    have hb1' : 5 * logN N * ((N:ℝ) / paramP N) * (5 * logN N)
        = 25 * ((N:ℝ) * (logN N) ^ 2 / paramP N) := by
      field_simp
      ring
    have hb2 : 10 * ((N:ℝ) / paramP N) * logN N
        ≤ 10 * ((N:ℝ) / paramP N) * (logN N) ^ 2 := by
      have hL2 : logN N ≤ (logN N) ^ 2 := by nlinarith [hL1]
      have hNN : (0:ℝ) ≤ (N:ℝ) / paramP N := by positivity
      nlinarith [hL2, hNN]
    have hb2' : 10 * ((N:ℝ) / paramP N) * (logN N) ^ 2
        = 10 * ((N:ℝ) * (logN N) ^ 2 / paramP N) := by
      field_simp
    linarith [hb1, hb2, hb1', hb2']
  calc ‖residuePhiDeriv N 2‖
      ≤ 3 / (N:ℝ) + 10 * (N:ℝ) * logN N / paramP N
          + 5 * logN N / 2 * (2 * paramQ N * (1 + Real.log ((N+1:ℕ):ℝ))
              + 4 * (N:ℝ) / paramP N) := hmain
    _ ≤ (N:ℝ) * (logN N) ^ 2 / paramP N + 10 * ((N:ℝ) * (logN N) ^ 2 / paramP N)
          + 35 * ((N:ℝ) * (logN N) ^ 2 / paramP N) := by linarith
    _ = 46 * ((N:ℝ) * (logN N) ^ 2 / paramP N) := by ring
    _ ≤ 1000 * (N : ℝ) * (logN N) ^ 2 / paramP N := by
        have hnn : (0:ℝ) ≤ (N:ℝ) * (logN N) ^ 2 / paramP N := le_of_lt hR
        have he : 1000 * (N:ℝ) * (logN N) ^ 2 / paramP N
            = 1000 * ((N:ℝ) * (logN N) ^ 2 / paramP N) := by ring
        rw [he]
        nlinarith

/-- Total mass of the zero coefficients: `Σ_ρ ‖m_ρ‖` (a constant). -/
noncomputable def zeroCoeffMass1 : ℝ :=
  ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖

lemma zeroCoeffMass1_nonneg : (0:ℝ) ≤ zeroCoeffMass1 :=
  Finset.sum_nonneg (fun ρ _ => norm_nonneg _)

/-- `log N / N → 0`. -/
lemma tendsto_logN_div_N : Tendsto (fun N : ℕ => logN N / (N : ℝ)) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ log_plus_one_div_N_tendsto_zero
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hL : (0:ℝ) ≤ logN N := by
      unfold logN
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hL : (0:ℝ) ≤ logN N := by
      unfold logN
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    apply div_le_div_of_nonneg_right _ hNpos.le
    unfold logN
    linarith

/-- Eventually `‖Φ(ρ)‖ ≤ 100·P·L²` for every zero `ρ`. -/
lemma eventually_zero_phi_norm_le :
    ∀ᶠ N : ℕ in atTop, ∀ ρ ∈ zetaZeros,
      ‖residuePhi N ρ‖ ≤ 100 * paramP N * (logN N) ^ 2 := by
  filter_upwards [paramP_sq_le_eventually, Filter.eventually_gt_atTop 4] with N hP2 hN4
  intro ρ hρ
  have hN2 : 2 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hL1 : (1:ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
    have hle := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hstrip := zeta_zeros_critical_strip ρ hρ
  have hnorm := residuePhi_norm_le_of_lt_one N ρ hstrip.2 hN2
  have hpow : (2:ℝ) ^ (ρ.re - 1) ≤ 1 := by
    have h := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2) (by linarith : ρ.re - 1 ≤ 0)
    simpa using h
  have hlogN1nn : (0:ℝ) ≤ Real.log ((N+1:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N+1))
  have hlogN1 : Real.log ((N+1:ℕ):ℝ) ≤ 4 * logN N := by
    have hle : Real.log ((N+1:ℕ):ℝ) ≤ Real.log (2 * (N:ℝ)) := by
      apply Real.log_le_log (by positivity)
      have : ((N+1:ℕ):ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (by omega : N+1 ≤ 2*N)
      linarith
    linarith [log_two_mul_le N hN3]
  have hsq : (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2 ≤ 25 * (logN N) ^ 2 := by
    have h1' : (1 + Real.log ((N+1:ℕ):ℝ)) ≤ 5 * logN N := by linarith
    have h2' : (0:ℝ) ≤ 1 + Real.log ((N+1:ℕ):ℝ) := by linarith
    nlinarith [h1', h2', hL1]
  have hsum := sum_abs_kappa_Icc_le N hP2
  have hsum' : (∑ k ∈ Finset.Icc (2 - (N:ℤ)) (N:ℤ), |kappa N k|)
      ≤ 100 * paramP N * (logN N) ^ 2 := by
    set x : ℝ := paramP N * (2 / Real.pi) * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2 with hx
    have hsum_le : (∑ k ∈ Finset.Icc (2 - (N:ℤ)) (N:ℤ), |kappa N k|) ≤ 1 + x := by
      refine hsum.trans (le_of_eq ?_)
      rw [hx]
    have hx_le : x ≤ 25 * (paramP N * (logN N) ^ 2) := by
      rw [hx]
      have h2pi : (2 / Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Real.pi_gt_three]
      have hP_coef : paramP N * (2 / Real.pi) ≤ paramP N :=
        mul_le_of_le_one_right hPpos.le h2pi
      have hstep : paramP N * (2 / Real.pi) * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2
          ≤ paramP N * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hP_coef (by positivity)
      refine hstep.trans ?_
      calc paramP N * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2
          ≤ paramP N * (25 * (logN N) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hPpos.le
        _ = 25 * (paramP N * (logN N) ^ 2) := by ring
    have hone : (1:ℝ) ≤ paramP N * (logN N) ^ 2 := by
      have hsq1 : (1:ℝ) ≤ (logN N) ^ 2 := by nlinarith [hL1]
      nlinarith [paramP_ge_one N, hsq1, hPpos]
    have hq0 : (0:ℝ) ≤ paramP N * (logN N) ^ 2 := by positivity
    linarith [hsum_le, hx_le, hone, hq0]
  calc ‖residuePhi N ρ‖
      ≤ (2:ℝ) ^ (ρ.re - 1) * ∑ k ∈ Finset.Icc (2 - (N:ℤ)) (N:ℤ), |kappa N k| := hnorm
    _ ≤ 1 * (100 * paramP N * (logN N) ^ 2) := by
        apply mul_le_mul hpow hsum' (by positivity) (by norm_num)
    _ = 100 * paramP N * (logN N) ^ 2 := by ring

noncomputable def poleLayerSum (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
    (kappa N j : ℂ) * epsilonMPole N (((N : ℤ) + j).toNat)

noncomputable def poleT1 (N : ℕ) : ℂ :=
  -((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
noncomputable def poleT2 (N : ℕ) : ℂ :=
  ((M1U (paramP N) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2
noncomputable def poleT3 (N : ℕ) : ℂ :=
  -((constC3 : ℂ) * (M1U (paramP N) : ℂ) * residuePhiDeriv N 1)
noncomputable def poleT4 (N : ℕ) : ℂ := (g0 : ℂ) * residuePhi N 1
noncomputable def poleT5 (N : ℕ) : ℂ := R1 N
noncomputable def poleT6 (N : ℕ) : ℂ :=
  -((constC3 : ℂ) * ∑ ρ ∈ zetaZeros, (zetaZeroMult ρ : ℂ) * residuePhi N ρ)

theorem poleLayerSum_eq_six (N : ℕ) :
    poleLayerSum N = poleT1 N + poleT2 N + poleT3 N + poleT4 N + poleT5 N + poleT6 N := by
  rw [poleLayerSum, sum_kappa_epsilonMPole_eq N]
  unfold poleT1 poleT2 poleT3 poleT4 poleT5 poleT6
  ring

noncomputable def poleE1 (N : ℕ) : ℝ :=
  9 * (|M1U (paramP N)| + |constC0| / logN N) * (logN N / paramP N)
noncomputable def poleE2 (N : ℕ) : ℝ :=
  1000 * |M1U (paramP N)| * (logN N) ^ 2 / paramP N
noncomputable def poleE3 (N : ℕ) : ℝ :=
  1000 * |constC3| * |M1U (paramP N)| * (paramP N * (logN N) ^ 4 / (N : ℝ))
noncomputable def poleE4 (N : ℕ) : ℝ :=
  |g0| * ‖residuePhi N 1‖ * (logN N / (N : ℝ))
noncomputable def poleE5 (N : ℕ) : ℝ :=
  ‖R1 N‖ / ((N : ℝ) / logN N)
noncomputable def poleE6 (N : ℕ) : ℝ :=
  100 * |constC3| * zeroCoeffMass1 * (paramP N * (logN N) ^ 3 / (N : ℝ))

noncomputable def poleMajorant (N : ℕ) : ℝ :=
  poleE1 N + poleE2 N + poleE3 N + poleE4 N + poleE5 N + poleE6 N

lemma eventually_denpos : ∀ᶠ N : ℕ in atTop, (0:ℝ) < (N:ℝ) / logN N := by
  filter_upwards [Filter.eventually_gt_atTop 3] with N hN
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by
    unfold logN
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  positivity

lemma eventually_Lpos : ∀ᶠ N : ℕ in atTop, 0 < logN N := by
  filter_upwards [Filter.eventually_gt_atTop 1] with N hN
  unfold logN
  exact Real.log_pos (by exact_mod_cast hN)

lemma eventually_Npos : ∀ᶠ N : ℕ in atTop, (0:ℝ) < (N:ℝ) := by
  filter_upwards [Filter.eventually_gt_atTop 0] with N hN
  exact_mod_cast hN

lemma poleRatio_le_one :
    ∀ᶠ N : ℕ in atTop, ‖poleT1 N‖ / ((N:ℝ) / logN N) ≤ poleE1 N := by
  filter_upwards [eventually_denpos, eventually_Lpos, eventually_Npos,
    paramP_sq_le_eventually, Goldbach.EvenMoment.eventually_paramP_pow4_le',
    Filter.eventually_gt_atTop 4] with N hden hLpos hNpos hP2 hP4 hN4
  have hN1 : 1 ≤ N := by omega
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hΦ : ‖residuePhi N 2‖ ≤ 9 * (N:ℝ) / paramP N := residuePhi_two_norm_le N hN1 hP4 hN4
  have hA : ‖((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖
      ≤ |M1U (paramP N)| + |constC0| / logN N := by
    refine le_trans (norm_add_le _ _) ?_
    have h1 : ‖(M1U (paramP N) : ℂ)‖ = |M1U (paramP N)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(constC0 : ℂ) / (logN N : ℂ)‖ = |constC0| / logN N := by
      rw [norm_div]
      have hc : ‖(constC0 : ℂ)‖ = |constC0| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hL : ‖(logN N : ℂ)‖ = logN N := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
      rw [hc, hL]
    rw [h1, h2]
  have hstep : ‖((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ * ‖residuePhi N 2‖
      ≤ (|M1U (paramP N)| + |constC0| / logN N) * (9 * (N:ℝ) / paramP N) :=
    mul_le_mul hA hΦ (norm_nonneg _) (by positivity)
  unfold poleT1 poleE1
  rw [neg_mul, norm_neg, norm_mul, div_le_iff₀ hden]
  calc ‖((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖ * ‖residuePhi N 2‖
      ≤ (|M1U (paramP N)| + |constC0| / logN N) * (9 * (N:ℝ) / paramP N) := hstep
    _ = 9 * (|M1U (paramP N)| + |constC0| / logN N) * (logN N / paramP N)
          * ((N : ℝ) / logN N) := by
        field_simp

lemma poleRatio_le_two :
    ∀ᶠ N : ℕ in atTop, ‖poleT2 N‖ / ((N:ℝ) / logN N) ≤ poleE2 N := by
  filter_upwards [eventually_denpos, eventually_Lpos, eventually_Npos,
    eventually_residuePhiDeriv_two_norm_le] with N hden hLpos hNpos hΦ
  have hB : ‖((M1U (paramP N) : ℂ) / (logN N : ℂ))‖ = |M1U (paramP N)| / logN N := by
    rw [norm_div]
    have h1 : ‖(M1U (paramP N) : ℂ)‖ = |M1U (paramP N)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(logN N : ℂ)‖ = logN N := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
    rw [h1, h2]
  unfold poleT2 poleE2
  rw [norm_mul, hB, div_le_iff₀ hden]
  calc (|M1U (paramP N)| / logN N) * ‖residuePhiDeriv N 2‖
      ≤ (|M1U (paramP N)| / logN N) * (1000 * (N:ℝ) * (logN N) ^ 2 / paramP N) :=
        mul_le_mul_of_nonneg_left hΦ (by positivity)
    _ = 1000 * |M1U (paramP N)| * (logN N) ^ 2 / paramP N * ((N : ℝ) / logN N) := by
        field_simp

lemma poleRatio_le_three :
    ∀ᶠ N : ℕ in atTop, ‖poleT3 N‖ / ((N:ℝ) / logN N) ≤ poleE3 N := by
  filter_upwards [eventually_denpos, eventually_Lpos, eventually_Npos,
    eventually_residuePhiDeriv_one_norm_le] with N hden hLpos hNpos hΦ
  have hC : ‖((constC3 : ℂ) * (M1U (paramP N) : ℂ))‖ = |constC3| * |M1U (paramP N)| := by
    rw [norm_mul]
    congr 1
    · rw [Complex.norm_real, Real.norm_eq_abs]
    · rw [Complex.norm_real, Real.norm_eq_abs]
  have hEq : poleT3 N = -(((constC3 : ℂ) * (M1U (paramP N) : ℂ)) * residuePhiDeriv N 1) := by
    unfold poleT3
    ring
  unfold poleE3
  rw [hEq, norm_neg, norm_mul, hC, div_le_iff₀ hden]
  calc (|constC3| * |M1U (paramP N)|) * ‖residuePhiDeriv N 1‖
      ≤ (|constC3| * |M1U (paramP N)|) * (1000 * paramP N * (logN N) ^ 3) :=
        mul_le_mul_of_nonneg_left hΦ (by positivity)
    _ = 1000 * |constC3| * |M1U (paramP N)| * (paramP N * (logN N) ^ 4 / (N : ℝ))
          * ((N : ℝ) / logN N) := by
        field_simp

lemma poleRatio_eq_four :
    ∀ᶠ N : ℕ in atTop, ‖poleT4 N‖ / ((N:ℝ) / logN N) = poleE4 N := by
  filter_upwards with N
  unfold poleT4 poleE4
  rw [norm_mul]
  have hg : ‖(g0 : ℂ)‖ = |g0| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hg, div_div_eq_mul_div]
  ring

lemma poleRatio_eq_five :
    ∀ᶠ N : ℕ in atTop, ‖poleT5 N‖ / ((N:ℝ) / logN N) = poleE5 N := by
  filter_upwards with N
  rfl

lemma poleRatio_le_six :
    ∀ᶠ N : ℕ in atTop, ‖poleT6 N‖ / ((N:ℝ) / logN N) ≤ poleE6 N := by
  filter_upwards [eventually_denpos, eventually_Lpos, eventually_Npos,
    eventually_zero_phi_norm_le, Filter.eventually_ge_atTop 1] with N hden hLpos hNpos hΦ hN1
  have hsum : ‖∑ ρ ∈ zetaZeros, (zetaZeroMult ρ : ℂ) * residuePhi N ρ‖
      ≤ zeroCoeffMass1 * (100 * paramP N * (logN N) ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ρ ∈ zetaZeros,
        ‖(zetaZeroMult ρ : ℂ) * residuePhi N ρ‖
          ≤ ‖(zetaZeroMult ρ : ℂ)‖ * (100 * paramP N * (logN N) ^ 2) := by
      intro ρ hρ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hΦ ρ hρ) (norm_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    unfold zeroCoeffMass1
    rw [Finset.sum_mul]
  have hc : ‖(constC3 : ℂ)‖ = |constC3| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hEq : poleT6 N = -((constC3 : ℂ) * ∑ ρ ∈ zetaZeros,
      (zetaZeroMult ρ : ℂ) * residuePhi N ρ) := by
    unfold poleT6
    ring
  unfold poleE6
  rw [hEq, norm_neg, norm_mul, hc, div_le_iff₀ hden]
  have hbound : |constC3| * ‖∑ ρ ∈ zetaZeros, (zetaZeroMult ρ : ℂ) * residuePhi N ρ‖
      ≤ |constC3| * (zeroCoeffMass1 * (100 * paramP N * (logN N) ^ 2)) :=
    mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  calc |constC3| * ‖∑ ρ ∈ zetaZeros, (zetaZeroMult ρ : ℂ) * residuePhi N ρ‖
      ≤ |constC3| * (zeroCoeffMass1 * (100 * paramP N * (logN N) ^ 2)) := hbound
    _ = 100 * |constC3| * zeroCoeffMass1 * (paramP N * (logN N) ^ 3 / (N : ℝ))
          * ((N : ℝ) / logN N) := by
        field_simp

lemma tendsto_poleE1 : Tendsto poleE1 atTop (nhds 0) := by
  unfold poleE1
  have h1 : Tendsto (fun N : ℕ => |M1U (paramP N)| * (logN N / paramP N)) atTop (nhds 0) := by
    simpa using (tendsto_M1U_paramP.abs.mul tendsto_logN_div_paramP)
  have h2 : Tendsto (fun N : ℕ => (|constC0| / logN N) * (logN N / paramP N)) atTop (nhds 0) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        (|constC0| / logN N) * (logN N / paramP N) = |constC0| / paramP N := by
      filter_upwards [eventually_Lpos] with N hL
      field_simp
    have hc : Tendsto (fun N : ℕ => |constC0| / paramP N) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_one_div_paramP_zero.const_mul |constC0|
    exact hc.congr' (heq.mono (fun N h => h.symm))
  have hsum : Tendsto (fun N : ℕ =>
      |M1U (paramP N)| * (logN N / paramP N)
        + (|constC0| / logN N) * (logN N / paramP N)) atTop (nhds 0) := by
    simpa using h1.add h2
  have hm : Tendsto (fun N : ℕ => 9 * (|M1U (paramP N)| * (logN N / paramP N)
        + (|constC0| / logN N) * (logN N / paramP N))) atTop (nhds 0) := by
    simpa using hsum.const_mul 9
  refine hm.congr' ?_
  filter_upwards with N
  ring

lemma tendsto_poleE2 : Tendsto poleE2 atTop (nhds 0) := by
  unfold poleE2
  have h : Tendsto (fun N : ℕ => |M1U (paramP N)| * ((logN N) ^ 2 / paramP N))
      atTop (nhds 0) := by
    simpa using (tendsto_M1U_paramP.abs.mul tendsto_logN_sq_div_paramP_zero)
  have hm : Tendsto (fun N : ℕ => 1000 * (|M1U (paramP N)| * ((logN N) ^ 2 / paramP N)))
      atTop (nhds 0) := by
    simpa using h.const_mul 1000
  refine hm.congr' ?_
  filter_upwards with N
  ring

lemma tendsto_poleE3 : Tendsto poleE3 atTop (nhds 0) := by
  unfold poleE3
  have h1 : Tendsto (fun N : ℕ => paramP N * (logN N) ^ 4 / (N : ℝ)) atTop (nhds 0) := by
    simpa [logN] using tendsto_paramP_log4_div_N
  have h : Tendsto (fun N : ℕ => (paramP N * (logN N) ^ 4 / (N : ℝ)) * |M1U (paramP N)|)
      atTop (nhds 0) := by
    simpa using h1.mul tendsto_M1U_paramP.abs
  have hm : Tendsto (fun N : ℕ => (1000 * |constC3|)
      * ((paramP N * (logN N) ^ 4 / (N : ℝ)) * |M1U (paramP N)|)) atTop (nhds 0) := by
    simpa using h.const_mul (1000 * |constC3|)
  refine hm.congr' ?_
  filter_upwards with N
  ring

lemma tendsto_poleE4 : Tendsto poleE4 atTop (nhds 0) := by
  unfold poleE4
  have h1 : Tendsto (fun N : ℕ => ‖residuePhi N 1‖ * (logN N / (N : ℝ))) atTop (nhds 0) := by
    simpa using (residuePhi_tendsto_zero.norm).mul tendsto_logN_div_N
  have hm : Tendsto (fun N : ℕ => |g0| * (‖residuePhi N 1‖ * (logN N / (N : ℝ))))
      atTop (nhds 0) := by
    simpa using h1.const_mul |g0|
  refine hm.congr' ?_
  filter_upwards with N
  ring

lemma tendsto_poleE5 : Tendsto poleE5 atTop (nhds 0) := by
  unfold poleE5
  exact R1_target zeta_zeros_critical_strip

lemma tendsto_poleE6 : Tendsto poleE6 atTop (nhds 0) := by
  unfold poleE6
  have hg : Tendsto (fun N : ℕ => 100 * |constC3| * zeroCoeffMass1
      * (paramP N * (logN N) ^ 4 / (N : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => paramP N * (logN N) ^ 4 / (N : ℝ)) atTop (nhds 0) := by
      simpa [logN] using tendsto_paramP_log4_div_N
    have hm : Tendsto (fun N : ℕ => (100 * |constC3| * zeroCoeffMass1)
        * (paramP N * (logN N) ^ 4 / (N : ℝ))) atTop (nhds 0) := by
      simpa using h1.const_mul (100 * |constC3| * zeroCoeffMass1)
    refine hm.congr' ?_
    filter_upwards with N
    ring
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [Filter.eventually_gt_atTop 0, eventually_Lpos] with N hN hLpos
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
    have hS : (0:ℝ) ≤ zeroCoeffMass1 := zeroCoeffMass1_nonneg
    have hP : (0:ℝ) ≤ paramP N := (paramP_pos N).le
    have hL3 : (0:ℝ) ≤ (logN N) ^ 3 := by positivity
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_gt_atTop 0,
      (tendsto_logN_atTop.eventually (eventually_ge_atTop (1:ℝ)))] with N hN1 hNpos' hL1
    have hL4 : (logN N) ^ 3 ≤ (logN N) ^ 4 := by
      have : (logN N) ^ 3 * 1 ≤ (logN N) ^ 3 * logN N := by
        apply mul_le_mul_of_nonneg_left hL1 (by positivity)
      simpa [pow_succ] using this
    have hS : (0:ℝ) ≤ zeroCoeffMass1 := zeroCoeffMass1_nonneg
    have hP : (0:ℝ) ≤ paramP N := (paramP_pos N).le
    have hcoef : (0:ℝ) ≤ 100 * |constC3| * zeroCoeffMass1 * paramP N := by positivity
    calc 100 * |constC3| * zeroCoeffMass1 * (paramP N * (logN N) ^ 3 / (N : ℝ))
        = (100 * |constC3| * zeroCoeffMass1 * paramP N) * ((logN N) ^ 3 / (N : ℝ)) := by ring
      _ ≤ (100 * |constC3| * zeroCoeffMass1 * paramP N) * ((logN N) ^ 4 / (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hcoef
          apply div_le_div_of_nonneg_right hL4 (by exact_mod_cast (by omega : 0 ≤ N))
      _ = 100 * |constC3| * zeroCoeffMass1 * (paramP N * (logN N) ^ 4 / (N : ℝ)) := by ring

/-- **The pole layer is `o(N/L)`** (`hpole`): the κ-weighted sum of the pole-layer coefficients is
`o(N/L)`, by the paper's L2452–L2468 table. -/
theorem hpole :
    Tendsto (fun N : ℕ => ‖poleLayerSum N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hE : Tendsto poleMajorant atTop (nhds 0) := by
    have hsum : Tendsto (fun N : ℕ => poleE1 N + poleE2 N + poleE3 N + poleE4 N
        + poleE5 N + poleE6 N) atTop (nhds 0) := by
      have h := ((((tendsto_poleE1.add tendsto_poleE2).add tendsto_poleE3).add
        tendsto_poleE4).add tendsto_poleE5).add tendsto_poleE6
      simpa using h
    exact hsum
  refine squeeze_zero' ?_ ?_ hE
  · filter_upwards [eventually_denpos] with N hden
    positivity
  · filter_upwards [poleRatio_le_one, poleRatio_le_two, poleRatio_le_three,
      poleRatio_eq_four.mono (fun N h => le_of_eq h),
      poleRatio_eq_five.mono (fun N h => le_of_eq h),
      poleRatio_le_six, eventually_denpos] with N h1 h2 h3 h4 h5 h6 hden
    have hsplit : ‖poleLayerSum N‖
        ≤ ‖poleT1 N‖ + ‖poleT2 N‖ + ‖poleT3 N‖ + ‖poleT4 N‖ + ‖poleT5 N‖ + ‖poleT6 N‖ := by
      rw [poleLayerSum_eq_six]
      have ha := norm_add_le (poleT1 N) (poleT2 N)
      have hb := norm_add_le (poleT1 N + poleT2 N) (poleT3 N)
      have hc := norm_add_le (poleT1 N + poleT2 N + poleT3 N) (poleT4 N)
      have hd := norm_add_le (poleT1 N + poleT2 N + poleT3 N + poleT4 N) (poleT5 N)
      have he := norm_add_le (poleT1 N + poleT2 N + poleT3 N + poleT4 N + poleT5 N) (poleT6 N)
      linarith
    have hstep : ‖poleLayerSum N‖ / ((N : ℝ) / logN N)
        ≤ (‖poleT1 N‖ + ‖poleT2 N‖ + ‖poleT3 N‖ + ‖poleT4 N‖ + ‖poleT5 N‖ + ‖poleT6 N‖)
          / ((N : ℝ) / logN N) :=
      div_le_div_of_nonneg_right hsplit hden.le
    have hdiv : (‖poleT1 N‖ + ‖poleT2 N‖ + ‖poleT3 N‖ + ‖poleT4 N‖ + ‖poleT5 N‖ + ‖poleT6 N‖)
          / ((N : ℝ) / logN N)
        = ‖poleT1 N‖ / ((N : ℝ) / logN N) + ‖poleT2 N‖ / ((N : ℝ) / logN N)
          + ‖poleT3 N‖ / ((N : ℝ) / logN N) + ‖poleT4 N‖ / ((N : ℝ) / logN N)
          + ‖poleT5 N‖ / ((N : ℝ) / logN N) + ‖poleT6 N‖ / ((N : ℝ) / logN N) := by
      simp only [add_div]
    rw [hdiv] at hstep
    unfold poleMajorant
    linarith

/-- **V31 axiom reduced to the smooth layer**: given the smooth-layer vanishing
(`hsmooth`, the strict-remainder dictionary), the Type-II interface axiom `Vmin_31_perron_axiom`
holds.  The pole layer is discharged unconditionally by `hpole`. -/
theorem Vmin_31_of_smooth
    (hsmooth : Tendsto (fun N : ℕ =>
        ‖∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * smoothDiffCoeff N (((N : ℤ) + j).toNat)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖V31 N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  refine Vmin_31_of_pole_and_smooth ?_ hsmooth
  simpa [poleLayerSum] using hpole


end Goldbach
