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

end Goldbach
