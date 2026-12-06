import Goldbach.PerronCenteredHorizontal

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

set_option maxHeartbeats 800000

lemma centeredKernel_edge_integrable (N : ℕ) (c w : ℂ) (k : ℕ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    IntervalIntegrable (fun x : ℝ => c * centeredResiduePhiExt N (x + (-T) * I) /
      (x + (-T) * I - w) ^ k) volume a b ∧
    IntervalIntegrable (fun x : ℝ => c * centeredResiduePhiExt N (x + T * I) /
      (x + T * I - w) ^ k) volume a b ∧
    IntervalIntegrable (fun t : ℝ => c * centeredResiduePhiExt N (b + t * I) /
      (b + t * I - w) ^ k) volume (-T) T ∧
    IntervalIntegrable (fun t : ℝ => c * centeredResiduePhiExt N (a + t * I) /
      (a + t * I - w) ^ k) volume (-T) T := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ w := by
    intro x h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ w := by
    intro x h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hfC : ContinuousOn (fun s => c * centeredResiduePhiExt N s / (s - w) ^ k) {w}ᶜ := by
    apply ContinuousOn.div
    · exact (continuous_const.mul (differentiable_centeredResiduePhiExt N).continuous).continuousOn
    · exact ((continuousOn_id.sub continuousOn_const).pow k)
    · intro s hs
      exact pow_ne_zero k (sub_ne_zero.mpr (by simpa using hs))
  exact rectBoundary_edge_integrable _ a b T {w}ᶜ hfC
    (fun x _ => by simpa using hne_bot x) (fun x _ => by simpa using hne_top x)
    (fun t _ => by simpa using hne_right t) (fun t _ => by simpa using hne_left t)

noncomputable def centeredR1 (N : ℕ) : ℂ :=
  ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
    centeredResiduePhiExt N (1 + ρ)

noncomputable def centeredExplicitResidue (N : ℕ) : ℂ :=
  -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * centeredResiduePhiExt N 2
    + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredResiduePhiDeriv N 2
    + (g0 : ℂ) * centeredResiduePhiExt N 1
    + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredResiduePhiDeriv N 1

noncomputable def centeredRhoResidue (N : ℕ) : ℂ :=
  ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredResiduePhiExt N ρ

theorem centeredRhoResidue_o_of_NL :
    Tendsto (fun N : ℕ => ‖centeredRhoResidue N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hmain := rhoLayer_o_of_NL
  set C := ∑ ρ ∈ zetaZeros, ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ with hC
  have hg : Tendsto (fun N : ℕ => (64 * C) *
      (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ))) atTop (nhds 0) := by
    simpa using tendsto_paramP_log4_div_N.const_mul (64 * C)
  refine squeeze_zero_norm' (a := fun N : ℕ =>
    ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
        / ((N : ℝ) / logN N)
      + (64 * C) * (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ))) ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 : ℕ), paramP_sq_le_eventually]
      with N hN hP
    have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hL1 : 1 ≤ Real.log (N : ℝ) := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
    have hden : 0 < (N : ℝ) / logN N := by
      unfold logN
      exact div_pos hNpos hLpos
    have hsum : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
        ≤ 32 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
      simpa only [logN] using kappa_Icc_sum_le_two_P_log_sq N hN2 hP
    have hterm : ∀ ρ ∈ zetaZeros,
        ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
            (centeredResiduePhiExt N ρ - residuePhi N ρ)‖
          ≤ ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖
            * (64 * paramP N * (Real.log (N : ℝ)) ^ 2) := by
      intro ρ hρ
      have hρne : ρ ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith [(zeta_zeros_critical_strip ρ hρ).1]
      rw [centeredResiduePhiExt_eq N hρne, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hd := centeredResiduePhi_sub_norm_le_of_re_le_one N hN2 ρ
        (zeta_zeros_critical_strip ρ hρ).2.le
      linarith
    have hdiff : ‖centeredRhoResidue N
        - ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
        ≤ C * (64 * paramP N * (Real.log (N : ℝ)) ^ 2) := by
      calc
        ‖centeredRhoResidue N
            - ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
            = ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
                (centeredResiduePhiExt N ρ - residuePhi N ρ)‖ := by
          unfold centeredRhoResidue
          rw [← Finset.sum_sub_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro ρ hρ
          ring
        _ ≤ ∑ ρ ∈ zetaZeros, ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
                (centeredResiduePhiExt N ρ - residuePhi N ρ)‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ zetaZeros, ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖
                * (64 * paramP N * (Real.log (N : ℝ)) ^ 2) :=
          Finset.sum_le_sum hterm
        _ = C * (64 * paramP N * (Real.log (N : ℝ)) ^ 2) := by
          rw [hC, Finset.sum_mul]
    have hsplit : ‖centeredRhoResidue N‖
        ≤ ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
          + C * (64 * paramP N * (Real.log (N : ℝ)) ^ 2) := by
      calc
        ‖centeredRhoResidue N‖ = ‖(∑ ρ ∈ zetaZeros,
            (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ)
            + (centeredRhoResidue N - ∑ ρ ∈ zetaZeros,
              (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ)‖ := by
          congr 1
          ring
        _ ≤ ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
            + ‖centeredRhoResidue N - ∑ ρ ∈ zetaZeros,
              (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖ :=
          norm_add_le _ _
        _ ≤ ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
            + C * (64 * paramP N * (Real.log (N : ℝ)) ^ 2) :=
          add_le_add le_rfl hdiff
    have hfrac : C * (64 * paramP N * (Real.log (N : ℝ)) ^ 2)
        / ((N : ℝ) / logN N)
        ≤ (64 * C) * (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) := by
      unfold logN
      rw [div_div_eq_mul_div]
      have hCnonneg : 0 ≤ C := by
        rw [hC]
        exact Finset.sum_nonneg (fun ρ _ => norm_nonneg _)
      have hcoef : 0 ≤ 64 * C * paramP N / (N : ℝ) :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCnonneg) (paramP_pos N).le)
          hNpos.le
      calc
        C * (64 * paramP N * (Real.log (N : ℝ)) ^ 2) * Real.log (N : ℝ) / (N : ℝ)
            = (64 * C * paramP N / (N : ℝ)) * Real.log (N : ℝ) ^ 3 := by ring
        _ ≤ (64 * C * paramP N / (N : ℝ)) * Real.log (N : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by norm_num)) hcoef
        _ = (64 * C) * (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) := by ring
    have hnonneg : 0 ≤ ‖centeredRhoResidue N‖ / ((N : ℝ) / logN N) :=
      div_nonneg (norm_nonneg _) hden.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc
      ‖centeredRhoResidue N‖ / ((N : ℝ) / logN N)
          ≤ (‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
              + C * (64 * paramP N * (Real.log (N : ℝ)) ^ 2))
            / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hsplit hden.le
      _ = ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
            / ((N : ℝ) / logN N)
          + C * (64 * paramP N * (Real.log (N : ℝ)) ^ 2) / ((N : ℝ) / logN N) := by ring
      _ ≤ ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
            / ((N : ℝ) / logN N)
          + (64 * C) * (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) :=
        add_le_add_right hfrac _
  · simpa only [add_zero] using hmain.add hg

theorem centeredNonR1_residue_o_of_NL :
    Tendsto (fun N : ℕ =>
        ‖centeredExplicitResidue N + centeredRhoResidue N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hf1 : Tendsto (fun N : ℕ =>
      ‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))
        * centeredResiduePhiExt N 2‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    have h := o_NL_of_o_NL2
      (fun N => ((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))
        * centeredResiduePhiExt N 2)
      (by simpa only [centeredResiduePhiExt_two] using residue_cancellation_at_two)
    convert h using 1
    funext N
    rw [neg_mul, norm_neg]
  have hf2 := centeredDoublePole_two_o_of_NL
  have hf3 : Tendsto (fun N : ℕ =>
      ‖(g0 : ℂ) * centeredResiduePhiExt N 1‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
    o_NL_of_o_NL2 (fun N => (g0 : ℂ) * centeredResiduePhiExt N 1)
      (by simpa only [centeredResiduePhiExt_one] using residue_cancellation_at_one)
  have hf4 : Tendsto (fun N : ℕ =>
      ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredResiduePhiDeriv N 1‖
        / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa only [logN] using centeredDoublePole_one_o_of_NL
  have hf5 := centeredRhoResidue_o_of_NL
  have hsum : Tendsto (fun N : ℕ =>
      (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))
          * centeredResiduePhiExt N 2‖
        + ‖((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredResiduePhiDeriv N 2‖
        + ‖(g0 : ℂ) * centeredResiduePhiExt N 1‖
        + ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredResiduePhiDeriv N 1‖
        + ‖centeredRhoResidue N‖) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    have h := hf1.add (hf2.add (hf3.add (hf4.add hf5)))
    simp only [zero_add, add_zero] at h
    convert h using 1
    funext N
    simp only [add_div]
    ring
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [eventually_ge_atTop 3] with N hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by
    unfold logN; exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden.le)]
  apply div_le_div_of_nonneg_right _ hden.le
  set t1 := (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))
    * centeredResiduePhiExt N 2
  set t2 := ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredResiduePhiDeriv N 2
  set t3 := (g0 : ℂ) * centeredResiduePhiExt N 1
  set t4 := (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredResiduePhiDeriv N 1
  set t5 := centeredRhoResidue N
  have h1 := norm_add_le (t1 + t2 + t3 + t4) t5
  have h2 := norm_add_le (t1 + t2 + t3) t4
  have h3 := norm_add_le (t1 + t2) t3
  have h4 := norm_add_le t1 t2
  change ‖t1 + t2 + t3 + t4 + t5‖ ≤ _
  linarith

set_option maxHeartbeats 2000000 in
theorem centeredExplicitPart_residue (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T) :
    rectBoundary (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a b T =
      (2 * Real.pi * Complex.I : ℂ) * centeredExplicitResidue N := by
  obtain ⟨ha2, hb2, hT12, hT22⟩ := h2
  obtain ⟨ha1, hb1, hT11, hT21⟩ := h1
  set c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) with hc1
  set c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ) with hc2
  set c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) with hc4
  have hI1 := centeredKernel_edge_integrable N c1 2 1 ha2 hb2 hT12 hT22
  have hI2 := centeredKernel_edge_integrable N c2 2 2 ha2 hb2 hT12 hT22
  have hI3 := centeredKernel_edge_integrable N (g0 : ℂ) 1 1 ha1 hb1 hT11 hT21
  have hI4 := centeredKernel_edge_integrable N c4 1 2 ha1 hb1 hT11 hT21
  simp only [pow_one] at hI1 hI3
  have hcong : rectBoundary (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a b T
      = rectBoundary (fun s => c1 * centeredResiduePhiExt N s / (s - 2)
          + (c2 * centeredResiduePhiExt N s / (s - 2) ^ 2
            + ((g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)
              + c4 * centeredResiduePhiExt N s / (s - 1) ^ 2))) a b T := by
    apply rectBoundary_congr <;> intro x _ <;>
      simp only [tildeD31_explicitPart_mul_centeredPhi] <;> ring
  rw [hcong]
  change rectBoundary ((fun s => c1 * centeredResiduePhiExt N s / (s - 2))
    + (fun s => c2 * centeredResiduePhiExt N s / (s - 2) ^ 2
      + ((g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)
        + c4 * centeredResiduePhiExt N s / (s - 1) ^ 2))) a b T = _
  rw [rectBoundary_add (fun s => c1 * centeredResiduePhiExt N s / (s - 2))
      (fun s => c2 * centeredResiduePhiExt N s / (s - 2) ^ 2
        + ((g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)
          + c4 * centeredResiduePhiExt N s / (s - 1) ^ 2)) a b T
      hI1.1 hI1.2.1 hI1.2.2.1 hI1.2.2.2
      (hI2.1.add (hI3.1.add hI4.1)) (hI2.2.1.add (hI3.2.1.add hI4.2.1))
      (hI2.2.2.1.add (hI3.2.2.1.add hI4.2.2.1)) (hI2.2.2.2.add (hI3.2.2.2.add hI4.2.2.2))]
  change rectBoundary (fun s => c1 * centeredResiduePhiExt N s / (s - 2)) a b T +
    rectBoundary ((fun s => c2 * centeredResiduePhiExt N s / (s - 2) ^ 2)
      + (fun s => (g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)
        + c4 * centeredResiduePhiExt N s / (s - 1) ^ 2)) a b T = _
  rw [rectBoundary_add (fun s => c2 * centeredResiduePhiExt N s / (s - 2) ^ 2)
      (fun s => (g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)
        + c4 * centeredResiduePhiExt N s / (s - 1) ^ 2) a b T
      hI2.1 hI2.2.1 hI2.2.2.1 hI2.2.2.2
      (hI3.1.add hI4.1) (hI3.2.1.add hI4.2.1)
      (hI3.2.2.1.add hI4.2.2.1) (hI3.2.2.2.add hI4.2.2.2)]
  change rectBoundary (fun s => c1 * centeredResiduePhiExt N s / (s - 2)) a b T +
    (rectBoundary (fun s => c2 * centeredResiduePhiExt N s / (s - 2) ^ 2) a b T +
    rectBoundary ((fun s => (g0 : ℂ) * centeredResiduePhiExt N s / (s - 1))
      + (fun s => c4 * centeredResiduePhiExt N s / (s - 1) ^ 2)) a b T) = _
  rw [rectBoundary_add (fun s => (g0 : ℂ) * centeredResiduePhiExt N s / (s - 1))
      (fun s => c4 * centeredResiduePhiExt N s / (s - 1) ^ 2) a b T
      hI3.1 hI3.2.1 hI3.2.2.1 hI3.2.2.2 hI4.1 hI4.2.1 hI4.2.2.1 hI4.2.2.2]
  rw [hc1, hc2, hc4,
    centeredSimplePole_summand_residue N c1 2 ha2 hb2 hT12 hT22,
    centeredDoublePole_summand_residue N c2 2 (by norm_num) ha2 hb2 hT12 hT22,
    centeredSimplePole_summand_residue N (g0 : ℂ) 1 ha1 hb1 hT11 hT21,
    centeredDoublePole_summand_residue N c4 1 (by norm_num) ha1 hb1 hT11 hT21]
  simp only [centeredExplicitResidue, hc1, hc2, hc4]
  ring

theorem centeredRhoLayer_residue (N : ℕ) {a b T : ℝ}
    (hstr : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T) :
    rectBoundary (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a b T =
      (2 * Real.pi * Complex.I : ℂ) * centeredRhoResidue N := by
  have hcong : rectBoundary (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a b T
      = rectBoundary (fun s => ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
          centeredResiduePhiExt N s / (s - ρ)) a b T := by
    apply rectBoundary_congr <;> intro x _ <;>
      simp only [tildeD31_rhoLayer_mul_centeredPhi]
  have hI : ∀ ρ ∈ zetaZeros,
      IntervalIntegrable (fun x : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredResiduePhiExt N (x + (-T) * I) / (x + (-T) * I - ρ)) volume a b ∧
      IntervalIntegrable (fun x : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredResiduePhiExt N (x + T * I) / (x + T * I - ρ)) volume a b ∧
      IntervalIntegrable (fun t : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredResiduePhiExt N (b + t * I) / (b + t * I - ρ)) volume (-T) T ∧
      IntervalIntegrable (fun t : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredResiduePhiExt N (a + t * I) / (a + t * I - ρ)) volume (-T) T := by
    intro ρ hρ
    obtain ⟨ha, hb, hT1, hT2⟩ := hstr ρ hρ
    simpa only [pow_one] using
      centeredKernel_edge_integrable N (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) ρ 1
        ha hb hT1 hT2
  rw [hcong, rectBoundary_finset_sum zetaZeros
      (fun ρ s => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredResiduePhiExt N s / (s - ρ)) a b T
      (fun ρ hρ => (hI ρ hρ).1) (fun ρ hρ => (hI ρ hρ).2.1)
      (fun ρ hρ => (hI ρ hρ).2.2.1) (fun ρ hρ => (hI ρ hρ).2.2.2)]
  have hterm : ∀ ρ ∈ zetaZeros,
      rectBoundary (fun s => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredResiduePhiExt N s / (s - ρ)) a b T =
      (2 * Real.pi * Complex.I : ℂ) *
        ((-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredResiduePhiExt N ρ) := by
    intro ρ hρ
    obtain ⟨ha, hb, hT1, hT2⟩ := hstr ρ hρ
    rw [centeredSimplePole_summand_residue N _ ρ ha hb hT1 hT2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rfl

theorem centeredZeroLayer_residue (N : ℕ) {a b T : ℝ}
    (hstr : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    rectBoundary (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a b T =
      (2 * Real.pi * Complex.I : ℂ) * centeredR1 N := by
  have hcong : rectBoundary (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a b T
      = rectBoundary (fun s => ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
            centeredResiduePhiExt N s / (s - (1 + ρ))) a b T := by
    apply rectBoundary_congr <;> intro x _ <;>
      simp only [tildeD31_zeroLayer_mul_centeredPhi]
  have hI : ∀ ρ ∈ zetaZeros,
      IntervalIntegrable (fun x : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredResiduePhiExt N (x + (-T) * I) / (x + (-T) * I - (1 + ρ))) volume a b ∧
      IntervalIntegrable (fun x : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredResiduePhiExt N (x + T * I) / (x + T * I - (1 + ρ))) volume a b ∧
      IntervalIntegrable (fun t : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredResiduePhiExt N (b + t * I) / (b + t * I - (1 + ρ))) volume (-T) T ∧
      IntervalIntegrable (fun t : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredResiduePhiExt N (a + t * I) / (a + t * I - (1 + ρ))) volume (-T) T := by
    intro ρ hρ
    obtain ⟨ha, hb, hT1, hT2⟩ := hstr ρ hρ
    simpa only [pow_one] using centeredKernel_edge_integrable N
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (1 + ρ) 1 ha hb hT1 hT2
  rw [hcong, rectBoundary_finset_sum zetaZeros
      (fun ρ s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredResiduePhiExt N s / (s - (1 + ρ))) a b T
      (fun ρ hρ => (hI ρ hρ).1) (fun ρ hρ => (hI ρ hρ).2.1)
      (fun ρ hρ => (hI ρ hρ).2.2.1) (fun ρ hρ => (hI ρ hρ).2.2.2)]
  have hterm : ∀ ρ ∈ zetaZeros,
      rectBoundary (fun s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredResiduePhiExt N s / (s - (1 + ρ))) a b T =
      (2 * Real.pi * Complex.I : ℂ) *
        (((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          centeredResiduePhiExt N (1 + ρ)) := by
    intro ρ hρ
    obtain ⟨ha, hb, hT1, hT2⟩ := hstr ρ hρ
    rw [centeredR1_summand_residue N ρ ha hb hT1 hT2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rfl

lemma continuousOn_tildeD31_centeredPhi (N : ℕ) :
    ContinuousOn (fun s => tildeD31 N s * centeredResiduePhiExt N s)
      {s : ℂ | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)} := by
  intro s hs
  have hdec : tildeD31 N = fun s => tildeD31_explicitPart N s
      + (tildeD31_zeroLayer N s + tildeD31_rhoLayer N s) := by
    funext s
    rw [tildeD31_layer_decomp]
    ring
  have htilde : DifferentiableAt ℂ (tildeD31 N) s := by
    rw [hdec]
    exact (differentiableAt_explicitPart N s hs.1 hs.2.1).add
      ((differentiableAt_zeroLayer N s hs.2.2.2).add (differentiableAt_rhoLayer N s hs.2.2.1))
  exact (htilde.mul (differentiable_centeredResiduePhiExt N s)).continuousAt.continuousWithinAt

lemma continuousOn_explicitPart_centeredPhi (N : ℕ) :
    ContinuousOn (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s)
      {s : ℂ | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)} := by
  intro s hs
  exact ((differentiableAt_explicitPart N s hs.1 hs.2.1).mul
    (differentiable_centeredResiduePhiExt N s)).continuousAt.continuousWithinAt

lemma continuousOn_zeroLayer_centeredPhi (N : ℕ) :
    ContinuousOn (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s)
      {s : ℂ | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)} := by
  intro s hs
  exact ((differentiableAt_zeroLayer N s hs.2.2.2).mul
    (differentiable_centeredResiduePhiExt N s)).continuousAt.continuousWithinAt

lemma continuousOn_rhoLayer_centeredPhi (N : ℕ) :
    ContinuousOn (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s)
      {s : ℂ | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)} := by
  intro s hs
  exact ((differentiableAt_rhoLayer N s hs.2.2.1).mul
    (differentiable_centeredResiduePhiExt N s)).continuousAt.continuousWithinAt

set_option maxHeartbeats 2000000 in
theorem centeredTildeD31_full_residue (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T =
      (2 * Real.pi * Complex.I : ℂ) *
        (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) := by
  set S : Set ℂ := {s | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧
    (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)} with hS
  have hbot : ∀ x ∈ uIcc a b, (x : ℂ) + (-T) * I ∈ S := by
    intro x _
    have him : ((x : ℂ) + (-T) * I).im = -T := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [h2.2.2.1]
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [h1.2.2.1]
    · intro ρ hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(hρ ρ hm).2.2.1]
    · intro ρ hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(h1ρ ρ hm).2.2.1]
  have htop : ∀ x ∈ uIcc a b, (x : ℂ) + T * I ∈ S := by
    intro x _
    have him : ((x : ℂ) + T * I).im = T := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [h2.2.2.2]
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [h1.2.2.2]
    · intro ρ hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(hρ ρ hm).2.2.2]
    · intro ρ hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(h1ρ ρ hm).2.2.2]
  have hright : ∀ t ∈ uIcc (-T) T, (b : ℂ) + t * I ∈ S := by
    intro t _
    have hre : ((b : ℂ) + t * I).re = b := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [h2.2.1]
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [h1.2.1]
    · intro ρ hm h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [(hρ ρ hm).2.1]
    · intro ρ hm h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [(h1ρ ρ hm).2.1]
  have hleft : ∀ t ∈ uIcc (-T) T, (a : ℂ) + t * I ∈ S := by
    intro t _
    have hre : ((a : ℂ) + t * I).re = a := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [h2.1]
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [h1.1]
    · intro ρ hm h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [(hρ ρ hm).1]
    · intro ρ hm h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [(h1ρ ρ hm).1]
  have hIexp := rectBoundary_edge_integrable
    (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a b T S
    (continuousOn_explicitPart_centeredPhi N) hbot htop hright hleft
  have hIzero := rectBoundary_edge_integrable
    (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a b T S
    (continuousOn_zeroLayer_centeredPhi N) hbot htop hright hleft
  have hIrho := rectBoundary_edge_integrable
    (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a b T S
    (continuousOn_rhoLayer_centeredPhi N) hbot htop hright hleft
  have hcong : rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T =
      rectBoundary ((fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s)
        + (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s
          + tildeD31_rhoLayer N s * centeredResiduePhiExt N s)) a b T := by
    apply rectBoundary_congr <;> intro s _ <;>
      simp only [Pi.add_apply] <;> rw [tildeD31_layer_decomp] <;> ring
  rw [hcong, rectBoundary_add
    (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s)
    (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s
      + tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a b T
    hIexp.1 hIexp.2.1 hIexp.2.2.1 hIexp.2.2.2
    (hIzero.1.add hIrho.1) (hIzero.2.1.add hIrho.2.1)
    (hIzero.2.2.1.add hIrho.2.2.1) (hIzero.2.2.2.add hIrho.2.2.2)]
  change rectBoundary (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a b T +
    rectBoundary ((fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s)
      + (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s)) a b T = _
  rw [rectBoundary_add
    (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s)
    (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a b T
    hIzero.1 hIzero.2.1 hIzero.2.2.1 hIzero.2.2.2
    hIrho.1 hIrho.2.1 hIrho.2.2.1 hIrho.2.2.2,
    centeredExplicitPart_residue N h2 h1, centeredZeroLayer_residue N h1ρ,
    centeredRhoLayer_residue N hρ]
  ring

theorem centeredTildeD31_phi_contour_sub_R1_o_of_NL {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    Tendsto (fun N : ℕ =>
        ‖rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T
          / (2 * Real.pi * Complex.I) - centeredR1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hinv : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have heq : ∀ N : ℕ,
      rectBoundary (fun s => tildeD31 N s * centeredResiduePhiExt N s) a b T
          / (2 * Real.pi * Complex.I) - centeredR1 N
        = centeredExplicitResidue N + centeredRhoResidue N := by
    intro N
    rw [centeredTildeD31_full_residue N h2 h1 hρ h1ρ, mul_div_cancel_left₀ _ hinv]
    ring
  have h := centeredNonR1_residue_o_of_NL
  convert h using 1
  funext N
  rw [heq N]

lemma centeredVertSeg_phi_pole_norm_le (N : ℕ) (c w : ℂ) (a T : ℝ)
    (ha : a ≤ 0) (hne : a ≠ w.re) (hT : 0 ≤ T) (hN : 2 ≤ N) :
    ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) a T‖
      ≤ ‖c‖ * 4
        * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
        * (2 * Real.log (1 + 2 * (T + |w.im|) / |w.re - a|)) := by
  set K := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| with hK
  set M := ‖c‖ * 4 * K with hM
  have hMnn : 0 ≤ M := by
    unfold M K
    positivity
  have hg : ∀ t ∈ uIcc (-T) T, ‖c * centeredResiduePhiExt N ((a : ℂ) + t * I)‖ ≤ M := by
    intro t ht
    have hre : ((a : ℂ) + t * I).re = a := by simp
    have hPhi : ‖centeredResiduePhiExt N ((a : ℂ) + t * I)‖ ≤ 4 * K := by
      exact centeredResiduePhiExt_norm_le_of_re_le_one N hN ((a : ℂ) + t * I)
        (by rw [hre]; linarith)
    calc
      ‖c * centeredResiduePhiExt N ((a : ℂ) + t * I)‖
          = ‖c‖ * ‖centeredResiduePhiExt N ((a : ℂ) + t * I)‖ := norm_mul _ _
      _ ≤ ‖c‖ * (4 * K) :=
        mul_le_mul_of_nonneg_left (by simpa only [hK] using hPhi) (norm_nonneg _)
      _ = M := by rw [hM]; ring
  exact vertSeg_div_sub_norm_le_log (fun s => c * centeredResiduePhiExt N s) w M a T hne hT hMnn hg
lemma centeredVertSeg_phi_double_pole_norm_le (N : ℕ) (c w : ℂ) (a T : ℝ)
    (ha : a ≤ 0) (hne : a ≠ w.re) (hT : 0 ≤ T) (hN : 2 ≤ N) :
    ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2) a T‖
      ≤ ‖c‖ * 4
        * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
        * (Real.pi / |w.re - a|) := by
  set K := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| with hK
  set M := ‖c‖ * 4 * K with hM
  have hMnn : 0 ≤ M := by
    unfold M K
    positivity
  have hg : ∀ t ∈ uIcc (-T) T, ‖c * centeredResiduePhiExt N ((a : ℂ) + t * I)‖ ≤ M := by
    intro t ht
    have hre : ((a : ℂ) + t * I).re = a := by simp
    have hPhi : ‖centeredResiduePhiExt N ((a : ℂ) + t * I)‖ ≤ 4 * K := by
      exact centeredResiduePhiExt_norm_le_of_re_le_one N hN ((a : ℂ) + t * I)
        (by rw [hre]; linarith)
    calc
      ‖c * centeredResiduePhiExt N ((a : ℂ) + t * I)‖
          = ‖c‖ * ‖centeredResiduePhiExt N ((a : ℂ) + t * I)‖ := norm_mul _ _
      _ ≤ ‖c‖ * (4 * K) :=
        mul_le_mul_of_nonneg_left (by simpa only [hK] using hPhi) (norm_nonneg _)
      _ = M := by rw [hM]; ring
  exact vertSeg_div_sub_sq_norm_le (fun s => c * centeredResiduePhiExt N s) w M a T hne hT hMnn hg
lemma centeredVertSeg_phi_pole_sum_norm_le {ι : Type*} (N : ℕ) (S : Finset ι) (c : ι → ℂ) (w : ι → ℂ)
    (a T : ℝ) (ha : a ≤ 0) (hN : 2 ≤ N) (hT : 0 ≤ T) (hne : ∀ i ∈ S, a ≠ (w i).re) :
    ‖vertSeg (fun s => ∑ i ∈ S, c i * centeredResiduePhiExt N s / (s - w i)) a T‖
      ≤ ∑ i ∈ S, ‖c i‖ * 4
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
          * (2 * Real.log (1 + 2 * (T + |(w i).im|) / |(w i).re - a|)) := by
  have hsum : vertSeg (fun s => ∑ i ∈ S, c i * centeredResiduePhiExt N s / (s - w i)) a T
      = ∑ i ∈ S, vertSeg (fun s => c i * centeredResiduePhiExt N s / (s - w i)) a T := by
    apply vertSeg_finset_sum
    intro i hi
    have hne_t : ∀ t : ℝ, (a : ℂ) + t * I ≠ w i := by
      intro t hx
      have hre := congrArg Complex.re hx
      simp at hre
      exact hne i hi hre
    have hedge : Continuous (fun t : ℝ => (a : ℂ) + t * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous
        (fun t : ℝ => c i * centeredResiduePhiExt N ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w i)) := by
      apply Continuous.div
      · exact continuous_const.mul ((differentiable_centeredResiduePhiExt N).continuous.comp hedge)
      · exact hedge.sub continuous_const
      · intro t; exact sub_ne_zero.mpr (hne_t t)
    exact hcont.intervalIntegrable (-T) T
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  exact centeredVertSeg_phi_pole_norm_le N (c i) (w i) a T ha (hne i hi) hT hN
lemma centeredContinuous_vertSeg_phi_pole (N : ℕ) (c w : ℂ) (k : ℕ) (a : ℝ) (hne : a ≠ w.re) :
    Continuous (fun t : ℝ => c * centeredResiduePhiExt N ((a : ℂ) + t * I)
      / (((a : ℂ) + t * I) - w) ^ k) := by
  have hsw : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t hx
    apply hne
    have hre := congrArg Complex.re hx
    simpa using hre
  have hedge : Continuous (fun t : ℝ => (a : ℂ) + t * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  apply Continuous.div
  · exact continuous_const.mul ((differentiable_centeredResiduePhiExt N).continuous.comp hedge)
  · exact (hedge.sub continuous_const).pow k
  · intro t
    exact pow_ne_zero k (sub_ne_zero.mpr (hsw t))
lemma centeredVertSeg_explicitPart_phi_norm_le (N : ℕ) {a T : ℝ}
    (ha : a ≤ 0) (hT : 0 ≤ T) (hN : 2 ≤ N) :
    ‖vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T‖
      ≤ (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖
          * (2 * Real.log (1 + 2 * (T + |(2 : ℂ).im|) / |(2 : ℂ).re - a|))
          + ‖(g0 : ℂ)‖ * (2 * Real.log (1 + 2 * (T + |(1 : ℂ).im|) / |(1 : ℂ).re - a|))
          + ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ * (Real.pi / |(2 : ℂ).re - a|)
          + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ * (Real.pi / |(1 : ℂ).re - a|))
        * (4 * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)) := by
  set c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) with hc1
  set c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ) with hc2
  set c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) with hc4
  let f1 : ℂ → ℂ := fun s => c1 * centeredResiduePhiExt N s / (s - 2)
  let f2 : ℂ → ℂ := fun s => c2 * centeredResiduePhiExt N s / (s - 2) ^ 2
  let f3 : ℂ → ℂ := fun s => (g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)
  let f4 : ℂ → ℂ := fun s => c4 * centeredResiduePhiExt N s / (s - 1) ^ 2
  have hcong : (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) =
      (fun s => f1 s + f2 s + f3 s + f4 s) := by
    funext s
    rw [tildeD31_explicitPart_mul_centeredPhi]
  have hI1 : IntervalIntegrable (fun t : ℝ => f1 ((a : ℂ) + t * I)) volume (-T) T := by
    simpa only [f1, pow_one] using
      (centeredContinuous_vertSeg_phi_pole N c1 2 1 a (by simp; linarith)).intervalIntegrable (-T) T
  have hI2 : IntervalIntegrable (fun t : ℝ => f2 ((a : ℂ) + t * I)) volume (-T) T :=
    (centeredContinuous_vertSeg_phi_pole N c2 2 2 a (by simp; linarith)).intervalIntegrable (-T) T
  have hI3 : IntervalIntegrable (fun t : ℝ => f3 ((a : ℂ) + t * I)) volume (-T) T := by
    simpa only [f3, pow_one] using
      (centeredContinuous_vertSeg_phi_pole N (g0 : ℂ) 1 1 a (by simp; linarith)).intervalIntegrable (-T) T
  have hI4 : IntervalIntegrable (fun t : ℝ => f4 ((a : ℂ) + t * I)) volume (-T) T :=
    (centeredContinuous_vertSeg_phi_pole N c4 1 2 a (by simp; linarith)).intervalIntegrable (-T) T
  have hI12 : IntervalIntegrable (fun t : ℝ => (f1 + f2) ((a : ℂ) + t * I)) volume (-T) T := hI1.add hI2
  have hI123 : IntervalIntegrable (fun t : ℝ => (f1 + f2 + f3) ((a : ℂ) + t * I)) volume (-T) T := hI12.add hI3
  rw [hcong]
  change ‖vertSeg (fun s => ((f1 + f2 + f3) s) + f4 s) a T‖ ≤ _
  rw [vertSeg_add _ _ a T hI123 hI4]
  change ‖vertSeg (fun s => (f1 + f2) s + f3 s) a T + vertSeg f4 a T‖ ≤ _
  rw [vertSeg_add _ _ a T hI12 hI3]
  change ‖vertSeg (fun s => f1 s + f2 s) a T + vertSeg f3 a T + vertSeg f4 a T‖ ≤ _
  rw [vertSeg_add _ _ a T hI1 hI2]
  have hb1 := centeredVertSeg_phi_pole_norm_le N c1 2 a T ha (by simp; linarith) hT hN
  have hb2 := centeredVertSeg_phi_double_pole_norm_le N c2 2 a T ha (by simp; linarith) hT hN
  have hb3 := centeredVertSeg_phi_pole_norm_le N (g0 : ℂ) 1 a T ha (by simp; linarith) hT hN
  have hb4 := centeredVertSeg_phi_double_pole_norm_le N c4 1 a T ha (by simp; linarith) hT hN
  calc
    ‖vertSeg f1 a T + vertSeg f2 a T + vertSeg f3 a T + vertSeg f4 a T‖
        ≤ ‖vertSeg f1 a T‖ + ‖vertSeg f2 a T‖ + ‖vertSeg f3 a T‖ + ‖vertSeg f4 a T‖ := by
          have h123 := norm_add_le (vertSeg f1 a T + vertSeg f2 a T) (vertSeg f3 a T)
          have h12 := norm_add_le (vertSeg f1 a T) (vertSeg f2 a T)
          have h4 := norm_add_le (vertSeg f1 a T + vertSeg f2 a T + vertSeg f3 a T) (vertSeg f4 a T)
          linarith
    _ ≤ _ := by
      nlinarith [hb1, hb2, hb3, hb4]
lemma centeredVertSeg_zeroLayer_phi_norm_le (N : ℕ) {a T : ℝ}
    (ha : a ≤ 0) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hne : ∀ ρ ∈ zetaZeros, a ≠ (1 + ρ).re) :
    ‖vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T‖
      ≤ ∑ ρ ∈ zetaZeros,
          ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * 4
            * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
            * (2 * Real.log (1 + 2 * (T + |(1 + ρ).im|) / |(1 + ρ).re - a|)) := by
  have hcong : (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s)
      = (fun s => ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * centeredResiduePhiExt N s / (s - (1 + ρ))) := by
    funext s
    rw [tildeD31_zeroLayer_mul_centeredPhi]
  rw [hcong]
  apply centeredVertSeg_phi_pole_sum_norm_le N zetaZeros
    (fun ρ => (zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (fun ρ => 1 + ρ)
    a T ha hN hT hne
lemma centeredVertSeg_rhoLayer_phi_norm_le (N : ℕ) {a T : ℝ}
    (ha : a ≤ 0) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hne : ∀ ρ ∈ zetaZeros, a ≠ ρ.re) :
    ‖vertSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a T‖
      ≤ ∑ ρ ∈ zetaZeros,
          ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * 4
            * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
            * (2 * Real.log (1 + 2 * (T + |ρ.im|) / |ρ.re - a|)) := by
  have hcong : (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s)
      = (fun s => ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredResiduePhiExt N s / (s - ρ)) := by
    funext s
    rw [tildeD31_rhoLayer_mul_centeredPhi]
  rw [hcong]
  apply centeredVertSeg_phi_pole_sum_norm_le N zetaZeros
    (fun ρ => -(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) (fun ρ => ρ)
    a T ha hN hT hne
set_option maxHeartbeats 800000 in
/-- Full left-vertical bound for `tildeD31·Φ`: the four explicit poles and both zero-pole
layers are summed with their respective `O(log T)` / `O(1)` vertical estimates. -/
lemma centeredVertSeg_tildeD31_phi_norm_le (N : ℕ) {a T : ℝ}
    (ha : a ≤ 0) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hneρ : ∀ ρ ∈ zetaZeros, a ≠ ρ.re)
    (hne1ρ : ∀ ρ ∈ zetaZeros, a ≠ (1 + ρ).re) :
    ‖vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) a T‖
      ≤ ((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖
          * (2 * Real.log (1 + 2 * (T + |(2 : ℂ).im|) / |(2 : ℂ).re - a|))
          + ‖(g0 : ℂ)‖ * (2 * Real.log (1 + 2 * (T + |(1 : ℂ).im|) / |(1 : ℂ).re - a|))
          + ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ * (Real.pi / |(2 : ℂ).re - a|)
          + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ * (Real.pi / |(1 : ℂ).re - a|))
        * (4 * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)))
        + (∑ ρ ∈ zetaZeros,
            ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * 4
              * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
              * (2 * Real.log (1 + 2 * (T + |(1 + ρ).im|) / |(1 + ρ).re - a|)))
        + (∑ ρ ∈ zetaZeros,
            ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * 4
              * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
              * (2 * Real.log (1 + 2 * (T + |ρ.im|) / |ρ.re - a|))) := by
  have hcurve : Continuous (fun t : ℝ => (a : ℂ) + t * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hne2 : ∀ t : ℝ, (a : ℂ) + t * I ≠ 2 := by
    intro t h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hne1 : ∀ t : ℝ, (a : ℂ) + t * I ≠ 1 := by
    intro t h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hIexp : IntervalIntegrable
      (fun t : ℝ => tildeD31_explicitPart N ((a : ℂ) + t * I) * centeredResiduePhiExt N ((a : ℂ) + t * I))
      volume (-T) T := by
    apply Continuous.intervalIntegrable
    rw [continuous_iff_continuousAt]
    intro t
    exact (((differentiableAt_explicitPart N ((a : ℂ) + t * I) (hne2 t) (hne1 t)).mul
      (differentiable_centeredResiduePhiExt N ((a : ℂ) + t * I))).continuousAt.comp (f := fun t : ℝ => (a : ℂ) + t * I) (x := t)
      (hcurve.continuousAt (x := t)))
  have hIzero : IntervalIntegrable
      (fun t : ℝ => tildeD31_zeroLayer N ((a : ℂ) + t * I) * centeredResiduePhiExt N ((a : ℂ) + t * I))
      volume (-T) T := by
    apply Continuous.intervalIntegrable
    rw [continuous_iff_continuousAt]
    intro t
    have hneZ : ∀ ρ ∈ zetaZeros, (a : ℂ) + t * I ≠ 1 + ρ := by
      intro ρ hρ h
      have hre := congrArg Complex.re h
      simp at hre
      exact hne1ρ ρ hρ hre
    exact (((differentiableAt_zeroLayer N ((a : ℂ) + t * I) hneZ).mul
      (differentiable_centeredResiduePhiExt N ((a : ℂ) + t * I))).continuousAt.comp (f := fun t : ℝ => (a : ℂ) + t * I) (x := t)
      (hcurve.continuousAt (x := t)))
  have hIrho : IntervalIntegrable
      (fun t : ℝ => tildeD31_rhoLayer N ((a : ℂ) + t * I) * centeredResiduePhiExt N ((a : ℂ) + t * I))
      volume (-T) T := by
    apply Continuous.intervalIntegrable
    rw [continuous_iff_continuousAt]
    intro t
    have hneR : ∀ ρ ∈ zetaZeros, (a : ℂ) + t * I ≠ ρ := by
      intro ρ hρ h
      have hre := congrArg Complex.re h
      simp at hre
      exact hneρ ρ hρ hre
    exact (((differentiableAt_rhoLayer N ((a : ℂ) + t * I) hneR).mul
      (differentiable_centeredResiduePhiExt N ((a : ℂ) + t * I))).continuousAt.comp (f := fun t : ℝ => (a : ℂ) + t * I) (x := t)
      (hcurve.continuousAt (x := t)))
  have hEq : vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) a T
      = vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T
        + vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T
        + vertSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a T := by
    have hfun : (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        = (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s
          + tildeD31_zeroLayer N s * centeredResiduePhiExt N s
          + tildeD31_rhoLayer N s * centeredResiduePhiExt N s) := by
      funext s
      rw [tildeD31_layer_decomp]
      ring
    rw [hfun, vertSeg_add _ _ a T (hIexp.add hIzero) hIrho,
      vertSeg_add _ _ a T hIexp hIzero]
  rw [hEq]
  have htri :
      ‖vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T
        + vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T
        + vertSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a T‖
      ≤ ‖vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T‖
        + ‖vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T‖
        + ‖vertSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a T‖ := by
    have h12 := norm_add_le (vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T)
      (vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T)
    have hAll := norm_add_le
      (vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T
        + vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T)
      (vertSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a T)
    linarith
  exact htri.trans (add_le_add
    (add_le_add (centeredVertSeg_explicitPart_phi_norm_le N ha hT hN)
      (centeredVertSeg_zeroLayer_phi_norm_le N ha hN hT hne1ρ))
    (centeredVertSeg_rhoLayer_phi_norm_le N ha hN hT hneρ))

lemma centeredVertSeg_phi_pole_norm_le_strip (N : ℕ) {b : ℝ} (hb : 1 ≤ b) (c w : ℂ) (a T : ℝ)
    (ha : a ≤ b) (hne : a ≠ w.re) (hT : 0 ≤ T) (hN : 2 ≤ N) :
    ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) a T‖
      ≤ ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
        * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
        * (2 * Real.log (1 + 2 * (T + |w.im|) / |w.re - a|)) := by
  set K := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| with hK
  set M := ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1)) * K with hM
  have hMnn : 0 ≤ M := by
    unfold M K
    positivity
  have hg : ∀ t ∈ uIcc (-T) T, ‖c * centeredResiduePhiExt N ((a : ℂ) + t * I)‖ ≤ M := by
    intro t ht
    have hre : ((a : ℂ) + t * I).re = a := by simp
    have hPhi : ‖centeredResiduePhiExt N ((a : ℂ) + t * I)‖ ≤ (4 * (4 * (N : ℝ)) ^ (b - 1)) * K := by
      exact centeredResiduePhiExt_norm_le_strip N hN ((a : ℂ) + t * I) b hb
        (by rw [hre]; exact ha)
    calc
      ‖c * centeredResiduePhiExt N ((a : ℂ) + t * I)‖
          = ‖c‖ * ‖centeredResiduePhiExt N ((a : ℂ) + t * I)‖ := norm_mul _ _
      _ ≤ ‖c‖ * ((4 * (4 * (N : ℝ)) ^ (b - 1)) * K) :=
        mul_le_mul_of_nonneg_left (by simpa only [hK] using hPhi) (norm_nonneg _)
      _ = M := by rw [hM]; ring
  exact vertSeg_div_sub_norm_le_log (fun s => c * centeredResiduePhiExt N s) w M a T hne hT hMnn hg
lemma centeredVertSeg_phi_double_pole_norm_le_strip (N : ℕ) {b : ℝ} (hb : 1 ≤ b) (c w : ℂ) (a T : ℝ)
    (ha : a ≤ b) (hne : a ≠ w.re) (hT : 0 ≤ T) (hN : 2 ≤ N) :
    ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2) a T‖
      ≤ ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
        * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
        * (Real.pi / |w.re - a|) := by
  set K := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| with hK
  set M := ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1)) * K with hM
  have hMnn : 0 ≤ M := by
    unfold M K
    positivity
  have hg : ∀ t ∈ uIcc (-T) T, ‖c * centeredResiduePhiExt N ((a : ℂ) + t * I)‖ ≤ M := by
    intro t ht
    have hre : ((a : ℂ) + t * I).re = a := by simp
    have hPhi : ‖centeredResiduePhiExt N ((a : ℂ) + t * I)‖ ≤ (4 * (4 * (N : ℝ)) ^ (b - 1)) * K := by
      exact centeredResiduePhiExt_norm_le_strip N hN ((a : ℂ) + t * I) b hb
        (by rw [hre]; exact ha)
    calc
      ‖c * centeredResiduePhiExt N ((a : ℂ) + t * I)‖
          = ‖c‖ * ‖centeredResiduePhiExt N ((a : ℂ) + t * I)‖ := norm_mul _ _
      _ ≤ ‖c‖ * ((4 * (4 * (N : ℝ)) ^ (b - 1)) * K) :=
        mul_le_mul_of_nonneg_left (by simpa only [hK] using hPhi) (norm_nonneg _)
      _ = M := by rw [hM]; ring
  exact vertSeg_div_sub_sq_norm_le (fun s => c * centeredResiduePhiExt N s) w M a T hne hT hMnn hg
lemma centeredVertSeg_phi_pole_sum_norm_le_strip {ι : Type*} (N : ℕ) (S : Finset ι) (c : ι → ℂ) (w : ι → ℂ)
    {a b T : ℝ} (hb : 1 ≤ b) (ha : a ≤ b) (hN : 2 ≤ N) (hT : 0 ≤ T) (hne : ∀ i ∈ S, a ≠ (w i).re) :
    ‖vertSeg (fun s => ∑ i ∈ S, c i * centeredResiduePhiExt N s / (s - w i)) a T‖
      ≤ ∑ i ∈ S, ‖c i‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
          * (2 * Real.log (1 + 2 * (T + |(w i).im|) / |(w i).re - a|)) := by
  have hsum : vertSeg (fun s => ∑ i ∈ S, c i * centeredResiduePhiExt N s / (s - w i)) a T
      = ∑ i ∈ S, vertSeg (fun s => c i * centeredResiduePhiExt N s / (s - w i)) a T := by
    apply vertSeg_finset_sum
    intro i hi
    have hne_t : ∀ t : ℝ, (a : ℂ) + t * I ≠ w i := by
      intro t hx
      have hre := congrArg Complex.re hx
      simp at hre
      exact hne i hi hre
    have hedge : Continuous (fun t : ℝ => (a : ℂ) + t * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcont : Continuous
        (fun t : ℝ => c i * centeredResiduePhiExt N ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w i)) := by
      apply Continuous.div
      · exact continuous_const.mul ((differentiable_centeredResiduePhiExt N).continuous.comp hedge)
      · exact hedge.sub continuous_const
      · intro t; exact sub_ne_zero.mpr (hne_t t)
    exact hcont.intervalIntegrable (-T) T
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  exact centeredVertSeg_phi_pole_norm_le_strip N hb (c i) (w i) a T ha (hne i hi) hT hN
lemma centeredContinuous_vertSeg_phi_pole_strip (N : ℕ) (c w : ℂ) (k : ℕ) (a : ℝ) (hne : a ≠ w.re) :
    Continuous (fun t : ℝ => c * centeredResiduePhiExt N ((a : ℂ) + t * I)
      / (((a : ℂ) + t * I) - w) ^ k) := by
  have hsw : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t hx
    apply hne
    have hre := congrArg Complex.re hx
    simpa using hre
  have hedge : Continuous (fun t : ℝ => (a : ℂ) + t * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  apply Continuous.div
  · exact continuous_const.mul ((differentiable_centeredResiduePhiExt N).continuous.comp hedge)
  · exact (hedge.sub continuous_const).pow k
  · intro t
    exact pow_ne_zero k (sub_ne_zero.mpr (hsw t))
lemma centeredVertSeg_explicitPart_phi_norm_le_strip (N : ℕ) {a b T : ℝ} (hb : 1 ≤ b)
    (ha : 2 < a) (hab : a ≤ b) (hT : 0 ≤ T) (hN : 2 ≤ N) :
    ‖vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T‖
      ≤ (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖
          * (2 * Real.log (1 + 2 * (T + |(2 : ℂ).im|) / |(2 : ℂ).re - a|))
          + ‖(g0 : ℂ)‖ * (2 * Real.log (1 + 2 * (T + |(1 : ℂ).im|) / |(1 : ℂ).re - a|))
          + ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ * (Real.pi / |(2 : ℂ).re - a|)
          + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ * (Real.pi / |(1 : ℂ).re - a|))
        * ((4 * (4 * (N : ℝ)) ^ (b - 1)) * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)) := by
  set c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) with hc1
  set c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ) with hc2
  set c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) with hc4
  let f1 : ℂ → ℂ := fun s => c1 * centeredResiduePhiExt N s / (s - 2)
  let f2 : ℂ → ℂ := fun s => c2 * centeredResiduePhiExt N s / (s - 2) ^ 2
  let f3 : ℂ → ℂ := fun s => (g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)
  let f4 : ℂ → ℂ := fun s => c4 * centeredResiduePhiExt N s / (s - 1) ^ 2
  have hcong : (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) =
      (fun s => f1 s + f2 s + f3 s + f4 s) := by
    funext s
    rw [tildeD31_explicitPart_mul_centeredPhi]
  have hI1 : IntervalIntegrable (fun t : ℝ => f1 ((a : ℂ) + t * I)) volume (-T) T := by
    simpa only [f1, pow_one] using
      (centeredContinuous_vertSeg_phi_pole_strip N c1 2 1 a (by simp; linarith)).intervalIntegrable (-T) T
  have hI2 : IntervalIntegrable (fun t : ℝ => f2 ((a : ℂ) + t * I)) volume (-T) T :=
    (centeredContinuous_vertSeg_phi_pole_strip N c2 2 2 a (by simp; linarith)).intervalIntegrable (-T) T
  have hI3 : IntervalIntegrable (fun t : ℝ => f3 ((a : ℂ) + t * I)) volume (-T) T := by
    simpa only [f3, pow_one] using
      (centeredContinuous_vertSeg_phi_pole_strip N (g0 : ℂ) 1 1 a (by simp; linarith)).intervalIntegrable (-T) T
  have hI4 : IntervalIntegrable (fun t : ℝ => f4 ((a : ℂ) + t * I)) volume (-T) T :=
    (centeredContinuous_vertSeg_phi_pole_strip N c4 1 2 a (by simp; linarith)).intervalIntegrable (-T) T
  have hI12 : IntervalIntegrable (fun t : ℝ => (f1 + f2) ((a : ℂ) + t * I)) volume (-T) T := hI1.add hI2
  have hI123 : IntervalIntegrable (fun t : ℝ => (f1 + f2 + f3) ((a : ℂ) + t * I)) volume (-T) T := hI12.add hI3
  rw [hcong]
  change ‖vertSeg (fun s => ((f1 + f2 + f3) s) + f4 s) a T‖ ≤ _
  rw [vertSeg_add _ _ a T hI123 hI4]
  change ‖vertSeg (fun s => (f1 + f2) s + f3 s) a T + vertSeg f4 a T‖ ≤ _
  rw [vertSeg_add _ _ a T hI12 hI3]
  change ‖vertSeg (fun s => f1 s + f2 s) a T + vertSeg f3 a T + vertSeg f4 a T‖ ≤ _
  rw [vertSeg_add _ _ a T hI1 hI2]
  have hb1 := centeredVertSeg_phi_pole_norm_le_strip N hb c1 2 a T hab (by simp; linarith) hT hN
  have hb2 := centeredVertSeg_phi_double_pole_norm_le_strip N hb c2 2 a T hab (by simp; linarith) hT hN
  have hb3 := centeredVertSeg_phi_pole_norm_le_strip N hb (g0 : ℂ) 1 a T hab (by simp; linarith) hT hN
  have hb4 := centeredVertSeg_phi_double_pole_norm_le_strip N hb c4 1 a T hab (by simp; linarith) hT hN
  calc
    ‖vertSeg f1 a T + vertSeg f2 a T + vertSeg f3 a T + vertSeg f4 a T‖
        ≤ ‖vertSeg f1 a T‖ + ‖vertSeg f2 a T‖ + ‖vertSeg f3 a T‖ + ‖vertSeg f4 a T‖ := by
          have h123 := norm_add_le (vertSeg f1 a T + vertSeg f2 a T) (vertSeg f3 a T)
          have h12 := norm_add_le (vertSeg f1 a T) (vertSeg f2 a T)
          have h4 := norm_add_le (vertSeg f1 a T + vertSeg f2 a T + vertSeg f3 a T) (vertSeg f4 a T)
          linarith
    _ ≤ _ := by
      nlinarith [hb1, hb2, hb3, hb4]
lemma centeredVertSeg_zeroLayer_phi_norm_le_strip (N : ℕ) {a b T : ℝ} (hb : 1 ≤ b)
    (ha : a ≤ b) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hne : ∀ ρ ∈ zetaZeros, a ≠ (1 + ρ).re) :
    ‖vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T‖
      ≤ ∑ ρ ∈ zetaZeros,
          ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
            * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
            * (2 * Real.log (1 + 2 * (T + |(1 + ρ).im|) / |(1 + ρ).re - a|)) := by
  have hcong : (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s)
      = (fun s => ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * centeredResiduePhiExt N s / (s - (1 + ρ))) := by
    funext s
    rw [tildeD31_zeroLayer_mul_centeredPhi]
  rw [hcong]
  apply centeredVertSeg_phi_pole_sum_norm_le_strip N zetaZeros
    (fun ρ => (zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (fun ρ => 1 + ρ)
    hb ha hN hT hne
lemma centeredVertSeg_rhoLayer_phi_norm_le_strip (N : ℕ) {a b T : ℝ} (hb : 1 ≤ b)
    (ha : a ≤ b) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hne : ∀ ρ ∈ zetaZeros, a ≠ ρ.re) :
    ‖vertSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a T‖
      ≤ ∑ ρ ∈ zetaZeros,
          ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
            * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
            * (2 * Real.log (1 + 2 * (T + |ρ.im|) / |ρ.re - a|)) := by
  have hcong : (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s)
      = (fun s => ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredResiduePhiExt N s / (s - ρ)) := by
    funext s
    rw [tildeD31_rhoLayer_mul_centeredPhi]
  rw [hcong]
  apply centeredVertSeg_phi_pole_sum_norm_le_strip N zetaZeros
    (fun ρ => -(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) (fun ρ => ρ)
    hb ha hN hT hne
set_option maxHeartbeats 800000 in
/-- Full left-vertical bound for `tildeD31·Φ`: the four explicit poles and both zero-pole
layers are summed with their respective `O(log T)` / `O(1)` vertical estimates. -/
lemma centeredVertSeg_tildeD31_phi_norm_le_strip (N : ℕ) {a b T : ℝ} (hb : 1 ≤ b)
    (ha : 2 < a) (hab : a ≤ b) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hneρ : ∀ ρ ∈ zetaZeros, a ≠ ρ.re)
    (hne1ρ : ∀ ρ ∈ zetaZeros, a ≠ (1 + ρ).re) :
    ‖vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) a T‖
      ≤ ((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖
          * (2 * Real.log (1 + 2 * (T + |(2 : ℂ).im|) / |(2 : ℂ).re - a|))
          + ‖(g0 : ℂ)‖ * (2 * Real.log (1 + 2 * (T + |(1 : ℂ).im|) / |(1 : ℂ).re - a|))
          + ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ * (Real.pi / |(2 : ℂ).re - a|)
          + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ * (Real.pi / |(1 : ℂ).re - a|))
        * ((4 * (4 * (N : ℝ)) ^ (b - 1)) * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)))
        + (∑ ρ ∈ zetaZeros,
            ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
              * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
              * (2 * Real.log (1 + 2 * (T + |(1 + ρ).im|) / |(1 + ρ).re - a|)))
        + (∑ ρ ∈ zetaZeros,
            ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
              * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
              * (2 * Real.log (1 + 2 * (T + |ρ.im|) / |ρ.re - a|))) := by
  have hcurve : Continuous (fun t : ℝ => (a : ℂ) + t * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hne2 : ∀ t : ℝ, (a : ℂ) + t * I ≠ 2 := by
    intro t h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hne1 : ∀ t : ℝ, (a : ℂ) + t * I ≠ 1 := by
    intro t h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hIexp : IntervalIntegrable
      (fun t : ℝ => tildeD31_explicitPart N ((a : ℂ) + t * I) * centeredResiduePhiExt N ((a : ℂ) + t * I))
      volume (-T) T := by
    apply Continuous.intervalIntegrable
    rw [continuous_iff_continuousAt]
    intro t
    exact (((differentiableAt_explicitPart N ((a : ℂ) + t * I) (hne2 t) (hne1 t)).mul
      (differentiable_centeredResiduePhiExt N ((a : ℂ) + t * I))).continuousAt.comp (f := fun t : ℝ => (a : ℂ) + t * I) (x := t)
      (hcurve.continuousAt (x := t)))
  have hIzero : IntervalIntegrable
      (fun t : ℝ => tildeD31_zeroLayer N ((a : ℂ) + t * I) * centeredResiduePhiExt N ((a : ℂ) + t * I))
      volume (-T) T := by
    apply Continuous.intervalIntegrable
    rw [continuous_iff_continuousAt]
    intro t
    have hneZ : ∀ ρ ∈ zetaZeros, (a : ℂ) + t * I ≠ 1 + ρ := by
      intro ρ hρ h
      have hre := congrArg Complex.re h
      simp at hre
      exact hne1ρ ρ hρ hre
    exact (((differentiableAt_zeroLayer N ((a : ℂ) + t * I) hneZ).mul
      (differentiable_centeredResiduePhiExt N ((a : ℂ) + t * I))).continuousAt.comp (f := fun t : ℝ => (a : ℂ) + t * I) (x := t)
      (hcurve.continuousAt (x := t)))
  have hIrho : IntervalIntegrable
      (fun t : ℝ => tildeD31_rhoLayer N ((a : ℂ) + t * I) * centeredResiduePhiExt N ((a : ℂ) + t * I))
      volume (-T) T := by
    apply Continuous.intervalIntegrable
    rw [continuous_iff_continuousAt]
    intro t
    have hneR : ∀ ρ ∈ zetaZeros, (a : ℂ) + t * I ≠ ρ := by
      intro ρ hρ h
      have hre := congrArg Complex.re h
      simp at hre
      exact hneρ ρ hρ hre
    exact (((differentiableAt_rhoLayer N ((a : ℂ) + t * I) hneR).mul
      (differentiable_centeredResiduePhiExt N ((a : ℂ) + t * I))).continuousAt.comp (f := fun t : ℝ => (a : ℂ) + t * I) (x := t)
      (hcurve.continuousAt (x := t)))
  have hEq : vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) a T
      = vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T
        + vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T
        + vertSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a T := by
    have hfun : (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        = (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s
          + tildeD31_zeroLayer N s * centeredResiduePhiExt N s
          + tildeD31_rhoLayer N s * centeredResiduePhiExt N s) := by
      funext s
      rw [tildeD31_layer_decomp]
      ring
    rw [hfun, vertSeg_add _ _ a T (hIexp.add hIzero) hIrho,
      vertSeg_add _ _ a T hIexp hIzero]
  rw [hEq]
  have htri :
      ‖vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T
        + vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T
        + vertSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a T‖
      ≤ ‖vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T‖
        + ‖vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T‖
        + ‖vertSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a T‖ := by
    have h12 := norm_add_le (vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T)
      (vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T)
    have hAll := norm_add_le
      (vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) a T
        + vertSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) a T)
      (vertSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) a T)
    linarith
  exact htri.trans (add_le_add
    (add_le_add (centeredVertSeg_explicitPart_phi_norm_le_strip N hb ha hab hT hN)
      (centeredVertSeg_zeroLayer_phi_norm_le_strip N hb hab hN hT hne1ρ))
    (centeredVertSeg_rhoLayer_phi_norm_le_strip N hb hab hN hT hneρ))

lemma centered_vert_log_factor_le {d T : ℝ} (hd : 0 < d) (hT : (3 : ℝ) ≤ T) :
    2 * Real.log (1 + 2 * T / d) ≤ (2 + 2 * |Real.log (8 / d)|) * Real.log T := by
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have harg : 0 < 1 + 2 * T / d := by positivity
  by_cases hdT : d ≤ T
  · have hle : 1 + 2 * T / d ≤ 8 * T / d := by
      have h6 : 1 ≤ 6 * T / d := (le_div_iff₀ hd).2 (by nlinarith)
      have h6' : d ≤ 6 * T := by simpa using (le_div_iff₀ hd).mp h6
      calc
        1 + 2 * T / d = (d + 2 * T) / d := by field_simp [ne_of_gt hd]
        _ ≤ 8 * T / d := div_le_div_of_nonneg_right (by linarith) hd.le
    have hlog := Real.log_le_log harg hle
    rw [Real.log_div (by positivity) (ne_of_gt hd)] at hlog
    have hlog8 : Real.log (8 * T) = Real.log 8 + Real.log T :=
      Real.log_mul (x := 8) (y := T) (by norm_num) (ne_of_gt (by linarith : 0 < T))
    rw [hlog8] at hlog
    have hlogdiv : Real.log 8 - Real.log d = Real.log (8 / d) :=
      (Real.log_div (by norm_num) (ne_of_gt hd)).symm
    have hlog' : Real.log (1 + 2 * T / d) ≤ Real.log T + Real.log (8 / d) := by
      rw [show Real.log 8 + Real.log T - Real.log d
        = Real.log T + (Real.log 8 - Real.log d) by ring, hlogdiv] at hlog
      exact hlog
    have habs := le_abs_self (Real.log (8 / d))
    have hmul := mul_le_mul_of_nonneg_right habs hlogT.le
    have heq : (1 + |Real.log (8 / d)|) * Real.log T
        = Real.log T + |Real.log (8 / d)| * Real.log T := by ring
    have hlogT1 : (1 : ℝ) ≤ Real.log T := by
      have hexp : Real.exp 1 ≤ T := Real.exp_one_lt_three.le.trans hT
      simpa using Real.log_le_log (Real.exp_pos 1) hexp
    have hmul2 : |Real.log (8 / d)| ≤ |Real.log (8 / d)| * Real.log T := by
      simpa using mul_le_mul_of_nonneg_left hlogT1 (abs_nonneg (Real.log (8 / d)))
    have hbound : Real.log (1 + 2 * T / d) ≤ (1 + |Real.log (8 / d)|) * Real.log T := by
      rw [heq]
      exact hlog'.trans (add_le_add le_rfl (habs.trans hmul2))
    nlinarith
  · have hle : 1 + 2 * T / d ≤ T := by
      have hTd : 2 * T / d < 2 := (div_lt_iff₀ hd).2 (by linarith)
      linarith
    have hlog := Real.log_le_log harg hle
    have hcoef : 1 ≤ 1 + |Real.log (8 / d)| := by
      have := abs_nonneg (Real.log (8 / d))
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hlogT.le
    have heq : (1 + |Real.log (8 / d)|) * Real.log T
        = Real.log T + |Real.log (8 / d)| * Real.log T := by ring
    rw [heq] at hmul
    nlinarith

noncomputable def centeredVerticalLeftConst : ℝ :=
  256 * ((1 + |constC0| + ‖(g0 : ℂ)‖) * (2 + 2 * |Real.log 8|)
    + ‖(g0 : ℂ)‖ * (2 + 2 * |Real.log 8|) + (2 + |constC3|) * Real.pi
    + (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ *
      (4 + 4 * |Real.log (8 / |(1 + ρ).re - 0|)|))
      + (∑ ρ ∈ zetaZeros, ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ *
        (4 + 4 * |Real.log (8 / |ρ.re - 0|)|)))

set_option maxHeartbeats 800000 in
lemma centeredVertical_left_norm_le (N : ℕ) (hN : 3 ≤ N) {T : ℝ}
    (hNT : (N : ℝ) ≤ T) (hTge : (N : ℝ) * logN N ≤ T)
    (hlogT : Real.log T ≤ 5 * Real.log (N : ℝ))
    (hM : |M1U (paramP N)| ≤ 1) (hL : (1 : ℝ) ≤ logN N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hcoef : ‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖
        ≤ 1 + |constC0| ∧
      ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ ≤ 1 ∧
      ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ ≤ |constC3|)
    (him : ∀ ρ ∈ zetaZeros, |ρ.im| ≤ (N : ℝ) ∧ |(1 + ρ).im| ≤ (N : ℝ)) :
    ‖vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) 0 T‖
      ≤ 5 * centeredVerticalLeftConst / 2 * paramP N * (Real.log (N : ℝ)) ^ 3 := by
  let K : ℝ := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|
  let L : ℝ := Real.log (N : ℝ)
  let LT : ℝ := Real.log T
  let eC : ℝ := (1 + |constC0| + ‖(g0 : ℂ)‖) * (2 + 2 * |Real.log 8|)
    + ‖(g0 : ℂ)‖ * (2 + 2 * |Real.log 8|) + (2 + |constC3|) * Real.pi
  let zC : ℝ := ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ *
    (4 + 4 * |Real.log (8 / |(1 + ρ).re - 0|)|)
  let rC : ℝ := ∑ ρ ∈ zetaZeros, ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ *
    (4 + 4 * |Real.log (8 / |ρ.re - 0|)|)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hT3 : (3 : ℝ) ≤ T := hN3.trans hNT
  have hTpos : 0 < T := by linarith
  have hLpos : 0 < L := by dsimp [L]; exact Real.log_pos (by linarith)
  have hLTnn : 0 ≤ LT := Real.log_nonneg (by linarith)
  have hLT1 : 1 ≤ LT := by
    have hNlogpos : 0 < (N : ℝ) * logN N :=
      mul_pos hNpos (by linarith [hL])
    have hTgt3 : (3 : ℝ) < T := by
      have hLstrict : (1 : ℝ) < logN N := by
        unfold logN
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) hN3,
          Real.log_three_gt_d9]
      have h3log : (3 : ℝ) < 3 * logN N := by nlinarith [hLstrict]
      have hmul : 3 * logN N ≤ (N : ℝ) * logN N :=
        mul_le_mul_of_nonneg_right hN3 (by linarith)
      exact h3log.trans_le (hmul.trans hTge)
    have hexp : Real.exp 1 ≤ T := Real.exp_one_lt_three.le.trans hTgt3.le
    have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      simpa only [logN] using hL
    simpa only [LT] using hlogN1.trans (Real.log_le_log hNpos hNT)
  have hKnn : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hPnn : 0 ≤ paramP N := (paramP_pos N).le
  have heCnn : 0 ≤ eC := by
    dsimp [eC]
    positivity
  have hzCnn : 0 ≤ zC := by
    dsimp [zC]
    apply Finset.sum_nonneg
    intro ρ hρ
    exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have hrCnn : 0 ≤ rC := by
    dsimp [rC]
    apply Finset.sum_nonneg
    intro ρ hρ
    exact mul_nonneg (norm_nonneg _) (by positivity)
  have hK32 : K ≤ 32 * paramP N * L ^ 2 :=
    kappa_Icc_sum_le_two_P_log_sq N (by omega) hP
  have hb1 : ‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖
      ≤ 1 + |constC0| + ‖(g0 : ℂ)‖ :=
    hcoef.1.trans (by linarith [norm_nonneg (g0 : ℂ)])
  have hb2 := hcoef.2.1
  have hb3 : ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ ≤ 1 + |constC3| :=
    hcoef.2.2.trans (by linarith [abs_nonneg constC3])
  have hf2 : 2 * Real.log (1 + 2 * (T + |(2 : ℂ).im|) / |(2 : ℂ).re - 0|)
      ≤ (2 + 2 * |Real.log 8|) * LT := by
    have hbase := centered_vert_log_factor_le (d := 2) (T := T) (by norm_num) hT3
    have habs : |Real.log 4| ≤ |Real.log 8| := by
      rw [abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)),
        abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8))]
      exact Real.log_le_log (by norm_num) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right
      (show 2 * |Real.log 4| ≤ 2 * |Real.log 8| by linarith) hLTnn
    norm_num at hbase ⊢
    nlinarith only [hbase, hmul]
  have hf1 : 2 * Real.log (1 + 2 * (T + |(1 : ℂ).im|) / |(1 : ℂ).re - 0|)
      ≤ (2 + 2 * |Real.log 8|) * LT := by
    have hbase := centered_vert_log_factor_le (d := 1) (T := T) (by norm_num) hT3
    norm_num at hbase ⊢
    exact hbase
  have hbase := centeredVertSeg_explicitPart_phi_norm_le N (a := 0) (T := T)
    (by norm_num) hTpos.le (by omega)
  have hterm1 := mul_le_mul_of_nonneg_right hb1
    (by positivity : 0 ≤ (2 + 2 * |Real.log 8|) * LT)
  have hterm2 := mul_le_mul_of_nonneg_left hf1 (norm_nonneg (g0 : ℂ))
  have hdouble : Real.pi / |(2 : ℂ).re - 0| ≤ Real.pi := by
    have : (1 : ℝ) ≤ |(2 : ℂ).re - 0| := by norm_num
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
  have hdouble1 : Real.pi / |(1 : ℂ).re - 0| ≤ Real.pi := by
    have : (1 : ℝ) ≤ |(1 : ℂ).re - 0| := by norm_num
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
  have hterm3 : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
      * (Real.pi / |(2 : ℂ).re - 0|) ≤ Real.pi := by
    calc
      _ ≤ 1 * (Real.pi / |(2 : ℂ).re - 0|) :=
        mul_le_mul_of_nonneg_right hb2 (by positivity)
      _ = Real.pi / |(2 : ℂ).re - 0| := one_mul _
      _ ≤ Real.pi := hdouble
  have hterm4 : ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖
      * (Real.pi / |(1 : ℂ).re - 0|) ≤ (1 + |constC3|) * Real.pi := by
    calc
      _ ≤ |constC3| * (Real.pi / |(1 : ℂ).re - 0|) :=
        mul_le_mul_of_nonneg_right hcoef.2.2 (by positivity)
      _ ≤ |constC3| * Real.pi :=
        mul_le_mul_of_nonneg_left hdouble1 (abs_nonneg _)
      _ ≤ (1 + |constC3|) * Real.pi := by
        rw [show (1 + |constC3|) * Real.pi = Real.pi + |constC3| * Real.pi by ring]
        have := mul_nonneg (abs_nonneg constC3) Real.pi_pos.le
        linarith [Real.pi_pos]
  have hEraw : (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖
      * (2 * Real.log (1 + 2 * (T + |(2 : ℂ).im|) / |(2 : ℂ).re - 0|))
      + ‖(g0 : ℂ)‖ * (2 * Real.log (1 + 2 * (T + |(1 : ℂ).im|) / |(1 : ℂ).re - 0|))
      + ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ * (Real.pi / |(2 : ℂ).re - 0|)
      + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ * (Real.pi / |(1 : ℂ).re - 0|))
      * (4 * K) ≤ eC * (4 * K) * LT := by
    have ht1 : ‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖
        * (2 * Real.log (1 + 2 * (T + |(2 : ℂ).im|) / |(2 : ℂ).re - 0|)) * (4 * K)
        ≤ (1 + |constC0| + ‖(g0 : ℂ)‖) * ((2 + 2 * |Real.log 8|) * LT) * (4 * K) := by
      have hlogNN : 0 ≤ 2 * Real.log
          (1 + 2 * (T + |(2 : ℂ).im|) / |(2 : ℂ).re - 0|) := by
        apply mul_nonneg (by norm_num)
        apply Real.log_nonneg
        have hdiv : 0 ≤ 2 * (T + |(2 : ℂ).im|) / |(2 : ℂ).re - 0| := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hb1 hf2 hlogNN (by positivity : 0 ≤ 1 + |constC0| + ‖(g0 : ℂ)‖))
        (mul_nonneg (by norm_num) hKnn)
    have ht2 := mul_le_mul_of_nonneg_right hterm2 (by positivity : 0 ≤ 4 * K)
    have ht3 : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        * (Real.pi / |(2 : ℂ).re - 0|) * (4 * K) ≤ Real.pi * (4 * K) * LT := by
      calc
        _ ≤ Real.pi * (4 * K) := mul_le_mul_of_nonneg_right hterm3 (by positivity)
        _ = Real.pi * (4 * K) * 1 := by ring
        _ ≤ Real.pi * (4 * K) * LT :=
          mul_le_mul_of_nonneg_left hLT1 (by positivity)
    have ht4 : ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖
        * (Real.pi / |(1 : ℂ).re - 0|) * (4 * K)
        ≤ (1 + |constC3|) * Real.pi * (4 * K) * LT := by
      calc
        _ ≤ (1 + |constC3|) * Real.pi * (4 * K) :=
          mul_le_mul_of_nonneg_right hterm4 (by positivity)
        _ = (1 + |constC3|) * Real.pi * (4 * K) * 1 := by ring
        _ ≤ (1 + |constC3|) * Real.pi * (4 * K) * LT :=
          mul_le_mul_of_nonneg_left hLT1 (by positivity)
    dsimp [eC]
    calc
      _ = (‖-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))‖
            * (2 * Real.log (1 + 2 * (T + |(2 : ℂ).im|) / |(2 : ℂ).re - 0|)) * (4 * K)
            + ‖(g0 : ℂ)‖
            * (2 * Real.log (1 + 2 * (T + |(1 : ℂ).im|) / |(1 : ℂ).re - 0|)) * (4 * K)
            + ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
            * (Real.pi / |(2 : ℂ).re - 0|) * (4 * K)
            + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖
            * (Real.pi / |(1 : ℂ).re - 0|) * (4 * K)) := by norm_num <;> ring
      _ ≤ (((1 + |constC0| + ‖(g0 : ℂ)‖) * ((2 + 2 * |Real.log 8|) * LT) * (4 * K))
            + ‖(g0 : ℂ)‖ * ((2 + 2 * |Real.log 8|) * LT) * (4 * K) + Real.pi * (4 * K) * LT
            + (1 + |constC3|) * Real.pi * (4 * K) * LT) := by
        exact add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4
      _ = _ := by ring
  have hE : ‖vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) 0 T‖
      ≤ eC * (4 * K) * LT := hbase.trans hEraw
  have hZ : (∑ ρ ∈ zetaZeros,
      (‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖ * 4 * K) *
        (2 * Real.log (1 + 2 * (T + |(1 + ρ).im|) / |(1 + ρ).re - 0|)))
      ≤ zC * (4 * K) * LT := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros, (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
          * (4 * K) * ((4 + 4 * |Real.log (8 / |(1 + ρ).re - 0|)|) * LT) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hd : 0 < |(1 + ρ).re - 0| := abs_pos.mpr (by
          have hs := zeta_zeros_critical_strip ρ hρ
          simp only [Complex.add_re, Complex.one_re]
          linarith)
        have hnum : 2 * (T + |(1 + ρ).im|) ≤ 4 * T := by
          calc
            2 * (T + |(1 + ρ).im|) = 2 * T + 2 * |(1 + ρ).im| := by ring
            _ ≤ 2 * T + 2 * (N : ℝ) :=
              add_le_add_right (mul_le_mul_of_nonneg_left (him ρ hρ).2 (by norm_num : (0 : ℝ) ≤ 2)) _
            _ ≤ 4 * T := by linarith
        have hfac2 := centered_vert_log_factor_le (d := |(1 + ρ).re - 0|)
          (T := 2 * T) hd (by linarith)
        have hlog2T : Real.log (2 * T) ≤ 2 * LT := by
          dsimp [LT]
          rw [Real.log_mul (by norm_num) (ne_of_gt hTpos)]
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ T by linarith)
          linarith
        have hcoefnn : 0 ≤ 2 + 2 * |Real.log (8 / |(1 + ρ).re - 0|)| := by positivity
        have hfac' : 2 * Real.log (1 + 2 * (T + |(1 + ρ).im|) / |(1 + ρ).re - 0|)
            ≤ (4 + 4 * |Real.log (8 / |(1 + ρ).re - 0|)|) * LT := by
          calc
            _ ≤ (2 + 2 * |Real.log (8 / |(1 + ρ).re - 0|)|) * Real.log (2 * T) := by
              apply le_trans _ hfac2
              apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
              apply Real.log_le_log (by positivity)
              exact add_le_add le_rfl (div_le_div_of_nonneg_right (by nlinarith) hd.le)
            _ ≤ ((2 + 2 * |Real.log (8 / |(1 + ρ).re - 0|)|) * 2) * LT := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left hlog2T hcoefnn
            _ = _ := by ring
        have hcoefle : ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖
            ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ := by
          have hρnorm : 0 < ‖ρ‖ := zetaZero_norm_pos hρ
          have hlogpos : 0 < logN N := by
            dsimp [logN]
            exact Real.log_pos (by linarith)
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogpos]
          apply div_le_div_of_nonneg_left (norm_nonneg _) hρnorm
          simpa using mul_le_mul_of_nonneg_right hL hρnorm.le
        have hlogNN : 0 ≤ 2 * Real.log
            (1 + 2 * (T + |(1 + ρ).im|) / |(1 + ρ).re - 0|) := by
          apply mul_nonneg (by norm_num)
          apply Real.log_nonneg
          have hdiv : 0 ≤ 2 * (T + |(1 + ρ).im|) / |(1 + ρ).re - 0| := by positivity
          linarith
        have hcoefnn' : 0 ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * K) :=
          mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (by norm_num) hKnn)
        calc
          _ = ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (4 * K)
              * (2 * Real.log (1 + 2 * (T + |(1 + ρ).im|) / |(1 + ρ).re - 0|)) := by ring
          _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * K)
              * (2 * Real.log (1 + 2 * (T + |(1 + ρ).im|) / |(1 + ρ).re - 0|)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoefle (mul_nonneg (by norm_num) hKnn)) hlogNN
          _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * K)
              * ((4 + 4 * |Real.log (8 / |(1 + ρ).re - 0|)|) * LT) :=
            mul_le_mul_of_nonneg_left hfac' hcoefnn'
      _ = (∑ ρ ∈ zetaZeros, (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) *
          (4 + 4 * |Real.log (8 / |(1 + ρ).re - 0|)|)) * (4 * K) * LT := by
        conv_rhs => rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ρ hρ
        ring
      _ = zC * (4 * K) * LT := by dsimp [zC]
  have hR : (∑ ρ ∈ zetaZeros,
      (‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ * 4 * K) *
        (2 * Real.log (1 + 2 * (T + |ρ.im|) / |ρ.re - 0|)))
      ≤ rC * (4 * K) * LT := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros, ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖
          * (4 * K) * ((4 + 4 * |Real.log (8 / |ρ.re - 0|)|) * LT) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hd : 0 < |ρ.re - 0| := abs_pos.mpr (by
          have hs := zeta_zeros_critical_strip ρ hρ
          linarith)
        have hnum : 2 * (T + |ρ.im|) ≤ 4 * T := by
          calc
            2 * (T + |ρ.im|) = 2 * T + 2 * |ρ.im| := by ring
            _ ≤ 2 * T + 2 * (N : ℝ) :=
              add_le_add_right (mul_le_mul_of_nonneg_left (him ρ hρ).1 (by norm_num : (0 : ℝ) ≤ 2)) _
            _ ≤ 4 * T := by linarith
        have hfac2 := centered_vert_log_factor_le (d := |ρ.re - 0|)
          (T := 2 * T) hd (by linarith)
        have hlog2T : Real.log (2 * T) ≤ 2 * LT := by
          dsimp [LT]
          rw [Real.log_mul (by norm_num) (ne_of_gt hTpos)]
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ T by linarith)
          linarith
        have hcoefnn : 0 ≤ 2 + 2 * |Real.log (8 / |ρ.re - 0|)| := by positivity
        have hfac' : 2 * Real.log (1 + 2 * (T + |ρ.im|) / |ρ.re - 0|)
            ≤ (4 + 4 * |Real.log (8 / |ρ.re - 0|)|) * LT := by
          calc
            _ ≤ (2 + 2 * |Real.log (8 / |ρ.re - 0|)|) * Real.log (2 * T) := by
              apply le_trans _ hfac2
              apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
              apply Real.log_le_log (by positivity)
              exact add_le_add le_rfl (div_le_div_of_nonneg_right (by nlinarith) hd.le)
            _ ≤ ((2 + 2 * |Real.log (8 / |ρ.re - 0|)|) * 2) * LT := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left hlog2T hcoefnn
            _ = _ := by ring
        have hcoefnn' : 0 ≤ ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ * (4 * K) :=
          mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hKnn)
        calc
          _ = ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ * (4 * K)
              * (2 * Real.log (1 + 2 * (T + |ρ.im|) / |ρ.re - 0|)) := by ring
          _ ≤ ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ * (4 * K)
              * ((4 + 4 * |Real.log (8 / |ρ.re - 0|)|) * LT) :=
            mul_le_mul_of_nonneg_left hfac' hcoefnn'
      _ = (∑ ρ ∈ zetaZeros, ‖-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ *
          (4 + 4 * |Real.log (8 / |ρ.re - 0|)|)) * (4 * K) * LT := by
        conv_rhs => rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ρ hρ
        ring
      _ = rC * (4 * K) * LT := by dsimp [rC]
  have hfull := centeredVertSeg_tildeD31_phi_norm_le N (a := 0) (T := T)
    (by norm_num) (by omega) hTpos.le
    (fun ρ hρ => by
      have hs := zeta_zeros_critical_strip ρ hρ
      linarith)
    (fun ρ hρ => by
      have hs := zeta_zeros_critical_strip ρ hρ
      simp only [Complex.add_re, Complex.one_re]
      linarith)
  have hsum : (eC + zC + rC) * (4 * K) * LT
      ≤ (eC + zC + rC) * (4 * (32 * paramP N * L ^ 2)) * LT := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hK32 (by norm_num))
        (add_nonneg (add_nonneg heCnn hzCnn) hrCnn)) hLTnn
  have hlogT : LT ≤ 5 * L := hlogT
  have hmain : ((eC + zC + rC) * (4 * K) * LT)
      ≤ 5 * centeredVerticalLeftConst / 2 * paramP N * L ^ 3 := by
    calc
      _ ≤ (eC + zC + rC) * (4 * (32 * paramP N * L ^ 2)) * LT := hsum
      _ ≤ (eC + zC + rC) * (4 * (32 * paramP N * L ^ 2)) * (5 * L) := by
        have hfac : 0 ≤ (eC + zC + rC) * (4 * (32 * paramP N * L ^ 2)) :=
          mul_nonneg (add_nonneg (add_nonneg heCnn hzCnn) hrCnn)
            (mul_nonneg (by norm_num)
              (mul_nonneg (mul_nonneg (by norm_num) hPnn) (sq_nonneg L)))
        exact mul_le_mul_of_nonneg_left hlogT hfac
      _ = 5 * centeredVerticalLeftConst / 2 * paramP N * L ^ 3 := by
        dsimp [centeredVerticalLeftConst, eC, zC, rC]
        ring
  calc
    _ ≤ eC * (4 * K) * LT + zC * (4 * K) * LT + rC * (4 * K) * LT := by
      exact hfull.trans (add_le_add (add_le_add hEraw hZ) hR)
    _ = (eC + zC + rC) * (4 * K) * LT := by ring
    _ ≤ _ := hmain

theorem centeredVertical_left_log_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) 0 ((N : ℝ) * logN N)‖
        / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  apply squeeze_zero' ?_ _
    (by
      simpa using (tendsto_paramP_log4_div_N.const_mul (5 * centeredVerticalLeftConst / 2)))
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hM0 : ∀ᶠ N : ℕ in atTop, |M1U (paramP N)| ≤ 1 := by
    have hP : Tendsto (fun N : ℕ => paramP N) atTop atTop := arcCutoff_tendsto_atTop
    have hM0 := M1U_tendsto_zero_real.comp hP
    have h := hM0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [h] with N hN
    have h2 : |M1U (paramP N)| < 1 := by
      have h3 := Metric.mem_ball.mp hN
      rwa [Real.dist_eq, sub_zero] at h3
    exact h2.le
  filter_upwards [horizontal_coeff_bound_eventually, eventually_ge_atTop 3, hM0,
    eventually_two_mul_paramP_sq_lt, vertical_zero_im_eventually] with N hcoef hN hMN hP him
  have hL : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hM : |M1U (paramP N)| ≤ 1 := hMN
  have hLpos : 0 < logN N := by linarith
  have hden : 0 < (N : ℝ) / logN N := div_pos (by positivity) hLpos
  have hbound := centeredVertical_left_norm_le N hN
    (hNT := by nlinarith [Nat.cast_nonneg (α := ℝ) N])
    (hTge := le_refl ((N : ℝ) * logN N))
    (hlogT := by
      rw [Real.log_mul (ne_of_gt (by exact_mod_cast (by omega : 0 < N)))
        (ne_of_gt hLpos)]
      have hLreal : (1 : ℝ) ≤ Real.log (N : ℝ) := by simpa only [logN] using hL
      have hll : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
        Real.log_le_self (by linarith)
      change Real.log (N : ℝ) + Real.log (Real.log (N : ℝ)) ≤ 5 * Real.log (N : ℝ)
      calc
        _ ≤ Real.log (N : ℝ) + Real.log (N : ℝ) := add_le_add le_rfl hll
        _ ≤ _ := by linarith)
    hM hL hP.le
    ⟨hcoef.1, hcoef.2.1, hcoef.2.2.1⟩ him
  calc
    _ ≤ (5 * centeredVerticalLeftConst / 2 * paramP N * (Real.log (N : ℝ)) ^ 3)
        / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hbound hden.le
    _ = (5 * centeredVerticalLeftConst / 2) * (paramP N * logN N ^ 4 / (N : ℝ)) := by
      unfold logN
      field_simp

theorem centeredVertical_left_truncation_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) 0
        ((N : ℝ) ^ (4 + perronEps N))‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  apply squeeze_zero' ?_ _
    (by
      simpa using (tendsto_paramP_log4_div_N.const_mul (5 * centeredVerticalLeftConst / 2)))
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hM0 : ∀ᶠ N : ℕ in atTop, |M1U (paramP N)| ≤ 1 := by
    have hP : Tendsto (fun N : ℕ => paramP N) atTop atTop := arcCutoff_tendsto_atTop
    have hM0 := M1U_tendsto_zero_real.comp hP
    have h := hM0.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [h] with N hN
    have h2 : |M1U (paramP N)| < 1 := by
      have h3 := Metric.mem_ball.mp hN
      rwa [Real.dist_eq, sub_zero] at h3
    exact h2.le
  filter_upwards [horizontal_coeff_bound_eventually, eventually_ge_atTop 3, hM0,
    eventually_two_mul_paramP_sq_lt, vertical_zero_im_eventually,
    eventually_perronEps_pos, eventually_perronEps_lt_one]
    with N hcoef hN hMN hP him heps hepslt
  have hL : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hTge := centeredPerronHeight_ge_Nlog N (by omega) heps.le
  have hNT : (N : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) := by nlinarith
  have hLpos : 0 < logN N := by linarith
  have hden : 0 < (N : ℝ) / logN N := div_pos (by positivity) hLpos
  have hlogT : Real.log ((N : ℝ) ^ (4 + perronEps N)) ≤ 5 * Real.log (N : ℝ) := by
    rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < N))]
    have hLreal : (1 : ℝ) ≤ Real.log (N : ℝ) := by simpa only [logN] using hL
    nlinarith
  have hbound := centeredVertical_left_norm_le N hN
    (T := (N : ℝ) ^ (4 + perronEps N)) (hNT := hNT) (hTge := hTge) (hlogT := hlogT)
    hMN hL hP.le
    ⟨hcoef.1, hcoef.2.1, hcoef.2.2.1⟩ him
  calc
    _ ≤ (5 * centeredVerticalLeftConst / 2 * paramP N * (Real.log (N : ℝ)) ^ 3)
        / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hbound hden.le
    _ = (5 * centeredVerticalLeftConst / 2) * (paramP N * logN N ^ 4 / (N : ℝ)) := by
      unfold logN
      field_simp

theorem centeredTildeD31_phi_vertSeg_shift (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) b T =
      vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) a T
        + horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) T a b
        - horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) (-T) a b
        + (2 * Real.pi * Complex.I : ℂ) *
          (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) := by
  rw [vertSeg_shift, centeredTildeD31_full_residue N h2 h1 hρ h1ρ]

lemma D31_norm_le_of_two_le_re (N : ℕ) (hN : 2 < N) (s : ℂ)
    (hs : 2 ≤ s.re) :
    ‖D31 N s‖ ≤ 64 * (Real.log (N : ℝ)) ^ 4 := by
  change ‖∑ p ∈ D31Idx N, D31Coeff N p * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)‖ ≤ _
  calc
    _ ≤ ∑ p ∈ D31Idx N, ‖D31Coeff N p * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
        (((p.1 + p.2 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hd : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := D31_index_pos N p hp
      have hcp : ‖((p.1 + p.2 : ℕ) : ℂ) ^ (-s)‖ ≤
          (((p.1 + p.2 : ℕ) : ℝ) ^ (-2 : ℝ)) := by
        have hcast : ((p.1 + p.2 : ℕ) : ℂ) = (((p.1 + p.2 : ℕ) : ℝ) : ℂ) := by
          push_cast
          rfl
        have hn := Complex.norm_cpow_eq_rpow_re_of_pos hd
        rw [← hcast] at hn
        rw [hn]
        simp only [Complex.neg_re]
        have hd1 : (1 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp hd))
        exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hcp (norm_nonneg _)
    _ ≤ _ := D31_coeff_norm_sum_inv_sq_le N hN

lemma centeredResiduePhiExt_eq_centeredPerronNum_div (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    centeredResiduePhiExt N s = centeredPerronNum N s / s := by
  rw [centeredResiduePhiExt_eq N hs]
  rfl

lemma D31_mul_centeredPhiExt_eq (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    D31 N s * centeredResiduePhiExt N s = D31 N s * centeredPerronNum N s / s := by
  rw [centeredResiduePhiExt_eq_centeredPerronNum_div N hs]
  ring

lemma vertSeg_D31_centeredPhi (N : ℕ) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) c T =
      I • ∫ t : ℝ in (-T)..T,
        D31 N (c + t * I) * centeredPerronNum N (c + t * I) / (c + t * I) := by
  unfold vertSeg
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  apply D31_mul_centeredPhiExt_eq N
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hc this

lemma centeredPerronPhi_eq_normalized_vertSeg (N : ℕ) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    centeredPerronPhi N c T =
      (1 / (2 * Real.pi * Complex.I : ℂ)) *
        vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) c T := by
  rw [centeredPerronPhi_eq_integral N hc T, vertSeg_D31_centeredPhi N hc T]

lemma differentiable_D31_centeredPhi (N : ℕ) :
    Differentiable ℂ (fun s => D31 N s * centeredResiduePhiExt N s) :=
  (differentiable_D31 N).mul (differentiable_centeredResiduePhiExt N)

lemma rectBoundary_D31_centeredPhi_eq_zero (N : ℕ) (a b T : ℝ) :
    rectBoundary (fun s => D31 N s * centeredResiduePhiExt N s) a b T = 0 := by
  apply rectBoundary_eq_zero_off_countable _ a b T ∅ Set.countable_empty
  · exact (differentiable_D31_centeredPhi N).continuous.continuousOn
  · intro x _
    exact differentiable_D31_centeredPhi N x

lemma centeredTildeD31_phi_edge_integrable (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    IntervalIntegrable
      (fun x : ℝ => tildeD31 N (x + (-T) * I) * centeredResiduePhiExt N (x + (-T) * I)) volume a b ∧
    IntervalIntegrable
      (fun x : ℝ => tildeD31 N (x + T * I) * centeredResiduePhiExt N (x + T * I)) volume a b ∧
    IntervalIntegrable
      (fun t : ℝ => tildeD31 N (b + t * I) * centeredResiduePhiExt N (b + t * I)) volume (-T) T ∧
    IntervalIntegrable
      (fun t : ℝ => tildeD31 N (a + t * I) * centeredResiduePhiExt N (a + t * I)) volume (-T) T := by
  set S : Set ℂ := {s | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧
    (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)} with hS
  have hbot : ∀ x ∈ uIcc a b, (x : ℂ) + (-T) * I ∈ S := by
    intro x _
    have him : ((x : ℂ) + (-T) * I).im = -T := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [h2.2.2.1]
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [h1.2.2.1]
    · intro ρ hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(hρ ρ hm).2.2.1]
    · intro ρ hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(h1ρ ρ hm).2.2.1]
  have htop : ∀ x ∈ uIcc a b, (x : ℂ) + T * I ∈ S := by
    intro x _
    have him : ((x : ℂ) + T * I).im = T := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [h2.2.2.2]
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [h1.2.2.2]
    · intro ρ hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(hρ ρ hm).2.2.2]
    · intro ρ hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(h1ρ ρ hm).2.2.2]
  have hright : ∀ t ∈ uIcc (-T) T, (b : ℂ) + t * I ∈ S := by
    intro t _
    have hre : ((b : ℂ) + t * I).re = b := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [h2.2.1]
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [h1.2.1]
    · intro ρ hm h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [(hρ ρ hm).2.1]
    · intro ρ hm h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [(h1ρ ρ hm).2.1]
  have hleft : ∀ t ∈ uIcc (-T) T, (a : ℂ) + t * I ∈ S := by
    intro t _
    have hre : ((a : ℂ) + t * I).re = a := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [h2.1]
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [h1.1]
    · intro ρ hm h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [(hρ ρ hm).1]
    · intro ρ hm h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [(h1ρ ρ hm).1]
  exact rectBoundary_edge_integrable _ a b T S
    (continuousOn_tildeD31_centeredPhi N) hbot htop hright hleft

set_option maxHeartbeats 2000000 in
theorem centeredD31_sub_tildeD31_residue (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    rectBoundary (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s) a b T =
      -(2 * Real.pi * Complex.I : ℂ) *
        (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) := by
  have hI := centeredTildeD31_phi_edge_integrable N h2 h1 hρ h1ρ
  have hD : IntervalIntegrable
      (fun x : ℝ => D31 N (x + (-T) * I) * centeredResiduePhiExt N (x + (-T) * I)) volume a b ∧
    IntervalIntegrable
      (fun x : ℝ => D31 N (x + T * I) * centeredResiduePhiExt N (x + T * I)) volume a b ∧
    IntervalIntegrable
      (fun t : ℝ => D31 N (b + t * I) * centeredResiduePhiExt N (b + t * I)) volume (-T) T ∧
    IntervalIntegrable
      (fun t : ℝ => D31 N (a + t * I) * centeredResiduePhiExt N (a + t * I)) volume (-T) T := by
    have hc := (differentiable_D31_centeredPhi N).continuous
    exact ⟨(hc.comp (by fun_prop)).intervalIntegrable _ _,
      (hc.comp (by fun_prop)).intervalIntegrable _ _,
      (hc.comp (by fun_prop)).intervalIntegrable _ _,
      (hc.comp (by fun_prop)).intervalIntegrable _ _⟩
  rw [show (fun s => (D31 N s - tildeD31 N s) * centeredResiduePhiExt N s) =
      ((fun s => D31 N s * centeredResiduePhiExt N s)
        - (fun s => tildeD31 N s * centeredResiduePhiExt N s)) from by
    funext s
    simp only [Pi.sub_apply]
    ring]
  rw [rectBoundary_sub _ _ a b T hD.1 hD.2.1 hD.2.2.1 hD.2.2.2
    hI.1 hI.2.1 hI.2.2.1 hI.2.2.2,
    rectBoundary_D31_centeredPhi_eq_zero, centeredTildeD31_full_residue N h2 h1 hρ h1ρ]
  ring

theorem centeredTildeD31_sub_D31_phi_vertSeg_shift (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) b T -
        vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) b T =
      vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) a T -
        vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) a T +
      (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) T a b -
        horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) T a b) -
      (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) (-T) a b -
        horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) (-T) a b) +
      (2 * Real.pi * Complex.I : ℂ) *
        (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) := by
  rw [centeredTildeD31_phi_vertSeg_shift N h2 h1 hρ h1ρ]
  have hD : vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) b T =
      vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) a T +
      horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) T a b -
      horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) (-T) a b := by
    rw [vertSeg_shift, rectBoundary_D31_centeredPhi_eq_zero]
    ring
  rw [hD]
  ring

theorem centeredTildeD31_perron_error_identity (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    (vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) b T -
        vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) b T) /
        (2 * Real.pi * Complex.I : ℂ) =
      (vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) a T -
        vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) a T) /
        (2 * Real.pi * Complex.I : ℂ) +
      (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) T a b -
        horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) T a b) /
        (2 * Real.pi * Complex.I : ℂ) -
      (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) (-T) a b -
        horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) (-T) a b) /
        (2 * Real.pi * Complex.I : ℂ) +
      (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) := by
  have hZ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have h := centeredTildeD31_sub_D31_phi_vertSeg_shift N h2 h1 hρ h1ρ
  calc
    _ = (vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) a T -
          vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) a T +
        (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) T a b -
          horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) T a b) -
        (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) (-T) a b -
          horizSeg (fun s => D31 N s * centeredResiduePhiExt N s) (-T) a b) +
        (2 * Real.pi * Complex.I : ℂ) *
          (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N)) /
        (2 * Real.pi * Complex.I : ℂ) := by rw [h]
    _ = _ := by field_simp

lemma centered_truncation_contour_conditions_eventually
    (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1) :
    ∀ᶠ N : ℕ in atTop,
      ((0 : ℝ) < (2 : ℂ).re ∧ (2 : ℂ).re < 3 ∧
        -((N : ℝ) ^ (4 + perronEps N)) < (2 : ℂ).im ∧
        (2 : ℂ).im < (N : ℝ) ^ (4 + perronEps N)) ∧
      ((0 : ℝ) < (1 : ℂ).re ∧ (1 : ℂ).re < 3 ∧
        -((N : ℝ) ^ (4 + perronEps N)) < (1 : ℂ).im ∧
        (1 : ℂ).im < (N : ℝ) ^ (4 + perronEps N)) ∧
      (∀ ρ ∈ zetaZeros,
        (0 : ℝ) < ρ.re ∧ ρ.re < 3 ∧
        -((N : ℝ) ^ (4 + perronEps N)) < ρ.im ∧
        ρ.im < (N : ℝ) ^ (4 + perronEps N)) ∧
      (∀ ρ ∈ zetaZeros,
        (0 : ℝ) < (1 + ρ).re ∧ (1 + ρ).re < 3 ∧
        -((N : ℝ) ^ (4 + perronEps N)) < (1 + ρ).im ∧
        (1 + ρ).im < (N : ℝ) ^ (4 + perronEps N)) := by
  filter_upwards [eventually_perronEps_pos,
    horizontal_height_eventually, eventually_ge_atTop 3] with N heps hheight hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTpos : (0 : ℝ) < (N : ℝ) ^ (4 + perronEps N) :=
    Real.rpow_pos_of_pos hNpos _
  have hTge := centeredPerronHeight_ge_Nlog N (by omega) heps.le
  have hTN : (N : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) := by
    have hL1 : (1 : ℝ) ≤ logN N := by linarith [hheight.1]
    have hNlog : (N : ℝ) ≤ (N : ℝ) * logN N := by nlinarith
    exact hNlog.trans hTge
  have hrim (x : ℝ) (hx : |x| ≤ (N : ℝ)) :
      -((N : ℝ) ^ (4 + perronEps N)) < x ∧ x < (N : ℝ) ^ (4 + perronEps N) := by
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (0 : ℝ) < 2 ∧ (2 : ℂ).re < 3 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < 0 ∧ 0 < (N : ℝ) ^ (4 + perronEps N)
    exact ⟨by norm_num, by norm_num, by linarith, hTpos⟩
  · change (0 : ℝ) < 1 ∧ (1 : ℂ).re < 3 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < 0 ∧ 0 < (N : ℝ) ^ (4 + perronEps N)
    exact ⟨by norm_num, by norm_num, by linarith, hTpos⟩
  · intro ρ hρ
    have hr := hZ ρ hρ
    refine ⟨?_, ?_, hrim ρ.im (hheight.2.2 ρ hρ).1⟩
    · change (0 : ℝ) < ρ.re
      exact hr.1
    · change ρ.re < (3 : ℝ)
      linarith
  · intro ρ hρ
    have hr := hZ ρ hρ
    refine ⟨?_, ?_, hrim (1 + ρ).im (hheight.2.2 ρ hρ).2⟩
    · change (0 : ℝ) < 1 + ρ.re
      linarith
    · change 1 + ρ.re < (3 : ℝ)
      linarith

theorem centeredTildeD31_perron_error_identity_truncation_eventually
    (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1) :
    ∀ᶠ N : ℕ in atTop,
      (vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) 3
          ((N : ℝ) ^ (4 + perronEps N)) -
        vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) 3
          ((N : ℝ) ^ (4 + perronEps N))) / (2 * Real.pi * Complex.I : ℂ) =
      (vertSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) 0
          ((N : ℝ) ^ (4 + perronEps N)) -
        vertSeg (fun s => D31 N s * centeredResiduePhiExt N s) 0
          ((N : ℝ) ^ (4 + perronEps N))) / (2 * Real.pi * Complex.I : ℂ) +
      (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 3 -
        horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 3) / (2 * Real.pi * Complex.I : ℂ) -
      (horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 3 -
        horizSeg (fun s => D31 N s * centeredResiduePhiExt N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 3) / (2 * Real.pi * Complex.I : ℂ) +
      (centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N) := by
  filter_upwards [centered_truncation_contour_conditions_eventually hZ] with N hc
  rcases hc with ⟨h2, h1, hρ, h1ρ⟩
  exact centeredTildeD31_perron_error_identity N (a := 0) (b := 3)
    (T := (N : ℝ) ^ (4 + perronEps N)) h2 h1 hρ h1ρ

end
