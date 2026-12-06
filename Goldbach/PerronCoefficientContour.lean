import Goldbach.PerronCoefficientKernel

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

set_option maxHeartbeats 2000000

lemma coefficientKernel_edge_integrable (M : ℕ) (c w : ℂ) (k : ℕ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    IntervalIntegrable (fun x : ℝ => c * centeredCoeffPhi M (x + (-T) * I) /
      (x + (-T) * I - w) ^ k) volume a b ∧
    IntervalIntegrable (fun x : ℝ => c * centeredCoeffPhi M (x + T * I) /
      (x + T * I - w) ^ k) volume a b ∧
    IntervalIntegrable (fun t : ℝ => c * centeredCoeffPhi M (b + t * I) /
      (b + t * I - w) ^ k) volume (-T) T ∧
    IntervalIntegrable (fun t : ℝ => c * centeredCoeffPhi M (a + t * I) /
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
  have hfC : ContinuousOn (fun s => c * centeredCoeffPhi M s / (s - w) ^ k) {w}ᶜ := by
    apply ContinuousOn.div
    · exact (continuous_const.mul (differentiable_centeredCoeffPhi M).continuous).continuousOn
    · exact ((continuousOn_id.sub continuousOn_const).pow k)
    · intro s hs
      exact pow_ne_zero k (sub_ne_zero.mpr (by simpa using hs))
  exact rectBoundary_edge_integrable _ a b T {w}ᶜ hfC
    (fun x _ => by simpa using hne_bot x) (fun x _ => by simpa using hne_top x)
    (fun t _ => by simpa using hne_right t) (fun t _ => by simpa using hne_left t)

lemma coefficientSimplePole_summand_residue (M : ℕ) (c w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => c * centeredCoeffPhi M s / (s - w)) a b T =
      (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhi M w) := by
  exact rectBoundary_div_sub_eq_two_pi_I_mul (fun s => c * centeredCoeffPhi M s) w
    ha hb hT1 hT2 ((differentiable_centeredCoeffPhi M).const_mul c)

lemma coefficientDoublePole_summand_residue (M : ℕ) (c w : ℂ) (hw : w ≠ 0)
    {a b T : ℝ} (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => c * centeredCoeffPhi M s / (s - w) ^ 2) a b T =
      (2 * Real.pi * Complex.I : ℂ) * (c * centeredCoeffPhiDeriv M w) := by
  have h := rectBoundary_div_sub_sq_eq_two_pi_I_mul_deriv
    (fun s => c * centeredCoeffPhi M s) w ha hb hT1 hT2
    ((differentiable_centeredCoeffPhi M).const_mul c)
  have hderiv : deriv (fun s => c * centeredCoeffPhi M s) w =
      c * centeredCoeffPhiDeriv M w := by
    simp only [centeredCoeffPhiDeriv, deriv_const_mul_field]
  simpa only [hderiv] using h

noncomputable def coefficientExplicitResidue (N M : ℕ) : ℂ :=
  -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * centeredCoeffPhi M 2
    + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * centeredCoeffPhiDeriv M 2
    + (g0 : ℂ) * centeredCoeffPhi M 1
    + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * centeredCoeffPhiDeriv M 1

noncomputable def coefficientR1 (N M : ℕ) : ℂ :=
  ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
    centeredCoeffPhi M (1 + ρ)

noncomputable def coefficientRhoResidue (N M : ℕ) : ℂ :=
  ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredCoeffPhi M ρ

set_option maxHeartbeats 2000000 in
theorem coefficientExplicitPart_residue (N M : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T) :
    rectBoundary (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) a b T =
      (2 * Real.pi * Complex.I : ℂ) * coefficientExplicitResidue N M := by
  obtain ⟨ha2, hb2, hT12, hT22⟩ := h2
  obtain ⟨ha1, hb1, hT11, hT21⟩ := h1
  set c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) with hc1
  set c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ) with hc2
  set c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) with hc4
  have hI1 := coefficientKernel_edge_integrable M c1 2 1 ha2 hb2 hT12 hT22
  have hI2 := coefficientKernel_edge_integrable M c2 2 2 ha2 hb2 hT12 hT22
  have hI3 := coefficientKernel_edge_integrable M (g0 : ℂ) 1 1 ha1 hb1 hT11 hT21
  have hI4 := coefficientKernel_edge_integrable M c4 1 2 ha1 hb1 hT11 hT21
  simp only [pow_one] at hI1 hI3
  have hcong : rectBoundary (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) a b T
      = rectBoundary (fun s => c1 * centeredCoeffPhi M s / (s - 2)
          + (c2 * centeredCoeffPhi M s / (s - 2) ^ 2
            + ((g0 : ℂ) * centeredCoeffPhi M s / (s - 1)
              + c4 * centeredCoeffPhi M s / (s - 1) ^ 2))) a b T := by
    apply rectBoundary_congr <;> intro x _ <;>
      simp only [tildeD31_explicitPart, hc1, hc2, hc4, div_eq_mul_inv, mul_inv_rev, mul_pow] <;>
      ring
  rw [hcong]
  change rectBoundary ((fun s => c1 * centeredCoeffPhi M s / (s - 2))
    + (fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2
      + ((g0 : ℂ) * centeredCoeffPhi M s / (s - 1)
        + c4 * centeredCoeffPhi M s / (s - 1) ^ 2))) a b T = _
  rw [rectBoundary_add (fun s => c1 * centeredCoeffPhi M s / (s - 2))
      (fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2
        + ((g0 : ℂ) * centeredCoeffPhi M s / (s - 1)
          + c4 * centeredCoeffPhi M s / (s - 1) ^ 2)) a b T
      hI1.1 hI1.2.1 hI1.2.2.1 hI1.2.2.2
      (hI2.1.add (hI3.1.add hI4.1)) (hI2.2.1.add (hI3.2.1.add hI4.2.1))
      (hI2.2.2.1.add (hI3.2.2.1.add hI4.2.2.1)) (hI2.2.2.2.add (hI3.2.2.2.add hI4.2.2.2))]
  change rectBoundary (fun s => c1 * centeredCoeffPhi M s / (s - 2)) a b T +
    rectBoundary ((fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2)
      + (fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1)
        + c4 * centeredCoeffPhi M s / (s - 1) ^ 2)) a b T = _
  rw [rectBoundary_add (fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2)
      (fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1)
        + c4 * centeredCoeffPhi M s / (s - 1) ^ 2) a b T
      hI2.1 hI2.2.1 hI2.2.2.1 hI2.2.2.2
      (hI3.1.add hI4.1) (hI3.2.1.add hI4.2.1)
      (hI3.2.2.1.add hI4.2.2.1) (hI3.2.2.2.add hI4.2.2.2)]
  change rectBoundary (fun s => c1 * centeredCoeffPhi M s / (s - 2)) a b T +
    (rectBoundary (fun s => c2 * centeredCoeffPhi M s / (s - 2) ^ 2) a b T +
    rectBoundary ((fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1))
      + (fun s => c4 * centeredCoeffPhi M s / (s - 1) ^ 2)) a b T) = _
  rw [rectBoundary_add (fun s => (g0 : ℂ) * centeredCoeffPhi M s / (s - 1))
      (fun s => c4 * centeredCoeffPhi M s / (s - 1) ^ 2) a b T
      hI3.1 hI3.2.1 hI3.2.2.1 hI3.2.2.2 hI4.1 hI4.2.1 hI4.2.2.1 hI4.2.2.2]
  rw [hc1, hc2, hc4,
    coefficientSimplePole_summand_residue M c1 2 ha2 hb2 hT12 hT22,
    coefficientDoublePole_summand_residue M c2 2 (by norm_num) ha2 hb2 hT12 hT22,
    coefficientSimplePole_summand_residue M (g0 : ℂ) 1 ha1 hb1 hT11 hT21,
    coefficientDoublePole_summand_residue M c4 1 (by norm_num) ha1 hb1 hT11 hT21]
  simp only [coefficientExplicitResidue, hc1, hc2, hc4]
  ring

theorem coefficientRhoLayer_residue (N M : ℕ) {a b T : ℝ}
    (hstr : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T) :
    rectBoundary (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) a b T =
      (2 * Real.pi * Complex.I : ℂ) * coefficientRhoResidue N M := by
  have hcong : rectBoundary (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) a b T
      = rectBoundary (fun s => ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
          centeredCoeffPhi M s / (s - ρ)) a b T := by
    apply rectBoundary_congr <;> intro x _ <;>
      simp only [tildeD31_rhoLayer, Finset.sum_apply, Pi.mul_apply, div_eq_mul_inv, Finset.sum_mul]
    all_goals
      apply Finset.sum_congr rfl
      intro ρ hρ
      ring
  have hI : ∀ ρ ∈ zetaZeros,
      IntervalIntegrable (fun x : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredCoeffPhi M (x + (-T) * I) / (x + (-T) * I - ρ)) volume a b ∧
      IntervalIntegrable (fun x : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredCoeffPhi M (x + T * I) / (x + T * I - ρ)) volume a b ∧
      IntervalIntegrable (fun t : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredCoeffPhi M (b + t * I) / (b + t * I - ρ)) volume (-T) T ∧
      IntervalIntegrable (fun t : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredCoeffPhi M (a + t * I) / (a + t * I - ρ)) volume (-T) T := by
    intro ρ hρ
    obtain ⟨ha, hb, hT1, hT2⟩ := hstr ρ hρ
    simpa only [pow_one] using
      coefficientKernel_edge_integrable M (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) ρ 1
        ha hb hT1 hT2
  rw [hcong, rectBoundary_finset_sum zetaZeros
      (fun ρ s => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredCoeffPhi M s / (s - ρ)) a b T
      (fun ρ hρ => (hI ρ hρ).1) (fun ρ hρ => (hI ρ hρ).2.1)
      (fun ρ hρ => (hI ρ hρ).2.2.1) (fun ρ hρ => (hI ρ hρ).2.2.2)]
  have hterm : ∀ ρ ∈ zetaZeros,
      rectBoundary (fun s => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredCoeffPhi M s / (s - ρ)) a b T =
      (2 * Real.pi * Complex.I : ℂ) *
        ((-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredCoeffPhi M ρ) := by
    intro ρ hρ
    obtain ⟨ha, hb, hT1, hT2⟩ := hstr ρ hρ
    exact coefficientSimplePole_summand_residue M _ ρ ha hb hT1 hT2
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rfl

theorem coefficientZeroLayer_residue (N M : ℕ) {a b T : ℝ}
    (hstr : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    rectBoundary (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) a b T =
      (2 * Real.pi * Complex.I : ℂ) * coefficientR1 N M := by
  have hcong : rectBoundary (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) a b T
      = rectBoundary (fun s => ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
            centeredCoeffPhi M s / (s - (1 + ρ))) a b T := by
    apply rectBoundary_congr <;> intro x _ <;>
      simp only [tildeD31_zeroLayer, Finset.sum_apply, Pi.mul_apply, div_eq_mul_inv, Finset.sum_mul]
    all_goals
      apply Finset.sum_congr rfl
      intro ρ hρ
      ring
  have hI : ∀ ρ ∈ zetaZeros,
      IntervalIntegrable (fun x : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredCoeffPhi M (x + (-T) * I) / (x + (-T) * I - (1 + ρ))) volume a b ∧
      IntervalIntegrable (fun x : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredCoeffPhi M (x + T * I) / (x + T * I - (1 + ρ))) volume a b ∧
      IntervalIntegrable (fun t : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredCoeffPhi M (b + t * I) / (b + t * I - (1 + ρ))) volume (-T) T ∧
      IntervalIntegrable (fun t : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredCoeffPhi M (a + t * I) / (a + t * I - (1 + ρ))) volume (-T) T := by
    intro ρ hρ
    obtain ⟨ha, hb, hT1, hT2⟩ := hstr ρ hρ
    simpa only [pow_one] using coefficientKernel_edge_integrable M
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (1 + ρ) 1 ha hb hT1 hT2
  rw [hcong, rectBoundary_finset_sum zetaZeros
      (fun ρ s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredCoeffPhi M s / (s - (1 + ρ))) a b T
      (fun ρ hρ => (hI ρ hρ).1) (fun ρ hρ => (hI ρ hρ).2.1)
      (fun ρ hρ => (hI ρ hρ).2.2.1) (fun ρ hρ => (hI ρ hρ).2.2.2)]
  have hterm : ∀ ρ ∈ zetaZeros,
      rectBoundary (fun s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredCoeffPhi M s / (s - (1 + ρ))) a b T =
      (2 * Real.pi * Complex.I : ℂ) *
        (((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * centeredCoeffPhi M (1 + ρ)) := by
    intro ρ hρ
    obtain ⟨ha, hb, hT1, hT2⟩ := hstr ρ hρ
    exact coefficientSimplePole_summand_residue M _ (1 + ρ) ha hb hT1 hT2
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rfl

lemma continuousOn_tildeD31_coefficientPhi (N M : ℕ) :
    ContinuousOn (fun s => tildeD31 N s * centeredCoeffPhi M s)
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
  exact (htilde.mul (differentiable_centeredCoeffPhi M s)).continuousAt.continuousWithinAt

lemma continuousOn_explicitPart_coefficientPhi (N M : ℕ) :
    ContinuousOn (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s)
      {s : ℂ | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)} := by
  intro s hs
  exact ((differentiableAt_explicitPart N s hs.1 hs.2.1).mul
    (differentiable_centeredCoeffPhi M s)).continuousAt.continuousWithinAt

lemma continuousOn_zeroLayer_coefficientPhi (N M : ℕ) :
    ContinuousOn (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s)
      {s : ℂ | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)} := by
  intro s hs
  exact ((differentiableAt_zeroLayer N s hs.2.2.2).mul
    (differentiable_centeredCoeffPhi M s)).continuousAt.continuousWithinAt

lemma continuousOn_rhoLayer_coefficientPhi (N M : ℕ) :
    ContinuousOn (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s)
      {s : ℂ | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)} := by
  intro s hs
  exact ((differentiableAt_rhoLayer N s hs.2.2.1).mul
    (differentiable_centeredCoeffPhi M s)).continuousAt.continuousWithinAt

lemma coefficientResidue_eq (N M : ℕ) :
    coefficientExplicitResidue N M + coefficientR1 N M + coefficientRhoResidue N M =
      centeredCoeffPhiResidue N M := by
  unfold coefficientExplicitResidue coefficientR1 coefficientRhoResidue centeredCoeffPhiResidue
  ring

set_option maxHeartbeats 3000000 in
theorem centeredCoeffPhi_tildeD31_full_residue (N M : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    rectBoundary (fun s => tildeD31 N s * centeredCoeffPhi M s) a b T =
      (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N M := by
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
    (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) a b T S
    (continuousOn_explicitPart_coefficientPhi N M) hbot htop hright hleft
  have hIzero := rectBoundary_edge_integrable
    (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s) a b T S
    (continuousOn_zeroLayer_coefficientPhi N M) hbot htop hright hleft
  have hIrho := rectBoundary_edge_integrable
    (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) a b T S
    (continuousOn_rhoLayer_coefficientPhi N M) hbot htop hright hleft
  have hcong : rectBoundary (fun s => tildeD31 N s * centeredCoeffPhi M s) a b T =
      rectBoundary ((fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s)
        + (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s
          + tildeD31_rhoLayer N s * centeredCoeffPhi M s)) a b T := by
    apply rectBoundary_congr <;> intro s _ <;>
      simp only [Pi.add_apply] <;> rw [tildeD31_layer_decomp] <;> ring
  rw [hcong, rectBoundary_add
    (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s)
    (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s
      + tildeD31_rhoLayer N s * centeredCoeffPhi M s) a b T
    hIexp.1 hIexp.2.1 hIexp.2.2.1 hIexp.2.2.2
    (hIzero.1.add hIrho.1) (hIzero.2.1.add hIrho.2.1)
    (hIzero.2.2.1.add hIrho.2.2.1) (hIzero.2.2.2.add hIrho.2.2.2)]
  change rectBoundary (fun s => tildeD31_explicitPart N s * centeredCoeffPhi M s) a b T +
    rectBoundary ((fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s)
      + (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s)) a b T = _
  rw [rectBoundary_add
    (fun s => tildeD31_zeroLayer N s * centeredCoeffPhi M s)
    (fun s => tildeD31_rhoLayer N s * centeredCoeffPhi M s) a b T
    hIzero.1 hIzero.2.1 hIzero.2.2.1 hIzero.2.2.2
    hIrho.1 hIrho.2.1 hIrho.2.2.1 hIrho.2.2.2,
    coefficientExplicitPart_residue N M h2 h1, coefficientZeroLayer_residue N M h1ρ,
    coefficientRhoLayer_residue N M hρ, ← coefficientResidue_eq]
  ring

lemma centeredCoeffPhi_tildeD31_truncation_eq (N M : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) b T =
      (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N M -
        horizSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) (-T) a b +
      horizSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) T a b +
      vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) a T := by
  rw [vertSeg_shift, centeredCoeffPhi_tildeD31_full_residue N M h2 h1 hρ h1ρ]
  ring

theorem centeredCoeffPhi_tildeD31_truncation_eq_paper (N M : ℕ) (hN : 2 < N)
    (heps : 0 < perronEps N) :
    let b := 2 + perronEps N / 2
    let T := (N : ℝ) ^ (4 + perronEps N)
    vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) b T =
      (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N M -
        horizSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) (-T) (-Real.sqrt T) b +
      horizSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) T (-Real.sqrt T) b +
      vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) (-Real.sqrt T) T := by
  dsimp only
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN4nat : (3 : ℝ) ^ 4 ≤ (N : ℝ) ^ 4 := by gcongr
  norm_num at hN4nat
  have hN4 : (N : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) ^ (4 + perronEps N) := by
    calc
      (N : ℝ) ^ (4 : ℕ) = (N : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast N 4).symm
      _ ≤ (N : ℝ) ^ (4 + perronEps N) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hT40 : 40 ≤ (N : ℝ) ^ (4 + perronEps N) := by linarith
  have hTpos : 0 < (N : ℝ) ^ (4 + perronEps N) := by linarith
  have hsqrt2 : 2 ≤ Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) := by
    have h := Real.sqrt_le_sqrt (by linarith : (4 : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N))
    norm_num at h
    exact h
  have hb2 : (2 : ℂ).re < 2 + perronEps N / 2 := by
    norm_num
    linarith
  have hb1 : (1 : ℂ).re < 2 + perronEps N / 2 := by
    norm_num
    linarith
  have ha2 : -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < (2 : ℂ).re := by
    norm_num
    linarith
  have ha1 : -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < (1 : ℂ).re := by
    norm_num
    linarith
  have h2 : -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < (2 : ℂ).re ∧
      (2 : ℂ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < (2 : ℂ).im ∧
      (2 : ℂ).im < (N : ℝ) ^ (4 + perronEps N) := by
    refine ⟨ha2, hb2, ?_, ?_⟩ <;> norm_num <;> linarith
  have h1 : -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < (1 : ℂ).re ∧
      (1 : ℂ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < (1 : ℂ).im ∧
      (1 : ℂ).im < (N : ℝ) ^ (4 + perronEps N) := by
    refine ⟨ha1, hb1, ?_, ?_⟩ <;> norm_num <;> linarith
  have hρ : ∀ ρ ∈ zetaZeros,
      -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < ρ.re ∧
      ρ.re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < ρ.im ∧
      ρ.im < (N : ℝ) ^ (4 + perronEps N) := by
    intro ρ hρmem
    have hstrip := zetaZeros_strip ρ hρmem
    have hheight := zetaZeros_im_abs_le_trunc hρmem
    have hheight' : |ρ.im| < (N : ℝ) ^ (4 + perronEps N) := by
      rw [zetaTruncRadius] at hheight
      linarith
    exact ⟨by linarith, by norm_num; linarith, by linarith [neg_abs_le ρ.im],
      by linarith [le_abs_self ρ.im]⟩
  have h1ρ : ∀ ρ ∈ zetaZeros,
      -Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) < (1 + ρ).re ∧
      (1 + ρ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < (1 + ρ).im ∧
      (1 + ρ).im < (N : ℝ) ^ (4 + perronEps N) := by
    intro ρ hρmem
    have hstrip := zetaZeros_strip ρ hρmem
    have hheight := zetaZeros_im_abs_le_trunc hρmem
    have hheight' : |ρ.im| < (N : ℝ) ^ (4 + perronEps N) := by
      rw [zetaTruncRadius] at hheight
      linarith
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    exact ⟨by linarith, by linarith, by linarith [neg_abs_le ρ.im],
      by linarith [le_abs_self ρ.im]⟩
  exact centeredCoeffPhi_tildeD31_truncation_eq N M h2 h1 hρ h1ρ

theorem centeredCoeffPhi_tildeD31_contour_remainder_tendsto_zero (M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun N : ℕ =>
      ‖-(horizSeg (fun s => tildeD31 N s * centeredCoeffPhi M s)
            (-((N : ℝ) ^ (4 + perronEps N))) (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N)))
            (2 + perronEps N / 2)) +
          horizSeg (fun s => tildeD31 N s * centeredCoeffPhi M s)
            ((N : ℝ) ^ (4 + perronEps N)) (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N)))
            (2 + perronEps N / 2) +
          vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s)
            (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) ((N : ℝ) ^ (4 + perronEps N))‖ /
        ((N : ℝ) / Real.log (N : ℝ))) atTop (nhds 0) := by
  have hprev := centeredCoeffPhi_tildeD31_truncation_tendsto_zero M hM
  apply hprev.congr'
  filter_upwards [eventually_gt_atTop (2 : ℕ), eventually_perronEps_pos] with N hN heps
  have heq : vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s)
        (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) -
        (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N M =
      -(horizSeg (fun s => tildeD31 N s * centeredCoeffPhi M s)
          (-((N : ℝ) ^ (4 + perronEps N))) (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N)))
          (2 + perronEps N / 2)) +
        horizSeg (fun s => tildeD31 N s * centeredCoeffPhi M s)
          ((N : ℝ) ^ (4 + perronEps N)) (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N)))
          (2 + perronEps N / 2) +
        vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s)
          (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) ((N : ℝ) ^ (4 + perronEps N)) := by
    rw [centeredCoeffPhi_tildeD31_truncation_eq_paper N M hN heps]
    ring
  rw [heq]

end
