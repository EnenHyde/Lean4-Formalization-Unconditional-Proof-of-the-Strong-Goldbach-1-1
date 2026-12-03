import Goldbach.Definitions
import Goldbach.Chapter17_Ramanujan
import Goldbach.Chapter18_PoleCancellation
import Goldbach.Chapter19_ZeroResidual
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Chapter 20: Five-Piece Decomposition of the Sum of Double Zeros and Theorem 20.5

Objects of Chapter 20: the canonical form of T1 and the equivalence chain
(§18A.0), the Beta convolution identity (Proposition 20.1), the
difference-quotient correspondence (Proposition 20.2), the
truncation-correction identity (Proposition 20.3), the edge identity
(Proposition 20.4), and Theorem 20.5 (T1 = o(N), proved in §18A.6).
-/

open scoped BigOperators

noncomputable section

/-- `R₂^{sum} := Σ_{ρ₁,ρ₂} m₁m₂ (Γ(ρ₁)Γ(ρ₂)/Γ(ρ₁+ρ₂)) Φ(ρ₁+ρ₂)` (Prop 20.1, sum-spectrum residue sum) -/
noncomputable def R2sum (N : ℕ) : ℂ :=
  ∑ ρ1 ∈ zetaZeros, ∑ ρ2 ∈ zetaZeros,
    ((zetaZeroMult ρ1 : ℂ) * (zetaZeroMult ρ2 : ℂ))
      * (Complex.Gamma ρ1 * Complex.Gamma ρ2 / Complex.Gamma (ρ1 + ρ2))
      * residuePhi N (ρ1 + ρ2)

/-- `T₀ = Σ_{ρ₁,ρ₂} m₁m₂ Σ_k κ(k) ∫₀¹ u^{ρ₁-1}(N+k-u)^{ρ₂-1} du` (layer 0, Prop 20.1) -/
noncomputable def T0piece (N : ℕ) : ℂ :=
  ∑ ρ1 ∈ zetaZeros, ∑ ρ2 ∈ zetaZeros,
    ((zetaZeroMult ρ1 : ℂ) * (zetaZeroMult ρ2 : ℂ))
      * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
          (kappa N k : ℂ) *
            ∫ u in (0 : ℝ)..1,
              (u : ℂ) ^ (ρ1 - 1) * (((N : ℂ) + (k : ℂ) - (u : ℂ)) ^ (ρ2 - 1))

/-- `T₁ = Σ_{ρ₁,ρ₂} m₁m₂ Σ_k κ(k) ∫₁^{N+k} u^{ρ₁-1}(N+k-u)^{ρ₂-1} du` (main segment, Prop 20.1) -/
noncomputable def T1piece (N : ℕ) : ℂ :=
  ∑ ρ1 ∈ zetaZeros, ∑ ρ2 ∈ zetaZeros,
    ((zetaZeroMult ρ1 : ℂ) * (zetaZeroMult ρ2 : ℂ))
      * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
          (kappa N k : ℂ) *
            ∫ u in (1 : ℝ)..((N : ℝ) + (k : ℝ)),
              (u : ℂ) ^ (ρ1 - 1) * (((N : ℂ) + (k : ℂ) - (u : ℂ)) ^ (ρ2 - 1))

/-- Truncation-correction term `R₂^{diff,off} = Σ_{ρ₁≠ρ₂} m₁m₂/(ρ₁−ρ₂)·[Φ(ρ₁)−Φ(ρ₂)]`
(original §20.3 Prop 20.3 / §20.4 Prop 20.4, L2952/L2958). -/
noncomputable def R2diff_off (N : ℕ) : ℂ :=
  ∑ ρ1 ∈ zetaZeros, ∑ ρ2 ∈ zetaZeros.filter (fun ρ2 => ρ2 ≠ ρ1),
    (zetaZeroMult ρ1 : ℂ) * (zetaZeroMult ρ2 : ℂ) *
      (residuePhi N ρ1 - residuePhi N ρ2) / (ρ1 - ρ2)

/-- `R₂^{diff,diag} = Σ_ρ m_ρ² Φ'(ρ)` (B4; `Φ'` is given by `residuePhiDeriv`) -/
noncomputable def R2diff_diag (N : ℕ) : ℂ :=
  ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) ^ 2) * residuePhiDeriv N ρ

/-- `L₃^{reg}(ρ)`: analytic continuation of the Dirichlet series of `L₃` at the zeros (opaque data) -/
opaque L3reg : ℕ → ℂ → ℂ

/-- `R₂^{diff,reg} = −Σ_ρ 2 m_ρ L₃^{reg}(ρ) Φ(ρ)` (B5) -/
noncomputable def R2diff_reg (N : ℕ) : ℂ :=
  ∑ ρ ∈ zetaZeros, (-(2 : ℂ)) * (zetaZeroMult ρ : ℂ) * L3reg N ρ * residuePhi N ρ

/-- The difference-frequency residue sum R2^{diff} = R2^{diff,off} + R2^{diff,diag} + R2^{diff,reg} (Theorem 19.4b). -/
def R2diff (N : ℕ) : ℂ := R2diff_off N + R2diff_diag N + R2diff_reg N

/-- The boundary-layer object edge = R2^{sum} - R2^{diff} (Proposition 20.4). -/
def edgePiece (N : ℕ) : ℂ := R2sum N - R2diff N

/-- Complex powers of positive reals multiply: `(↑(M·t))^z = (↑M)^z · (↑t)^z` (`M > 0`, `t > 0`) -/
lemma ofReal_mul_cpow (M t : ℝ) (hM : 0 < M) (ht : 0 < t) (z : ℂ) :
    (((M * t : ℝ)) : ℂ) ^ z = (M : ℂ) ^ z * (t : ℂ) ^ z := by
  have hMt : (0:ℝ) < M * t := mul_pos hM ht
  have hlog : Complex.log ((M:ℂ) * (t:ℂ)) = Complex.log (M:ℂ) + Complex.log (t:ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_log hMt.le, ← Complex.ofReal_log hM.le,
      ← Complex.ofReal_log ht.le, ← Complex.ofReal_add, Real.log_mul hM.ne' ht.ne']
  rw [Complex.cpow_def, Complex.cpow_def, Complex.cpow_def]
  simp only [Complex.ofReal_eq_zero, hM.ne', ht.ne', hMt.ne', if_false]
  rw [Complex.ofReal_mul, hlog, add_mul, Complex.exp_add]
/-- Pointwise identity (`0 < v < 1`): `(Mv)^{a−1}(M−Mv)^{b−1} = M^{a+b−2}·v^{a−1}(1−v)^{b−1}`. -/
lemma beta_pointwise (M : ℝ) (hM : 0 < M) (a b : ℂ) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    (((M*v : ℝ)) : ℂ)^(a-1) * ((M:ℂ) - (((M*v : ℝ)) : ℂ))^(b-1)
      = (M:ℂ)^(a+b-2) * ((v:ℂ)^(a-1) * (1 - (v:ℂ))^(b-1)) := by
  have hMne : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 : (((M*v : ℝ)) : ℂ)^(a-1) = (M:ℂ)^(a-1) * (v:ℂ)^(a-1) :=
    ofReal_mul_cpow M v hM hv0 (a-1)
  have hM1v : 0 < 1 - v := by linarith
  have hsub : (M:ℂ) - (((M*v : ℝ)) : ℂ) = (((M*(1-v) : ℝ)) : ℂ) := by push_cast; ring
  have h2 : (((M*(1-v) : ℝ)) : ℂ)^(b-1) = (M:ℂ)^(b-1) * (((1-v : ℝ)) : ℂ)^(b-1) :=
    ofReal_mul_cpow M (1-v) hM hM1v (b-1)
  rw [h1, hsub, h2]
  have h3 : (M:ℂ)^(a-1) * (M:ℂ)^(b-1) = (M:ℂ)^(a+b-2) := by
    rw [← Complex.cpow_add _ _ hMne]
    congr 1
    ring
  calc (M:ℂ)^(a-1) * (v:ℂ)^(a-1) * ((M:ℂ)^(b-1) * (((1-v : ℝ)) : ℂ)^(b-1))
      = ((M:ℂ)^(a-1) * (M:ℂ)^(b-1)) * ((v:ℂ)^(a-1) * (((1-v : ℝ)) : ℂ)^(b-1)) := by ring
    _ = (M:ℂ)^(a+b-2) * ((v:ℂ)^(a-1) * (1 - (v:ℂ))^(b-1)) := by
        rw [h3]
        congr 2
        push_cast
        ring

/-- Core of original Prop 20.1: `∫₀^M u^{a−1}(M−u)^{b−1}du = M^{a+b−1}·B(a,b)`. -/
lemma beta_integral_cpow (M : ℝ) (hM : 0 < M) (a b : ℂ) :
    ∫ u in (0:ℝ)..M, (u:ℂ)^(a-1) * ((M:ℂ) - (u:ℂ))^(b-1)
      = (M:ℂ)^(a+b-1) * Complex.betaIntegral a b := by
  have hMne : M ≠ 0 := hM.ne'
  have hMneC : (M:ℂ) ≠ 0 := by exact_mod_cast hMne
  have hsub : ∫ u in (0:ℝ)..M, (u:ℂ)^(a-1) * ((M:ℂ) - (u:ℂ))^(b-1)
      = M • ∫ v in (0:ℝ)..1, (((M*v : ℝ)) : ℂ)^(a-1) * ((M:ℂ) - (((M*v : ℝ)) : ℂ))^(b-1) := by
    have h := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1) (c := M)
      (f := fun u : ℝ => (u:ℂ)^(a-1) * ((M:ℂ) - (u:ℂ))^(b-1)) hMne
    simp only [mul_zero, mul_one] at h
    rw [h, smul_inv_smul₀ hMne]
  rw [hsub]
  have hcongr : ∫ v in (0:ℝ)..1, (((M*v : ℝ)) : ℂ)^(a-1) * ((M:ℂ) - (((M*v : ℝ)) : ℂ))^(b-1)
      = ∫ v in (0:ℝ)..1, (M:ℂ)^(a+b-2) * ((v:ℂ)^(a-1) * (1 - (v:ℂ))^(b-1)) := by
    apply intervalIntegral.integral_congr_ae
    have h0 : ∀ᵐ v : ℝ ∂(MeasureTheory.volume), v ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simp
    have h1 : ∀ᵐ v : ℝ ∂(MeasureTheory.volume), v ≠ 1 := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [h0, h1] with v hv0 hv1 hvIoc
    simp only [Set.mem_uIoc, min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)] at hvIoc
    rcases hvIoc with ⟨hvpos, hvle⟩ | ⟨hbad1, hbad2⟩
    · exact beta_pointwise M hM a b hvpos (lt_of_le_of_ne hvle hv1)
    · linarith
  rw [hcongr]
  rw [intervalIntegral.integral_const_mul]
  rw [Complex.betaIntegral]
  rw [Complex.real_smul]
  have hpow : (M:ℂ)^(a+b-2) * (M:ℂ) = (M:ℂ)^(a+b-1) := by
    nth_rewrite 2 [show (M:ℂ) = (M:ℂ)^(1:ℂ) from (Complex.cpow_one _).symm]
    rw [← Complex.cpow_add _ _ hMneC]
    congr 1
    ring
  calc (M:ℂ) * ((M:ℂ)^(a+b-2) * ∫ x in (0:ℝ)..1, (x:ℂ)^(a-1) * (1 - (x:ℂ))^(b-1))
      = ((M:ℂ)^(a+b-2) * (M:ℂ)) * ∫ x in (0:ℝ)..1, (x:ℂ)^(a-1) * (1 - (x:ℂ))^(b-1) := by ring
    _ = (M:ℂ)^(a+b-1) * ∫ x in (0:ℝ)..1, (x:ℂ)^(a-1) * (1 - (x:ℂ))^(b-1) := by rw [hpow]

/-- Integrand of the split Beta integral (auxiliary). -/
private def betaF (M : ℝ) (a b : ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ (a - 1) * (((M : ℂ) - (u : ℂ)) ^ (b - 1))

/-- The integrand of `betaIntegral` in the `1 - t` form (auxiliary). -/
private def betaG (a b : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (a - 1) * ((1 : ℂ) - (t : ℂ)) ^ (b - 1)

private lemma betaG_eq_betaIntegral_integrand (a b : ℂ) :
    betaG a b = fun t : ℝ => (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1) := rfl

open MeasureTheory Complex in
/-- **Beta integral split at 1**:
`∫₀¹ + ∫₁^M u^{a-1}(M-u)^{b-1} = M^{a+b-1}·B(a,b)` for `1 < M`, `Re a, Re b > 0`.
This is the analytic core of Proposition 20.1. -/
lemma beta_integral_split (M : ℝ) (hM1 : 1 < M) (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    (∫ u in (0 : ℝ)..1, betaF M a b u) + (∫ u in (1 : ℝ)..M, betaF M a b u)
      = (M : ℂ) ^ (a + b - 1) * Complex.betaIntegral a b := by
  have hM : 0 < M := lt_trans zero_lt_one hM1
  have hMne : M ≠ 0 := ne_of_gt hM
  have hMneC : (M : ℂ) ≠ 0 := by exact_mod_cast hMne
  have hMinv_pos : 0 < M⁻¹ := inv_pos.mpr hM
  have hMinv_lt : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM1
  have hMinv_le : M⁻¹ ≤ 1 := le_of_lt hMinv_lt
  have hMM : M * M⁻¹ = 1 := mul_inv_cancel₀ hMne
  have hpow : (M : ℂ) * (M : ℂ) ^ (a + b - 2) = (M : ℂ) ^ (a + b - 1) := by
    nth_rewrite 1 [show (M : ℂ) = (M : ℂ) ^ (1 : ℂ) from (Complex.cpow_one _).symm]
    rw [← Complex.cpow_add _ _ hMneC]
    congr 1; ring
  have hae : ∀ᵐ x : ℝ ∂(MeasureTheory.volume), x ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simp
  have hae1 : ∀ᵐ x : ℝ ∂(MeasureTheory.volume), x ≠ 1 := by
    rw [MeasureTheory.ae_iff]; simp
  -- **(1) T0: substitute u = M t on (0,1)**
  have hT0 : ∫ u in (0 : ℝ)..1, betaF M a b u
      = (M : ℂ) ^ (a + b - 1) * ∫ t in (0 : ℝ)..M⁻¹, betaG a b t := by
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := M⁻¹) (c := M)
      (f := betaF M a b) hMne
    simp only [mul_zero, hMM] at hsub
    have hpt : ∫ x in (0 : ℝ)..M⁻¹, betaF M a b (M * x)
        = (M : ℂ) ^ (a + b - 2) * ∫ x in (0 : ℝ)..M⁻¹, betaG a b x := by
      have h1 : ∫ x in (0 : ℝ)..M⁻¹, betaF M a b (M * x)
          = ∫ x in (0 : ℝ)..M⁻¹, ((M : ℂ) ^ (a + b - 2)) * betaG a b x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hae] with x hx0 hxmem
        rw [Set.uIoc_of_le (le_of_lt hMinv_pos)] at hxmem
        have hxpos : 0 < x := hxmem.1
        have hxlt : x < 1 := lt_of_le_of_lt hxmem.2 hMinv_lt
        exact beta_pointwise M hM a b hxpos hxlt
      rw [h1, intervalIntegral.integral_const_mul]
    have hB : ∫ u in (0 : ℝ)..1, betaF M a b u
        = M • ∫ x in (0 : ℝ)..M⁻¹, betaF M a b (M * x) := by
      calc ∫ u in (0 : ℝ)..1, betaF M a b u
          = M • (M⁻¹ • ∫ u in (0 : ℝ)..1, betaF M a b u) := by
              rw [smul_smul, hMM, one_smul]
        _ = M • (∫ x in (0 : ℝ)..M⁻¹, betaF M a b (M * x)) := by
              rw [show M⁻¹ • ∫ u in (0 : ℝ)..1, betaF M a b u
                    = ∫ x in (0 : ℝ)..M⁻¹, betaF M a b (M * x) from hsub.symm]
    rw [hB, hpt, Complex.real_smul, ← mul_assoc, hpow]
  -- **(2) T1: substitute u = M t on (1,M)**
  have hT1 : ∫ u in (1 : ℝ)..M, betaF M a b u
      = (M : ℂ) ^ (a + b - 1) * ∫ t in M⁻¹..1, betaG a b t := by
    have hsub := intervalIntegral.integral_comp_mul_left (a := M⁻¹) (b := (1 : ℝ)) (c := M)
      (f := betaF M a b) hMne
    simp only [hMM, mul_one] at hsub
    have hpt : ∫ x in M⁻¹..1, betaF M a b (M * x)
        = (M : ℂ) ^ (a + b - 2) * ∫ x in M⁻¹..1, betaG a b x := by
      have h1 : ∫ x in M⁻¹..1, betaF M a b (M * x)
          = ∫ x in M⁻¹..1, ((M : ℂ) ^ (a + b - 2)) * betaG a b x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hae1] with x hx1 hxmem
        rw [Set.uIoc_of_le hMinv_le] at hxmem
        have hxpos : 0 < x := lt_trans hMinv_pos hxmem.1
        have hxlt : x < 1 := lt_of_le_of_ne hxmem.2 hx1
        exact beta_pointwise M hM a b hxpos hxlt
      rw [h1, intervalIntegral.integral_const_mul]
    have hB : ∫ u in (1 : ℝ)..M, betaF M a b u
        = M • ∫ x in M⁻¹..1, betaF M a b (M * x) := by
      calc ∫ u in (1 : ℝ)..M, betaF M a b u
          = M • (M⁻¹ • ∫ u in (1 : ℝ)..M, betaF M a b u) := by
              rw [smul_smul, hMM, one_smul]
        _ = M • (∫ x in M⁻¹..1, betaF M a b (M * x)) := by
              rw [show M⁻¹ • ∫ u in (1 : ℝ)..M, betaF M a b u
                    = ∫ x in M⁻¹..1, betaF M a b (M * x) from hsub.symm]
    rw [hB, hpt, Complex.real_smul, ← mul_assoc, hpow]
  -- **(3) additivity of the halves**
  have hgint : IntervalIntegrable (betaG a b) MeasureTheory.volume (0 : ℝ) 1 := by
    have := Complex.betaIntegral_convergent ha hb
    simpa [betaG_eq_betaIntegral_integrand] using this
  have hsub01 : Set.uIcc (0 : ℝ) M⁻¹ ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (le_of_lt hMinv_pos), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc le_rfl hMinv_le
  have hsub11 : Set.uIcc M⁻¹ (1 : ℝ) ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hMinv_le, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc (le_of_lt hMinv_pos) le_rfl
  have hsplit : ∫ t in (0 : ℝ)..1, betaG a b t
      = (∫ t in (0 : ℝ)..M⁻¹, betaG a b t) + ∫ t in M⁻¹..1, betaG a b t := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hgint.mono_set hsub01) (hgint.mono_set hsub11)).symm
  have hbeta : ∫ t in (0 : ℝ)..1, betaG a b t = Complex.betaIntegral a b := rfl
  rw [hT0, hT1, ← mul_add, ← hsplit, hbeta]

/-- For `k` in the actual range, `N + k ≥ 2 > 1` (real). -/
lemma one_lt_N_add_k {N : ℕ} {k : ℤ} (hk : k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ)) :
    (1 : ℝ) < (N : ℝ) + (k : ℝ) := by
  have hk1 : (2 - (N : ℤ) : ℤ) ≤ k := (Finset.mem_Icc.mp hk).1
  have hk1' : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  linarith

open MeasureTheory Complex in
/-- The `(ρ₁,ρ₂)`-term of `R2sum` equals the corresponding `T₀`-plus-`T₁` pair term,
for `Re ρ₁, Re ρ₂ > 0`.  (Analytic core of Proposition 20.1.) -/
lemma beta_pair_identity (N : ℕ) (ρ1 ρ2 : ℂ) (h1 : 0 < ρ1.re) (h2 : 0 < ρ2.re) :
    ((zetaZeroMult ρ1 : ℂ) * (zetaZeroMult ρ2 : ℂ))
        * (Complex.Gamma ρ1 * Complex.Gamma ρ2 / Complex.Gamma (ρ1 + ρ2))
        * residuePhi N (ρ1 + ρ2)
      = ((zetaZeroMult ρ1 : ℂ) * (zetaZeroMult ρ2 : ℂ))
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), (kappa N k : ℂ) *
              ∫ u in (0 : ℝ)..1, betaF ((N : ℝ) + (k : ℝ)) ρ1 ρ2 u)
        + ((zetaZeroMult ρ1 : ℂ) * (zetaZeroMult ρ2 : ℂ))
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), (kappa N k : ℂ) *
              ∫ u in (1 : ℝ)..((N : ℝ) + (k : ℝ)), betaF ((N : ℝ) + (k : ℝ)) ρ1 ρ2 u) := by
  have hB : Complex.betaIntegral ρ1 ρ2
      = Complex.Gamma ρ1 * Complex.Gamma ρ2 / Complex.Gamma (ρ1 + ρ2) :=
    Complex.betaIntegral_eq_Gamma_mul_div ρ1 ρ2 h1 h2
  have hk_id : ∀ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
      (∫ u in (0 : ℝ)..1, betaF ((N : ℝ) + (k : ℝ)) ρ1 ρ2 u)
        + (∫ u in (1 : ℝ)..((N : ℝ) + (k : ℝ)), betaF ((N : ℝ) + (k : ℝ)) ρ1 ρ2 u)
      = (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (ρ1 + ρ2 - 1) * Complex.betaIntegral ρ1 ρ2 := by
    intro k hk
    have hM1 : (1 : ℝ) < (N : ℝ) + (k : ℝ) := one_lt_N_add_k hk
    have := beta_integral_split ((N : ℝ) + (k : ℝ)) hM1 ρ1 ρ2 h1 h2
    simpa using this
  have hsum : (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), (kappa N k : ℂ) *
              ∫ u in (0 : ℝ)..1, betaF ((N : ℝ) + (k : ℝ)) ρ1 ρ2 u)
      + (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), (kappa N k : ℂ) *
              ∫ u in (1 : ℝ)..((N : ℝ) + (k : ℝ)), betaF ((N : ℝ) + (k : ℝ)) ρ1 ρ2 u)
      = (Complex.betaIntegral ρ1 ρ2) * residuePhi N (ρ1 + ρ2) := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∀ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
        (kappa N k : ℂ) * (∫ u in (0 : ℝ)..1, betaF ((N : ℝ) + (k : ℝ)) ρ1 ρ2 u)
          + (kappa N k : ℂ) * (∫ u in (1 : ℝ)..((N : ℝ) + (k : ℝ)),
              betaF ((N : ℝ) + (k : ℝ)) ρ1 ρ2 u)
        = (kappa N k : ℂ) * ((((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (ρ1 + ρ2 - 1)
            * Complex.betaIntegral ρ1 ρ2) := by
      intro k hk
      rw [← mul_add, hk_id k hk]
    rw [Finset.sum_congr rfl hcongr]
    have hPhi : residuePhi N (ρ1 + ρ2)
        = ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
            (kappa N k : ℂ) * ((((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (ρ1 + ρ2 - 1)) := by
      rw [residuePhi]
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      push_cast
      ring
    have hstep : (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
          (kappa N k : ℂ) * ((((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (ρ1 + ρ2 - 1)
            * Complex.betaIntegral ρ1 ρ2))
        = (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
            (kappa N k : ℂ) * ((((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (ρ1 + ρ2 - 1)))
          * Complex.betaIntegral ρ1 ρ2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hstep, ← hPhi]
    ring
  rw [← hB]
  have hfac : ((zetaZeroMult ρ1 : ℂ) * (zetaZeroMult ρ2 : ℂ))
      * Complex.betaIntegral ρ1 ρ2 * residuePhi N (ρ1 + ρ2)
      = ((zetaZeroMult ρ1 : ℂ) * (zetaZeroMult ρ2 : ℂ))
        * (Complex.betaIntegral ρ1 ρ2 * residuePhi N (ρ1 + ρ2)) := by ring
  rw [hfac, ← hsum]
  ring

/-- **Proposition 20.1 (Beta convolution identity)**: `R2^{sum} = T₀ + T₁`.

The classical critical-strip input `∀ ρ ∈ zetaZeros, 0 < ρ.re` is carried explicitly because
`zetaZeros` is (for now) opaque data; the paper uses that every nontrivial zero has `0 < Re ρ < 1`. -/
theorem beta_convolution_identity (N : ℕ) (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re) :
    R2sum N = T0piece N + T1piece N := by
  unfold R2sum T0piece T1piece
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ1 h1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ2 h2
  have h1' : 0 < ρ1.re := hZ ρ1 h1
  have h2' : 0 < ρ2.re := hZ ρ2 h2
  have := beta_pair_identity N ρ1 ρ2 h1' h2'
  simpa [betaF] using this

/-- Proposition 20.2 (difference-quotient integral correspondence): (M^{rho1-1} - M^{rho2-1})/(rho1-rho2) = ∫_0^{M-1} M^{rho1-1}(M-v)^{rho2-rho1-1} dv. -/
theorem difference_quotient_correspondence (M : ℝ) (ρ1 ρ2 : ℂ) (h : ρ1 ≠ ρ2) (hM : 1 < M) :
    ((M : ℂ) ^ (ρ1 - 1) - (M : ℂ) ^ (ρ2 - 1)) / (ρ1 - ρ2) =
      ∫ v in (0 : ℝ)..(M - 1), (M : ℂ) ^ (ρ1 - 1) * (((M - v : ℝ) : ℂ) ^ (ρ2 - ρ1 - 1)) := by
  have hden : ρ2 - ρ1 ≠ 0 := sub_ne_zero.mpr h.symm
  have h12 : ρ1 - ρ2 ≠ 0 := sub_ne_zero.mpr h
  have hM0 : (M : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_trans zero_lt_one hM))
  have hcont_cpow (c : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ c) (Set.Icc (1 : ℝ) M) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    exact (Complex.continuousAt_ofReal_cpow_const t c (Or.inr (ne_of_gt htpos))).continuousWithinAt
  have hFTC : ∫ t in (1 : ℝ)..M, (t : ℂ) ^ (ρ2 - ρ1 - 1) =
      ((M : ℂ) ^ (ρ2 - ρ1) / (ρ2 - ρ1)) - ((1 : ℂ) ^ (ρ2 - ρ1) / (ρ2 - ρ1)) := by
    have hderiv : ∀ x ∈ Set.Ioo (1 : ℝ) M,
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (ρ2 - ρ1) / (ρ2 - ρ1)) ((x : ℂ) ^ (ρ2 - ρ1 - 1)) x := by
      intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx.1)
      have hneg1 : ρ2 - ρ1 - 1 ≠ -1 := by
        intro h'
        have h'' := congrArg (fun z : ℂ => z + 1) h'
        ring_nf at h''
        exact hden h''
      simpa [sub_add_cancel] using
        (hasDerivAt_ofReal_cpow_const' (x := x) (hx := hx0) (r := ρ2 - ρ1 - 1) (hr := hneg1))
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (ρ2 - ρ1) / (ρ2 - ρ1)) (Set.Icc (1 : ℝ) M) :=
      (hcont_cpow (ρ2 - ρ1)).div_const (ρ2 - ρ1)
    have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (ρ2 - ρ1 - 1)) MeasureTheory.volume (1 : ℝ) M :=
      ContinuousOn.intervalIntegrable_of_Icc (le_of_lt hM) (hcont_cpow (ρ2 - ρ1 - 1))
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t : ℝ => (t : ℂ) ^ (ρ2 - ρ1) / (ρ2 - ρ1))
      (f' := fun t : ℝ => (t : ℂ) ^ (ρ2 - ρ1 - 1))
      (a := (1 : ℝ)) (b := M) (le_of_lt hM) hcont hderiv hint)
  have hsub : ∫ v in (0 : ℝ)..(M - 1), ((M - v : ℝ) : ℂ) ^ (ρ2 - ρ1 - 1) =
      ∫ t in (1 : ℝ)..M, (t : ℂ) ^ (ρ2 - ρ1 - 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => (x : ℂ) ^ (ρ2 - ρ1 - 1)) M]
    simp
  have hpow : (M : ℂ) ^ (ρ1 - 1) * (M : ℂ) ^ (ρ2 - ρ1) = (M : ℂ) ^ (ρ2 - 1) := by
    rw [← Complex.cpow_add (x := (M : ℂ)) (ρ1 - 1) (ρ2 - ρ1) hM0]
    rw [show (ρ1 - 1) + (ρ2 - ρ1) = ρ2 - 1 by ring]
  have hmain : ∫ v in (0 : ℝ)..(M - 1), (M : ℂ) ^ (ρ1 - 1) * (((M - v : ℝ) : ℂ) ^ (ρ2 - ρ1 - 1)) =
      ((M : ℂ) ^ (ρ1 - 1) - (M : ℂ) ^ (ρ2 - 1)) / (ρ1 - ρ2) := by
    calc
      ∫ v in (0 : ℝ)..(M - 1), (M : ℂ) ^ (ρ1 - 1) * (((M - v : ℝ) : ℂ) ^ (ρ2 - ρ1 - 1))
          = (M : ℂ) ^ (ρ1 - 1) * ∫ v in (0 : ℝ)..(M - 1), (((M - v : ℝ) : ℂ) ^ (ρ2 - ρ1 - 1)) := by
              simp only [intervalIntegral.integral_const_mul]
      _ = (M : ℂ) ^ (ρ1 - 1) * ∫ t in (1 : ℝ)..M, (t : ℂ) ^ (ρ2 - ρ1 - 1) := by
              rw [hsub]
      _ = (M : ℂ) ^ (ρ1 - 1) * (((M : ℂ) ^ (ρ2 - ρ1) / (ρ2 - ρ1)) - ((1 : ℂ) ^ (ρ2 - ρ1) / (ρ2 - ρ1))) := by
              rw [hFTC]
      _ = (M : ℂ) ^ (ρ1 - 1) * (((M : ℂ) ^ (ρ2 - ρ1) - 1) / (ρ2 - ρ1)) := by
              rw [Complex.one_cpow, div_sub_div_same]
      _ = ((M : ℂ) ^ (ρ2 - 1) - (M : ℂ) ^ (ρ1 - 1)) / (ρ2 - ρ1) := by
              rw [mul_div_assoc', mul_sub_one, hpow]
      _ = ((M : ℂ) ^ (ρ1 - 1) - (M : ℂ) ^ (ρ2 - 1)) / (ρ1 - ρ2) := by
              field_simp [hden, h12]
              ring
  exact hmain.symm

/-- Proposition 20.4 (edge identity): edge = (T0 + T1) - R2^{diff,off} - R2^{diff,diag} - R2^{diff,reg}. -/
theorem edge_identity (N : ℕ) (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re) :
    edgePiece N = (T0piece N + T1piece N) - R2diff_off N - R2diff_diag N - R2diff_reg N := by
  unfold edgePiece R2diff
  rw [beta_convolution_identity N hZ]
  ring

/-! ### Inputs imported from earlier sections (paper §20.2, B1/B2)

The paper states in §20.2 that the following two facts are **already proved in earlier chapters**
and are used here as inputs to Theorem 20.5:

* **B1**: `R₂^diff = o(N)` (paper Theorem 19.4b; Chapter 19, §19.2–19.4);
* **B2**: `T₀ = o(N)`, in fact `≪ N^{3/4}L^{O(1)}` (integration by parts with
  `C(u) = Σ_ρ m_ρ u^ρ/ρ`, `C' = Z`; paper §20.2).

Likewise the five-piece summary (§20.5) states `C^{(3,3)} = R₂^sum + o(N)`; the three facts are
carried as explicit hypotheses below (they belong to the parts of Chapters 19/20 whose analytic
content — zero sums, zero-free region, the nine-component decomposition — is not yet formalized).
-/

end



/-- Pointwise change-of-variables identity (with Jacobian `M`):
`M·(Mt)^{a-1}(M-Mt)^{b-1} = M^{a+b-1}·t^{a-1}(1-t)^{b-1}`. -/
lemma beta_ptwise (M : ℝ) (hM : 0 < M) (a b : ℂ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (M:ℂ) * ((((M*t:ℝ):ℂ))^(a-1) * ((M:ℂ)-((M*t:ℝ):ℂ))^(b-1))
      = ((M:ℂ)^(a+b-1)) * ((t:ℂ)^(a-1) * ((1:ℂ)-(t:ℂ))^(b-1)) := by
  have h1m : (0:ℝ) < 1 - t := by linarith
  have hM0 : (M:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hM
  have hmix : (M:ℂ) - (((M*t:ℝ)):ℂ) = (((M*(1-t):ℝ)):ℂ) := by push_cast; ring
  have htc : (((1-t:ℝ)):ℂ) = (1:ℂ) - (t:ℂ) := by push_cast; ring
  rw [hmix]
  rw [ofReal_mul_cpow M t hM ht (a-1)]
  rw [ofReal_mul_cpow M (1-t) hM h1m (b-1)]
  rw [htc]
  have hgroup : (M:ℂ) * ((M:ℂ)^(a-1) * (t:ℂ)^(a-1) * ((M:ℂ)^(b-1) * ((1:ℂ)-(t:ℂ))^(b-1)))
      = ((M:ℂ) * (M:ℂ)^(a-1) * (M:ℂ)^(b-1)) * ((t:ℂ)^(a-1) * ((1:ℂ)-(t:ℂ))^(b-1)) := by ring
  rw [hgroup]
  have hM1 : (M:ℂ) = (M:ℂ)^(1:ℂ) := by simp
  nth_rw 1 [hM1]
  rw [← Complex.cpow_add (1:ℂ) (a-1) hM0]
  rw [← Complex.cpow_add (1+(a-1)) (b-1) hM0]
  rw [show (1:ℂ)+(a-1)+(b-1) = a+b-1 from by ring]


set_option maxHeartbeats 1000000 in
/-- Beta integral scaling: `∫_0^M u^{a-1}(M-u)^{b-1}du = M^{a+b-1}·B(a,b)`. -/
lemma betaIntegral_scale (M : ℝ) (hM : 0 < M) (a b : ℂ) :
    ∫ u in (0:ℝ)..M, (u:ℂ)^(a-1) * ((M:ℂ)-(u:ℂ))^(b-1)
      = (M:ℂ)^(a+b-1) * a.betaIntegral b := by
  rw [Complex.betaIntegral]
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM
  have hsubst : ∫ u in (0:ℝ)..M, (u:ℂ)^(a-1) * ((M:ℂ)-(u:ℂ))^(b-1)
      = M • ∫ t in (0:ℝ)..1, ((((M*t:ℝ)):ℂ))^(a-1) * ((M:ℂ)-((((M*t:ℝ)):ℂ)))^(b-1) := by
    have h := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := (1:ℝ)) (c := M)
      (f := fun x : ℝ => (x:ℂ)^(a-1) * ((M:ℂ)-(x:ℂ))^(b-1)) hMne
    rw [h]
    simp only [mul_zero, mul_one]
    rw [smul_smul, mul_inv_cancel₀ hMne, one_smul]
  rw [hsubst]
  have hsmul : M • ∫ t in (0:ℝ)..1, ((((M*t:ℝ)):ℂ))^(a-1) * ((M:ℂ)-((((M*t:ℝ)):ℂ)))^(b-1)
      = ∫ t in (0:ℝ)..1, (M:ℂ) * (((((M*t:ℝ)):ℂ))^(a-1) * ((M:ℂ)-((((M*t:ℝ)):ℂ)))^(b-1)) := by
    rw [Complex.real_smul]
    exact (intervalIntegral.integral_const_mul (M:ℂ) _).symm
  rw [hsmul]
  have hcongr : ∫ t in (0:ℝ)..1, (M:ℂ) * (((((M*t:ℝ)):ℂ))^(a-1) * ((M:ℂ)-((((M*t:ℝ)):ℂ)))^(b-1))
      = ∫ t in (0:ℝ)..1, (M:ℂ)^(a+b-1) * ((t:ℂ)^(a-1) * ((1:ℂ)-(t:ℂ))^(b-1)) := by
    apply intervalIntegral.integral_congr_ae
    have hne0 : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simp
    have hne1 : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), x ≠ 1 := by
      rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hne0, hne1] with x hx0 hx1 hxmem
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hxmem
    have hxlt : x < 1 := by
      rcases lt_or_eq_of_le hxmem.2 with h | h
      · exact h
      · exact absurd h hx1
    exact beta_ptwise M hM a b hxmem.1 hxlt
  rw [hcongr, intervalIntegral.integral_const_mul]


 /-! ## Equivalence chain of Theorem 20.5 (the first two conjuncts) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

lemma edgePiece_eq_R2sum_sub (N : ℕ) (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re) :
    edgePiece N = R2sum N - R2diff N := by
  rw [edge_identity N hZ, beta_convolution_identity N hZ]
  unfold R2diff
  ring

/-- Auxiliary: `f = o(N) ⟺ f + g = o(N)` (when `g = o(N)`). -/
lemma tendsto_add_iff {f g : ℕ → ℂ}
    (hg : Filter.Tendsto (fun N : ℕ => ‖g N‖ / (N : ℝ)) Filter.atTop (nhds 0)) :
    (Filter.Tendsto (fun N : ℕ => ‖f N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
    (Filter.Tendsto (fun N : ℕ => ‖f N + g N‖ / (N : ℝ)) Filter.atTop (nhds 0)) := by
  constructor
  · intro hf
    have h : Filter.Tendsto (fun N : ℕ => ‖f N‖ / (N : ℝ) + ‖g N‖ / (N : ℝ)) Filter.atTop (nhds 0) := by
      simpa using hf.add hg
    refine squeeze_zero_norm' ?_ h
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hNpos, abs_of_nonneg (norm_nonneg _)]
    have h1 : (0:ℝ) ≤ (N:ℝ) := hNpos.le
    calc ‖f N + g N‖ / (N:ℝ) ≤ (‖f N‖ + ‖g N‖) / (N:ℝ) := by
            apply div_le_div_of_nonneg_right (norm_add_le _ _) hNpos.le
      _ = ‖f N‖ / (N:ℝ) + ‖g N‖ / (N:ℝ) := by ring
  · intro hfg
    have h : Filter.Tendsto (fun N : ℕ => ‖f N + g N‖ / (N : ℝ) + ‖g N‖ / (N : ℝ)) Filter.atTop (nhds 0) := by
      simpa using hfg.add hg
    refine squeeze_zero_norm' ?_ h
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hNpos, abs_of_nonneg (norm_nonneg _)]
    calc ‖f N‖ / (N:ℝ) = ‖(f N + g N) - g N‖ / (N:ℝ) := by ring_nf
      _ ≤ (‖f N + g N‖ + ‖g N‖) / (N:ℝ) := by
            apply div_le_div_of_nonneg_right (norm_sub_le _ _) hNpos.le
      _ = ‖f N + g N‖ / (N:ℝ) + ‖g N‖ / (N:ℝ) := by ring

/-- If `f - g = o(N)`, then `f = o(N) ⟺ g = o(N)`. -/
lemma tendsto_iff_of_sub {f g : ℕ → ℂ}
    (h : Filter.Tendsto (fun N : ℕ => ‖f N - g N‖ / (N : ℝ)) Filter.atTop (nhds 0)) :
    (Filter.Tendsto (fun N : ℕ => ‖f N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
    (Filter.Tendsto (fun N : ℕ => ‖g N‖ / (N : ℝ)) Filter.atTop (nhds 0)) := by
  have hgf : (Filter.Tendsto (fun N : ℕ => ‖g N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
      (Filter.Tendsto (fun N : ℕ => ‖f N‖ / (N : ℝ)) Filter.atTop (nhds 0)) := by
    have h' := tendsto_add_iff (f := g) (g := fun N : ℕ => f N - g N) h
    have e : (fun N : ℕ => ‖g N + (f N - g N)‖ / (N : ℝ))
        = (fun N : ℕ => ‖f N‖ / (N : ℝ)) := by
      funext N
      congr 2
      ring
    rw [e] at h'
    exact h'
  exact hgf.symm

/-- The first link of the equivalence chain: `T₁ = o(N) ⟺ R₂^sum = o(N)`, using B2 (`T₀ = o(N)`). -/
lemma T1_iff_R2sum (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re)
    (hB2 : Filter.Tendsto (fun N : ℕ => ‖T0piece N‖ / (N : ℝ)) Filter.atTop (nhds 0)) :
    (Filter.Tendsto (fun N : ℕ => ‖T1piece N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
    (Filter.Tendsto (fun N : ℕ => ‖R2sum N‖ / (N : ℝ)) Filter.atTop (nhds 0)) := by
  have h1 : Filter.Tendsto (fun N : ℕ => ‖T0piece N‖ / (N : ℝ)) Filter.atTop (nhds 0) := hB2
  have h2 : ∀ N, R2sum N = T0piece N + T1piece N := fun N => beta_convolution_identity N hZ
  constructor
  · intro h
    have := (tendsto_add_iff (f := T1piece) (g := T0piece) h1).mp h
    refine this.congr' ?_
    filter_upwards with N
    rw [h2 N]; ring
  · intro h
    have := (tendsto_add_iff (f := T1piece) (g := T0piece) h1).mpr ?_
    · exact this
    refine h.congr' ?_
    filter_upwards with N
    rw [h2 N]; ring

/-- The second link of the equivalence chain: `R₂^sum = o(N) ⟺ edge = o(N)`, using B1. -/
lemma R2sum_iff_edge (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re)
    (hB1 : Filter.Tendsto (fun N : ℕ => ‖R2diff N‖ / (N : ℝ)) Filter.atTop (nhds 0)) :
    (Filter.Tendsto (fun N : ℕ => ‖R2sum N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
    (Filter.Tendsto (fun N : ℕ => ‖edgePiece N‖ / (N : ℝ)) Filter.atTop (nhds 0)) := by
  have hR : Filter.Tendsto (fun N : ℕ => ‖-R2diff N‖ / (N : ℝ)) Filter.atTop (nhds 0) := by
    simpa using hB1
  have hfun : ∀ N : ℕ, edgePiece N = R2sum N + (-R2diff N) := fun N => by
    rw [edgePiece_eq_R2sum_sub N hZ]; ring
  constructor
  · intro h
    have := (tendsto_add_iff (f := R2sum) (g := fun N => -R2diff N) hR).mp h
    refine this.congr' ?_
    filter_upwards with N
    rw [hfun N]
  · intro h
    have := (tendsto_add_iff (f := R2sum) (g := fun N => -R2diff N) hR).mpr ?_
    · exact this
    refine h.congr' ?_
    filter_upwards with N
    rw [hfun N]

lemma equivalence_chain_part12 (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re)
    (hB2 : Filter.Tendsto (fun N : ℕ => ‖T0piece N‖ / (N : ℝ)) Filter.atTop (nhds 0))
    (hB1 : Filter.Tendsto (fun N : ℕ => ‖R2diff N‖ / (N : ℝ)) Filter.atTop (nhds 0)) :
    ((Filter.Tendsto (fun N : ℕ => ‖T1piece N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
     (Filter.Tendsto (fun N : ℕ => ‖R2sum N‖ / (N : ℝ)) Filter.atTop (nhds 0))) ∧
    ((Filter.Tendsto (fun N : ℕ => ‖R2sum N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
     (Filter.Tendsto (fun N : ℕ => ‖edgePiece N‖ / (N : ℝ)) Filter.atTop (nhds 0))) :=
  ⟨T1_iff_R2sum hZ hB2, R2sum_iff_edge hZ hB1⟩

/-- Original Prop 20.4 / five-piece decomposition: `edge = o(N) ⟺ C^(3,3) = o(N)`,
using B1 and the §20.5 summary `C^{(3,3)} = R₂^sum + o(N)`. -/
theorem edge_iff_C33 (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re)
    (hB1 : Filter.Tendsto (fun N : ℕ => ‖R2diff N‖ / (N : ℝ)) Filter.atTop (nhds 0))
    (hFive : Filter.Tendsto
      (fun N : ℕ => ‖CminComp (majorArcs N) N 3 3 - R2sum N‖ / (N : ℝ)) Filter.atTop (nhds 0)) :
    (Filter.Tendsto (fun N : ℕ => ‖edgePiece N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
    (Filter.Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 3 3‖ / (N : ℝ)) Filter.atTop (nhds 0)) := by
  have hA : (Filter.Tendsto (fun N : ℕ => ‖R2sum N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
      (Filter.Tendsto (fun N : ℕ => ‖edgePiece N‖ / (N : ℝ)) Filter.atTop (nhds 0)) :=
    R2sum_iff_edge hZ hB1
  have hB : (Filter.Tendsto (fun N : ℕ => ‖R2sum N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
      (Filter.Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 3 3‖ / (N : ℝ)) Filter.atTop (nhds 0)) :=
    (tendsto_iff_of_sub (f := fun N : ℕ => CminComp (majorArcs N) N 3 3)
      (g := R2sum) hFive).symm
  exact hA.symm.trans hB

/-- The equivalence chain: T1 = o(N) ⟺ R2^{sum} = o(N) ⟺ edge = o(N) ⟺ C^{(3,3)} = o(N) ⟺ Theorem 21.3. -/
theorem equivalence_chain (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re)
    (hB1 : Filter.Tendsto (fun N : ℕ => ‖R2diff N‖ / (N : ℝ)) Filter.atTop (nhds 0))
    (hB2 : Filter.Tendsto (fun N : ℕ => ‖T0piece N‖ / (N : ℝ)) Filter.atTop (nhds 0))
    (hFive : Filter.Tendsto
      (fun N : ℕ => ‖CminComp (majorArcs N) N 3 3 - R2sum N‖ / (N : ℝ)) Filter.atTop (nhds 0)) :
    ((Filter.Tendsto (fun N : ℕ => ‖T1piece N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
     (Filter.Tendsto (fun N : ℕ => ‖R2sum N‖ / (N : ℝ)) Filter.atTop (nhds 0))) ∧
    ((Filter.Tendsto (fun N : ℕ => ‖R2sum N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
     (Filter.Tendsto (fun N : ℕ => ‖edgePiece N‖ / (N : ℝ)) Filter.atTop (nhds 0))) ∧
    ((Filter.Tendsto (fun N : ℕ => ‖edgePiece N‖ / (N : ℝ)) Filter.atTop (nhds 0)) ↔
     (Filter.Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 3 3‖ / (N : ℝ)) Filter.atTop (nhds 0))) :=
  ⟨T1_iff_R2sum hZ hB2, R2sum_iff_edge hZ hB1, edge_iff_C33 hZ hB1 hFive⟩

/-- Theorem 20.5: `T1 = o(N)`, conditional on the inputs B1, B2 and the five-piece summary
`C^{(3,3)} = R₂^sum + o(N)` (see the note on imported inputs above), together with
`C^{(3,3)} = o(N)` (paper Theorem 19.7, Chapter 19). -/
theorem theorem_20_5 (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re)
    (hB1 : Filter.Tendsto (fun N : ℕ => ‖R2diff N‖ / (N : ℝ)) Filter.atTop (nhds 0))
    (hB2 : Filter.Tendsto (fun N : ℕ => ‖T0piece N‖ / (N : ℝ)) Filter.atTop (nhds 0))
    (hFive : Filter.Tendsto
      (fun N : ℕ => ‖CminComp (majorArcs N) N 3 3 - R2sum N‖ / (N : ℝ)) Filter.atTop (nhds 0))
    (hC33 : Filter.Tendsto
      (fun N : ℕ => ‖CminComp (majorArcs N) N 3 3‖ / (N : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ => ‖T1piece N‖ / (N : ℝ)) Filter.atTop (nhds 0) := by
  have hedge : Filter.Tendsto (fun N : ℕ => ‖edgePiece N‖ / (N : ℝ)) Filter.atTop (nhds 0) :=
    (edge_iff_C33 hZ hB1 hFive).mpr hC33
  exact (equivalence_chain_part12 hZ hB2 hB1).1.mpr
    ((equivalence_chain_part12 hZ hB2 hB1).2.mpr hedge)

end
