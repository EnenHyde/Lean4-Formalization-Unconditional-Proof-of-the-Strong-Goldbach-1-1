import Goldbach.Chapter20_FivePiece
import Goldbach.Chapter13_CoefficientCancellation
import Goldbach.Chapter21_Synthesis
import Goldbach.Chapter19_ZeroResidual
import Goldbach.Chapter18c_TypeIPerron

/-!
# Deferred targets (following the paper's logical chain) — Deferred targets

The proofs of original §15.3 (Theorem 15.7), §15.4 (Theorem 15.9) and §16.2 (Lemma 16.2a) respectively require
the machinery of §16 (Laplace–Mellin), §17 (Ramanujan/κ), §18 (residue cancellation), §19 and §21.
In the paper's logical dependency chain, the **proofs** of these three theorems must come after all of that machinery.

They are therefore deferred from `Chapter15_TypeIEstimate` / `Chapter16_LaplaceMellin` to this file.
The definitions and remaining lemmas in Ch15/Ch16 are unchanged (`Ch15` still depends only on `Definitions` + `Chapter14_Vaughan`).
-/

open scoped BigOperators
open Complex Classical MeasureTheory
open Filter
noncomputable section

/-! ## Spectral κ-forms for `VminComp (1,1)` and `(2,1)` (from PR #3, proved) -/

lemma vaughanLambda2_zero (N : ℕ) : vaughanLambda2 N 0 = 0 := by
  unfold vaughanLambda2
  refine neg_eq_zero.mpr ?_
  apply Finset.sum_eq_zero
  intro d hd
  have hmem := Finset.mem_filter.mp hd
  have hd0 : d = 0 := by
    have : d ∈ Finset.range (0 + 1) := hmem.1
    simp at this
    exact this
  subst hd0
  simp [moebius_zero]

/-- Coefficient match for `rConvV11` against `exp_sum_convolution`. -/
lemma rConvV11_eq_sum (N k : ℕ) :
    (∑ m ∈ (Finset.range (N + 1)).filter (fun m => m ≤ k ∧ k - m ≤ N),
      (vaughanLambda1 N m : ℂ) * rhoWeight N (k - m)) =
      rConvV11 N ((k : ℤ) - (N : ℤ)) := by
  have hk : ((N : ℤ) + ((k : ℤ) - (N : ℤ))).toNat = k := by
    rw [show ((N : ℤ) + ((k : ℤ) - (N : ℤ))) = (k : ℤ) from by ring]
    simp
  simp only [rConvV11, rhoWeight, hk]

/-- Coefficient match for `rConvV21` against `exp_sum_convolution`. -/
lemma rConvV21_eq_sum (N k : ℕ) :
    (∑ m ∈ (Finset.range (N + 1)).filter (fun m => m ≤ k ∧ k - m ≤ N),
      (vaughanLambda2 N m : ℂ) * rhoWeight N (k - m)) =
      rConvV21 N ((k : ℤ) - (N : ℤ)) := by
  have hk : ((N : ℤ) + ((k : ℤ) - (N : ℤ))).toNat = k := by
    rw [show ((N : ℤ) + ((k : ℤ) - (N : ℤ))) = (k : ℤ) from by ring]
    simp
  simp only [rConvV21, rhoWeight, hk]

/-- Spectral reindexing: `F1·E1·e(−Nα) = Σ_k c_k^{(1,1)} e((k−N)α)`. -/
lemma F1_E1_e_reindex (N : ℕ) (α : ℝ) :
    F1 N α * E1 N α * e (-(N : ℝ) * α) =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConvV11 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
  unfold F1
  rw [E1_eq_sum_rho N α]
  rw [show e (-(N : ℝ) * α) = e (-((N : ℝ) * α)) from by congr 1; exact neg_mul (N : ℝ) α]
  rw [exp_sum_convolution N (fun m => (vaughanLambda1 N m : ℂ)) (rhoWeight N) α]
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  rw [← Finset.sum_mul]
  rw [rConvV11_eq_sum N k]
  apply congr_arg (fun z : ℝ => rConvV11 N ((k : ℤ) - (N : ℤ)) * e z)
  push_cast
  ring

/-- Spectral reindexing: `F2·E1·e(−Nα) = Σ_k c_k^{(2,1)} e((k−N)α)`. -/
lemma F2_E1_e_reindex (N : ℕ) (α : ℝ) :
    F2 N α * E1 N α * e (-(N : ℝ) * α) =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConvV21 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
  unfold F2
  rw [E1_eq_sum_rho N α]
  rw [show e (-(N : ℝ) * α) = e (-((N : ℝ) * α)) from by congr 1; exact neg_mul (N : ℝ) α]
  rw [exp_sum_convolution N (fun m => (vaughanLambda2 N m : ℂ)) (rhoWeight N) α]
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  rw [← Finset.sum_mul]
  rw [rConvV21_eq_sum N k]
  apply congr_arg (fun z : ℝ => rConvV21 N ((k : ℤ) - (N : ℤ)) * e z)
  push_cast
  ring

/-- Spectral form: `V_m^{(1,1)} = Σ_k κ(k) c_k^{(1,1)}`. -/
lemma V11_spectral_kappa (N : ℕ) :
    VminComp (majorArcs N) N 1 1 =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConvV11 N ((k : ℤ) - (N : ℤ)) * kappaComplex N ((k : ℤ) - (N : ℤ)) := by
  unfold VminComp vaughanF_component vaughanE_component
  simp only [if_true]
  have hpt : ∀ α, F1 N α * E1 N α * e (-(N : ℝ) * α) =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConvV11 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) :=
    fun α => F1_E1_e_reindex N α
  simp_rw [hpt]
  rw [minorArcIntegral_finset_sum (majorArcs N) (Finset.range (2 * N + 1))
    (fun k => rConvV11 N ((k : ℤ) - (N : ℤ))) (fun k => (((k : ℤ) - (N : ℤ) : ℤ) : ℝ))]
  exact Finset.sum_congr rfl (fun k _ => by
    simp only [kappaComplex, minorArcIntegral, minorArcs, Set.Icc])

/-- Spectral form: `V_m^{(2,1)} = Σ_k κ(k) c_k^{(2,1)}`. -/
lemma V21_spectral_kappa (N : ℕ) :
    VminComp (majorArcs N) N 2 1 =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConvV21 N ((k : ℤ) - (N : ℤ)) * kappaComplex N ((k : ℤ) - (N : ℤ)) := by
  change minorArcIntegral (majorArcs N)
      (fun α => F2 N α * E1 N α * e (-(N : ℝ) * α)) = _
  have hpt : ∀ α, F2 N α * E1 N α * e (-(N : ℝ) * α) =
      ∑ k ∈ Finset.range (2 * N + 1),
        rConvV21 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) :=
    fun α => F2_E1_e_reindex N α
  simp_rw [hpt]
  rw [minorArcIntegral_finset_sum (majorArcs N) (Finset.range (2 * N + 1))
    (fun k => rConvV21 N ((k : ℤ) - (N : ℤ))) (fun k => (((k : ℤ) - (N : ℤ) : ℤ) : ℝ))]
  exact Finset.sum_congr rfl (fun k _ => by
    simp only [kappaComplex, minorArcIntegral, minorArcs, Set.Icc])

/-- Commute factors in the V11 spectral sum (matches the residue-axiom indexing). -/
lemma V11_spectral_kappa' (N : ℕ) :
    VminComp (majorArcs N) N 1 1 =
      ∑ k ∈ Finset.range (2 * N + 1),
        kappaComplex N ((k : ℤ) - (N : ℤ)) * rConvV11 N ((k : ℤ) - (N : ℤ)) := by
  rw [V11_spectral_kappa]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- Commute factors in the V21 spectral sum. -/
lemma V21_spectral_kappa' (N : ℕ) :
    VminComp (majorArcs N) N 2 1 =
      ∑ k ∈ Finset.range (2 * N + 1),
        kappaComplex N ((k : ℤ) - (N : ℤ)) * rConvV21 N ((k : ℤ) - (N : ℤ)) := by
  rw [V21_spectral_kappa]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)



/-- The full-circle integral of `F1·E1·e(−Nα)` is the diagonal coefficient `c_N^{(1,1)} = D11Diag N N`
(orthogonality of the exponential system). -/
lemma integral01_F1E1_e_eq_rConvV11_zero (N : ℕ) :
    integral01 (fun α => F1 N α * E1 N α * e (-(N : ℝ) * α)) = rConvV11 N 0 := by
  unfold integral01
  have hpt : ∀ α : ℝ, F1 N α * E1 N α * e (-(N : ℝ) * α)
      = ∑ k ∈ Finset.range (2 * N + 1),
          rConvV11 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) :=
    fun α => F1_E1_e_reindex N α
  simp_rw [hpt]
  have hint : ∀ k ∈ Finset.range (2 * N + 1), IntervalIntegrable
      (fun α : ℝ => rConvV11 N ((k : ℤ) - (N : ℤ)) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α))
      MeasureTheory.volume (0 : ℝ) 1 := by
    intro k hk
    apply Continuous.intervalIntegrable
    unfold e
    fun_prop
  rw [intervalIntegral.integral_finsetSum hint]
  rw [Finset.sum_eq_single N]
  · have hzero : ((N : ℤ) - (N : ℤ)) = 0 := by ring
    rw [hzero, intervalIntegral.integral_const_mul]
    rw [show (∫ x in (0 : ℝ)..1, e ((((0 : ℤ) : ℤ) : ℝ) * x)) = 1 from by
      have := integral01_orthogonality 0
      simpa [integral01] using this]
    simp
  · intro k hk hkne
    rw [intervalIntegral.integral_const_mul]
    have hne : ((k : ℤ) - (N : ℤ)) ≠ 0 := by
      intro h
      exact hkne (by omega)
    rw [show (∫ x in (0 : ℝ)..1, e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * x)) = 0 from by
      have := integral01_orthogonality ((k : ℤ) - (N : ℤ))
      simp [integral01, hne] at this ⊢
      exact this]
    simp
  · intro hN
    rw [Finset.mem_range] at hN
    omega

/-- The whole-circle integral equals the diagonal coefficient `D11Diag N N`. -/
lemma integral01_F1E1_e_eq_D11Diag (N : ℕ) :
    integral01 (fun α => F1 N α * E1 N α * e (-(N : ℝ) * α)) = (D11Diag N N : ℂ) := by
  rw [integral01_F1E1_e_eq_rConvV11_zero]
  have h := rConvV11_eq_D11Diag N N
  simpa using h

/-- **Reduction of the `(1,1)` component to its whole-circle and major-arc pieces**:
`V_m^{(1,1)} = c_N^{(1,1)} − ∫_𝔐 F1·E1·e(−Nα)`. -/
lemma VminComp_11_eq_integral01_sub_major (N : ℕ) :
    VminComp (majorArcs N) N 1 1
      = integral01 (fun α => F1 N α * E1 N α * e (-(N : ℝ) * α))
        - ∫ α in majorArcs N, F1 N α * E1 N α * e (-(N : ℝ) * α) := by
  have hf : MeasureTheory.IntegrableOn (fun α : ℝ => F1 N α * E1 N α * e (-(N : ℝ) * α))
      (Set.Icc (0 : ℝ) 1) := by
    apply Continuous.integrableOn_Icc
    unfold F1 E1 e
    fun_prop
  have hmaj : MeasurableSet (majorArcs N) := measurableSet_majorArcs N
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.1⟩
  unfold VminComp vaughanF_component vaughanE_component minorArcIntegral
  simp only [if_true]
  have hmid : (∫ x in (Set.Icc (0 : ℝ) 1) \ majorArcs N, F1 N x * E1 N x * e (-(N : ℝ) * x))
      = (∫ x in Set.Icc (0 : ℝ) 1, F1 N x * E1 N x * e (-(N : ℝ) * x))
        - (∫ x in majorArcs N, F1 N x * E1 N x * e (-(N : ℝ) * x)) := by
    rw [MeasureTheory.setIntegral_sdiff hmaj hf hsub]
  rw [hmid, integral01_eq_setIntegral]

/-- **Reduction of `Vmin_11_o_of_NL` to two explicit asymptotic statements**:
the whole-circle diagonal coefficient and the major-arc integral of `F1·E1` are both `o(N/L)`. -/
lemma Vmin_11_of_conv_and_major
    (hconv : Tendsto (fun N : ℕ => ‖(D11Diag N N : ℂ)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0))
    (hmajor : Tendsto (fun N : ℕ =>
        ‖∫ α in majorArcs N, F1 N α * E1 N α * e (-(N : ℝ) * α)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hsum : Tendsto (fun N : ℕ =>
      ‖(D11Diag N N : ℂ)‖ / ((N : ℝ) / logN N)
        + ‖∫ α in majorArcs N, F1 N α * E1 N α * e (-(N : ℝ) * α)‖
            / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using hconv.add hmajor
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
    rw [VminComp_11_eq_integral01_sub_major N, integral01_F1E1_e_eq_D11Diag N]
    have h1 : ‖(D11Diag N N : ℂ)
          - ∫ α in majorArcs N, F1 N α * E1 N α * e (-(N : ℝ) * α)‖
        ≤ ‖(D11Diag N N : ℂ)‖
          + ‖∫ α in majorArcs N, F1 N α * E1 N α * e (-(N : ℝ) * α)‖ :=
      norm_sub_le _ _
    calc ‖(D11Diag N N : ℂ)
          - ∫ α in majorArcs N, F1 N α * E1 N α * e (-(N : ℝ) * α)‖
          / ((N : ℝ) / logN N)
        ≤ (‖(D11Diag N N : ℂ)‖
            + ‖∫ α in majorArcs N, F1 N α * E1 N α * e (-(N : ℝ) * α)‖)
            / ((N : ℝ) / logN N) := by
          apply div_le_div_of_nonneg_right h1 hden.le
      _ = ‖(D11Diag N N : ℂ)‖ / ((N : ℝ) / logN N)
            + ‖∫ α in majorArcs N, F1 N α * E1 N α * e (-(N : ℝ) * α)‖
              / ((N : ℝ) / logN N) := by ring

/-! ## Interface axioms for the Type-I and Chapter-17 leaves (documented, not proved) -/

/-- Paper Theorem 15.7: `V_𝔪^(1,1) = o(N/L)` (§15.3 Perron + residue cancellation). -/
axiom Vmin_11_o_of_NL :
    Filter.Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N)) Filter.atTop (nhds 0)

/-- Paper Theorem 15.9: `V_𝔪^(2,1) = o(N/L)` (§15.4 spectral route). -/
axiom Vmin_21_o_of_NL :
    Filter.Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N)) Filter.atTop (nhds 0)

/-- **Theorem 15.7** (Type I reaches the target upper bound): `V_m^{(1,1)} = o(N/L)` (original (15.5)).
(From the documented interface axiom `Vmin_11_o_of_NL`.) -/
theorem Vmin_11_target :
    Filter.Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N : ℝ) / logN N)) Filter.atTop (nhds 0) :=
  Vmin_11_o_of_NL

/-- **Theorem 15.9** (Type I, short sum): `V_m^{(2,1)} = o(N/L)`.
(From the documented interface axiom `Vmin_21_o_of_NL`.) -/
theorem Vmin_21_target :
    Filter.Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N : ℝ) / logN N)) Filter.atTop (nhds 0) :=
  Vmin_21_o_of_NL

/-- **Lemma 16.2a** (classical arithmetic count): `C_m^{(1,1)} = o(N)`.

The paper proves this as "minor arcs = whole circle − major arcs": the whole-circle integral is the
arithmetic count `Σ_{m+n=N} Λ₁(m)Λ₁(n)` (`integral01_F1_sq`), the minor-arc integral is
`whole − major` (`CminComp_11_decomp`), and "the major-arc part gives the same main term by the
standard major-arc estimate (the Type I form of Theorem 13.5)".

The decomposition chain is formalized here (Chapter 16 lemmas); the quoted major-arc main-term
estimate is not yet formalized in this package, so it enters as the explicit hypothesis `hMajor`.
(Once `hMajor` is discharged this becomes the unconditional Lemma 16.2a.) -/
theorem C11_classical_count
    (hMajor : Filter.Tendsto (fun N : ℕ =>
        ‖(∫ α in majorArcs N, F1 N α * F1 N α * e (-(N : ℝ) * α))
          - ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
              (if m + n = N then (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N n : ℂ) else 0)‖
        / (N : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 1 1‖ / (N : ℝ)) Filter.atTop (nhds 0) := by
  have hpoint : ∀ N : ℕ, CminComp (majorArcs N) N 1 1
      = -((∫ α in majorArcs N, F1 N α * F1 N α * e (-(N : ℝ) * α))
          - ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
              (if m + n = N then (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N n : ℂ) else 0)) := by
    intro N
    rw [CminComp_11_decomp N, integral01_F1_sq N]
    ring
  have hcongr : (fun N : ℕ => ‖CminComp (majorArcs N) N 1 1‖ / (N : ℝ))
      = fun N : ℕ =>
          ‖(∫ α in majorArcs N, F1 N α * F1 N α * e (-(N : ℝ) * α))
            - ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
                (if m + n = N then (vaughanLambda1 N m : ℂ) * (vaughanLambda1 N n : ℂ) else 0)‖
            / (N : ℝ) := by
    funext N
    rw [hpoint N, norm_neg]
  rw [hcongr]
  exact hMajor

/-- **Original §21 L3348**: `C_𝔪^(1,1) = Σ_k κ(k)(Λ₁*Λ₁)(N+k)` (real-valued form,
obtained by bridging Ch16's `C11_spectral_kappa` with `kappa`/`kappaComplex`). -/
lemma C11_eq_kappa_real_conv (N : ℕ) :
    (CminComp (majorArcs N) N 1 1).re =
      ∑ k ∈ Finset.range (2 * N + 1),
        kappa N ((k : ℤ) - (N : ℤ)) * (rConv11 N ((k : ℤ) - (N : ℤ))).re := by
  rw [C11_spectral_kappa, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hr : rConv11 N ((k : ℤ) - (N : ℤ)) = ((rConv11 N ((k : ℤ) - (N : ℤ))).re : ℂ) :=
    rConv11_eq_ofReal_re N _
  have hk' : (kappaComplex N ((k : ℤ) - (N : ℤ))).re = kappa N ((k : ℤ) - (N : ℤ)) :=
    kappaComplex_re N _
  rw [hr]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hk', mul_comm]
 /-! ## §21 Lemma 21.2b: main-term decomposition of `C_𝔪^(1,1)` (original L3356) -/

/-- `symPartialSum` is additive -/
lemma symPartialSum_add' (J : ℕ) (f g : ℤ → ℝ) :
    symPartialSum J (fun k => f k + g k) = symPartialSum J f + symPartialSum J g := by
  unfold symPartialSum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [add_assoc, add_comm, add_left_comm]

/-- `symPartialSum` is homogeneous under scalar multiplication -/
lemma symPartialSum_const_mul' (J : ℕ) (c : ℝ) (f : ℤ → ℝ) :
    symPartialSum J (fun k => c * f k) = c * symPartialSum J f := by
  unfold symPartialSum
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **Original §21 L3356**: main-term decomposition of `C_𝔪^(1,1)` (exact form):
`Re C_𝔪 = N·Σ_{|k|≤N}κ(k) + Σ_k κ(k)(k−1) + Σ_k κ(k)[c_k − (N+k−1)]`. -/
lemma C11_re_eq_N_kappa_sum_add_error (N : ℕ) :
    (CminComp (majorArcs N) N 1 1).re
      = (N : ℝ) * symPartialSum N (fun k => kappa N k)
        + symPartialSum N (fun k => kappa N k * ((k : ℝ) - 1))
        + ∑ k ∈ Finset.range (2*N+1),
            kappa N ((k : ℤ) - (N : ℤ)) *
              ((rConv11 N ((k : ℤ) - (N : ℤ))).re - ((k : ℝ) - 1)) := by
  rw [C11_eq_kappa_real_conv]
  have hterm : ∀ k ∈ Finset.range (2*N+1),
      kappa N ((k : ℤ) - (N : ℤ)) * (rConv11 N ((k : ℤ) - (N : ℤ))).re
        = kappa N ((k : ℤ) - (N : ℤ)) * ((k : ℝ) - 1)
          + kappa N ((k : ℤ) - (N : ℤ)) *
              ((rConv11 N ((k : ℤ) - (N : ℤ))).re - ((k : ℝ) - 1)) := by
    intro k hk; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  have hsym : (∑ k ∈ Finset.range (2*N+1), kappa N ((k : ℤ) - (N : ℤ)) * ((k : ℝ) - 1))
      = symPartialSum N (fun kp : ℤ => kappa N kp * ((kp : ℝ) + (N : ℝ) - 1)) := by
    rw [← sum_range_sym N (fun kp : ℤ => kappa N kp * ((kp : ℝ) + (N : ℝ) - 1))]
    apply Finset.sum_congr rfl
    intro k hk
    have hcast : ((((k : ℤ) - (N : ℤ)) : ℤ) : ℝ) = (k : ℝ) - (N : ℝ) := by push_cast; ring
    rw [hcast]; ring
  rw [hsym]
  have hdecomp : (fun kp : ℤ => kappa N kp * ((kp : ℝ) + (N : ℝ) - 1))
      = (fun kp : ℤ => kappa N kp * ((kp : ℝ) - 1) + (N : ℝ) * kappa N kp) := by
    funext kp; ring
  rw [hdecomp, symPartialSum_add', symPartialSum_const_mul']
  ring
 /-! ## §21 L3358–L3360: main-term estimates -/

/-- **Original §21 L3358–L3360**: the main term `N·Σ_{|k|≤N}κ(k) + Σ_k κ(k)(k−1)` of `C_𝔪^(1,1)` is `o(N)`.

Original: "The first term equals $N\cdot O(1/P)=O(N/P)=o(N)$. The second term: $\kappa$ is an even
function, the inner pairwise cancellation leaves only boundary terms, and moment pairing gives
$\sum_k\kappa(k)(k-1)=-\sum_{|k|\le N}\kappa(k)=O(1/P)=o(N)$." -/
lemma C11_main_part_tendsto_zero :
    Filter.Tendsto (fun N : ℕ =>
      ((N : ℝ) * symPartialSum N (fun k => kappa N k)
        + symPartialSum N (fun k => kappa N k * ((k : ℝ) - 1))) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := kappa_total_sum_bound
  have hform : ∀ N : ℕ, 1 ≤ N →
      ((N : ℝ) * symPartialSum N (fun k => kappa N k)
          + symPartialSum N (fun k => kappa N k * ((k : ℝ) - 1))) / (N : ℝ)
        = ((N : ℝ) - 1) / (N : ℝ) * symPartialSum N (fun k => kappa N k) := by
    intro N hN
    rw [symPartialSum_kappa_mul_sub_one]
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    field_simp
    ring
  have hP : Filter.Tendsto (fun N : ℕ => paramP N) Filter.atTop Filter.atTop :=
    arcCutoff_tendsto_atTop
  have hCP : Filter.Tendsto (fun N : ℕ => C / paramP N) Filter.atTop (nhds 0) := by
    simpa using hP.const_div_atTop C
  have hkey : ∀ N : ℕ, 1 ≤ N →
      ‖((N : ℝ) - 1) / (N : ℝ) * symPartialSum N (fun k => kappa N k)‖ ≤ C / paramP N := by
    intro N hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : |((N : ℝ) - 1) / (N : ℝ)| ≤ 1 := by
      have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      have hnn : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) :=
        div_nonneg (by linarith) (le_of_lt hNpos)
      rw [abs_of_nonneg hnn, div_le_one hNpos]
      linarith
    rw [Real.norm_eq_abs, abs_mul]
    calc |((N : ℝ) - 1) / (N : ℝ)| * |symPartialSum N (fun k => kappa N k)|
        ≤ 1 * |symPartialSum N (fun k => kappa N k)| := by
            apply mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = |symPartialSum N (fun k => kappa N k)| := one_mul _
      _ ≤ C / paramP N := hC N
  have hmain : Filter.Tendsto
      (fun N : ℕ => ((N : ℝ) - 1) / (N : ℝ) * symPartialSum N (fun k => kappa N k))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hCP
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact hkey N hN
  exact hmain.congr' (by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (hform N hN).symm)

end

 /-! ## §17.4 deferred from Ch17 (forward references to Ch18/Ch21) -/

/- Proposition 17.7 (complete counting identity): `V_m = Σ_{k≠0} κ(k)(R(k) − R(0)) + o(N/L)`.
   Proved below, after Lemma 15.1 whose `L²` bound it uses. -/

/-- Lemma 17.7a (i): the `𝔖`-weighted smooth model of `R(k)`:
`R̃^{sm}(k) = 𝔖(N+k)·(N+k)/L²`.  (For odd `M = N+k` the singular series `𝔖(M)` is `0`, which is
exactly the paper's parity indicator `1_{2 | M}`.) -/
noncomputable def RtildeSm (N : ℕ) (k : ℤ) : ℝ :=
  singularSeries (((N : ℤ) + k).toNat) * ((((N : ℤ) + k).toNat : ℕ) : ℝ) / (logN N) ^ 2



/- **Lemma 17.10a** (expansion of `R(k)`, paper (17.13)):
`R(k) = R̃^{sm}(k) + R^{aff}(k) + Σ_{|γ|≤T} (m_ρ/(Lρ)) C_ρ M^ρ + R^{err}(k)`.

This decomposition cannot yet be stated faithfully in this package: the components `R^{aff}`,
the five classes `C_ρ` and the strict remainder `R^{err}` (17.13a) are not defined here, and the
previous placeholder (a single `big-O` claim `R(k) − 𝔖(M)M/L² = O(N/L³)`) is *not* the paper's
lemma and is in fact false (the zero-residue sum is of size `≫ N/L³`).  It has therefore been
withdrawn; the paper's Lemma 17.10a is recorded as a deferred target in `FIDELITY.md`. -/


 /-! ## Skeleton of original Prop 17.7 (`R(k) = Σ_{n+p=N+k} Λ(n)ρ_p`) -/

open scoped BigOperators
open Complex Classical MeasureTheory

/-- Indicator-function form of `E₁` -/
lemma E1_eq_indicator' (N : ℕ) (α : ℝ) :
    E1 N α = ∑ n ∈ Finset.range (N + 1), (if n.Prime then (weight N n : ℂ) else 0) * e (α * (n : ℝ)) := by
  unfold E1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : n.Prime <;> simp [h]

/-- **Original Prop 17.7**: indicator-function form of `R(k) = Σ_{n+p=N+k} Λ(n)ρ_p` -/
lemma RCount_eq_sum_indicator (N k : ℕ) (hk : k ≤ 2 * N) :
    RCount N ((k : ℤ) - (N : ℤ))
      = ∑ y ∈ Finset.range (N + 1),
          if (y ≤ k ∧ k - y ≤ N ∧ Nat.Prime (k - y)) then
            vonMangoldt y * weight N (k - y)
          else 0 := by
  unfold RCount
  rw [Finset.sum_filter]
  have hkN : ((N : ℤ) + ((k : ℤ) - (N : ℤ))).toNat = k := by
    rw [show ((N : ℤ) + ((k : ℤ) - (N : ℤ))) = (k : ℤ) from by ring]
    simp
  rw [hkN]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h3 : Nat.Prime (k - y)
  · have hle : y ≤ k := by have := h3.two_le; omega
    by_cases h2 : k - y ≤ N
    · by_cases h4 : vonMangoldt y = 0 <;> simp [h3, hle, h2, h4]
    · simp [h3, hle, h2]
  · simp [h3]

/-- **Original Prop 17.7 (a)**: `F·E₁·e(−Nα) = Σ_k R(k)·e(kα)` (Fourier expansion). -/
lemma F_E1_e_spectral (N : ℕ) (α : ℝ) :
    F N α * E1 N α * e (-(N : ℝ) * α)
      = ∑ k ∈ Finset.range (2 * N + 1),
          (RCount N ((k : ℤ) - (N : ℤ)) : ℂ) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
  unfold F
  rw [E1_eq_indicator']
  rw [show e (-(N : ℝ) * α) = e (-((N : ℝ) * α)) from by congr 1; exact neg_mul (N : ℝ) α]
  rw [exp_sum_convolution N (fun m => (vonMangoldt m : ℂ))
        (fun n => if n.Prime then (weight N n : ℂ) else 0) α]
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  simp only [Prod.fst, Prod.snd]
  rw [RCount_eq_sum_indicator N k (by omega)]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y hy
  have he : e (α * (k : ℝ) - (N : ℝ) * α) = e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) := by
    congr 1; push_cast; ring
  by_cases h1 : y ≤ k
  · by_cases h2 : k - y ≤ N
    · by_cases h3 : Nat.Prime (k - y)
      · simp [h1, h2, h3, he]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · have hp0 : ¬ Nat.Prime (k - y) := by
      have hz : k - y = 0 := by omega
      rw [hz]; exact Nat.not_prime_zero
    simp [h1, hp0]

/-- **Parseval inversion of original Prop 17.7 (a)**: `∫_𝔪 F·E₁·e(−Nα) = Σ_k R(k)·κ(k)`. -/
lemma integral_F_E1_eq_sum_kappa_R (N : ℕ) :
    minorArcIntegral (majorArcs N) (fun α => F N α * E1 N α * e (-(N : ℝ) * α))
      = ∑ k ∈ Finset.range (2 * N + 1),
          (RCount N ((k : ℤ) - (N : ℤ)) : ℂ) * kappaComplex N ((k : ℤ) - (N : ℤ)) := by
  unfold minorArcIntegral
  have hpt : ∀ α : ℝ, F N α * E1 N α * e (-(N : ℝ) * α)
      = ∑ k ∈ Finset.range (2 * N + 1),
          (RCount N ((k : ℤ) - (N : ℤ)) : ℂ) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α) :=
    fun α => F_E1_e_spectral N α
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [MeasureTheory.integral_const_mul]
    congr 1
  · intro k hk
    -- each term is continuous, hence integrable
    have hfin : MeasureTheory.volume (Set.Icc (0:ℝ) 1 \ majorArcs N) < ⊤ := by
      calc MeasureTheory.volume (Set.Icc (0:ℝ) 1 \ majorArcs N) ≤ MeasureTheory.volume (Set.Icc (0:ℝ) 1) :=
            MeasureTheory.measure_mono (Set.diff_subset)
        _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hcont : Continuous (fun α : ℝ => (RCount N ((k : ℤ) - (N : ℤ)) : ℂ) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)) := by
      unfold e; fun_prop
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun α : ℝ => (RCount N ((k : ℤ) - (N : ℤ)) : ℂ) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α))
        (MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1 \ majorArcs N)) := hcont.aestronglyMeasurable
    have hb : ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1 \ majorArcs N)),
        ‖(RCount N ((k : ℤ) - (N : ℤ)) : ℂ) * e ((((k : ℤ) - (N : ℤ) : ℤ) : ℝ) * α)‖ ≤ ‖(RCount N ((k : ℤ) - (N : ℤ)) : ℂ)‖ := by
      filter_upwards with α
      rw [norm_mul, e_norm, mul_one]
    exact MeasureTheory.IntegrableOn.of_bound hfin hmeas _ hb



/-- `(log N)² / P → 0` (`P = e^{(log N)^{1/4}}`) — the ratio needed by Prop 17.7 (c). -/
lemma logN_sq_div_paramP_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => (logN N) ^ 2 / paramP N) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hquarter : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (1/4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hlog
  have h8 : Filter.Tendsto (fun x : ℝ => x ^ 8 / Real.exp x) Filter.atTop (nhds 0) :=
    (Real.isLittleO_pow_exp_atTop (n := 8)).tendsto_div_nhds_zero
  have hcomp : Filter.Tendsto
      (fun N : ℕ => ((Real.log (N : ℝ)) ^ (1/4 : ℝ)) ^ 8 / Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ)))
      Filter.atTop (nhds 0) := h8.comp hquarter
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  unfold logN paramP arcCutoff
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL)]
  norm_num

/-- `R(0) ≤ (N+1)·log N` (the crude bound `R(0) ≪ N` used in original Prop 17.7 (c)). -/
lemma RCount_zero_le (N : ℕ) (hN : 1 < N) :
    RCount N 0 ≤ ((N : ℝ) + 1) * Real.log (N : ℝ) := by
  unfold RCount
  have htoNat : ((N : ℤ) + (0 : ℤ)).toNat = N := by simp
  rw [htoNat]
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hterm : ∀ n ∈ (Finset.range (N + 1)).filter
      (fun n => vonMangoldt n ≠ 0 ∧ N - n ≤ N ∧ (N - n).Prime),
      vonMangoldt n * weight N (N - n) ≤ Real.log (N : ℝ) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnran, hne, _, hp⟩ := hn
    have hnN : n ≤ N := by omega
    have hp0 : 0 < N - n := hp.pos
    have hnpos : 0 < n := by
      by_contra h
      have h0 : n = 0 := by omega
      exact hne (by simp [h0, vonMangoldt])
    have h1 : vonMangoldt n ≤ Real.log (N : ℝ) := by
      calc vonMangoldt n ≤ Real.log (n : ℝ) := vonMangoldt_le_log n
        _ ≤ Real.log (N : ℝ) := by
            apply Real.log_le_log
            · exact_mod_cast hnpos
            · exact_mod_cast hnN
    have h2 : weight N (N - n) ≤ 1 := weight_le_one N (N - n) hN hp0
    calc vonMangoldt n * weight N (N - n)
        ≤ Real.log (N : ℝ) * 1 := by
          apply mul_le_mul h1 h2 (weight_nonneg N (N-n) hN hp0 (by omega)) hlogN
      _ = Real.log (N : ℝ) := mul_one _
  calc ∑ n ∈ (Finset.range (N + 1)).filter
        (fun n => vonMangoldt n ≠ 0 ∧ N - n ≤ N ∧ (N - n).Prime),
        vonMangoldt n * weight N (N - n)
      ≤ ∑ n ∈ (Finset.range (N + 1)).filter
        (fun n => vonMangoldt n ≠ 0 ∧ N - n ≤ N ∧ (N - n).Prime), Real.log (N : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range (N + 1)).filter
        (fun n => vonMangoldt n ≠ 0 ∧ N - n ≤ N ∧ (N - n).Prime)).card : ℝ) * Real.log (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) * Real.log (N : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hlogN
        have hc : (((Finset.range (N + 1)).filter
            (fun n => vonMangoldt n ≠ 0 ∧ N - n ≤ N ∧ (N - n).Prime)).card : ℝ) ≤ ((N : ℝ) + 1) := by
          have h1 : ((Finset.range (N + 1)).filter
              (fun n => vonMangoldt n ≠ 0 ∧ N - n ≤ N ∧ (N - n).Prime)).card ≤ (Finset.range (N + 1)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have h2 : (Finset.range (N + 1)).card = N + 1 := Finset.card_range (N + 1)
          calc (((Finset.range (N + 1)).filter
              (fun n => vonMangoldt n ≠ 0 ∧ N - n ≤ N ∧ (N - n).Prime)).card : ℝ)
              ≤ ((Finset.range (N + 1)).card : ℝ) := by exact_mod_cast h1
            _ = ((N : ℝ) + 1) := by rw [h2]; push_cast; ring
        exact hc

 /-! ## Original Prop 17.7 (c): `R(0)·Σκ = o(N/L)` -/

/-- `R(k) ≥ 0` -/
lemma RCount_nonneg'' (N : ℕ) (hN : 1 < N) (k : ℤ) : 0 ≤ RCount N k := by
  unfold RCount
  apply Finset.sum_nonneg
  intro n hn
  rw [Finset.mem_filter] at hn
  obtain ⟨-, -, hle, hp⟩ := hn
  exact mul_nonneg (vonMangoldt_nonneg n) (weight_nonneg N _ hN hp.pos (by omega))

/-- **Original Prop 17.7 (c)**: `R(0)·Σ_{|k|≤N}κ(k) = o(N/L)`.
Original: `≪ |R(0)|·|Φ(1)| ≪ N/P = o(N/L)`, where `|Φ(1)| ≪ 1/P`. -/
lemma R0_mul_kappa_sum_tendsto_zero :
    Filter.Tendsto (fun N : ℕ =>
      (RCount N 0 * symPartialSum N (fun k => kappa N k)) / ((N : ℝ) / logN N))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := kappa_total_sum_bound
  have hbound : Filter.Tendsto (fun N : ℕ => (2 * |C|) * ((logN N) ^ 2 / paramP N)) Filter.atTop (nhds 0) := by
    have h := logN_sq_div_paramP_tendsto_zero.const_mul (2 * |C|)
    simpa using h
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [Filter.eventually_gt_atTop 1] with N hN
  have hL : 0 < logN N := logN_pos N hN
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hR : RCount N 0 ≤ ((N:ℝ)+1) * logN N := RCount_zero_le N hN
  have hRnn : 0 ≤ RCount N 0 := RCount_nonneg'' N hN 0
  have hCbound : |symPartialSum N (fun k => kappa N k)| ≤ C / paramP N := hC N
  have hP : 0 < paramP N := arcCutoff_pos N
  have hCnn : 0 ≤ C := by
    have h1 : 0 ≤ C / paramP N := le_trans (abs_nonneg _) hCbound
    calc 0 ≤ paramP N * (C / paramP N) := mul_nonneg hP.le h1
      _ = C := by field_simp
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < (N:ℝ) / logN N)]
  have h1 : |RCount N 0 * symPartialSum N (fun k => kappa N k)|
      ≤ ((N:ℝ)+1) * logN N * (C / paramP N) := by
    rw [abs_mul, abs_of_nonneg hRnn]
    calc RCount N 0 * |symPartialSum N (fun k => kappa N k)|
        ≤ (((N:ℝ)+1) * logN N) * (C / paramP N) := by
          apply mul_le_mul hR hCbound (abs_nonneg _) (by positivity)
      _ = ((N:ℝ)+1) * logN N * (C / paramP N) := by ring
  have hstep : |RCount N 0 * symPartialSum N (fun k => kappa N k)| / ((N:ℝ) / logN N)
      ≤ (((N:ℝ)+1) * logN N * (C / paramP N)) / ((N:ℝ) / logN N) := by
    apply div_le_div_of_nonneg_right h1 (by positivity)
  refine le_trans hstep ?_
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hratio : ((N:ℝ)+1) / (N:ℝ) ≤ 2 := by
    rw [div_le_iff₀ hNpos]; linarith
  have hkey : ((N:ℝ)+1) * logN N * (C / paramP N) / ((N:ℝ) / logN N)
      = (((N:ℝ)+1) / (N:ℝ)) * (C * ((logN N)^2 / paramP N)) := by
    field_simp
  rw [hkey]
  have hfac2 : 0 ≤ (logN N)^2 / paramP N := by positivity
  have hCabs : C ≤ |C| := le_abs_self C
  have h1' : (((N:ℝ)+1) / (N:ℝ)) * (C * ((logN N)^2 / paramP N))
      ≤ 2 * (C * ((logN N)^2 / paramP N)) :=
    mul_le_mul_of_nonneg_right hratio (mul_nonneg hCnn hfac2)
  nlinarith [h1', hfac2, hCabs, hCnn]

 /-! ## Original Lemma 15.1 (`L2` bound for F) -/

/-- `L2normSq (F N) = Σ_{n≤N} Λ(n)²` (Parseval). -/
lemma L2normSq_F_eq (N : ℕ) :
    L2normSq (F N) = ∑ n ∈ Finset.range (N + 1), (vonMangoldt n) ^ 2 := by
  unfold F
  rw [L2normSq_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]

/-- **Original Lemma 15.1 (F part)**: `‖F‖₂² ≤ (N+1)(log N)²`. -/
lemma L2normSq_F_le (N : ℕ) (hN : 1 < N) :
    L2normSq (F N) ≤ ((N : ℝ) + 1) * (logN N) ^ 2 := by
  rw [L2normSq_F_eq]
  have hlogN : 0 ≤ logN N := (logN_pos N hN).le
  calc ∑ n ∈ Finset.range (N + 1), (vonMangoldt n) ^ 2
      ≤ ∑ n ∈ Finset.range (N + 1), (logN N) ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_range] at hn
        have h2 : vonMangoldt n ≤ logN N := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · subst h0
            simp only [vonMangoldt]
            norm_num
            exact hlogN
          · calc vonMangoldt n ≤ Real.log (n : ℝ) := vonMangoldt_le_log n
              _ ≤ Real.log (N : ℝ) := by
                  apply Real.log_le_log (by positivity)
                  exact_mod_cast (by omega : n ≤ N)
              _ = logN N := rfl
        have hnn : 0 ≤ vonMangoldt n := vonMangoldt_nonneg n
        nlinarith [h2, hnn, hlogN]
    _ = ((N : ℝ) + 1) * (logN N) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring




/-- `‖∫_𝔪 F·E₂·e(−Nα)‖ ≤ ‖F‖₂·‖E₂‖₂` (Cauchy–Schwarz at the level of the minor-arc integral). -/
lemma integral_F_E2_norm_le (N : ℕ) :
    ‖minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α))‖
      ≤ Real.sqrt (L2normSq (F N)) * Real.sqrt (L2normSq (E2 N)) := by
  unfold minorArcIntegral
  have hcontF : Continuous (F N) := by
    unfold F
    exact continuous_finsetSum _ (fun n hn => continuous_const.mul (cont_e_nat n))
  have hcontE : Continuous (E2 N) := continuous_E2 N
  calc
    ‖∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), F N x * E2 N x * e (-(N : ℝ) * x)‖
        ≤ ∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), ‖F N x * E2 N x * e (-(N : ℝ) * x)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), ‖F N x‖ * ‖E2 N x‖ := by
          congr 1
          funext x
          rw [Complex.norm_mul, Complex.norm_mul, norm_e_eq_one]
          ring
    _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖F N x‖ * ‖E2 N x‖ := by
          apply MeasureTheory.setIntegral_mono_set
          · exact (hcontF.norm.mul hcontE.norm).continuousOn.integrableOn_Icc
          · exact Filter.Eventually.of_forall (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
          · exact Filter.Eventually.of_forall (fun x hx => hx.1)
    _ ≤ Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖F N x‖ ^ 2)
          * Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖E2 N x‖ ^ 2) :=
          cauchy_schwarz_Icc (F N) (E2 N) hcontF hcontE
    _ = Real.sqrt (L2normSq (F N)) * Real.sqrt (L2normSq (E2 N)) := by
          rw [L2normSq_eq_setIntegral_Icc, L2normSq_eq_setIntegral_Icc]

/-- `(Nat.log 2 N : ℝ) ≤ 2 * logN N` (`N ≥ 1`). -/
lemma natLog2_le_two_logN (N : ℕ) (hN : 1 ≤ N) : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * logN N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
    have h2 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    exact_mod_cast h2
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log 2 N)) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hm0 : (0 : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) := by positivity
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by nlinarith [Real.log_two_gt_d9]
  unfold logN
  nlinarith [hlog, hm0, hlog2pos, hlog2]

/-- `sqrt(√N + 1) ≤ 2 * N^{1/4}`. -/
lemma sqrt_sqrtN_add_one_le (N : ℕ) (hN : 1 ≤ N) :
    Real.sqrt (Real.sqrt (N : ℝ) + 1) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.mpr hN1
  have hsqrtnn : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
  have hp : (0 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hp, ?_⟩
  have hsq : (2 * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = 4 * Real.sqrt (N : ℝ) := by
    rw [mul_pow]
    have h2 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      rw [show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 from by norm_num, Real.sqrt_eq_rpow]
    rw [h2]; ring
  rw [hsq]
  nlinarith [hsqrt1, hsqrtnn]

/-- The `E₂` term is `o(N/L)` (Prop 17.7, step (b): Cauchy–Schwarz + Lemma 15.1). -/
lemma E2term_tendsto :
    Tendsto (fun N : ℕ =>
      ‖minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α))‖
        / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hB : Tendsto (fun N : ℕ => 16 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 5 / (N : ℝ) ^ (1 / 4 : ℝ))
      atTop (nhds 0) := by
    have h := Tendsto.const_mul (16 : ℝ) (tendsto_one_add_log_pow_div 5 (1 / 4) (by norm_num) (by norm_num))
    have h' : Tendsto (fun N : ℕ => 16 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 5 / (N : ℝ) ^ (1 / 4 : ℝ))
        atTop (nhds (16 * 0)) := by
      exact h.congr' (by filter_upwards with N; simp [mul_div_assoc])
    simpa [mul_zero] using h'
  refine squeeze_zero' ?_ ?_ hB
  · filter_upwards [eventually_gt_atTop 1] with N hN
    exact div_nonneg (norm_nonneg _) (div_nonneg (by exact_mod_cast (Nat.zero_le N)) (logN_pos N hN).le)
  · filter_upwards [eventually_gt_atTop 2] with N hN
    have hN1 : (1 : ℕ) ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hLnonneg : (0 : ℝ) ≤ logN N := hLpos.le
    have hKpos : (0 : ℝ) < 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
      have h0 : (0:ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
      linarith
    have hK1 : (1 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
      have h0 : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
      linarith
    have hLle : logN N ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
      have hpos : (0:ℝ) < (N : ℝ) := hNpos
      have hle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + 1)
      have h2 := Real.log_le_log hpos hle
      unfold logN
      linarith
    have hF : Real.sqrt (L2normSq (F N))
        ≤ 2 * Real.sqrt (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
      have hle := L2normSq_F_le N (by omega)
      have hsq : Real.sqrt (L2normSq (F N)) ≤ Real.sqrt (((N : ℝ) + 1) * (logN N) ^ 2) :=
        Real.sqrt_le_sqrt hle
      have hmul : Real.sqrt (((N : ℝ) + 1) * (logN N) ^ 2)
          = Real.sqrt ((N : ℝ) + 1) * logN N := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hLnonneg]
      have hNle : ((N : ℝ) + 1) ≤ 2 * (N : ℝ) := by
        have h2 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
        linarith
      have hsq1 : Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt hNle
      have hsq2 : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) _
      have hsq3 : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      calc Real.sqrt (L2normSq (F N)) ≤ Real.sqrt ((N : ℝ) + 1) * logN N := by rw [← hmul]; exact hsq
        _ ≤ (Real.sqrt 2 * Real.sqrt (N : ℝ)) * logN N :=
            mul_le_mul_of_nonneg_right (hsq2 ▸ hsq1) hLnonneg
        _ ≤ (2 * Real.sqrt (N : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
            apply mul_le_mul
            · nlinarith [hsq3, Real.sqrt_nonneg (N:ℝ)]
            · exact hLle
            · exact hLnonneg
            · positivity
    have hE : Real.sqrt (L2normSq (E2 N)) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) * (2 * logN N + 2) := by
      have hle := L2normSq_E2_le N (by omega)
      have hsq : Real.sqrt (L2normSq (E2 N))
          ≤ Real.sqrt ((((Nat.sqrt N : ℕ) : ℝ) + 1) * (((Nat.log 2 N : ℕ) : ℝ) + 1)) :=
        Real.sqrt_le_sqrt hle
      have hmul : Real.sqrt ((((Nat.sqrt N : ℕ) : ℝ) + 1) * (((Nat.log 2 N : ℕ) : ℝ) + 1))
          = Real.sqrt (((Nat.sqrt N : ℕ) : ℝ) + 1) * Real.sqrt ((((Nat.log 2 N : ℕ) : ℝ) + 1)) :=
        Real.sqrt_mul (by positivity) _
      have hsqrtN : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have h2 : ((Nat.sqrt N : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by
          exact_mod_cast Nat.sqrt_le' N
        exact h2
      have hsqrtN1 : Real.sqrt (((Nat.sqrt N : ℕ) : ℝ) + 1) ≤ Real.sqrt (Real.sqrt (N : ℝ) + 1) := by
        apply Real.sqrt_le_sqrt
        linarith
      have hsqrtN2 : Real.sqrt (Real.sqrt (N : ℝ) + 1) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) :=
        sqrt_sqrtN_add_one_le N hN1
      have hlog2le : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * logN N := natLog2_le_two_logN N hN1
      have hlog2le1 : ((Nat.log 2 N : ℕ) : ℝ) + 1 ≤ 2 * logN N + 2 := by linarith
      have hsqrtlog : Real.sqrt ((((Nat.log 2 N : ℕ) : ℝ) + 1)) ≤ 2 * logN N + 2 := by
        have h2 : Real.sqrt ((((Nat.log 2 N : ℕ) : ℝ) + 1)) ≤ (((Nat.log 2 N : ℕ) : ℝ) + 1) + 1 := by
          nlinarith [Real.sqrt_nonneg ((((Nat.log 2 N : ℕ) : ℝ) + 1)),
            Real.sq_sqrt (by positivity : (0:ℝ) ≤ (((Nat.log 2 N : ℕ) : ℝ) + 1))]
        linarith
      calc Real.sqrt (L2normSq (E2 N))
          ≤ Real.sqrt (((Nat.sqrt N : ℕ) : ℝ) + 1) * Real.sqrt ((((Nat.log 2 N : ℕ) : ℝ) + 1)) := by
            rw [← hmul]; exact hsq
        _ ≤ (2 * (N : ℝ) ^ (1 / 4 : ℝ)) * (2 * logN N + 2) := by
            have h12 : Real.sqrt (((Nat.sqrt N : ℕ) : ℝ) + 1) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) :=
              hsqrtN1.trans hsqrtN2
            exact mul_le_mul h12 hsqrtlog (by positivity) (by positivity)
    have hM : ‖minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α))‖
        ≤ (2 * Real.sqrt (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)))
          * (2 * (N : ℝ) ^ (1 / 4 : ℝ) * (2 * logN N + 2)) := by
      calc ‖minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α))‖
          ≤ Real.sqrt (L2normSq (F N)) * Real.sqrt (L2normSq (E2 N)) := integral_F_E2_norm_le N
        _ ≤ (2 * Real.sqrt (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)))
            * (2 * (N : ℝ) ^ (1 / 4 : ℝ) * (2 * logN N + 2)) := by
            apply mul_le_mul hF hE
            · exact Real.sqrt_nonneg _
            · positivity
    calc ‖minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α))‖ / ((N : ℝ) / logN N)
        = ‖minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α))‖ * logN N / (N : ℝ) := by
          field_simp
      _ ≤ ((2 * Real.sqrt (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)))
            * (2 * (N : ℝ) ^ (1 / 4 : ℝ) * (2 * logN N + 2))) * logN N / (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ hNpos.le
          exact mul_le_mul_of_nonneg_right hM hLnonneg
      _ = 4 * (N : ℝ) ^ (-(1 / 4) : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ))
            * ((2 * logN N + 2) * logN N) := by
          rw [Real.sqrt_eq_rpow]
          have hcomb : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)
              = (N : ℝ) ^ (-(1 / 4) : ℝ) := by
            rw [← Real.rpow_add hNpos]
            have hsub := Real.rpow_sub hNpos (x := (N : ℝ)) (1 / 2 + 1 / 4) 1
            rw [Real.rpow_one] at hsub
            rw [← hsub]
            norm_num
          calc 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ))
                * (2 * (N : ℝ) ^ (1 / 4 : ℝ) * (2 * logN N + 2)) * logN N / (N : ℝ)
              = 4 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) * ((2 * logN N + 2) * logN N)
                * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) := by
                field_simp
                ring
            _ = 4 * (N : ℝ) ^ (-(1 / 4) : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ))
                * ((2 * logN N + 2) * logN N) := by
                rw [hcomb]
                ring
      _ ≤ 16 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 5 / (N : ℝ) ^ (1 / 4 : ℝ) := by
          have hK3 : (1 + Real.log ((N + 1 : ℕ) : ℝ)) * ((2 * logN N + 2) * logN N)
              ≤ 4 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 := by
            have h2 : (0:ℝ) ≤ logN N := hLnonneg
            have hLL : logN N * logN N
                ≤ (1 + Real.log ((N + 1 : ℕ) : ℝ)) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
              nlinarith [hLle, hLnonneg, hKpos.le]
            nlinarith [hLL, hLle, hK1, hKpos.le]
          have hK35 : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3
              ≤ (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 5 := by
            have h2 : (1:ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := hK1
            have h3 : (1:ℝ) ≤ (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
            calc (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3
                = (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * 1 := by ring
              _ ≤ (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3
                  * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
                  apply mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 5 := by ring
          have hneg : (N : ℝ) ^ (-(1 / 4) : ℝ) = ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
            rw [Real.rpow_neg hNpos.le]
          rw [hneg]
          have hp : (0:ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
          rw [div_eq_mul_inv]
          calc 4 * ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (1 + Real.log ((N + 1 : ℕ) : ℝ))
                * ((2 * logN N + 2) * logN N)
              = 4 * ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹
                * ((1 + Real.log ((N + 1 : ℕ) : ℝ)) * ((2 * logN N + 2) * logN N)) := by ring
            _ ≤ 4 * ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹
                * (4 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3) := by
                apply mul_le_mul_of_nonneg_left hK3 (by positivity)
            _ = 16 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by ring
            _ ≤ 16 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 5 * ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                nlinarith [hK35]

/-- `Vmin = ∫_m F·E₁·e − ∫_m F·E₂·e` (linearity of the minor-arc integral). -/
lemma Vmin_eq_E1_sub_E2 (N : ℕ) :
    Vmin (majorArcs N) N
      = minorArcIntegral (majorArcs N) (fun α => F N α * E1 N α * e (-(N : ℝ) * α))
        - minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α)) := by
  unfold Vmin minorArcIntegral ES
  have hcontF : Continuous (F N) := by
    unfold F
    exact continuous_finsetSum _ (fun n hn => continuous_const.mul (cont_e_nat n))
  have hcont : Continuous (fun α : ℝ => e (-(N : ℝ) * α)) := by unfold e; fun_prop
  have h1 : MeasureTheory.IntegrableOn (fun α : ℝ => F N α * E1 N α * e (-(N : ℝ) * α))
      (Set.Icc (0 : ℝ) 1 \ majorArcs N) :=
    ((hcontF.mul (continuous_E1' N)).mul hcont).integrableOn_Icc.mono_set Set.sdiff_subset
  have h2 : MeasureTheory.IntegrableOn (fun α : ℝ => F N α * E2 N α * e (-(N : ℝ) * α))
      (Set.Icc (0 : ℝ) 1 \ majorArcs N) :=
    ((hcontF.mul (continuous_E2 N)).mul hcont).integrableOn_Icc.mono_set Set.sdiff_subset
  rw [← MeasureTheory.integral_sub h1 h2]
  congr 1
  funext α
  ring


 /-! ## Symmetry of the major arcs (the key to Im C_𝔪 = 0) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- `distToInteger (1 - x) = distToInteger x`. -/
lemma distToInteger_one_sub (x : ℝ) : distToInteger (1 - x) = distToInteger x := by
  have h1 : (1:ℝ) - x = (-x) + ((1:ℤ) : ℝ) := by push_cast; ring
  rw [h1, distToInteger_add_int, distToInteger_neg]

/-- `Nat.Coprime (q-a) q` (when `a ≤ q` and `Coprime a q`). -/
lemma coprime_sub_left' {q a : ℕ} (h : Nat.Coprime a q) (hle : a ≤ q) :
    Nat.Coprime (q - a) q := by
  rw [Nat.coprime_iff_gcd_eq_one] at h ⊢
  have h1 : Nat.gcd (q - a) q ∣ a := by
    have hd1 : Nat.gcd (q - a) q ∣ q := Nat.gcd_dvd_right _ _
    have hd2 : Nat.gcd (q - a) q ∣ q - a := Nat.gcd_dvd_left _ _
    have := Nat.dvd_sub hd1 hd2
    rwa [Nat.sub_sub_self hle] at this
  have h2 : Nat.gcd (q - a) q ∣ Nat.gcd a q := Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _)
  rw [h] at h2
  exact Nat.dvd_one.mp h2

/-- Auxiliary: replace the witness `(q,a)` of `majorArcs` by `(q, q-a)` (`a ≥ 1`). -/
lemma majorArcs_step (N : ℕ) {y : ℝ} {q a : ℕ}
    (hq1 : 1 ≤ q) (hqP : (q:ℝ) ≤ arcCutoff N) (ha : a < q) (hcop : Nat.Coprime a q)
    (hdist : distToInteger (y - (a:ℝ)/(q:ℝ)) ≤ arcHalfWidth N q) (ha1 : 1 ≤ a) :
    distToInteger ((1 - y) - ((q - a : ℕ) : ℝ)/(q:ℝ)) ≤ arcHalfWidth N q := by
  have hq0 : (q:ℝ) ≠ 0 := by positivity
  have hqa : ((q - a : ℕ) : ℝ) = (q:ℝ) - (a:ℝ) := by
    have : a ≤ q := by omega
    push_cast [this]; ring
  have hfrac : (1:ℝ) - y - ((q - a : ℕ) : ℝ)/(q:ℝ) = -(y - (a:ℝ)/(q:ℝ)) := by
    rw [hqa]; field_simp; ring
  rw [hfrac, distToInteger_neg]
  exact hdist

/-- **`majorArcs` is symmetric about `1/2`**. -/
lemma majorArcs_symm (N : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ∈ majorArcs N ↔ (1 - x) ∈ majorArcs N := by
  have hstep : ∀ y : ℝ, y ∈ majorArcs N → (1 - y) ∈ majorArcs N := by
    intro y hy
    obtain ⟨hy0, hy1, q, hq1, hqP, a, ha, hcop, hdist⟩ := hy
    refine ⟨by linarith, by linarith, q, hq1, hqP, ?_⟩
    rcases Nat.eq_zero_or_pos a with ha0 | hapos
    · subst ha0
      refine ⟨0, ha, hcop, ?_⟩
      have h0 : ((0:ℕ) : ℝ) / (q:ℝ) = 0 := by simp
      rw [h0, sub_zero]
      rw [distToInteger_one_sub]
      simpa using hdist
    · exact ⟨q - a, by omega, coprime_sub_left' hcop (by omega),
        majorArcs_step N hq1 hqP ha hcop hdist hapos⟩
  constructor
  · exact hstep x
  · intro h
    have := hstep (1 - x) h
    rwa [sub_sub_cancel] at this

end


 /-! ## Symmetry of the minor arcs -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- The minor arcs are measurable. -/
lemma minorArcs_measurable' (N : ℕ) : MeasurableSet (minorArcs N) := by
  unfold minorArcs
  exact measurableSet_Icc.diff (majorArcs_measurable N)

/-- **`minorArcs` is symmetric about `1/2`**. -/
lemma minorArcs_symm (N : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ∈ minorArcs N ↔ (1 - x) ∈ minorArcs N := by
  have h1x0 : 0 ≤ 1 - x := by linarith
  have h1x1 : 1 - x ≤ 1 := by linarith
  unfold minorArcs
  rw [Set.mem_sdiff, Set.mem_sdiff]
  constructor
  · rintro ⟨hxI, hxmaj⟩
    exact ⟨⟨h1x0, h1x1⟩, fun h => hxmaj ((majorArcs_symm N x hx0 hx1).mpr h)⟩
  · rintro ⟨hI, hmaj⟩
    exact ⟨⟨hx0, hx1⟩, fun h => hmaj ((majorArcs_symm N x hx0 hx1).mp h)⟩

end


 /-! ## Measure-preserving change of variables on the minor arcs (x ↦ 1-x) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

lemma measurePreserving_one_sub' : MeasurePreserving (fun x : ℝ => 1 - x) volume volume := by
  have h1 : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    ⟨measurable_neg, by simpa using Measure.map_neg_eq_self (volume : Measure ℝ)⟩
  have h2 : MeasurePreserving (fun x : ℝ => x + 1) volume volume := measurePreserving_add_right volume 1
  have hcomp : MeasurePreserving ((fun x : ℝ => x + 1) ∘ (fun x : ℝ => -x)) volume volume := h2.comp h1
  have heq : (fun x : ℝ => 1 - x) = ((fun x : ℝ => x + 1) ∘ (fun x : ℝ => -x)) := by
    funext x; simp [Function.comp]; ring
  rw [heq]
  exact hcomp

lemma minorArcs_preimage_one_sub (N : ℕ) :
    (fun x : ℝ => 1 - x) ⁻¹' (minorArcs N) = minorArcs N := by
  ext x
  rw [Set.mem_preimage]
  by_cases h0 : 0 ≤ x
  · by_cases h1 : x ≤ 1
    · exact (minorArcs_symm N x h0 h1).symm
    · have hx1 : 1 < x := lt_of_not_ge h1
      constructor
      · intro hmem; unfold minorArcs at hmem; rw [Set.mem_sdiff] at hmem
        exact absurd hmem.1.1 (by linarith)
      · intro hmem; unfold minorArcs at hmem; rw [Set.mem_sdiff] at hmem
        exact absurd hmem.1.2 (by linarith)
  · have hx0 : x < 0 := lt_of_not_ge h0
    constructor
    · intro hmem; unfold minorArcs at hmem; rw [Set.mem_sdiff] at hmem
      exact absurd hmem.1.2 (by linarith)
    · intro hmem; unfold minorArcs at hmem; rw [Set.mem_sdiff] at hmem
      exact absurd hmem.1.1 (by linarith)

end


 /-! ## Change of variables over a symmetric set + Im κ = 0 -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

lemma measurableEmbedding_one_sub' : MeasurableEmbedding (fun x : ℝ => 1 - x) := by
  have h1 : MeasurableEmbedding (fun x : ℝ => -x) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have h2 : MeasurableEmbedding (fun x : ℝ => x + 1) := (MeasurableEquiv.addRight 1).measurableEmbedding
  have hcomp : MeasurableEmbedding ((fun x : ℝ => x + 1) ∘ (fun x : ℝ => -x)) := h2.comp h1
  have heq : (fun x : ℝ => 1 - x) = ((fun x : ℝ => x + 1) ∘ (fun x : ℝ => -x)) := by
    funext x; simp [Function.comp]; ring
  rw [heq]
  exact hcomp

/-- Change of variables over a symmetric set: `∫_𝔪 f(1−α) dα = ∫_𝔪 f α dα`. -/
lemma integral_minorArcs_comp_one_sub (N : ℕ) (f : ℝ → ℂ) :
    ∫ α in minorArcs N, f (1 - α) = ∫ α in minorArcs N, f α := by
  have hs : MeasurableSet (minorArcs N) := minorArcs_measurable' N
  have hmp := measurePreserving_one_sub'
  have hemb := measurableEmbedding_one_sub'
  rw [← MeasureTheory.integral_indicator hs (f := fun α => f (1 - α)),
      ← MeasureTheory.integral_indicator hs (f := f)]
  have hfun : (fun x => (minorArcs N).indicator (fun α => f (1 - α)) x)
      = (fun x => (minorArcs N).indicator f (1 - x)) := by
    funext x
    by_cases hx : x ∈ minorArcs N
    · have hxI : x ∈ Set.Icc (0:ℝ) 1 := by
        have h := hx; unfold minorArcs at h; exact h.1
      have hx' : (1 - x) ∈ minorArcs N := (minorArcs_symm N x hxI.1 hxI.2).mp hx
      simp only [Set.indicator_apply, if_pos hx, if_pos hx']
    · have hx' : (1 - x) ∉ minorArcs N := by
        intro h
        have hI : (1 - x) ∈ Set.Icc (0:ℝ) 1 := by
          have h' := h; unfold minorArcs at h'; exact h'.1
        have := (minorArcs_symm N (1 - x) hI.1 hI.2).mp h
        exact hx (by simpa using this)
      simp only [Set.indicator_apply, if_neg hx, if_neg hx']
  rw [hfun]
  exact hmp.integral_comp hemb (fun α => (minorArcs N).indicator f α)

end


 /-! ## Im κ_ℂ = 0 (minor-arc symmetry + oddness of sin) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

lemma e_im_eq_sin' (x : ℝ) : (e x).im = Real.sin (2 * Real.pi * x) := by
  unfold e
  rw [Complex.exp_im]
  simp

lemma kappaComplex_im_eq (N : ℕ) (k : ℤ) :
    (kappaComplex N k).im = ∫ α in minorArcs N, Real.sin (2 * Real.pi * ((k:ℝ) * α)) := by
  unfold kappaComplex
  have hfin : MeasureTheory.volume (minorArcs N) < ⊤ := by
    calc MeasureTheory.volume (minorArcs N) ≤ MeasureTheory.volume (Set.Icc (0:ℝ) 1) :=
          MeasureTheory.measure_mono (fun x hx => ⟨hx.1.1, hx.1.2⟩)
      _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hcont : Continuous (fun α : ℝ => e ((k:ℝ)*α)) := by unfold e; fun_prop
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun α : ℝ => e ((k:ℝ)*α)) (MeasureTheory.volume.restrict (minorArcs N)) :=
    hcont.aestronglyMeasurable
  have hb : ∀ᵐ α ∂(MeasureTheory.volume.restrict (minorArcs N)), ‖e ((k:ℝ)*α)‖ ≤ 1 := by
    filter_upwards with α
    rw [e_norm]
  have hint : MeasureTheory.IntegrableOn (fun α : ℝ => e ((k:ℝ)*α)) (minorArcs N) :=
    MeasureTheory.IntegrableOn.of_bound hfin hmeas 1 hb
  have h := ContinuousLinearMap.integral_comp_comm Complex.imCLM hint
  calc (∫ α in minorArcs N, e ((k:ℝ)*α)).im
      = Complex.imCLM (∫ α in minorArcs N, e ((k:ℝ)*α)) := by rw [Complex.imCLM_apply]
    _ = ∫ α in minorArcs N, Complex.imCLM (e ((k:ℝ)*α)) := h.symm
    _ = ∫ α in minorArcs N, (e ((k:ℝ)*α)).im := by simp only [Complex.imCLM_apply]
    _ = ∫ α in minorArcs N, Real.sin (2 * Real.pi * ((k:ℝ) * α)) := by
        apply MeasureTheory.setIntegral_congr_fun (minorArcs_measurable' N)
        intro α hα
        exact e_im_eq_sin' ((k:ℝ) * α)

lemma sin_two_pi_int' (k : ℤ) : Real.sin (2 * Real.pi * (k:ℝ)) = 0 := by
  have h : 2 * Real.pi * (k:ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h, Real.sin_int_mul_pi]

lemma cos_two_pi_int' (k : ℤ) : Real.cos (2 * Real.pi * (k:ℝ)) = 1 := by
  have h : 2 * Real.pi * (k:ℝ) = (k:ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_int_mul_two_pi]

lemma integral_minorArcs_comp_one_sub_real (N : ℕ) (f : ℝ → ℝ) :
    ∫ α in minorArcs N, f (1 - α) = ∫ α in minorArcs N, f α := by
  have hs : MeasurableSet (minorArcs N) := minorArcs_measurable' N
  have hmp := measurePreserving_one_sub'
  have hemb := measurableEmbedding_one_sub'
  rw [← MeasureTheory.integral_indicator hs (f := fun α => f (1 - α)),
      ← MeasureTheory.integral_indicator hs (f := f)]
  have hfun : (fun x => (minorArcs N).indicator (fun α => f (1 - α)) x)
      = (fun x => (minorArcs N).indicator f (1 - x)) := by
    funext x
    by_cases hx : x ∈ minorArcs N
    · have hxI : x ∈ Set.Icc (0:ℝ) 1 := by
        have h := hx; unfold minorArcs at h; exact h.1
      have hx' : (1 - x) ∈ minorArcs N := (minorArcs_symm N x hxI.1 hxI.2).mp hx
      simp only [Set.indicator_apply, if_pos hx, if_pos hx']
    · have hx' : (1 - x) ∉ minorArcs N := by
        intro h
        have hI : (1 - x) ∈ Set.Icc (0:ℝ) 1 := by
          have h' := h; unfold minorArcs at h'; exact h'.1
        have := (minorArcs_symm N (1 - x) hI.1 hI.2).mp h
        exact hx (by simpa using this)
      simp only [Set.indicator_apply, if_neg hx, if_neg hx']
  rw [hfun]
  exact hmp.integral_comp hemb (fun α => (minorArcs N).indicator f α)

lemma integral_sin_minorArcs_zero (N : ℕ) (k : ℤ) :
    ∫ α in minorArcs N, Real.sin (2 * Real.pi * ((k:ℝ) * α)) = 0 := by
  set f : ℝ → ℝ := fun α => Real.sin (2 * Real.pi * ((k:ℝ) * α)) with hf
  have hsub : ∫ α in minorArcs N, f (1 - α) = ∫ α in minorArcs N, f α :=
    integral_minorArcs_comp_one_sub_real N f
  have hpt : ∀ α, f (1 - α) = -f α := by
    intro α
    simp only [hf]
    have harg : 2 * Real.pi * ((k:ℝ) * (1 - α)) = (2 * Real.pi * (k:ℝ)) + (-(2 * Real.pi * ((k:ℝ) * α))) := by ring
    rw [harg, Real.sin_add, sin_two_pi_int', cos_two_pi_int', Real.sin_neg, Real.cos_neg]
    ring
  have h1 : ∫ α in minorArcs N, f (1 - α) = ∫ α in minorArcs N, -f α := by
    apply MeasureTheory.setIntegral_congr_fun (minorArcs_measurable' N)
    intro α hα
    exact hpt α
  rw [h1, MeasureTheory.integral_neg] at hsub
  linarith

lemma kappaComplex_im_zero (N : ℕ) (k : ℤ) : (kappaComplex N k).im = 0 := by
  rw [kappaComplex_im_eq, integral_sin_minorArcs_zero]

open Filter


/-- `kappaComplex` is the complexification of the real `kappa`. -/
lemma kappaComplex_eq_kappa (N : ℕ) (k : ℤ) : kappaComplex N k = (kappa N k : ℂ) := by
  apply Complex.ext
  · simpa using kappaComplex_re N k
  · simpa using kappaComplex_im_zero N k

/-- **`V^{(1,1)}` as a `κ`-weighted sum of diagonal `D11` coefficients** (paper §15.3 Step 1):
`V_𝔪^{(1,1)} = Σ_j κ(j)·c_{N+j}^{(1,1)}`, indexed by `j ∈ [2−N, N]`. -/
theorem V11_eq_sum_D11Diag (N : ℕ) :
    VminComp (majorArcs N) N 1 1
      = ∑ j ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N j : ℂ) * D11Diag N (((N : ℤ) + j).toNat) := by
  rw [V11_spectral_kappa]
  simp only [kappaComplex_eq_kappa]
  have hrange : (∑ k ∈ Finset.range (2 * N + 1),
        rConvV11 N ((k : ℤ) - (N : ℤ)) * (kappa N ((k : ℤ) - (N : ℤ)) : ℂ))
      = ∑ M ∈ Finset.Icc 2 (2 * N),
          rConvV11 N ((M : ℤ) - (N : ℤ)) * (kappa N ((M : ℤ) - (N : ℤ)) : ℂ) := by
    have hrange_eq : Finset.range (2 * N + 1) = Finset.Icc 0 (2 * N) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hrange_eq]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro M hM
      rw [Finset.mem_Icc] at hM ⊢
      omega
    · intro M hM0 hM2
      rw [Finset.mem_Icc] at hM0
      have hMlt : M < 2 := by
        by_contra hc
        push Not at hc
        exact hM2 (Finset.mem_Icc.mpr ⟨hc, hM0.2⟩)
      have hzero : rConvV11 N ((M : ℤ) - (N : ℤ)) = 0 := by
        rw [rConvV11_eq_D11Diag N M, D11Diag_eq_zero_of_lt_two N M hMlt]
      rw [hzero, zero_mul]
  rw [hrange]
  have hconv : (∑ M ∈ Finset.Icc 2 (2 * N),
        rConvV11 N ((M : ℤ) - (N : ℤ)) * (kappa N ((M : ℤ) - (N : ℤ)) : ℂ))
      = ∑ M ∈ Finset.Icc 2 (2 * N),
          (kappa N ((M : ℤ) - (N : ℤ)) : ℂ) * D11Diag N M := by
    apply Finset.sum_congr rfl
    intro M hM
    rw [rConvV11_eq_D11Diag N M]
    ring
  rw [hconv]
  refine (Finset.sum_bij (fun j _ => ((N : ℤ) + j).toNat) ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    have hnonneg : (0 : ℤ) ≤ (N : ℤ) + j := by omega
    have hcast : ((((N : ℤ) + j).toNat : ℤ)) = (N : ℤ) + j := Int.toNat_of_nonneg hnonneg
    omega
  · intro j1 hj1 j2 hj2 h
    rw [Finset.mem_Icc] at hj1 hj2
    have h1 : (0 : ℤ) ≤ (N : ℤ) + j1 := by omega
    have h2 : (0 : ℤ) ≤ (N : ℤ) + j2 := by omega
    have c1 : ((((N : ℤ) + j1).toNat : ℤ)) = (N : ℤ) + j1 := Int.toNat_of_nonneg h1
    have c2 : ((((N : ℤ) + j2).toNat : ℤ)) = (N : ℤ) + j2 := Int.toNat_of_nonneg h2
    omega
  · intro M hM
    rw [Finset.mem_Icc] at hM
    refine ⟨(M : ℤ) - (N : ℤ), ?_, ?_⟩
    · rw [Finset.mem_Icc]; omega
    · rw [show (N : ℤ) + ((M : ℤ) - (N : ℤ)) = (M : ℤ) by ring]
      simp
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hnonneg : (0 : ℤ) ≤ (N : ℤ) + j := by omega
    have hcast : ((((N : ℤ) + j).toNat : ℤ)) = (N : ℤ) + j := Int.toNat_of_nonneg hnonneg
    show (kappa N j : ℂ) * D11Diag N ((N : ℤ) + j).toNat
        = (kappa N ((((N : ℤ) + j).toNat : ℤ) - (N : ℤ)) : ℂ) * D11Diag N ((N : ℤ) + j).toNat
    have hidx : ((((N : ℤ) + j).toNat : ℤ) - (N : ℤ)) = j := by omega
    rw [hidx]



/-- **§15.3 Step 4, coefficient identity** (first brick of the difference route):
`V^{(1,1)} = Σ_k κ(k)·ε_{N+k} − Φ(2)/L + c₃·Φ(1)`, where the coefficient difference is
`ε_M = c_M + M/L − c₃` with `c_M` the diagonal coefficient `D11Diag N M`.  Equivalently, this says that
the model coefficients of `tildeD11` are `−M/L + c₃`; the two "large" pieces of `ε` are exactly the
signed `Φ(1)`/`Φ(2)` sums, which Lemma 18.7a bounds by `o(N/L)`. -/
theorem V11_eq_kappa_eps_sub_Phi (N : ℕ) :
    VminComp (majorArcs N) N 1 1
      = (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N k : ℂ) *
            (D11Diag N (((N : ℤ) + k).toNat) + (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) / (logN N : ℂ)
              - (constC3 : ℂ)))
        - residuePhi N 2 / (logN N : ℂ) + (constC3 : ℂ) * residuePhi N 1 := by
  rw [V11_eq_sum_D11Diag N]
  have h2 : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N k : ℂ) * ((((N : ℝ) + (k : ℝ) : ℝ) : ℂ) / (logN N : ℂ)))
      = residuePhi N 2 / (logN N : ℂ) := by
    rw [residuePhi_two_eq_kappa_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    have hcast : (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) = (N : ℂ) + (k : ℂ) := by push_cast; ring
    rw [hcast]
    ring
  have h1 : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N k : ℂ) * (constC3 : ℂ))
      = (constC3 : ℂ) * residuePhi N 1 := by
    rw [residuePhi_one_eq_kappa_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hpt : ∀ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N k : ℂ) *
        (D11Diag N (((N : ℤ) + k).toNat) + (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) / (logN N : ℂ)
          - (constC3 : ℂ))
      = (kappa N k : ℂ) * D11Diag N (((N : ℤ) + k).toNat)
        + (kappa N k : ℂ) * ((((N : ℝ) + (k : ℝ) : ℝ) : ℂ) / (logN N : ℂ))
        - (kappa N k : ℂ) * (constC3 : ℂ) := fun k _ => by ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, h2, h1]
  ring
/-- **Unconditional truncated-Perron representation of `V^{(1,1)}`** (paper §15.3 Step 1, with
explicit Perron truncation error): the contour integral of `D₁₁` against the half-integer kernel `K`
differs from `2πi·V_𝔪^{(1,1)}` by the explicit `O(y^c/(T|log y|))` error. -/
theorem V11_phiHalf_approx (N : ℕ) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖I • (∫ t : ℝ in (-T)..T, D11 N (c + t * I) * phiHalfKernel N (c + t * I))
      - (2 * (Real.pi : ℂ) * I) * VminComp (majorArcs N) N 1 1‖
      ≤ ∑ p ∈ phiHalfIdx N, ∑ q ∈ D11Idx N,
          ‖phiHalfWeight N p‖ * ‖D11Coeff N q‖ *
            (2 * (Real.exp (c * Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))) /
              |Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))| / T)) := by
  rw [V11_eq_sum_D11Diag N]
  exact D11_phiHalf_approx N hc hT

/-- **Proposition 17.7 (complete counting identity)**, proved:
`V_m = Σ_k κ(k)(R(k) − R(0)) + o(N/L)`.

Proof: `V_m = ∫_𝔪 F·E₁·e − ∫_𝔪 F·E₂·e`; the first integral is the spectral sum
`Σ_k R(k)κ(k)` (Prop 17.7(a), `integral_F_E1_eq_sum_kappa_R`), the second is `o(N/L)` by
Cauchy–Schwarz (Prop 17.7(b), `E2term_tendsto`), and the `R(0)·Σ_k κ(k)` correction is
`o(N/L)` by Prop 17.7(c) (`R0_mul_kappa_sum_tendsto_zero`). -/
theorem complete_counting_identity :
    Filter.Tendsto (fun n : ℕ => ‖Vmin (majorArcs n) n - (∑ k ∈ Finset.range (2 * n + 1),
      (kappa n ((k : ℤ) - (n : ℤ)) : ℂ) * ((RCount n ((k : ℤ) - (n : ℤ)) : ℂ) - (RCount n 0 : ℂ)))‖ / ((n : ℝ) / logN n)) Filter.atTop (nhds 0) := by
  have hE2 := E2term_tendsto
  have hR0 := R0_mul_kappa_sum_tendsto_zero
  have hR0' : Tendsto (fun N : ℕ =>
      |RCount N 0 * symPartialSum N (fun k => kappa N k)| / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    have h := hR0.norm
    have h0 : ‖(0 : ℝ)‖ = 0 := by simp
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 2] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNL : (0 : ℝ) < (N : ℝ) / logN N := div_pos hNpos hLpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hNL]
  have hsum : Tendsto (fun N : ℕ =>
      |RCount N 0 * symPartialSum N (fun k => kappa N k)| / ((N : ℝ) / logN N)
        + ‖minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α))‖
            / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    have h0 : (0:ℝ) + 0 = 0 := by ring
    simpa [h0] using hR0'.add hE2
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_gt_atTop 2] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    positivity
  · filter_upwards [eventually_gt_atTop 2] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNL : (0 : ℝ) < (N : ℝ) / logN N := div_pos hNpos hLpos
    have hV := Vmin_eq_E1_sub_E2 N
    have hI := integral_F_E1_eq_sum_kappa_R N
    have hκ : ∀ k : ℤ, kappaComplex N k = (kappa N k : ℂ) := fun k => kappaComplex_eq_kappa N k
    have hsumsym : (∑ k ∈ Finset.range (2 * N + 1), (kappa N ((k : ℤ) - (N : ℤ)) : ℂ))
        = ((symPartialSum N (fun k => kappa N k)) : ℂ) := by
      have hrel := sum_range_sym N (fun k => kappa N k)
      rw [← hrel]
      push_cast
      rfl
    have hsumdiff : (∑ k ∈ Finset.range (2 * N + 1),
          (kappa N ((k : ℤ) - (N : ℤ)) : ℂ) * ((RCount N ((k : ℤ) - (N : ℤ)) : ℂ) - (RCount N 0 : ℂ)))
        = (∑ k ∈ Finset.range (2 * N + 1),
            (RCount N ((k : ℤ) - (N : ℤ)) : ℂ) * (kappaComplex N ((k : ℤ) - (N : ℤ))))
          - (RCount N 0 : ℂ) * ((symPartialSum N (fun k => kappa N k)) : ℂ) := by
      rw [← hsumsym, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← hκ ((k : ℤ) - (N : ℤ))]
      ring
    have hdiff : Vmin (majorArcs N) N - (∑ k ∈ Finset.range (2 * N + 1),
        (kappa N ((k : ℤ) - (N : ℤ)) : ℂ) * ((RCount N ((k : ℤ) - (N : ℤ)) : ℂ) - (RCount N 0 : ℂ)))
        = (RCount N 0 : ℂ) * ((symPartialSum N (fun k => kappa N k)) : ℂ)
          - minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α)) := by
      rw [hV, hI, hsumdiff]
      ring
    rw [hdiff]
    have htri : ‖((RCount N 0 : ℂ) * ((symPartialSum N (fun k => kappa N k)) : ℂ))
        - minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α))‖
        ≤ ‖(RCount N 0 : ℂ) * ((symPartialSum N (fun k => kappa N k)) : ℂ)‖
          + ‖minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α))‖ := norm_sub_le _ _
    calc ‖((RCount N 0 : ℂ) * ((symPartialSum N (fun k => kappa N k)) : ℂ)
            - minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α)))‖ / ((N : ℝ) / logN N)
        ≤ (‖(RCount N 0 : ℂ) * ((symPartialSum N (fun k => kappa N k)) : ℂ)‖
          + ‖minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α))‖) / ((N : ℝ) / logN N) := by
          apply div_le_div_of_nonneg_right htri hNL.le
      _ = |RCount N 0 * symPartialSum N (fun k => kappa N k)| / ((N : ℝ) / logN N)
          + ‖minorArcIntegral (majorArcs N) (fun α => F N α * E2 N α * e (-(N : ℝ) * α))‖ / ((N : ℝ) / logN N) := by
          rw [add_div]
          congr 1
          rw [show (RCount N 0 : ℂ) * ((symPartialSum N (fun k => kappa N k)) : ℂ)
              = ((RCount N 0 * symPartialSum N (fun k => kappa N k) : ℝ) : ℂ) by
            push_cast
            ring]
          rw [Complex.norm_real, Real.norm_eq_abs]



/-- **Proposition 17.10** (proof of the fluctuation):
`|Σ_{k≠0} κ(k)(R(k) − R(0))| = o(N/L)`.

Following the paper's Theorem 17.11 chain (Prop 17.7 + 17.9 + 17.10), this is derived here from the
already-proved complete counting identity (Proposition 17.7) together with the explicit input that
`V_𝔪 = o(N/L)` (`hV`, Theorem 21.1):  the identity says `V_𝔪 = Σ + o(N/L)`, so `Σ = o(N/L)` iff
`V_𝔪 = o(N/L)`.  The paper's independent proof of Prop 17.10 goes through the expansion
(Lemma 17.10a) that is currently deferred in this package. -/
theorem fluctuation_bound
    (hV : Filter.Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ => ‖(∑ k ∈ Finset.range (2 * n + 1),
      (kappa n ((k : ℤ) - (n : ℤ)) : ℂ) * ((RCount n ((k : ℤ) - (n : ℤ)) : ℂ) - (RCount n 0 : ℂ)))‖ / ((n : ℝ) / logN n)) Filter.atTop (nhds 0) := by
  have hA := complete_counting_identity
  have hsum : Filter.Tendsto (fun N : ℕ =>
      ‖Vmin (majorArcs N) N - (∑ k ∈ Finset.range (2 * N + 1),
        (kappa N ((k : ℤ) - (N : ℤ)) : ℂ) * ((RCount N ((k : ℤ) - (N : ℤ)) : ℂ) - (RCount N 0 : ℂ)))‖
        / ((N : ℝ) / logN N)
      + ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) Filter.atTop (nhds 0) := by
    have h := hA.add hV
    have h0 : (0:ℝ) + 0 = 0 := by ring
    simpa [h0] using h
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_gt_atTop 2] with N hN
    exact div_nonneg (norm_nonneg _) (div_nonneg (by exact_mod_cast (Nat.zero_le N)) (logN_pos N (by omega)).le)
  · filter_upwards [eventually_gt_atTop 2] with N hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNL : (0:ℝ) < (N:ℝ)/logN N := div_pos hNpos hLpos
    set S : ℂ := ∑ k ∈ Finset.range (2 * N + 1),
      (kappa N ((k : ℤ) - (N : ℤ)) : ℂ) * ((RCount N ((k : ℤ) - (N : ℤ)) : ℂ) - (RCount N 0 : ℂ)) with hSdef
    have htri : ‖S‖ ≤ ‖Vmin (majorArcs N) N‖ + ‖Vmin (majorArcs N) N - S‖ := by
      have h := norm_sub_le (Vmin (majorArcs N) N) S
      have h' : Vmin (majorArcs N) N = S + (Vmin (majorArcs N) N - S) := by ring
      calc ‖S‖ = ‖Vmin (majorArcs N) N - (Vmin (majorArcs N) N - S)‖ := by
            congr 1
            ring
        _ ≤ ‖Vmin (majorArcs N) N‖ + ‖Vmin (majorArcs N) N - S‖ := norm_sub_le _ _
    calc ‖S‖ / ((N : ℝ) / logN N)
        ≤ (‖Vmin (majorArcs N) N‖ + ‖Vmin (majorArcs N) N - S‖) / ((N : ℝ) / logN N) := by
          apply div_le_div_of_nonneg_right htri hNL.le
      _ = ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)
          + ‖Vmin (majorArcs N) N - S‖ / ((N : ℝ) / logN N) := by rw [add_div]
      _ = ‖Vmin (majorArcs N) N - S‖ / ((N : ℝ) / logN N)
          + ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N) := by ring

end


 /-! ## Im C_m^(1,1) = 0 and norm simplification -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

lemma C11_im_zero' (N : ℕ) : (CminComp (majorArcs N) N 1 1).im = 0 := by
  rw [C11_spectral_kappa, Complex.im_sum]
  apply Finset.sum_eq_zero
  intro k hk
  have hr : rConv11 N ((k:ℤ) - (N:ℤ)) = ((rConv11 N ((k:ℤ) - (N:ℤ))).re : ℂ) :=
    rConv11_eq_ofReal_re N _
  have hi : (kappaComplex N ((k:ℤ) - (N:ℤ))).im = 0 := kappaComplex_im_zero N _
  have hk' : kappaComplex N ((k:ℤ) - (N:ℤ)) = ((kappaComplex N ((k:ℤ) - (N:ℤ))).re : ℂ) := by
    rw [Complex.ext_iff]
    exact ⟨rfl, by simpa using hi⟩
  have hprod : rConv11 N ((k:ℤ) - (N:ℤ)) * kappaComplex N ((k:ℤ) - (N:ℤ))
      = (((rConv11 N ((k:ℤ) - (N:ℤ))).re * (kappaComplex N ((k:ℤ) - (N:ℤ))).re : ℝ) : ℂ) := by
    rw [hr, hk']
    exact (Complex.ofReal_mul _ _).symm
  rw [hprod]
  simp

/-- `‖CminComp‖ = |Re CminComp|` (the imaginary part vanishes). -/
lemma C11_norm_eq_abs_re' (N : ℕ) :
    ‖CminComp (majorArcs N) N 1 1‖ = |(CminComp (majorArcs N) N 1 1).re| := by
  have h := C11_im_zero' N
  set z := CminComp (majorArcs N) N 1 1 with hz
  have h1 : Complex.normSq z = z.re ^ 2 := by
    rw [Complex.normSq_apply, h]
    ring
  have h2 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  have h3 : ‖z‖ ^ 2 = z.re ^ 2 := by rw [← h2, h1]
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (z.re ^ 2) := by rw [h3]
    _ = |z.re| := Real.sqrt_sq_eq_abs _

end


 /-! ## κ-moment identity for the C11 assembly -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- `Σ_{|k|≤N} κ(k)(N+k) = N·Σ_{|k|≤N} κ(k)` (using the proved `Σκ(k)(k-1) = -Σκ`). -/
lemma symPartialSum_kappa_mul_N_add_k (N : ℕ) :
    symPartialSum N (fun k => kappa N k * ((k:ℝ) + (N:ℝ)))
      = (N:ℝ) * symPartialSum N (fun k => kappa N k) := by
  have h1 : symPartialSum N (fun k => kappa N k * ((k:ℝ) + (N:ℝ)))
      = symPartialSum N (fun k => kappa N k * ((k:ℝ) - 1) + ((N:ℝ) + 1) * kappa N k) := by
    unfold symPartialSum
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk; ring
    · apply Finset.sum_congr rfl
      intro k hk; ring
  rw [h1, symPartialSum_add', symPartialSum_const_mul', symPartialSum_kappa_mul_sub_one]
  ring

/-- `|Σ_{|k|≤N} κ(k)(N+k)| ≤ C·N/P`. -/
lemma symPartialSum_kappa_mul_N_add_k_bound (N : ℕ) :
    ∃ C : ℝ, |symPartialSum N (fun k => kappa N k * ((k:ℝ) + (N:ℝ)))| ≤ C * (N:ℝ) / paramP N := by
  obtain ⟨C, hC⟩ := kappa_total_sum_bound
  refine ⟨C, ?_⟩
  rw [symPartialSum_kappa_mul_N_add_k, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
  have := hC N
  calc (N:ℝ) * |symPartialSum N (fun k => kappa N k)| ≤ (N:ℝ) * (C / paramP N) := by
        apply mul_le_mul_of_nonneg_left this (Nat.cast_nonneg N)
    _ = C * (N:ℝ) / paramP N := by ring

end


 /-! ## Λ₁ prefix-sum framework (preparation for the convolution asymptotic) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

noncomputable def Lambda1Prefix (N u : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (u + 1), vaughanLambda1 N n

lemma vaughanLambda1_eq_prefix_diff (N u : ℕ) :
    vaughanLambda1 N u = Lambda1Prefix N u - Lambda1Prefix N (u - 1) := by
  unfold Lambda1Prefix
  rcases Nat.eq_zero_or_pos u with h | h
  · subst h
    simp [vaughanLambda1]
  · have hpred : u - 1 + 1 = u := Nat.succ_pred_eq_of_pos h
    rw [hpred, Finset.sum_range_succ]
    ring

end

/- The duplicated statement of Theorem 21.2 (`C_m = o(N)`) has been removed: it is
Theorem 19.8 (`Cmin_target`) of Chapter 19. -/

 /-! ## Component decomposition of Vmin (the key step of Vmin_o_bound) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- Decomposition of `F` (references Ch15's `F_eq_F1_add_F2_add_F3_add_small`). -/
lemma F_decomp_pt (N : ℕ) (α : ℝ) :
    F N α = F1 N α + F2 N α + F3 N α
      + ∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
          (vonMangoldt n : ℂ) * e (α * (n:ℝ)) :=
  F_eq_F1_add_F2_add_F3_add_small N α

/-- Pointwise algebraic identity: `F·(E1−E2)·e = Σ_{i=1,2,3} (F_i·E1·e − F_i·E2·e) + small·(E1−E2)·e`. -/
lemma Vmin_pointwise (N : ℕ) (α : ℝ) :
    F N α * (E1 N α - E2 N α) * e (-(N:ℝ)*α)
      = (vaughanF_component 1 N α * vaughanE_component 1 N α * e (-(N:ℝ)*α)
          - vaughanF_component 1 N α * vaughanE_component 2 N α * e (-(N:ℝ)*α))
        + (vaughanF_component 2 N α * vaughanE_component 1 N α * e (-(N:ℝ)*α)
          - vaughanF_component 2 N α * vaughanE_component 2 N α * e (-(N:ℝ)*α))
        + (vaughanF_component 3 N α * vaughanE_component 1 N α * e (-(N:ℝ)*α)
          - vaughanF_component 3 N α * vaughanE_component 2 N α * e (-(N:ℝ)*α))
        + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
            (vonMangoldt n : ℂ) * e (α * (n:ℝ))) * (E1 N α - E2 N α) * e (-(N:ℝ)*α) := by
  rw [F_decomp_pt N α]
  unfold vaughanF_component vaughanE_component
  norm_num
  ring

end


 /-! ## Linearity of minorArcIntegral (preparation for the Vmin decomposition) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

theorem minorArcIntegral_add' (𝔐 : Set ℝ) (f g : ℝ → ℂ)
    (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 1 \ 𝔐))
    (hg : MeasureTheory.IntegrableOn g (Set.Icc 0 1 \ 𝔐)) :
    minorArcIntegral 𝔐 (fun x => f x + g x) = minorArcIntegral 𝔐 f + minorArcIntegral 𝔐 g := by
  unfold minorArcIntegral
  rw [MeasureTheory.integral_add hf hg]

/-- The integral of `-g` is the negative of the integral. -/
theorem minorArcIntegral_neg' (𝔐 : Set ℝ) (g : ℝ → ℂ) :
    minorArcIntegral 𝔐 (fun x => -g x) = -minorArcIntegral 𝔐 g := by
  rw [show (fun x => -g x) = (fun x => (-1 : ℂ) * g x) from by funext x; ring]
  rw [minorArcIntegral_smul]
  ring

/-- `minorArcIntegral` is additive on continuous functions. -/
theorem minorArcIntegral_add_cont (𝔐 : Set ℝ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    minorArcIntegral 𝔐 (fun x => f x + g x) = minorArcIntegral 𝔐 f + minorArcIntegral 𝔐 g := by
  have hf' : MeasureTheory.IntegrableOn f (Set.Icc 0 1 \ 𝔐) :=
    hf.integrableOn_Icc.mono_set Set.sdiff_subset
  have hg' : MeasureTheory.IntegrableOn g (Set.Icc 0 1 \ 𝔐) :=
    hg.integrableOn_Icc.mono_set Set.sdiff_subset
  exact minorArcIntegral_add' 𝔐 f g hf' hg'

/-- `minorArcIntegral` is subtractive on continuous functions. -/
theorem minorArcIntegral_sub_cont (𝔐 : Set ℝ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    minorArcIntegral 𝔐 (fun x => f x - g x) = minorArcIntegral 𝔐 f - minorArcIntegral 𝔐 g := by
  have hf' : MeasureTheory.IntegrableOn f (Set.Icc 0 1 \ 𝔐) :=
    hf.integrableOn_Icc.mono_set Set.sdiff_subset
  have hg' : MeasureTheory.IntegrableOn g (Set.Icc 0 1 \ 𝔐) :=
    hg.integrableOn_Icc.mono_set Set.sdiff_subset
  exact minorArcIntegral_sub 𝔐 f g hf' hg'

end


 /-! ## Component decomposition of Vmin (integral form) — the core of Vmin_o_bound -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

set_option maxHeartbeats 800000 in
lemma Vmin_decomp (N : ℕ) :
    Vmin (majorArcs N) N =
      ((VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
        + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)
        + (VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2))
      + minorArcIntegral (majorArcs N)
          (fun α => (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
            (vonMangoldt n : ℂ) * e (α * (n:ℝ))) * (E1 N α - E2 N α) * e (-(N:ℝ)*α)) := by
  rw [Vmin_unfold N]
  unfold VminComp
  set T11 : ℝ → ℂ := fun α => vaughanF_component 1 N α * vaughanE_component 1 N α * e (-(N:ℝ)*α) with hT11
  set T12 : ℝ → ℂ := fun α => vaughanF_component 1 N α * vaughanE_component 2 N α * e (-(N:ℝ)*α) with hT12
  set T21 : ℝ → ℂ := fun α => vaughanF_component 2 N α * vaughanE_component 1 N α * e (-(N:ℝ)*α) with hT21
  set T22 : ℝ → ℂ := fun α => vaughanF_component 2 N α * vaughanE_component 2 N α * e (-(N:ℝ)*α) with hT22
  set T31 : ℝ → ℂ := fun α => vaughanF_component 3 N α * vaughanE_component 1 N α * e (-(N:ℝ)*α) with hT31
  set T32 : ℝ → ℂ := fun α => vaughanF_component 3 N α * vaughanE_component 2 N α * e (-(N:ℝ)*α) with hT32
  set Ts : ℝ → ℂ := fun α => (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
      (vonMangoldt n : ℂ) * e (α * (n:ℝ))) * (E1 N α - E2 N α) * e (-(N:ℝ)*α) with hTs
  have ce : Continuous (fun α : ℝ => e (-(N:ℝ)*α)) := by unfold e; fun_prop
  have cT11 : Continuous T11 := by
    rw [hT11]; show Continuous (fun α : ℝ => F1 N α * E1 N α * e (-(N:ℝ)*α))
    exact ((continuous_F1 N).mul (continuous_E1' N)).mul ce
  have cT12 : Continuous T12 := by
    rw [hT12]; show Continuous (fun α : ℝ => F1 N α * E2 N α * e (-(N:ℝ)*α))
    exact ((continuous_F1 N).mul (continuous_E2 N)).mul ce
  have cT21 : Continuous T21 := by
    rw [hT21]; show Continuous (fun α : ℝ => F2 N α * E1 N α * e (-(N:ℝ)*α))
    exact ((continuous_F2 N).mul (continuous_E1' N)).mul ce
  have cT22 : Continuous T22 := by
    rw [hT22]; show Continuous (fun α : ℝ => F2 N α * E2 N α * e (-(N:ℝ)*α))
    exact ((continuous_F2 N).mul (continuous_E2 N)).mul ce
  have cT31 : Continuous T31 := by
    rw [hT31]; show Continuous (fun α : ℝ => F3 N α * E1 N α * e (-(N:ℝ)*α))
    exact ((continuous_F3 N).mul (continuous_E1' N)).mul ce
  have cT32 : Continuous T32 := by
    rw [hT32]; show Continuous (fun α : ℝ => F3 N α * E2 N α * e (-(N:ℝ)*α))
    exact ((continuous_F3 N).mul (continuous_E2 N)).mul ce
  have cTs : Continuous Ts := by
    rw [hTs]
    exact ((continuous_finsetSum _ (fun n hn => continuous_const.mul
      (continuous_e.comp (continuous_id.mul continuous_const)))).mul
      ((continuous_E1' N).sub (continuous_E2 N))).mul ce
  rw [show minorArcIntegral (majorArcs N) (fun α => F N α * (E1 N α - E2 N α) * e (-(N:ℝ)*α))
      = minorArcIntegral (majorArcs N)
          (fun α => T11 α - T12 α + (T21 α - T22 α) + (T31 α - T32 α) + Ts α) from by
    congr 1
    funext α
    rw [hT11, hT12, hT21, hT22, hT31, hT32, hTs]
    exact Vmin_pointwise N α]
  rw [minorArcIntegral_add_cont (majorArcs N) (fun α => T11 α - T12 α + (T21 α - T22 α) + (T31 α - T32 α)) Ts
        (by fun_prop) cTs]
  rw [minorArcIntegral_add_cont (majorArcs N) (fun α => T11 α - T12 α + (T21 α - T22 α)) (fun α => T31 α - T32 α)
        (by fun_prop) (by fun_prop)]
  rw [minorArcIntegral_sub_cont (majorArcs N) T31 T32 cT31 cT32]
  rw [minorArcIntegral_add_cont (majorArcs N) (fun α => T11 α - T12 α) (fun α => T21 α - T22 α)
        (by fun_prop) (by fun_prop)]
  rw [minorArcIntegral_sub_cont (majorArcs N) T21 T22 cT21 cT22]
  rw [minorArcIntegral_sub_cont (majorArcs N) T11 T12 cT11 cT12]
  try ring

end


 /-! ## Norm bound for the Vmin remainder -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- `e(x)` has modulus 1. -/
lemma norm_e' (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp [Complex.ofReal_re]

/-- Pointwise norm bound for the remainder `small`: `‖Σ_{n≤V} Λ(n) e(nα)‖ ≤ Σ_{n≤V} Λ(n)`. -/
lemma small_norm_le (N : ℕ) (α : ℝ) :
    ‖(∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
        (vonMangoldt n : ℂ) * e (α * (n:ℝ)))‖
      ≤ ∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), vonMangoldt n := by
  refine le_trans (norm_sum_le _ _) ?_
  apply Finset.sum_le_sum
  intro n hn
  rw [norm_mul, norm_e', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vonMangoldt_nonneg n)]

end


 /-! ## Λ-sum bound for the Vmin remainder -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

lemma filter_le_vaughanV_subset (N : ℕ) :
    (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ))
      ⊆ Finset.range (Nat.floor (vaughanV N) + 1) := by
  intro n hn
  rw [Finset.mem_filter, Finset.mem_range] at hn
  rw [Finset.mem_range]
  have hnV : (n:ℝ) ≤ vaughanV N := by
    by_contra h
    push_neg at h
    exact hn.2 h
  have : n ≤ Nat.floor (vaughanV N) := Nat.le_floor hnV
  omega

lemma sum_vonMangoldt_le (N : ℕ) :
    (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), vonMangoldt n)
      ≤ ((Nat.floor (vaughanV N) + 1 : ℕ) : ℝ) * Real.log (vaughanV N + 2) := by
  have hV0 : 0 ≤ vaughanV N := vaughanV_nonneg N
  have hlog0 : 0 ≤ Real.log (vaughanV N + 2) := Real.log_nonneg (by linarith)
  have hpt : ∀ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
      vonMangoldt n ≤ Real.log (vaughanV N + 2) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hnV : (n:ℝ) ≤ vaughanV N := by
      by_contra h
      push_neg at h
      exact hn.2 h
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have hz : vonMangoldt 0 = 0 := by simp [vonMangoldt]
      rw [hz]
      linarith
    · calc vonMangoldt n ≤ Real.log (n:ℝ) := vonMangoldt_le_log n
        _ ≤ Real.log (vaughanV N + 2) := Real.log_le_log (by exact_mod_cast h) (by linarith)
  calc (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), vonMangoldt n)
      ≤ ∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
          Real.log (vaughanV N + 2) := Finset.sum_le_sum hpt
    _ = (((Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ))).card : ℝ)
          * Real.log (vaughanV N + 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.floor (vaughanV N) + 1 : ℕ) : ℝ) * Real.log (vaughanV N + 2) := by
        apply mul_le_mul_of_nonneg_right _ hlog0
        have hcard := Finset.card_le_card (filter_le_vaughanV_subset N)
        rw [Finset.card_range] at hcard
        exact_mod_cast hcard

end


 /-! ## Integral bound for the Vmin remainder -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- `‖∫_𝔪 f‖ ≤ ∫_𝔪 ‖f‖`. -/
lemma minorArcIntegral_norm_le (𝔐 : Set ℝ) (f : ℝ → ℂ) :
    ‖minorArcIntegral 𝔐 f‖ ≤ ∫ x in (Set.Icc 0 1 \ 𝔐), ‖f x‖ := by
  unfold minorArcIntegral
  exact norm_integral_le_integral_norm f

/-- Pointwise: `‖small·E_S·e‖ ≤ C·‖E_S‖`, where `C = Σ_{n≤V} Λ(n)`. -/
lemma small_mul_ES_pointwise (N : ℕ) (α : ℝ) :
    ‖(∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
        (vonMangoldt n : ℂ) * e (α * (n:ℝ))) * (E1 N α - E2 N α) * e (-(N:ℝ)*α)‖
      ≤ (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), vonMangoldt n)
        * ‖E1 N α - E2 N α‖ := by
  rw [norm_mul, norm_mul, norm_e', mul_one]
  exact mul_le_mul_of_nonneg_right (small_norm_le N α) (norm_nonneg _)

end


 /-! ## Cauchy–Schwarz integral bound for the Vmin remainder -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

lemma small_term_bound (N : ℕ) (hN : 1 < N) :
    ‖minorArcIntegral (majorArcs N)
        (fun α => (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
          (vonMangoldt n : ℂ) * e (α * (n:ℝ))) * (E1 N α - E2 N α) * e (-(N:ℝ)*α))‖
      ≤ (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), vonMangoldt n)
          * Real.sqrt (L2normSq (ES N)) := by
  set C := ∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), vonMangoldt n with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun n _ => vonMangoldt_nonneg n)
  have hEs_cont : Continuous (fun α : ℝ => ES N α) := by
    unfold ES
    exact (continuous_E1' N).sub (continuous_E2 N)
  refine le_trans (minorArcIntegral_norm_le (majorArcs N) _) ?_
  have hpt : ∀ x : ℝ, ‖(∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
        (vonMangoldt n : ℂ) * e (x * (n:ℝ))) * (E1 N x - E2 N x) * e (-(N:ℝ)*x)‖
      ≤ C * ‖ES N x‖ := by
    intro x
    have h := small_mul_ES_pointwise N x
    rw [← hC] at h
    calc ‖(∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
          (vonMangoldt n : ℂ) * e (x * (n:ℝ))) * (E1 N x - E2 N x) * e (-(N:ℝ)*x)‖
        ≤ C * ‖E1 N x - E2 N x‖ := h
      _ = C * ‖ES N x‖ := by rfl
  have h1 : ∀ x : ℝ, 0 ≤ ‖(∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
        (vonMangoldt n : ℂ) * e (x * (n:ℝ))) * (E1 N x - E2 N x) * e (-(N:ℝ)*x)‖ := fun x => norm_nonneg _
  have h2 : MeasureTheory.IntegrableOn (fun x : ℝ => C * ‖ES N x‖) (Set.Icc 0 1 \ majorArcs N) :=
    (continuous_const.mul hEs_cont.norm).integrableOn_Icc.mono_set Set.sdiff_subset
  have hmono : ∫ x in (Set.Icc 0 1 \ majorArcs N), ‖(∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
        (vonMangoldt n : ℂ) * e (x * (n:ℝ))) * (E1 N x - E2 N x) * e (-(N:ℝ)*x)‖
      ≤ ∫ x in (Set.Icc 0 1 \ majorArcs N), C * ‖ES N x‖ := by
    apply MeasureTheory.integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall h1
    · exact h2
    · exact Filter.Eventually.of_forall hpt
  refine le_trans hmono ?_
  rw [MeasureTheory.integral_const_mul]
  have hEs_nn : ∀ x : ℝ, 0 ≤ ‖ES N x‖ := fun x => norm_nonneg _
  have hEs_int : MeasureTheory.IntegrableOn (fun x : ℝ => ‖ES N x‖) (Set.Icc (0:ℝ) 1) :=
    hEs_cont.norm.integrableOn_Icc
  have hstep4 : ∫ x in (Set.Icc 0 1 \ majorArcs N), ‖ES N x‖ ≤ Real.sqrt (L2normSq (ES N)) := by
    have hle : ∫ x in (Set.Icc 0 1 \ majorArcs N), ‖ES N x‖ ≤ ∫ x in Set.Icc (0:ℝ) 1, ‖ES N x‖ := by
      apply MeasureTheory.setIntegral_mono_set hEs_int
      · exact Filter.Eventually.of_forall hEs_nn
      · exact Filter.Eventually.of_forall (fun x hx => hx.1)
    refine le_trans hle ?_
    have hcs := cauchy_schwarz_Icc (fun _ : ℝ => (1:ℂ)) (ES N) continuous_const hEs_cont
    have hone : (∫ x in Set.Icc (0:ℝ) 1, ‖(1:ℂ)‖ * ‖ES N x‖) = ∫ x in Set.Icc (0:ℝ) 1, ‖ES N x‖ := by
      simp
    rw [hone] at hcs
    have hsq : (∫ x in Set.Icc (0:ℝ) 1, ‖(1:ℂ)‖ ^ 2) = 1 := by
      simp
    rw [hsq] at hcs
    rw [Real.sqrt_one, one_mul] at hcs
    rw [L2normSq_eq_setIntegral_Icc (ES N)]
    exact hcs
  calc C * ∫ x in (Set.Icc 0 1 \ majorArcs N), ‖ES N x‖
      ≤ C * Real.sqrt (L2normSq (ES N)) := mul_le_mul_of_nonneg_left hstep4 hC0

end


 /-! ## Crude bound for L2normSq(ES) (used in the Vmin_o_bound assembly) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- `Nat.sqrt N ≤ Real.sqrt N` (as reals). -/
lemma natSqrt_cast_le_realSqrt (N : ℕ) :
    ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have h1 : (((Nat.sqrt N : ℕ) : ℝ)) ^ 2 ≤ (N : ℝ) := by
    exact_mod_cast Nat.sqrt_le' N
  calc ((Nat.sqrt N : ℕ) : ℝ) = Real.sqrt ((((Nat.sqrt N : ℕ) : ℝ)) ^ 2) := by
        rw [Real.sqrt_sq (Nat.cast_nonneg _)]
    _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h1

lemma L2normSq_ES_le_crude (N : ℕ) (hN : 4 ≤ N) :
    L2normSq (ES N) ≤ 8 * ((N:ℝ) * Real.sqrt (N:ℝ)) := by
  have hN1 : 1 < N := by omega
  rw [L2normSq_E1_sub_E2 N hN1]
  have h1 := L2normSq_E1_le N hN1
  have h2 := L2normSq_E2_le N hN1
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1R : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hs0 : (0:ℝ) ≤ Real.sqrt (N:ℝ) := Real.sqrt_nonneg _
  have hs1 : (1:ℝ) ≤ Real.sqrt (N:ℝ) := Real.one_le_sqrt.mpr hN1R
  have hlog : (Nat.log 2 N : ℝ) ≤ (N:ℝ) := by
    have := Nat.log_le_self 2 N
    exact_mod_cast this
  have hns : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N:ℝ) := natSqrt_cast_le_realSqrt N
  have hk : Real.sqrt (N:ℝ) ≤ (N:ℝ) * Real.sqrt (N:ℝ) := by
    calc Real.sqrt (N:ℝ) = 1 * Real.sqrt (N:ℝ) := (one_mul _).symm
      _ ≤ (N:ℝ) * Real.sqrt (N:ℝ) := mul_le_mul_of_nonneg_right hN1R hs0
  -- replace the bound on L2normSq(E2) by one in terms of Real.sqrt
  have h2' : L2normSq (E2 N) ≤ (Real.sqrt (N:ℝ) + 1) * ((N:ℝ) + 1) := by
    have hlog0 : (0:ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
    have hA : ((Nat.sqrt N : ℕ) : ℝ) + 1 ≤ Real.sqrt (N:ℝ) + 1 := by linarith
    have hB : (Nat.log 2 N : ℝ) + 1 ≤ (N:ℝ) + 1 := by linarith
    have hB0 : (0:ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by linarith
    have hb0 : (0:ℝ) ≤ Real.sqrt (N:ℝ) + 1 := by positivity
    exact le_trans h2 (mul_le_mul hA hB hB0 hb0)
  -- main bound
  calc L2normSq (E1 N) + L2normSq (E2 N)
      ≤ ((N:ℝ) + 1) + (Real.sqrt (N:ℝ) + 1) * ((N:ℝ) + 1) := add_le_add h1 h2'
    _ = (N:ℝ) + 1 + (N:ℝ) * Real.sqrt (N:ℝ) + Real.sqrt (N:ℝ) + (N:ℝ) + 1 := by ring
    _ ≤ 8 * ((N:ℝ) * Real.sqrt (N:ℝ)) := by nlinarith [hk, hs0, hNpos.le, hs1]

end


 /-! ## sqrt limit of arcCutoff (used in the Vmin_o_bound assembly) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- `arcCutoff N / sqrt N → 0` (square root of `arcCutoff²/N → 0`). -/
lemma arcCutoff_div_sqrt_tendsto :
    Filter.Tendsto (fun N : ℕ => arcCutoff N / Real.sqrt (N : ℝ)) Filter.atTop (nhds 0) := by
  have hsq := arcCutoff_sq_div_tendsto
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards with N
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [arcCutoff]
  · have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
    have hPpos : 0 ≤ arcCutoff N := (Real.exp_pos _).le
    simp only [Function.comp]
    rw [Real.sqrt_div' _ hNpos.le, Real.sqrt_sq hPpos]

end


 /-! ## Exponential rate bound: exp(2·L^{1/4} - L/2) → 0 (= P²/√N → 0) -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter

noncomputable section

lemma logN_tendsto' : Tendsto (fun N : ℕ => logN N) atTop atTop := by
  unfold logN
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_iff.mpr tendsto_id)

lemma rpow_quarter_div_tendsto :
    Tendsto (fun N : ℕ => (logN N) ^ (1/4:ℝ) / logN N) atTop (nhds 0) := by
  have hL := logN_tendsto'
  have h := (tendsto_rpow_neg_atTop (y := (3/4:ℝ)) (by norm_num)).comp hL
  refine h.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with N hN
  show (logN N) ^ (-(3/4):ℝ) = (logN N) ^ (1/4:ℝ) / logN N
  rw [show (-(3/4):ℝ) = 1/4 - 1 from by norm_num]
  rw [Real.rpow_sub hN, Real.rpow_one]

lemma exp_rate_tendsto :
    Tendsto (fun N : ℕ => Real.exp (2 * (logN N) ^ (1/4:ℝ) - (logN N)/2)) atTop (nhds 0) := by
  have hL := logN_tendsto'
  have hr := rpow_quarter_div_tendsto
  have hone : Tendsto (fun N : ℕ => 1 - 4 * ((logN N) ^ (1/4:ℝ) / logN N)) atTop (nhds 1) := by
    have h4 : Tendsto (fun N : ℕ => 4 * ((logN N) ^ (1/4:ℝ) / logN N)) atTop (nhds 0) := by
      simpa using hr.const_mul 4
    simpa using tendsto_const_nhds.sub h4
  have hquarter : Tendsto (fun N : ℕ => (logN N)/4) atTop atTop := by
    have h := Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 1/4) hL
    simpa [div_eq_mul_inv, mul_comm] using h
  have hev : ∀ᶠ N : ℕ in atTop,
      (logN N)/4 ≤ ((logN N)/2) * (1 - 4 * ((logN N)^(1/4:ℝ)/logN N)) := by
    filter_upwards [hquarter.eventually_ge_atTop 0,
      hone.eventually (isOpen_Ioi.mem_nhds (by norm_num : (1/2:ℝ) < 1))] with N hN1 hN2
    nlinarith [hN1, hN2]
  have hmain : Tendsto (fun N : ℕ => ((logN N)/2) * (1 - 4 * ((logN N)^(1/4:ℝ)/logN N))) atTop atTop :=
    tendsto_atTop_mono' atTop hev hquarter
  have hmul : ∀ N : ℕ, (logN N) * ((logN N)^(1/4:ℝ)/logN N) = (logN N)^(1/4:ℝ) := by
    intro N
    rcases eq_or_ne (logN N) 0 with h | h
    · rw [h]; simp
    · field_simp
  have heq : ∀ N : ℕ, 2 * (logN N)^(1/4:ℝ) - (logN N)/2
      = -(((logN N)/2) * (1 - 4 * ((logN N)^(1/4:ℝ)/logN N))) := by
    intro N
    rw [show ((logN N)/2) * (1 - 4 * ((logN N)^(1/4:ℝ)/logN N))
        = (logN N)/2 - 4 * ((logN N)/2) * ((logN N)^(1/4:ℝ)/logN N) from by ring]
    rw [show 4 * ((logN N)/2) * ((logN N)^(1/4:ℝ)/logN N)
        = 2 * ((logN N) * ((logN N)^(1/4:ℝ)/logN N)) from by ring]
    rw [hmul N]
    ring
  simp only [heq]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmain)

end


/-! ## P²/√N = exp(2L^{1/4} - L/2) → 0 -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter

noncomputable section

lemma arcCutoff_eq_expP (N : ℕ) : arcCutoff N = Real.exp ((logN N) ^ (1/4:ℝ)) := by
  unfold arcCutoff logN
  rfl

lemma arcCutoff_sq_div_sqrt_eq (N : ℕ) (hN : 1 < N) :
    (arcCutoff N)^2 / Real.sqrt (N:ℝ) =
      Real.exp (2*(logN N)^(1/4:ℝ) - (logN N)/2) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrt : Real.sqrt (N:ℝ) = Real.exp ((logN N)/2) := by
    rw [show Real.sqrt (N:ℝ) = Real.exp (Real.log (Real.sqrt (N:ℝ))) from
      (Real.exp_log (Real.sqrt_pos.mpr hNpos)).symm]
    rw [Real.log_sqrt hNpos.le]
    unfold logN
    ring
  rw [hsqrt, arcCutoff_eq_expP N]
  rw [show (Real.exp ((logN N) ^ (1/4:ℝ)))^2 = Real.exp (2 * (logN N)^(1/4:ℝ)) from by
    rw [sq, ← Real.exp_add]; congr 1; ring]
  rw [div_eq_mul_inv, show (Real.exp ((logN N)/2))⁻¹ = Real.exp (-((logN N)/2)) from by
    rw [Real.exp_neg]]
  rw [← Real.exp_add]
  ring

end


 /-! ## P²/√N → 0 and L^5/√N → 0 -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter Asymptotics

noncomputable section

lemma arcCutoff_sq_div_sqrt_tendsto :
    Tendsto (fun N : ℕ => (arcCutoff N)^2 / Real.sqrt (N:ℝ)) atTop (nhds 0) := by
  have h := exp_rate_tendsto
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  exact (arcCutoff_sq_div_sqrt_eq N hN).symm
lemma log_pow_five_div_sqrt_tendsto :
    Tendsto (fun N : ℕ => (logN N)^(5:ℝ) / Real.sqrt (N:ℝ)) atTop (nhds 0) := by
  have hreal : Tendsto (fun x : ℝ => (Real.log x)^(5:ℝ) / x^(1/2:ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (r := 5) (s := (1/2:ℝ)) (by norm_num)).tendsto_div_nhds_zero
  have hcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnat : Tendsto (fun N : ℕ => (Real.log (N:ℝ))^(5:ℝ) / (N:ℝ)^(1/2:ℝ)) atTop (nhds 0) :=
    hreal.comp hcast
  refine hnat.congr' ?_
  filter_upwards with N
  unfold logN
  rw [Real.sqrt_eq_rpow]

end


 /-! ## P²L^5/N → 0 and its 4th root -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter Asymptotics

noncomputable section

lemma arcCutoff_sq_mul_log_pow_div_tendsto :
    Tendsto (fun N : ℕ => (arcCutoff N)^2 * (logN N)^(5:ℝ) / (N:ℝ)) atTop (nhds 0) := by
  have h1 := arcCutoff_sq_div_sqrt_tendsto
  have h2 := log_pow_five_div_sqrt_tendsto
  have hmul : Tendsto (fun N : ℕ => ((arcCutoff N)^2 / Real.sqrt (N:ℝ))
      * ((logN N)^(5:ℝ) / Real.sqrt (N:ℝ))) atTop (nhds 0) := by
    simpa using h1.mul h2
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hsq : Real.sqrt (N:ℝ) ^ 2 = (N:ℝ) := Real.sq_sqrt hNpos.le
  have hsne : Real.sqrt (N:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  field_simp
  rw [hsq]
  ring

lemma arcCutoff_sq_mul_log_pow_div_rpow_tendsto :
    Tendsto (fun N : ℕ => ((arcCutoff N)^2 * (logN N)^(5:ℝ) / (N:ℝ))^(1/4:ℝ)) atTop (nhds 0) := by
  have hbase := arcCutoff_sq_mul_log_pow_div_tendsto
  have hcont : Tendsto (fun x : ℝ => x^(1/4:ℝ)) (nhds 0) (nhds 0) := by
    have h : Tendsto (fun x : ℝ => x^(1/4:ℝ)) (nhds 0) (nhds ((0:ℝ)^(1/4:ℝ))) :=
      (Real.continuous_rpow_const (q := (1/4:ℝ)) (by norm_num)).tendsto 0
    simpa using h
  exact hcont.comp hbase

end


 /-! ## V·logV·L/N^{1/4} → 0 (the last piece of the Vmin remainder) -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter Asymptotics

noncomputable section

lemma vaughanU_eq_sqrt_arcCutoffP (N : ℕ) : vaughanU N = Real.sqrt (arcCutoff N) := rfl

lemma log_vaughanU_eqP (N : ℕ) :
    Real.log (vaughanU N) = (logN N)^(1/4:ℝ) / 2 := by
  have hPpos : 0 < arcCutoff N := Real.exp_pos _
  rw [vaughanU_eq_sqrt_arcCutoffP, Real.log_sqrt hPpos.le, arcCutoff_eq_expP N, Real.log_exp]

lemma vaughanU_log_logN_div_rpow_eq (N : ℕ) (hN : 1 < N) :
    vaughanU N * Real.log (vaughanU N) * logN N / (N:ℝ)^(1/4:ℝ)
      = (1/2) * (((arcCutoff N)^2 * (logN N)^(5:ℝ) / (N:ℝ))^(1/4:ℝ)) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : 0 ≤ arcCutoff N := (Real.exp_pos _).le
  have hLpos : 0 < logN N := logN_pos N hN
  have hV : vaughanU N = (arcCutoff N)^(1/2:ℝ) := by
    rw [vaughanU_eq_sqrt_arcCutoffP, Real.sqrt_eq_rpow]
  have hlogV : Real.log (vaughanU N) = (logN N)^(1/4:ℝ) / 2 := log_vaughanU_eqP N
  have hrhs : ((arcCutoff N)^2 * (logN N)^(5:ℝ) / (N:ℝ))^(1/4:ℝ)
      = (arcCutoff N)^(1/2:ℝ) * (logN N)^(5/4:ℝ) / (N:ℝ)^(1/4:ℝ) := by
    rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    rw [show ((arcCutoff N)^2 : ℝ) = (arcCutoff N)^(2:ℝ) from (Real.rpow_natCast (arcCutoff N) 2).symm]
    rw [← Real.rpow_mul hPpos, ← Real.rpow_mul hLpos.le]
    norm_num
  rw [hrhs, hlogV, hV]
  have hL5 : (logN N)^(1/4:ℝ) * logN N = (logN N)^(5/4:ℝ) := by
    rw [show (5/4:ℝ) = 1/4 + 1 from by norm_num, Real.rpow_add hLpos, Real.rpow_one]
  field_simp
  rw [mul_assoc, hL5]

lemma vaughanU_log_logN_div_rpow_tendsto :
    Tendsto (fun N : ℕ => vaughanU N * Real.log (vaughanU N) * logN N / (N:ℝ)^(1/4:ℝ))
      atTop (nhds 0) := by
  have h := arcCutoff_sq_mul_log_pow_div_rpow_tendsto
  have h2 : Tendsto (fun N : ℕ => (1/2) * (((arcCutoff N)^2 * (logN N)^(5:ℝ) / (N:ℝ))^(1/4:ℝ)))
      atTop (nhds 0) := by
    simpa using h.const_mul (1/2 : ℝ)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  exact (vaughanU_log_logN_div_rpow_eq N hN).symm

end


 /-! ## Auxiliary bounds for the Vmin remainder assembly -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter Asymptotics

noncomputable section

lemma vaughanU_ge_one (N : ℕ) : 1 ≤ vaughanU N := by
  unfold vaughanU
  apply Real.one_le_sqrt.mpr
  unfold arcCutoff
  apply Real.one_le_exp
  positivity

lemma N_mul_sqrt_eq_rpow (N : ℕ) (hN : 0 < N) :
    (N:ℝ) * Real.sqrt (N:ℝ) = (N:ℝ)^(3/2:ℝ) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  rw [Real.sqrt_eq_rpow, show (3/2:ℝ) = 1 + 1/2 from by norm_num, Real.rpow_add hNpos, Real.rpow_one]

lemma sqrt_eight_mul_le (N : ℕ) (hN : 1 ≤ N) :
    Real.sqrt (8 * ((N:ℝ) * Real.sqrt (N:ℝ))) ≤ 4 * (N:ℝ)^(3/4:ℝ) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1R : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hsqrt : Real.sqrt (N:ℝ) ≤ (N:ℝ) := by
    calc Real.sqrt (N:ℝ) ≤ Real.sqrt ((N:ℝ) * (N:ℝ)) := by
          apply Real.sqrt_le_sqrt
          nlinarith [hN1R, hNpos.le]
      _ = (N:ℝ) := Real.sqrt_mul_self hNpos.le
  have hstep : 8 * ((N:ℝ) * Real.sqrt (N:ℝ)) ≤ 16 * ((N:ℝ) * Real.sqrt (N:ℝ)) := by
    nlinarith [Real.sqrt_nonneg (N:ℝ), hNpos.le, hsqrt]
  calc Real.sqrt (8 * ((N:ℝ) * Real.sqrt (N:ℝ)))
      ≤ Real.sqrt (16 * ((N:ℝ) * Real.sqrt (N:ℝ))) := Real.sqrt_le_sqrt hstep
    _ = Real.sqrt 16 * Real.sqrt ((N:ℝ) * Real.sqrt (N:ℝ)) := Real.sqrt_mul (by norm_num) _
    _ = 4 * Real.sqrt ((N:ℝ) * Real.sqrt (N:ℝ)) := by
        rw [show Real.sqrt (16:ℝ) = 4 from by
          rw [show (16:ℝ) = 4^2 from by norm_num, Real.sqrt_sq (by norm_num)]]
    _ = 4 * (((N:ℝ) * Real.sqrt (N:ℝ))^(1/2:ℝ)) := by rw [Real.sqrt_eq_rpow]
    _ = 4 * (((N:ℝ)^(3/2:ℝ))^(1/2:ℝ)) := by rw [N_mul_sqrt_eq_rpow N (by omega)]
    _ = 4 * ((N:ℝ)^((3/2:ℝ) * (1/2:ℝ))) := by rw [Real.rpow_mul hNpos.le]
    _ = 4 * (N:ℝ)^(3/4:ℝ) := by norm_num

end


/-! ## (⌊V⌋+1)·log(V+2) ≤ 4V·logV -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter Asymptotics

noncomputable section

lemma floor_add_one_le (N : ℕ) :
    ((Nat.floor (vaughanU N) + 1 : ℕ) : ℝ) ≤ 2 * vaughanU N := by
  have hV1 : (1:ℝ) ≤ vaughanU N := vaughanU_ge_one N
  have hfl : ((Nat.floor (vaughanU N) : ℕ) : ℝ) ≤ vaughanU N := Nat.floor_le (by linarith)
  have hcast : ((Nat.floor (vaughanU N) + 1 : ℕ) : ℝ) = ((Nat.floor (vaughanU N) : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hcast]; linarith

lemma log_V_add_two_le (N : ℕ) (hV : 2 ≤ vaughanU N) :
    Real.log (vaughanU N + 2) ≤ 2 * Real.log (vaughanU N) := by
  have hV0 : (0:ℝ) < vaughanU N := by linarith
  have hlogV0 : 0 < Real.log (vaughanU N) := Real.log_pos (by linarith)
  -- V + 2 ≤ 2V
  have hVadd : vaughanU N + 2 ≤ 2 * vaughanU N := by linarith
  have hlog1 : Real.log (vaughanU N + 2) ≤ Real.log (2 * vaughanU N) :=
    Real.log_le_log (by linarith) hVadd
  have hlog2 : Real.log (2 * vaughanU N) = Real.log 2 + Real.log (vaughanU N) :=
    Real.log_mul (by norm_num) (ne_of_gt hV0)
  have hlog2le : Real.log 2 ≤ Real.log (vaughanU N) := Real.log_le_log (by norm_num) hV
  linarith

lemma vonMangoldt_sum_le_four (N : ℕ) (hV : 2 ≤ vaughanU N) :
    ((Nat.floor (vaughanU N) + 1 : ℕ) : ℝ) * Real.log (vaughanU N + 2)
      ≤ 4 * (vaughanU N * Real.log (vaughanU N)) := by
  have hV1 : (1:ℝ) ≤ vaughanU N := vaughanU_ge_one N
  have hV0 : (0:ℝ) < vaughanU N := by linarith
  have hlogV0 : 0 ≤ Real.log (vaughanU N) := Real.log_nonneg (by linarith)
  have h1 := floor_add_one_le N
  have h2 := log_V_add_two_le N hV
  have h3 : (0:ℝ) ≤ Real.log (vaughanU N + 2) := Real.log_nonneg (by linarith)
  have h4 : (0:ℝ) ≤ ((Nat.floor (vaughanU N) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [h1, h2, h3, h4, hlogV0, hV0]

end


 /-! ## The Vmin remainder is o(N/L) -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter Asymptotics

noncomputable section

lemma small_term_tendsto :
    Tendsto (fun N : ℕ => ‖minorArcIntegral (majorArcs N)
        (fun α => (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
          (vonMangoldt n : ℂ) * e (α * (n:ℝ))) * (E1 N α - E2 N α) * e (-(N:ℝ)*α))‖
      / ((N:ℝ)/logN N)) atTop (nhds 0) := by
  set M : ℕ → ℝ := fun N => 16 * (vaughanU N * Real.log (vaughanU N) * logN N / (N:ℝ)^(1/4:ℝ)) with hMdef
  have hMlim : Tendsto M atTop (nhds 0) := by
    have h := vaughanU_log_logN_div_rpow_tendsto.const_mul (16:ℝ)
    simpa [hMdef] using h
  refine squeeze_zero' ?_ ?_ hMlim
  · filter_upwards [eventually_gt_atTop 4] with N hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hV1 : (1:ℝ) ≤ vaughanU N := vaughanU_ge_one N
    have hlogV0 : 0 ≤ Real.log (vaughanU N) := Real.log_nonneg (by linarith)
    have hN14 : 0 < (N:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hNpos _
    positivity
  · filter_upwards [eventually_gt_atTop 4, vaughanU_tendsto.eventually_ge_atTop 2] with N hN hV2
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hlogV0 : 0 ≤ Real.log (vaughanU N) := Real.log_nonneg (by linarith)
    have hb1 := small_term_bound N (by omega : 1 < N)
    have hb2 := sum_vonMangoldt_le N
    have hb2' : (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), vonMangoldt n)
        ≤ ((Nat.floor (vaughanU N) + 1 : ℕ) : ℝ) * Real.log (vaughanU N + 2) := by
      simpa [vaughanU, vaughanV] using hb2
    have hb3 := L2normSq_ES_le_crude N (by omega : 4 ≤ N)
    have hb4 : Real.sqrt (L2normSq (ES N)) ≤ Real.sqrt (8 * ((N:ℝ) * Real.sqrt (N:ℝ))) :=
      Real.sqrt_le_sqrt hb3
    have hb5 := sqrt_eight_mul_le N (by omega : 1 ≤ N)
    have hb6 := vonMangoldt_sum_le_four N hV2
    have hC0 : (0:ℝ) ≤ ∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), vonMangoldt n :=
      Finset.sum_nonneg (fun n _ => vonMangoldt_nonneg n)
    have hfac : (0:ℝ) ≤ 4 * (vaughanU N * Real.log (vaughanU N)) := by positivity
    have hb7 : ‖minorArcIntegral (majorArcs N)
        (fun α => (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
          (vonMangoldt n : ℂ) * e (α * (n:ℝ))) * (E1 N α - E2 N α) * e (-(N:ℝ)*α))‖
        ≤ 16 * (vaughanU N * Real.log (vaughanU N) * (N:ℝ)^(3/4:ℝ)) := by
      have hsqrt_nn : 0 ≤ Real.sqrt (L2normSq (ES N)) := Real.sqrt_nonneg _
      calc ‖minorArcIntegral (majorArcs N) _‖
          ≤ (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), vonMangoldt n)
              * Real.sqrt (L2normSq (ES N)) := hb1
        _ ≤ (((Nat.floor (vaughanU N) + 1 : ℕ) : ℝ) * Real.log (vaughanU N + 2))
              * Real.sqrt (L2normSq (ES N)) := mul_le_mul_of_nonneg_right hb2' hsqrt_nn
        _ ≤ (4 * (vaughanU N * Real.log (vaughanU N))) * Real.sqrt (L2normSq (ES N)) :=
            mul_le_mul_of_nonneg_right hb6 hsqrt_nn
        _ ≤ (4 * (vaughanU N * Real.log (vaughanU N))) * Real.sqrt (8 * ((N:ℝ) * Real.sqrt (N:ℝ))) :=
            mul_le_mul_of_nonneg_left hb4 hfac
        _ ≤ (4 * (vaughanU N * Real.log (vaughanU N))) * (4 * (N:ℝ)^(3/4:ℝ)) :=
            mul_le_mul_of_nonneg_left hb5 hfac
        _ = 16 * (vaughanU N * Real.log (vaughanU N) * (N:ℝ)^(3/4:ℝ)) := by ring
    have hkey : (N:ℝ)^(3/4:ℝ) / (N:ℝ) = 1/(N:ℝ)^(1/4:ℝ) := by
      have hpos : 0 < (N:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hNpos _
      rw [div_eq_div_iff (ne_of_gt hNpos) (ne_of_gt hpos)]
      rw [one_mul, ← Real.rpow_add hNpos, show (3/4:ℝ) + 1/4 = 1 from by norm_num, Real.rpow_one]
    calc ‖minorArcIntegral (majorArcs N) _‖ / ((N:ℝ)/logN N)
        ≤ (16 * (vaughanU N * Real.log (vaughanU N) * (N:ℝ)^(3/4:ℝ))) / ((N:ℝ)/logN N) :=
          div_le_div_of_nonneg_right hb7 (div_nonneg hNpos.le hLpos.le)
      _ = M N := by
          rw [hMdef]
          have hLne : logN N ≠ 0 := ne_of_gt hLpos
          have hNne : (N:ℝ) ≠ 0 := ne_of_gt hNpos
          have hN14ne : (N:ℝ)^(1/4:ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos _)
          field_simp
          rw [mul_assoc, ← Real.rpow_add hNpos, show (3/4:ℝ) + 1/4 = 1 from by norm_num, Real.rpow_one]

end


 /-! ## ★ Vmin = o(N/L) (full proof of Theorem 21.1) -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter Asymptotics

noncomputable section

theorem Vmin_o_bound_proof (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1)
    (hperron : Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N:ℝ)/logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N:ℝ)/logN N)) atTop (nhds 0) := by
  have hsum : Tendsto (fun N : ℕ =>
      (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N:ℝ)/logN N)
      + (‖VminComp (majorArcs N) N 1 2‖ : ℝ) / ((N:ℝ)/logN N)
      + (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N:ℝ)/logN N)
      + (‖VminComp (majorArcs N) N 2 2‖ : ℝ) / ((N:ℝ)/logN N)
      + (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N:ℝ)/logN N)
      + (‖VminComp (majorArcs N) N 3 2‖ : ℝ) / ((N:ℝ)/logN N)
      + ‖minorArcIntegral (majorArcs N)
          (fun α => (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
            (vonMangoldt n : ℂ) * e (α * (n:ℝ))) * (E1 N α - E2 N α) * e (-(N:ℝ)*α))‖
          / ((N:ℝ)/logN N)) atTop (nhds 0) := by
    have h1 := Vmin_11_target.add (Vmin_i2_target 1)
    have h2 := h1.add Vmin_21_target
    have h3 := h2.add (Vmin_i2_target 2)
    have h4 := h3.add (Vmin_31_target hZ hperron)
    have h5 := h4.add (Vmin_i2_target 3)
    have h6 := h5.add small_term_tendsto
    simpa using h6
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [eventually_gt_atTop 4] with N hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    positivity
  · filter_upwards [eventually_gt_atTop 4] with N hN
    have hd := Vmin_decomp N
    rw [hd]
    set sm : ℝ → ℂ := fun α => (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)),
      (vonMangoldt n : ℂ) * e (α * (n:ℝ))) * (E1 N α - E2 N α) * e (-(N:ℝ)*α) with hsm
    have hA1 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 1 1‖ : ℝ) := norm_nonneg _
    have hB1 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 1 2‖ : ℝ) := norm_nonneg _
    have hA2 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 2 1‖ : ℝ) := norm_nonneg _
    have hB2 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 2 2‖ : ℝ) := norm_nonneg _
    have hA3 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 3 1‖ : ℝ) := norm_nonneg _
    have hB3 : (0:ℝ) ≤ (‖VminComp (majorArcs N) N 3 2‖ : ℝ) := norm_nonneg _
    have hS : (0:ℝ) ≤ ‖minorArcIntegral (majorArcs N) sm‖ := norm_nonneg _
    have htri : ‖((VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
        + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)
        + (VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2))
        + minorArcIntegral (majorArcs N) sm‖
        ≤ ‖VminComp (majorArcs N) N 1 1‖ + ‖VminComp (majorArcs N) N 1 2‖
        + ‖VminComp (majorArcs N) N 2 1‖ + ‖VminComp (majorArcs N) N 2 2‖
        + ‖VminComp (majorArcs N) N 3 1‖ + ‖VminComp (majorArcs N) N 3 2‖
        + ‖minorArcIntegral (majorArcs N) sm‖ := by
      have e1 : ‖((VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
          + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)
          + (VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2))
          + minorArcIntegral (majorArcs N) sm‖
          ≤ ‖(VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
          + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)
          + (VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2)‖
          + ‖minorArcIntegral (majorArcs N) sm‖ := norm_add_le _ _
      have e2 : ‖(VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
          + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)
          + (VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2)‖
          ≤ ‖(VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
          + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)‖
          + ‖VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2‖ := norm_add_le _ _
      have e3 : ‖(VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
          + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)‖
          ≤ ‖VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2‖
          + ‖VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2‖ := norm_add_le _ _
      have e4 : ‖VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2‖
          ≤ ‖VminComp (majorArcs N) N 1 1‖ + ‖VminComp (majorArcs N) N 1 2‖ := norm_sub_le _ _
      have e5 : ‖VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2‖
          ≤ ‖VminComp (majorArcs N) N 2 1‖ + ‖VminComp (majorArcs N) N 2 2‖ := norm_sub_le _ _
      have e6 : ‖VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2‖
          ≤ ‖VminComp (majorArcs N) N 3 1‖ + ‖VminComp (majorArcs N) N 3 2‖ := norm_sub_le _ _
      linarith
    have hdpos : (0:ℝ) < (N:ℝ)/logN N := div_pos (by exact_mod_cast (by omega : 0 < N)) (logN_pos N (by omega))
    calc ‖((VminComp (majorArcs N) N 1 1 - VminComp (majorArcs N) N 1 2)
        + (VminComp (majorArcs N) N 2 1 - VminComp (majorArcs N) N 2 2)
        + (VminComp (majorArcs N) N 3 1 - VminComp (majorArcs N) N 3 2))
        + minorArcIntegral (majorArcs N) sm‖ / ((N:ℝ)/logN N)
        ≤ (‖VminComp (majorArcs N) N 1 1‖ + ‖VminComp (majorArcs N) N 1 2‖
          + ‖VminComp (majorArcs N) N 2 1‖ + ‖VminComp (majorArcs N) N 2 2‖
          + ‖VminComp (majorArcs N) N 3 1‖ + ‖VminComp (majorArcs N) N 3 2‖
          + ‖minorArcIntegral (majorArcs N) sm‖) / ((N:ℝ)/logN N) :=
          div_le_div_of_nonneg_right htri hdpos.le
      _ = (‖VminComp (majorArcs N) N 1 1‖ : ℝ) / ((N:ℝ)/logN N)
          + (‖VminComp (majorArcs N) N 1 2‖ : ℝ) / ((N:ℝ)/logN N)
          + (‖VminComp (majorArcs N) N 2 1‖ : ℝ) / ((N:ℝ)/logN N)
          + (‖VminComp (majorArcs N) N 2 2‖ : ℝ) / ((N:ℝ)/logN N)
          + (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N:ℝ)/logN N)
          + (‖VminComp (majorArcs N) N 3 2‖ : ℝ) / ((N:ℝ)/logN N)
          + ‖minorArcIntegral (majorArcs N) sm‖ / ((N:ℝ)/logN N) := by
          rw [add_div, add_div, add_div, add_div, add_div, add_div]


/-- **Theorem 21.1**: `V_m = o(N/L)`.

Proved from the component decomposition `Vmin_o_bound_proof` by supplying the documented interface
axioms (`zeta_zeros_critical_strip`, `Vmin_31_perron_axiom`) and the component targets. -/
theorem Vmin_target :
    Filter.Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N)) Filter.atTop (nhds 0) :=
  Vmin_o_bound_proof zeta_zeros_critical_strip Vmin_31_perron_axiom
end


 /-! ## Positivity of the constant fraction in Theorem 21.7 (user-authorised correction: even N + sufficiently large N₀) -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter Asymptotics

noncomputable section

lemma singularSeries_ge_two_C2 (N : ℕ) (hN : Even N) :
    2 * twinPrimeConst ≤ singularSeries N := by
  have h2dvd : 2 ∣ N := hN.two_dvd
  unfold singularSeries
  rw [if_pos h2dvd]
  have hC2 : 0 ≤ twinPrimeConst := le_of_lt twin_prime_constant_pos
  have hprod : 1 ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
      ((p - 1) / (p - 2) : ℝ) := by
    apply Finset.one_le_prod
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_, hprime, hp2, _⟩ := hp
    have hp2R : (2:ℝ) < (p:ℝ) := by exact_mod_cast hp2
    have hp_pos : (0:ℝ) < (p:ℝ) - 2 := by linarith
    rw [le_div_iff₀ hp_pos]
    linarith
  have hstep : 2 * twinPrimeConst * (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
      ((p - 1) / (p - 2) : ℝ)) * 1
      = 2 * twinPrimeConst * (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
      ((p - 1) / (p - 2) : ℝ)) := by ring
  rw [hstep]
  calc 2 * twinPrimeConst
      = 2 * twinPrimeConst * 1 := by ring
    _ ≤ 2 * twinPrimeConst * (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
        ((p - 1) / (p - 2) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hprod (by positivity)

/-- **Theorem 21.7** (first bound, Appendix J crossing): `|V_𝔪| ≤ 𝔖(N)/8 · N/L` for all sufficiently
large even `N`.

Following the paper (§21.7 and Appendix J), the constant bound is obtained from the sharp target
`V_𝔪 = o(N/L)`: the sharp bound crosses the constant `𝔖(N)/8 ≥ 2C₂/8 = C₂/4` at a finite `N₀`.
The sharp target is therefore an **explicit hypothesis** `hV` here. -/
theorem constant_fraction_Vmin
    (hV : Filter.Tendsto (fun N : ℕ => ‖Vmin (majorArcs N) N‖ / ((N : ℝ) / logN N))
      Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖Vmin (majorArcs N) N‖ ≤ (singularSeries N / 8) * ((N : ℝ) / logN N) := by
  have hε : (0:ℝ) < twinPrimeConst / 4 := by
    have h := twin_prime_constant_pos
    linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    (hV.eventually (eventually_le_nhds hε))
  refine ⟨max N0 2, ?_⟩
  intro N hN hEven
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hNL : (0:ℝ) < (N:ℝ)/logN N := div_pos hNpos hLpos
  have hratio := hN0 N hN0'
  rw [div_le_iff₀ hNL] at hratio
  have hS : 2 * twinPrimeConst ≤ singularSeries N := singularSeries_ge_two_C2 N hEven
  calc ‖Vmin (majorArcs N) N‖ ≤ (twinPrimeConst / 4) * ((N:ℝ)/logN N) := hratio
    _ ≤ (singularSeries N / 8) * ((N:ℝ)/logN N) := by
        apply mul_le_mul_of_nonneg_right _ hNL.le
        linarith

/-- **Theorem 21.7** (second bound, Appendix J crossing): `|C_𝔪| ≤ 𝔖(N)/4 · N` for all sufficiently
large even `N`; obtained from the sharp target `C_𝔪 = o(N)` (explicit hypothesis `hC`). -/
theorem constant_fraction_Cmin
    (hC : Filter.Tendsto (fun N : ℕ => ‖Cmin (majorArcs N) N‖ / (N : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖Cmin (majorArcs N) N‖ ≤ (singularSeries N / 4) * (N : ℝ) := by
  have hε : (0:ℝ) < twinPrimeConst / 2 := by
    have h := twin_prime_constant_pos
    linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    (hC.eventually (eventually_le_nhds hε))
  refine ⟨max N0 2, ?_⟩
  intro N hN hEven
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hratio := hN0 N hN0'
  rw [div_le_iff₀ hNpos] at hratio
  have hS : 2 * twinPrimeConst ≤ singularSeries N := singularSeries_ge_two_C2 N hEven
  calc ‖Cmin (majorArcs N) N‖ ≤ (twinPrimeConst / 2) * (N:ℝ) := hratio
    _ ≤ (singularSeries N / 4) * (N:ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hNpos.le
        linarith

end


 /-! ## Intermediate steps of the Theorem 21.3 assembly (Step 2/3: the V_𝔪, C_𝔪 terms are o(N/L²)) -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter Asymptotics

noncomputable section

/-- Step 3: `C_𝔪/L² = o(N/L²)` (from `Cmin_o_bound`). -/
lemma Cmin_div_logsq_tendsto :
    Tendsto (fun N : ℕ => ‖Cmin (majorArcs N) N / ((logN N : ℂ)^2)‖
      / ((N:ℝ)/(logN N)^2)) atTop (nhds 0) := by
  refine Cmin_target.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with N hN
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hLne : (logN N : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hLpos
  have hL2 : ‖((logN N : ℂ))^2‖ = (logN N)^2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
  rw [norm_div, hL2]
  field_simp

/-- Step 2: `2V_𝔪/L = o(N/L²)` (from `Vmin_o_bound_proof`). -/
lemma Vmin_div_log_tendsto (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1)
    (hperron : Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N:ℝ)/logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖2 * Vmin (majorArcs N) N / (logN N : ℂ)‖
      / ((N:ℝ)/(logN N)^2)) atTop (nhds 0) := by
  have h := Vmin_o_bound_proof hZ hperron
  have h2 : Tendsto (fun N : ℕ => 2 * (‖Vmin (majorArcs N) N‖ / ((N:ℝ)/logN N))) atTop (nhds 0) := by
    simpa using h.const_mul 2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 2] with N hN
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hLne : (logN N : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hLpos
  have key : ‖2 * Vmin (majorArcs N) N / (logN N : ℂ)‖
      = 2 * ‖Vmin (majorArcs N) N‖ / logN N := by
    rw [norm_div, show ‖(2 : ℂ) * Vmin (majorArcs N) N‖ = 2 * ‖Vmin (majorArcs N) N‖ from by
      rw [norm_mul]; norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
  rw [key]
  field_simp

end


 /-! ## Step 4a: ‖E2int‖ ≤ L2normSq(ES) -/

open scoped BigOperators Topology
open Complex Classical MeasureTheory Filter Asymptotics Interval

noncomputable section

lemma phase_norm (N : ℕ) (x : ℝ) : ‖phase N x‖ = 1 := by
  unfold phase
  exact norm_e' _

/-- Step 4a: `‖E2int‖ ≤ L2normSq(ES)`. -/
lemma E2int_norm_le (N : ℕ) : ‖E2int N‖ ≤ L2normSq (ES N) := by
  have h1 : ‖E2int N‖ ≤ ∫ x in (0:ℝ)..1, ‖ES N x * ES N x * phase N x‖ := by
    unfold E2int integral01
    exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  have h2 : ∫ x in (0:ℝ)..1, ‖ES N x * ES N x * phase N x‖
      = ∫ x in (0:ℝ)..1, ‖ES N x‖^2 := by
    apply intervalIntegral.integral_congr
    intro x _
    show ‖ES N x * ES N x * phase N x‖ = ‖ES N x‖^2
    rw [norm_mul, norm_mul, phase_norm N x, mul_one]
    ring
  have h3 : L2normSq (ES N) = ∫ x in (0:ℝ)..1, ‖ES N x‖^2 := by
    unfold L2normSq
    have hcongr : ∫ x in (0:ℝ)..1, ((‖ES N x‖ : ℂ)^2)
        = ∫ x in (0:ℝ)..1, ((‖ES N x‖^2 : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x _
      show ((‖ES N x‖ : ℂ)^2) = ((‖ES N x‖^2 : ℝ) : ℂ)
      rw [← Complex.ofReal_pow]
    rw [hcongr, intervalIntegral.integral_ofReal]
    exact Complex.ofReal_re _
  linarith [h1, h2, h3]


/-- **`2 V_𝔪/L = o(N/L²)`, unconditional form** (Theorem 19.6 / (21.1) restated). -/
lemma Vmin_div_log_tendsto_unconditional :
    Tendsto (fun N : ℕ => ‖2 * Vmin (majorArcs N) N / (logN N : ℂ)‖
      / ((N:ℝ)/(logN N)^2)) atTop (nhds 0) :=
  Vmin_div_log_tendsto zeta_zeros_critical_strip Vmin_31_perron_axiom

/-- **Theorem 21.7 (constant bound for `V_𝔪`), unconditional form**: the sharp target `hV` is
supplied by `Vmin_target`. -/
theorem constant_fraction_Vmin_unconditional :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖Vmin (majorArcs N) N‖ ≤ (singularSeries N / 8) * ((N : ℝ) / logN N) :=
  constant_fraction_Vmin Vmin_target

/-- **Theorem 21.7 (constant bound for `C_𝔪`), unconditional form**: the sharp target `hC` is
supplied by `Cmin_target`. -/
theorem constant_fraction_Cmin_unconditional :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ‖Cmin (majorArcs N) N‖ ≤ (singularSeries N / 4) * (N : ℝ) :=
  constant_fraction_Cmin Cmin_target

/-- **Proposition 17.10 (fluctuation), unconditional form**: `hV` is supplied by `Vmin_target`. -/
theorem fluctuation_bound_unconditional :
    Filter.Tendsto (fun n : ℕ => ‖(∑ k ∈ Finset.range (2 * n + 1),
      (kappa n ((k : ℤ) - (n : ℤ)) : ℂ) * ((RCount n ((k : ℤ) - (n : ℤ)) : ℂ) - (RCount n 0 : ℂ)))‖ / ((n : ℝ) / logN n)) Filter.atTop (nhds 0) :=
  fluctuation_bound Vmin_target

/-! ## V11 closure, Step 1: geometric-sum and minor-arc separation bricks (r302) -/

/-! ## Stage A (brick 1): geometric-sum and minor-arc separation lemmas for `Phi_d` -/

/-- `e (x * m) = (e x)^m`. -/
lemma e_mul_nat_cast' (x : ℝ) (m : ℕ) : e (x * (m : ℝ)) = (e x) ^ m := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma e_eq_exp_two_pi' (x : ℝ) : e x = Complex.exp (Complex.I * (2 * Real.pi * x)) := by
  unfold e
  congr 1
  ring

/-- Geometric partial sum bound along the unit circle: `‖Σ_{m<M}(e x)^m‖ ≤ 2/‖1−e x‖`. -/
lemma norm_geom_range_e_le (x : ℝ) (hx : e x ≠ 1) (M : ℕ) :
    ‖∑ m ∈ Finset.range M, (e x) ^ m‖ ≤ 2 / ‖1 - e x‖ := by
  have hbase2 : Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) = e x := by
    unfold e
    congr 1
    push_cast
    ring
  have hθ : Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) ≠ 1 := by
    rw [hbase2]
    exact hx
  have h := norm_sum_exp_geom_le M (2 * Real.pi * x) hθ
  have hpow : ∀ m : ℕ, (e x) ^ m
      = Complex.exp (Complex.I * ((m : ℝ) * (2 * Real.pi * x))) := by
    intro m
    rw [e_eq_exp_two_pi', ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hbase : (∑ m ∈ Finset.range M, Complex.exp (Complex.I * ((m : ℝ) * (2 * Real.pi * x))))
      = ∑ m ∈ Finset.range M, Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) ^ m := by
    apply Finset.sum_congr rfl
    intro m _
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hden : ‖1 - e x‖ = ‖1 - Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))‖ := by
    rw [hbase2]
  calc ‖∑ m ∈ Finset.range M, (e x) ^ m‖
      = ‖∑ m ∈ Finset.range M, Complex.exp (Complex.I * ((m : ℝ) * (2 * Real.pi * x)))‖ := by
        congr 1
        apply Finset.sum_congr rfl
        intro m _
        rw [hpow m]
    _ = ‖∑ m ∈ Finset.range M, Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) ^ m‖ := by
        rw [hbase]
    _ ≤ 2 / ‖1 - e x‖ := by
        rw [hden]
        exact h

/-- Tail geometric bound: `‖Σ_{m=a}^{M}(e x)^m‖ ≤ 2/‖1−e x‖`. -/
lemma norm_geom_Icc_e_le (x : ℝ) (hx : e x ≠ 1) {a M : ℕ} (ha : a ≤ M) :
    ‖∑ m ∈ Finset.Icc a M, (e x) ^ m‖ ≤ 2 / ‖1 - e x‖ := by
  have hsplit : (∑ m ∈ Finset.Icc a M, (e x) ^ m)
      = (e x) ^ a * ∑ k ∈ Finset.range (M + 1 - a), (e x) ^ k := by
    have hI : Finset.Icc a M = Finset.Ico a (M + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
    rw [hI, Finset.sum_Ico_eq_sum_range]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← pow_add]
  rw [hsplit, norm_mul, norm_pow, norm_e_eq_one, one_pow, one_mul]
  exact norm_geom_range_e_le x hx (M + 1 - a)

/-- `‖1 − e x‖ ≥ 4·distToInteger x`. -/
lemma four_mul_distToInteger_le_norm_one_sub_e (x : ℝ) :
    4 * distToInteger x ≤ ‖1 - e x‖ := by
  rw [abs_one_sub_e]
  have h := abs_sin_ge_two_mul_distToInteger x
  linarith

/-- For `α` on the minor arcs and `1 ≤ d ≤ P`: `distToInteger (dα) > 0`. -/
lemma distToInteger_mul_pos_of_mem_minorArcs (N d : ℕ) (hN : 0 < N) (hd : 0 < d)
    (hdP : (d : ℝ) ≤ paramP N) {α : ℝ} (hα : α ∈ minorArcs N) :
    0 < distToInteger ((d : ℝ) * α) := by
  have h := dfold_separation N α d hα hdP hd hN
  have hQpos : 0 < paramQ N := by
    dsimp [paramQ, arcScale]
    exact div_pos (by exact_mod_cast hN) (Real.exp_pos _)
  exact lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / paramQ N) h

/-! ## V11 closure, Step 2: periodic substitution for minor-arc integrals (r303) -/

/-- Integral of a `1`-periodic function against `d·α`: `∫₀¹ F(dα)dα = ∫₀¹ F`. -/
lemma integral_comp_mul_nat_periodic (F : ℝ → ℝ) (hF : Function.Periodic F 1)
    (hint : ∀ a b : ℝ, IntervalIntegrable F volume a b) (d : ℕ) (hd : 0 < d) :
    ∫ α in (0:ℝ)..1, F ((d:ℝ) * α) = ∫ β in (0:ℝ)..1, F β := by
  have hc : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [intervalIntegral.integral_comp_mul_left (f := F) hc]
  have hz : (d:ℝ) * 0 = (0:ℝ) := by ring
  have hd1 : (d:ℝ) * 1 = (d:ℝ) := by ring
  rw [hz, hd1]
  have hper : ∫ x in (0:ℝ)..(d:ℝ), F x
      = (d : ℤ) • ∫ x in (0:ℝ)..(1:ℝ), F x := by
    have h := hF.intervalIntegral_add_zsmul_eq (n := (d : ℤ)) (t := 0) hint
    have hz' : (0:ℝ) + (d : ℤ) • (1:ℝ) = (d:ℝ) := by
      simp [zsmul_eq_mul]
    have h1' : (0:ℝ) + (1:ℝ) = (1:ℝ) := by ring
    rwa [hz', h1'] at h
  rw [hper]
  have hsmul : ((d : ℤ) • (∫ x in (0:ℝ)..(1:ℝ), F x) : ℝ)
      = (d:ℝ) * (∫ x in (0:ℝ)..(1:ℝ), F x) := by
    simp [zsmul_eq_mul]
  rw [hsmul, smul_eq_mul]
  field_simp

/-! ## V11 closure, Step 2b: the minor-arc distance function (r304) -/

/-! ## Brick 2 helpers: measurability/symmetry/boundedness of the minor-arc distance function -/

lemma measurable_distToInteger' : Measurable (distToInteger : ℝ → ℝ) := by
  have h : distToInteger = fun y : ℝ => min (Int.fract y) (1 - Int.fract y) := by
    funext y
    exact distToInteger_eq_min_fract y
  rw [h]
  exact Measurable.min measurable_fract (measurable_const.sub measurable_fract)

/-- Symmetry: `distToInteger (1 − β) = distToInteger β` for `β ∈ [0,1]`. -/
lemma distToInteger_one_sub' (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    distToInteger (1 - β) = distToInteger β := by
  have h2 : 0 ≤ 1 - β := by linarith
  have h3 : 1 - β ≤ 1 := by linarith
  rw [distToInteger_eq_min_sub β h0 h1, distToInteger_eq_min_sub (1 - β) h2 h3]
  rw [show (1:ℝ) - (1 - β) = β from by ring]
  exact min_comm _ _

/-- `F(β) = 1_{‖β‖≥1/Q}·‖β‖⁻²` is `1`-periodic. -/
lemma periodic_distToInteger_indicator {Q : ℝ} :
    Function.Periodic
      (fun β : ℝ => if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0) 1 := by
  intro x
  simp only [distToInteger_add_one]

/-- `F` is bounded by `Q²`. -/
lemma periodic_distToInteger_indicator_bound {Q : ℝ} (hQpos : 0 < Q) (β : ℝ) :
    |(if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)| ≤ Q ^ 2 := by
  split_ifs with h
  · have hpos : 0 < distToInteger β := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/Q) h
    rw [abs_of_nonneg (by positivity)]
    have h1 : (distToInteger β)⁻¹ ≤ Q := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      have hQinv : Q * (1 / Q) = 1 := by field_simp
      nlinarith [h, hQinv]
    calc ((distToInteger β) ^ 2)⁻¹ = ((distToInteger β)⁻¹) ^ 2 := by ring
      _ ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  · rw [abs_zero]
    positivity

/-- `F` is measurable. -/
lemma measurable_distToInteger_indicator {Q : ℝ} :
    Measurable (fun β : ℝ => if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0) := by
  have hs : MeasurableSet {β : ℝ | 1 / Q ≤ distToInteger β} :=
    measurableSet_le measurable_const measurable_distToInteger'
  have hf : Measurable (fun β : ℝ => ((distToInteger β) ^ 2)⁻¹) :=
    (measurable_distToInteger'.pow_const 2).inv
  have h := hf.indicator hs
  have hfun : (fun β : ℝ => if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)
      = {β : ℝ | 1 / Q ≤ distToInteger β}.indicator
          (fun β : ℝ => ((distToInteger β) ^ 2)⁻¹) := rfl
  rw [hfun]
  exact h

/-! ## V11 closure, Step 2c: the distance function on the two halves of [0,1] (r305) -/

/-- On the first half `[0,1/2]`: `distToInteger β = β`, hence the minor-arc distance function
equals `β ↦ 1_{β≥1/Q}·β⁻²`. -/
lemma indicator_distToInteger_eq_half {Q : ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2) :
    (if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)
      = (if 1 / Q ≤ β then ((β) ^ 2)⁻¹ else 0) := by
  have hdist : distToInteger β = β := by
    rw [distToInteger_eq_min_sub β hβ0 (by linarith)]
    exact min_eq_left (by linarith)
  rw [hdist]

/-- On the second half `[1/2,1]`: `distToInteger β = 1 − β`. -/
lemma indicator_distToInteger_eq_second_half {Q : ℝ} {β : ℝ} (hβ0 : 1 / 2 ≤ β) (hβ1 : β ≤ 1) :
    (if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)
      = (if 1 / Q ≤ 1 - β then (((1 - β)) ^ 2)⁻¹ else 0) := by
  have hdist : distToInteger β = 1 - β := by
    rw [distToInteger_eq_min_sub β (by linarith) hβ1]
    exact min_eq_right (by linarith)
  rw [hdist]

/-! ## V11 closure, Step 2d: the second-half integral `∫_0^{1/2} 1_{β≥1/Q}β⁻² = Q−2` (r306) -/

/-- `H(β) = 1_{β ≥ 1/Q}·(β²)⁻¹` is bounded by `Q²`. -/
lemma H_bound {Q : ℝ} (hQpos : 0 < Q) (β : ℝ) :
    |(if 1 / Q ≤ β then ((β) ^ 2)⁻¹ else 0)| ≤ Q ^ 2 := by
  split_ifs with h
  · have hβpos : 0 < β := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/Q) h
    rw [abs_of_nonneg (by positivity)]
    have hβsq : (1 / Q) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have hinv : ((β) ^ 2)⁻¹ ≤ ((1 / Q) ^ 2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr hβsq
    have hsq : ((1 / Q) ^ 2)⁻¹ = Q ^ 2 := by
      rw [show (1 / Q) ^ 2 = 1 / Q ^ 2 by ring]
      field_simp
    rw [hsq] at hinv
    exact hinv
  · rw [abs_zero]
    positivity

/-- `H` is interval integrable everywhere (bounded measurable). -/
lemma H_intervalIntegrable {Q : ℝ} (hQpos : 0 < Q) (a b : ℝ) :
    IntervalIntegrable (fun β : ℝ => if 1 / Q ≤ β then ((β) ^ 2)⁻¹ else 0) volume a b := by
  have hmeas : Measurable (fun β : ℝ => if 1 / Q ≤ β then ((β) ^ 2)⁻¹ else 0) := by
    have hfun : (fun β : ℝ => if 1 / Q ≤ β then ((β) ^ 2)⁻¹ else 0)
        = {β : ℝ | 1 / Q ≤ β}.indicator (fun β : ℝ => ((β) ^ 2)⁻¹) := rfl
    rw [hfun]
    exact ((measurable_id.pow_const 2).inv).indicator
      (measurableSet_le measurable_const measurable_id)
  have hbound : ∀ x, ‖(if 1 / Q ≤ x then ((x) ^ 2)⁻¹ else 0)‖ ≤ Q ^ 2 := fun x => by
    rw [Real.norm_eq_abs]
    exact H_bound hQpos x
  rw [IntervalIntegrable]
  exact ⟨IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable (Q ^ 2)
      (Filter.Eventually.of_forall hbound),
    IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable (Q ^ 2)
      (Filter.Eventually.of_forall hbound)⟩

/-- `∫_0^{1/Q} H = 0`. -/
lemma integral_H_zero {Q : ℝ} (hQpos : 0 < Q) :
    ∫ β in (0:ℝ)..(1/Q), (if 1 / Q ≤ β then ((β) ^ 2)⁻¹ else 0) = 0 := by
  have hsingle : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 / Q := by
    rw [MeasureTheory.ae_iff]
    simpa using (MeasureTheory.measure_singleton (1 / Q) : volume ({1 / Q} : Set ℝ) = 0)
  have hcongr : ∫ β in (0:ℝ)..(1/Q), (if 1 / Q ≤ β then ((β) ^ 2)⁻¹ else 0)
      = ∫ β in (0:ℝ)..(1/Q), (0:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hsingle] with x hx hxI
    rw [Set.uIoc_of_le (by positivity : (0:ℝ) ≤ 1/Q)] at hxI
    have hxlt : x < 1 / Q := lt_of_le_of_ne hxI.2 hx
    rw [if_neg (not_le.mpr hxlt)]
  simpa using hcongr

/-- `∫_{1/Q}^{1/2} H = Q − 2`. -/
lemma integral_H_mid {Q : ℝ} (hQ2 : 2 < Q) :
    ∫ β in (1/Q : ℝ)..(1/2), (if 1 / Q ≤ β then ((β) ^ 2)⁻¹ else 0) = Q - 2 := by
  have hQpos : 0 < Q := by linarith
  have h1Qpos : 0 < 1 / Q := by positivity
  have h1Q_le_half : 1 / Q ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ Q)
  have hcongr : ∫ β in (1/Q : ℝ)..(1/2), (if 1 / Q ≤ β then ((β) ^ 2)⁻¹ else 0)
      = ∫ β in (1/Q : ℝ)..(1/2), ((β) ^ 2)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le h1Q_le_half] at hx
    show (if 1 / Q ≤ x then ((x) ^ 2)⁻¹ else 0) = ((x) ^ 2)⁻¹
    rw [if_pos (by simpa only [one_div] using hx.1)]
  rw [hcongr, integral_inv_sq (1/Q) (1/2) h1Qpos h1Q_le_half]
  field_simp

/-- `∫_0^{1/2} H = Q − 2`. -/
lemma integral_H_half {Q : ℝ} (hQ2 : 2 < Q) :
    ∫ β in (0:ℝ)..(1/2), (if 1 / Q ≤ β then ((β) ^ 2)⁻¹ else 0) = Q - 2 := by
  have hQpos : 0 < Q := by linarith
  have h1Qpos : 0 < 1 / Q := by positivity
  have h1Q_le_half : 1 / Q ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ Q)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (H_intervalIntegrable hQpos 0 (1/Q)) (H_intervalIntegrable hQpos (1/Q) (1/2))
  rw [integral_H_zero hQpos, integral_H_mid hQ2, zero_add] at hsplit
  exact hsplit.symm

/-! ## V11 closure, Brick 2 complete: `∫_𝔪 ‖dα‖⁻² ≤ 2Q` (paper Lemma 15.5) (r307) -/

/-- `F` is interval integrable everywhere (bounded measurable). -/
lemma F_intervalIntegrable {Q : ℝ} (hQpos : 0 < Q) (a b : ℝ) :
    IntervalIntegrable
      (fun β : ℝ => if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0) volume a b := by
  have hbound : ∀ x, ‖(if 1 / Q ≤ distToInteger x then ((distToInteger x) ^ 2)⁻¹ else 0)‖ ≤ Q ^ 2 := by
    intro x
    rw [Real.norm_eq_abs]
    exact periodic_distToInteger_indicator_bound hQpos x
  rw [IntervalIntegrable]
  exact ⟨IntegrableOn.of_bound measure_Ioc_lt_top
      (measurable_distToInteger_indicator.aestronglyMeasurable) (Q ^ 2)
      (Filter.Eventually.of_forall hbound),
    IntegrableOn.of_bound measure_Ioc_lt_top
      (measurable_distToInteger_indicator.aestronglyMeasurable) (Q ^ 2)
      (Filter.Eventually.of_forall hbound)⟩

/-- Symmetry of `F`: `F (1 − x) = F x` for `x ∈ [0,1]`. -/
lemma F_one_sub {Q : ℝ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (if 1 / Q ≤ distToInteger (1 - x) then ((distToInteger (1 - x)) ^ 2)⁻¹ else 0)
      = (if 1 / Q ≤ distToInteger x then ((distToInteger x) ^ 2)⁻¹ else 0) := by
  rw [distToInteger_one_sub' x h0 h1]

/-- `∫_{1/2}^1 F = ∫_0^{1/2} F`. -/
lemma integral_F_second_half {Q : ℝ} (hQpos : 0 < Q) :
    ∫ β in (1/2 : ℝ)..1, (if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)
      = ∫ β in (0:ℝ)..(1/2), (if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0) := by
  have hcongr : ∫ β in (1/2 : ℝ)..1,
        (if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)
      = ∫ β in (1/2 : ℝ)..1,
        (if 1 / Q ≤ distToInteger (1 - β) then ((distToInteger (1 - β)) ^ 2)⁻¹ else 0) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hx
    show (if 1 / Q ≤ distToInteger x then ((distToInteger x) ^ 2)⁻¹ else 0)
      = (if 1 / Q ≤ distToInteger (1 - x) then ((distToInteger (1 - x)) ^ 2)⁻¹ else 0)
    exact (F_one_sub (by linarith [hx.1]) hx.2).symm
  rw [hcongr]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun β : ℝ => if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)
    (a := (1/2 : ℝ)) (b := 1) (d := 1)
  norm_num at hsub
  simpa only [one_div] using hsub

/-- `∫_0^{1/2} F = ∫_0^{1/2} H = Q − 2`. -/
lemma integral_F_half_eq {Q : ℝ} (hQ2 : 2 < Q) :
    ∫ β in (0:ℝ)..(1/2), (if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)
      = Q - 2 := by
  have hQpos : 0 < Q := by linarith
  have hcongr : ∫ β in (0:ℝ)..(1/2),
        (if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)
      = ∫ β in (0:ℝ)..(1/2), (if 1 / Q ≤ β then ((β) ^ 2)⁻¹ else 0) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    exact indicator_distToInteger_eq_half hx.1 hx.2
  rw [hcongr, integral_H_half hQ2]

/-- `∫_0^1 F ≤ 2Q`. -/
lemma integral_F_zero_one_le {Q : ℝ} (hQ2 : 2 < Q) :
    ∫ β in (0:ℝ)..1, (if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)
      ≤ 2 * Q := by
  have hQpos : 0 < Q := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (F_intervalIntegrable hQpos 0 (1/2)) (F_intervalIntegrable hQpos (1/2) 1)
  rw [integral_F_second_half hQpos, integral_F_half_eq hQ2] at hsplit
  have hval : ∫ β in (0:ℝ)..1,
        (if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)
      = (Q - 2) + (Q - 2) := hsplit.symm
  rw [hval]
  nlinarith

/-- **Brick 2 (finished)**: `∫_𝔪 ‖dα‖⁻² ≤ 2Q` for `1 ≤ d ≤ P`. -/
lemma integral_minorArcs_distToInteger_neg_two_le (N d : ℕ) (hN : 0 < N) (hd : 0 < d)
    (hdP : (d:ℝ) ≤ paramP N) (hQ2 : 2 < paramQ N) :
    ∫ α in (minorArcs N), ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹ ≤ 2 * paramQ N := by
  set Q : ℝ := paramQ N with hQ
  have hQpos : 0 < Q := by linarith
  -- pointwise: on the minor arcs the indicator is active
  have hpt : ∀ α ∈ minorArcs N, ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹
      = (if 1 / Q ≤ distToInteger ((d:ℝ) * α) then ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹ else 0) := by
    intro α hα
    have hge : 1 / Q ≤ distToInteger ((d:ℝ) * α) := by
      have := dfold_separation N α d hα hdP hd hN
      simpa [hQ] using this
    rw [if_pos hge]
  have hcongr : ∫ α in (minorArcs N), ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹
      = ∫ α in (minorArcs N),
          (if 1 / Q ≤ distToInteger ((d:ℝ) * α) then ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹ else 0) := by
    apply MeasureTheory.setIntegral_congr_fun (minorArcs_measurable' N)
    intro α hα
    exact hpt α hα
  rw [hcongr]
  -- integrable dominating function on `[0,1]`
  have hInt : IntegrableOn
      (fun α : ℝ => if 1 / Q ≤ distToInteger ((d:ℝ) * α) then ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹ else 0)
      (Set.Icc (0:ℝ) 1) := by
    apply IntegrableOn.of_bound measure_Icc_lt_top
    · exact (measurable_distToInteger_indicator (Q := Q)).comp
        (measurable_const.mul measurable_id) |>.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun α => ?_)
      exact periodic_distToInteger_indicator_bound (Q := Q) hQpos ((d:ℝ) * α)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (0:ℝ) 1)]
      (fun α : ℝ => if 1 / Q ≤ distToInteger ((d:ℝ) * α) then ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹ else 0) :=
    Filter.Eventually.of_forall (fun α => by
      by_cases h : 1 / Q ≤ distToInteger ((d:ℝ) * α)
      · show (0:ℝ) ≤ (if 1 / Q ≤ distToInteger ((d:ℝ) * α) then ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹ else 0)
        rw [if_pos h]
        positivity
      · show (0:ℝ) ≤ (if 1 / Q ≤ distToInteger ((d:ℝ) * α) then ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹ else 0)
        rw [if_neg h])
  have hsub : minorArcs N ≤ᵐ[volume] Set.Icc (0:ℝ) 1 := by
    apply Filter.Eventually.of_forall
    intro α hα
    exact ⟨hα.1.1, hα.1.2⟩
  have h2 := MeasureTheory.setIntegral_mono_set hInt hnonneg hsub
  -- bridge to the interval integral and use periodicity
  have h3 : (∫ α in Set.Icc (0:ℝ) 1,
        (if 1 / Q ≤ distToInteger ((d:ℝ) * α) then ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹ else 0))
      = ∫ α in (0:ℝ)..1,
        (if 1 / Q ≤ distToInteger ((d:ℝ) * α) then ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹ else 0) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [h3] at h2
  have h4 : ∫ α in (0:ℝ)..1,
        (if 1 / Q ≤ distToInteger ((d:ℝ) * α) then ((distToInteger ((d:ℝ) * α)) ^ 2)⁻¹ else 0)
      = ∫ β in (0:ℝ)..1, (if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0) :=
    integral_comp_mul_nat_periodic
      (fun β : ℝ => if 1 / Q ≤ distToInteger β then ((distToInteger β) ^ 2)⁻¹ else 0)
      (periodic_distToInteger_indicator (Q := Q)) (F_intervalIntegrable (Q := Q) hQpos) d hd
  rw [h4] at h2
  have h5 := integral_F_zero_one_le (Q := Q) (by simpa [hQ] using hQ2)
  rw [hQ]
  linarith

/-! ## V11 closure, Brick 3a: `Phi_d` as a power sum; log telescoping (r308) -/

/-! ## Brick 3a: rewriting `Phi_d` as a power sum and the log telescoping identity -/

/-- `Phi_d(α) = Σ_{m ≤ M} (log m)·(e(dα))^m`, `M = N/d`. -/
lemma Phi_d_eq_pow_sum (N d : ℕ) (α : ℝ) :
    Phi_d N d α
      = ∑ m ∈ Finset.range (N / d + 1),
          ((Real.log (m : ℝ) : ℝ) : ℂ) * (e ((d : ℝ) * α)) ^ m := by
  unfold Phi_d
  apply Finset.sum_congr rfl
  intro m _
  have harg : (α * ((d * m : ℕ) : ℝ)) = ((d : ℝ) * α) * (m : ℝ) := by
    push_cast
    ring
  rw [harg, e_mul_nat_cast']

/-- Telescoping identity: `log m = Σ_{j∈Icc 2 m} (log j − log (j−1))`. -/
lemma log_eq_sum_Icc_sub' (m : ℕ) :
    Real.log (m : ℝ)
      = ∑ j ∈ Finset.Icc 2 m, (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) := by
  rcases lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp
    · simp
  · -- m ≥ 2: reindex `Icc 2 m` as `range (m−1)` via `j = k + 2`
    have htel := Finset.sum_range_sub (fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ)) (m - 1)
    have htel' : (∑ k ∈ Finset.range (m - 1),
        (Real.log (((k + 1) + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)))
        = Real.log (m : ℝ) := by
      have h1 : ((m - 1) + 1 : ℕ) = m := Nat.sub_add_cancel (by omega : 1 ≤ m)
      have h2 : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
      rw [h1, h2, Real.log_one, sub_zero] at htel
      exact htel
    rw [← htel']
    apply Finset.sum_bij (fun k _ => k + 2)
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k1 hk1 k2 hk2 h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨j - 2, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · show (j - 2) + 2 = j
        omega
    · intro k hk
      rw [Finset.mem_range] at hk
      congr 1 <;> push_cast <;> omega

/-! ## V11 closure, Brick 3b: Abel bound for log-weighted sums (r309) -/

/-- Total variation of `log` on `[1, M]`: `Σ_{j<M}|log(j+1) − log j| ≤ log M`. -/
lemma sum_abs_log_diff_le (M : ℕ) :
    ∑ j ∈ Finset.range M, |Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)| ≤ Real.log (M : ℝ) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp
  · have hMsucc : M = (M - 1) + 1 := by omega
    conv_lhs => rw [hMsucc]
    rw [Finset.sum_range_succ']
    have h0 : |Real.log ((0 + 1 : ℕ) : ℝ) - Real.log ((0 : ℕ) : ℝ)| = 0 := by
      norm_num
    rw [h0, add_zero]
    -- for `k` in `range (M-1)`, the index `j = k+1 ≥ 1`: absolute value is a nonnegative log difference
    have hcongr : ∀ k ∈ Finset.range (M - 1),
        |Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)|
          = (Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
      intro k _
      rw [abs_of_nonneg]
      apply sub_nonneg.mpr
      apply Real.log_le_log
      · exact_mod_cast Nat.succ_pos k
      · push_cast
        linarith
    rw [Finset.sum_congr rfl hcongr]
    have htel := Finset.sum_range_sub (fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ)) (M - 1)
    have htel' : (∑ k ∈ Finset.range (M - 1),
        (Real.log ((k + 1 + 1 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)))
        = Real.log ((M : ℕ) : ℝ) - Real.log ((0 + 1 : ℕ) : ℝ) := by
      rw [htel]
      rw [Nat.sub_add_cancel hM]
    rw [htel']
    have h01 : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h01, Real.log_one, sub_zero]

/-- **Abel bound**: if all partial sums of `a` are bounded by `C`, then
`|Σ_{k<M+1} a_k log k| ≤ 2 C log M`. -/
lemma abs_sum_mul_log_le {a : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ j : ℕ, |∑ k ∈ Finset.range (j + 1), a k| ≤ C) (M : ℕ) :
    |∑ k ∈ Finset.range (M + 1), a k * Real.log (k : ℝ)| ≤ 2 * C * Real.log (M : ℝ) := by
  have habel := abs_sum_mul_le_abel a (fun k => Real.log (k : ℝ)) M
  have hb := hA M
  have hTV := sum_abs_log_diff_le M
  have hbound : |∑ k ∈ Finset.range (M + 1), a k * Real.log (k : ℝ)|
      ≤ C * |Real.log (M : ℝ)| + C * ∑ j ∈ Finset.range M,
          |Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)| := by
    calc |∑ k ∈ Finset.range (M + 1), a k * Real.log (k : ℝ)|
        ≤ |∑ k ∈ Finset.range (M + 1), a k| * |Real.log (M : ℝ)|
          + ∑ j ∈ Finset.range M,
              |∑ k ∈ Finset.range (j + 1), a k| * |Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)| :=
          habel
      _ ≤ C * |Real.log (M : ℝ)| + ∑ j ∈ Finset.range M,
              C * |Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)| := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
          · apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul_of_nonneg_right (hA j) (abs_nonneg _)
      _ = C * |Real.log (M : ℝ)| + C * ∑ j ∈ Finset.range M,
              |Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)| := by
          rw [Finset.mul_sum]
  rcases lt_or_ge M 2 with hM | hM
  · -- `M = 0,1`: both sides vanish
    interval_cases M <;> simp [Finset.sum_range_succ, Real.log_zero, Real.log_one]
  · have hlogMpos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM)
    rw [abs_of_pos hlogMpos] at hbound
    have hTV' := mul_le_mul_of_nonneg_left hTV hC
    nlinarith

/-! ## V11 closure, Brick 3 complete: pointwise bound on Φ_d over the minor arcs (r310) -/

/-- **Brick 3 (finished)**: pointwise bound on the minor arcs,
`‖Phi_d(α)‖ ≤ 2·log(N+1)/‖dα‖` (paper (15.3)). -/
lemma norm_Phi_d_le_minorArcs' (N d : ℕ) (hN : 0 < N) (hd : 0 < d)
    (hdP : (d : ℝ) ≤ paramP N) {α : ℝ} (hα : α ∈ minorArcs N) :
    ‖Phi_d N d α‖ ≤ 2 * Real.log ((N : ℝ) + 1) / distToInteger ((d : ℝ) * α) := by
  set z : ℂ := e ((d : ℝ) * α) with hz
  set M : ℕ := N / d with hM
  have hdistpos : 0 < distToInteger ((d : ℝ) * α) :=
    distToInteger_mul_pos_of_mem_minorArcs N d hN hd hdP hα
  have hz1 : z ≠ 1 := by
    have h := e_ne_one_of_distToInteger_pos ((d : ℝ) * α) hdistpos
    simpa [hz] using h
  have hden : 0 < ‖1 - z‖ := by
    rw [norm_pos_iff]
    intro h0
    apply hz1
    linear_combination -h0
  have hC : 0 ≤ 2 / ‖1 - z‖ := by positivity
  have hlogN1 : 0 ≤ Real.log ((N : ℝ) + 1) := by
    apply Real.log_nonneg
    have : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  -- geometric partial-sum bound
  have hgeo : ∀ j : ℕ, ‖∑ k ∈ Finset.range (j + 1), z ^ k‖ ≤ 2 / ‖1 - z‖ := by
    intro j
    have h := norm_geom_range_e_le ((d : ℝ) * α) (by simpa [hz] using hz1) (j + 1)
    simpa [hz] using h
  -- real/imaginary parts as log-weighted sums
  have hre_sum : (Phi_d N d α).re
      = ∑ k ∈ Finset.range (M + 1), (z ^ k).re * Real.log (k : ℝ) := by
    rw [Phi_d_eq_pow_sum (N := N) (d := d) (α := α)]
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.re_ofReal_mul]
    ring
  have him_sum : (Phi_d N d α).im
      = ∑ k ∈ Finset.range (M + 1), (z ^ k).im * Real.log (k : ℝ) := by
    rw [Phi_d_eq_pow_sum (N := N) (d := d) (α := α)]
    rw [Complex.im_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.im_ofReal_mul]
    ring
  have hre_part : ∀ j : ℕ, |∑ k ∈ Finset.range (j + 1), (z ^ k).re| ≤ 2 / ‖1 - z‖ := by
    intro j
    have h1 : (∑ k ∈ Finset.range (j + 1), (z ^ k).re)
        = (∑ k ∈ Finset.range (j + 1), z ^ k).re := by
      rw [Complex.re_sum]
    rw [h1]
    exact le_trans (Complex.abs_re_le_norm _) (hgeo j)
  have him_part : ∀ j : ℕ, |∑ k ∈ Finset.range (j + 1), (z ^ k).im| ≤ 2 / ‖1 - z‖ := by
    intro j
    have h1 : (∑ k ∈ Finset.range (j + 1), (z ^ k).im)
        = (∑ k ∈ Finset.range (j + 1), z ^ k).im := by
      rw [Complex.im_sum]
    rw [h1]
    exact le_trans (Complex.abs_im_le_norm _) (hgeo j)
  -- log bound `log M ≤ log(N+1)`
  have hlogM : Real.log ((M : ℕ) : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
    by_cases hM0 : M = 0
    · rw [hM0]
      simpa using hlogN1
    · have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM0
      apply Real.log_le_log
      · exact_mod_cast hM1
      · have hMN : (M : ℝ) ≤ (N : ℝ) := by
          have : M ≤ N := Nat.div_le_self N d
          exact_mod_cast this
        linarith
  have hre_bound : |(Phi_d N d α).re| ≤ 2 * (2 / ‖1 - z‖) * Real.log ((N : ℝ) + 1) := by
    rw [hre_sum]
    have h := abs_sum_mul_log_le (a := fun k => (z ^ k).re) hC hre_part M
    calc |∑ k ∈ Finset.range (M + 1), (z ^ k).re * Real.log (k : ℝ)|
        ≤ 2 * (2 / ‖1 - z‖) * Real.log ((M : ℕ) : ℝ) := h
      _ ≤ 2 * (2 / ‖1 - z‖) * Real.log ((N : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left hlogM
          positivity
  have him_bound : |(Phi_d N d α).im| ≤ 2 * (2 / ‖1 - z‖) * Real.log ((N : ℝ) + 1) := by
    rw [him_sum]
    have h := abs_sum_mul_log_le (a := fun k => (z ^ k).im) hC him_part M
    calc |∑ k ∈ Finset.range (M + 1), (z ^ k).im * Real.log (k : ℝ)|
        ≤ 2 * (2 / ‖1 - z‖) * Real.log ((M : ℕ) : ℝ) := h
      _ ≤ 2 * (2 / ‖1 - z‖) * Real.log ((N : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left hlogM
          positivity
  -- combine
  have hnorm : ‖Phi_d N d α‖ ≤ |(Phi_d N d α).re| + |(Phi_d N d α).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hsum : |(Phi_d N d α).re| + |(Phi_d N d α).im|
      ≤ 8 * Real.log ((N : ℝ) + 1) / ‖1 - z‖ := by
    have hk : 2 * (2 / ‖1 - z‖) * Real.log ((N : ℝ) + 1)
        = 4 * Real.log ((N : ℝ) + 1) / ‖1 - z‖ := by
      ring_nf
    rw [hk] at hre_bound him_bound
    calc |(Phi_d N d α).re| + |(Phi_d N d α).im|
        ≤ 4 * Real.log ((N : ℝ) + 1) / ‖1 - z‖
          + 4 * Real.log ((N : ℝ) + 1) / ‖1 - z‖ := add_le_add hre_bound him_bound
      _ = 8 * Real.log ((N : ℝ) + 1) / ‖1 - z‖ := by ring
  have hfour : 4 * distToInteger ((d : ℝ) * α) ≤ ‖1 - z‖ := by
    have := four_mul_distToInteger_le_norm_one_sub_e ((d : ℝ) * α)
    simpa [hz] using this
  calc ‖Phi_d N d α‖ ≤ 8 * Real.log ((N : ℝ) + 1) / ‖1 - z‖ := le_trans hnorm hsum
    _ ≤ 2 * Real.log ((N : ℝ) + 1) / distToInteger ((d : ℝ) * α) := by
        have hA : 0 < ‖1 - z‖ := hden
        have hB : 0 < distToInteger ((d : ℝ) * α) := hdistpos
        rw [div_le_iff₀ hA]
        have hsplit : (2 * Real.log ((N : ℝ) + 1) / distToInteger ((d : ℝ) * α)) * ‖1 - z‖
            = 2 * (‖1 - z‖ / distToInteger ((d : ℝ) * α)) * Real.log ((N : ℝ) + 1) := by
          field_simp
        rw [hsplit]
        have hratio : 4 ≤ ‖1 - z‖ / distToInteger ((d : ℝ) * α) :=
          (le_div_iff₀ hB).mpr hfour
        nlinarith [hlogN1, hratio]

/-! ## V11 closure, Brick 4a: F1 = Σ μ(d)Φ_d and pointwise C-S (r312) -/

/-! ## Brick 4a: `F1` as the `μ`-weighted sum of `Phi_d`, and its pointwise C-S bound -/

/-- `F1` in terms of the finite Dirichlet polynomials `Phi_d` (paper §14.3). -/
lemma F1_eq_sum_Phi (N : ℕ) (α : ℝ) :
    F1 N α = ∑ d ∈ (Finset.range (N + 1)).filter
        (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N),
      (moebius d : ℂ) * Phi_d N d α := by
  rw [F1_moebius_expansion]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  unfold Phi_d
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  push_cast
  ring

/-- Pointwise Cauchy–Schwarz: `‖F1(α)‖² ≤ #S · Σ_{d∈S}‖Phi_d(α)‖²`. -/
lemma norm_F1_sq_le_sum (N : ℕ) (α : ℝ) :
    ‖F1 N α‖ ^ 2
      ≤ (((Finset.range (N + 1)).filter
            (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)).card : ℝ) *
        ∑ d ∈ (Finset.range (N + 1)).filter
            (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), ‖Phi_d N d α‖ ^ 2 := by
  set S : Finset ℕ := (Finset.range (N + 1)).filter
    (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N) with hS
  have hmu : ∀ d ∈ S, ‖(moebius d : ℝ)‖ ≤ 1 := by
    intro d _
    have h := ArithmeticFunction.abs_moebius_le_one (n := d)
    have h' : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ (1:ℝ) := by exact_mod_cast h
    unfold moebius
    rwa [Real.norm_eq_abs]
  have htri : ‖∑ d ∈ S, (moebius d : ℂ) * Phi_d N d α‖
      ≤ ∑ d ∈ S, ‖Phi_d N d α‖ := by
    refine le_trans (norm_sum_le S (fun d => (moebius d : ℂ) * Phi_d N d α)) ?_
    apply Finset.sum_le_sum
    intro d hd
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖(moebius d : ℝ)‖ ≤ 1 := hmu d hd
    have h2 : (0:ℝ) ≤ ‖Phi_d N d α‖ := norm_nonneg _
    calc ‖(moebius d : ℝ)‖ * ‖Phi_d N d α‖ ≤ 1 * ‖Phi_d N d α‖ :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = ‖Phi_d N d α‖ := one_mul _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := S) (f := fun _ : ℕ => (1:ℝ))
    (g := fun d : ℕ => ‖Phi_d N d α‖)
  have hsq : ‖F1 N α‖ ^ 2 ≤ (∑ d ∈ S, ‖Phi_d N d α‖) ^ 2 := by
    rw [F1_eq_sum_Phi]
    have hnn : (0:ℝ) ≤ ∑ d ∈ S, ‖Phi_d N d α‖ :=
      Finset.sum_nonneg (fun d _ => norm_nonneg _)
    nlinarith [htri, norm_nonneg (∑ d ∈ S, (moebius d : ℂ) * Phi_d N d α)]
  calc ‖F1 N α‖ ^ 2 ≤ (∑ d ∈ S, ‖Phi_d N d α‖) ^ 2 := hsq
    _ ≤ (S.card : ℝ) * ∑ d ∈ S, ‖Phi_d N d α‖ ^ 2 := by
        simpa using hcs

/-! ## V11 Step-4 preparation: finite-difference form of the Stirling error (r314) -/

/-- The Stirling error `log(n!) − (n log n − n)`. -/
noncomputable def stirlingErr (n : ℕ) : ℝ :=
  Real.log ((n.factorial : ℕ) : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))

/-- **Fine finite-difference form of the Stirling error** (the key input for the sharp `Λ₁` error):
`f(n) − f(n−1) = 1 − (n−1)·log(n/(n−1))`. -/
lemma stirlingErr_sub (n : ℕ) (hn : 2 ≤ n) :
    stirlingErr n - stirlingErr (n - 1)
      = 1 - ((n : ℝ) - 1) * Real.log ((n : ℝ) / ((n : ℝ) - 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hdecomp : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
  have hfacnat : n.factorial = n * (n - 1).factorial := by
    conv_lhs => rw [hdecomp]
    rw [Nat.factorial_succ]
    congr 1
    omega
  have hfac : ((n.factorial : ℕ) : ℝ) = (n : ℝ) * (((n - 1).factorial : ℕ) : ℝ) := by
    rw [hfacnat]
    push_cast
    ring
  have hnpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1pos : (0:ℝ) < ((n : ℝ) - 1) := by
    have : (2:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hfac1pos : (0:ℝ) < (((n - 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n - 1)
  unfold stirlingErr
  rw [hfac, Real.log_mul hnpos.ne' hfac1pos.ne']
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1]
    norm_num
  rw [hcast]
  have hlog : Real.log ((n : ℝ) / ((n : ℝ) - 1)) = Real.log (n : ℝ) - Real.log ((n : ℝ) - 1) :=
    Real.log_div hnpos.ne' hn1pos.ne'
  rw [hlog]
  ring

/-! ## V11 Step-4 input: sharp finite-difference bound for the Stirling error (r316) -/

/-- The sharp bound on the finite difference of the Stirling error:
`|f(n) − f(n−1)| ≤ 1/(n−1)`. -/
lemma abs_stirlingErr_sub_le (n : ℕ) (hn : 2 ≤ n) :
    |stirlingErr n - stirlingErr (n - 1)| ≤ 1 / ((n : ℝ) - 1) := by
  rw [stirlingErr_sub n hn]
  set x : ℝ := (n : ℝ) - 1 with hx
  have hxpos : 0 < x := by
    have : (2:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [hx]; linarith
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hne : ((n : ℝ) - 1) ≠ 0 := by
    have : (1:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hratio : (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / x := by
    rw [hx]
    field_simp
    ring
  rw [hratio]
  -- lower bound `log(1+1/x) ≥ 1/(x+1)` via `log(x/(x+1)) ≤ x/(x+1) − 1`
  have hlow : 1 / (x + 1) ≤ Real.log (1 + 1 / x) := by
    have hargpos : (0:ℝ) < x / (x + 1) := by positivity
    have h := Real.log_le_sub_one_of_pos hargpos
    have hval : x / (x + 1) - 1 = -(1 / (x + 1)) := by
      field_simp
      ring
    rw [hval] at h
    have hlog : Real.log (x / (x + 1)) = -Real.log (1 + 1 / x) := by
      have he : x / (x + 1) = (1 + 1 / x)⁻¹ := by
        field_simp
      rw [he, Real.log_inv]
    rw [hlog] at h
    linarith
  -- upper bound `log(1+1/x) ≤ 1/x`
  have hupper : Real.log (1 + 1 / x) ≤ 1 / x := by
    have hpos : (0:ℝ) < 1 + 1 / x := by positivity
    have h := Real.log_le_sub_one_of_pos hpos
    have hval : 1 + 1 / x - 1 = 1 / x := by ring
    rw [hval] at h
    exact h
  have hxlog_le : x * Real.log (1 + 1 / x) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hupper hxpos.le
    have hval : x * (1 / x) = 1 := by field_simp
    linarith
  have hnonneg : 0 ≤ 1 - x * Real.log (1 + 1 / x) := by linarith
  rw [abs_of_nonneg hnonneg]
  have hkey : 1 - x * Real.log (1 + 1 / x) ≤ 1 / (x + 1) := by
    have hm := mul_le_mul_of_nonneg_left hlow hxpos.le
    have hval : x * (1 / (x + 1)) = x / (x + 1) := by ring
    rw [hval] at hm
    have : 1 - x / (x + 1) = 1 / (x + 1) := by
      field_simp
      ring
    linarith
  have hfin : 1 / (x + 1) ≤ 1 / x :=
    one_div_le_one_div_of_le hxpos (by linarith)
  rw [hx] at hkey hfin
  exact le_trans hkey hfin

/-! ## V11/V31 Step-4 inputs: divisor sums and Stirling-error endpoints (r317) -/

/-- The Stirling error at `0` and `1`: `f(0) = 0`, `f(1) = 1`. -/
lemma stirlingErr_zero : stirlingErr 0 = 0 := by
  unfold stirlingErr
  rw [Nat.factorial_zero, Nat.cast_one, Real.log_one]
  ring

lemma stirlingErr_one : stirlingErr 1 = 1 := by
  unfold stirlingErr
  rw [Nat.factorial_one, Nat.cast_one, Real.log_one]
  norm_num

/-- `d ↦ u/d` is injective on the divisors of `u ≠ 0`. -/
lemma div_injOn_divisors (u : ℕ) (hu : u ≠ 0) :
    Set.InjOn (fun x : ℕ => u / x) (↑u.divisors : Set ℕ) := by
  intro a ha b hb hab
  have ha' : a ∈ u.divisors := by simpa using ha
  have hb' : b ∈ u.divisors := by simpa using hb
  rw [Nat.mem_divisors] at ha' hb'
  have h2a : u / (u / a) = a := Nat.div_div_self ha'.1 hu
  have h2b : u / (u / b) = b := Nat.div_div_self hb'.1 hu
  have := congrArg (fun t => u / t) hab
  rw [h2a, h2b] at this
  exact this

/-- `Σ_{d|u} 1/(u/d) = Σ_{d|u} 1/d`. -/
lemma sum_inv_div_divisors (u : ℕ) (hu : u ≠ 0) :
    (∑ d ∈ u.divisors, (1:ℝ) / ((u / d : ℕ) : ℝ))
      = ∑ d ∈ u.divisors, (1:ℝ) / (d : ℝ) := by
  have himg : u.divisors.image (fun x => u / x) = u.divisors :=
    Nat.image_div_divisors_eq_divisors u
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (div_injOn_divisors u hu)]

/-- `Σ_{d|u} 1/d ≤ 1 + log u`. -/
lemma sum_inv_divisors_le (u : ℕ) (hu : 1 ≤ u) :
    (∑ d ∈ u.divisors, (1:ℝ) / (d : ℝ)) ≤ 1 + Real.log (u:ℝ) := by
  have hsub : u.divisors ⊆ Finset.Icc 1 u := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdvd, -⟩ := hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    exact Finset.mem_Icc.mpr ⟨hdpos, Nat.le_of_dvd (by omega) hdvd⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x hx _ => by
      have hx1 : (0:ℝ) < (x:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hx).1
      positivity : ∀ x ∈ Finset.Icc 1 u, x ∉ u.divisors → (0:ℝ) ≤ 1 / (x:ℝ))
  have hharm : (∑ d ∈ Finset.Icc 1 u, (1:ℝ) / (d : ℝ)) = (harmonic u : ℝ) := by
    rw [harmonic_eq_sum_Icc (n := u)]
    push_cast
    apply Finset.sum_congr rfl
    intro d _
    rw [one_div]
  rw [hharm] at h
  exact h.trans (harmonic_le_one_add_log u)

/-! ## V11/V31 Step-4: floor main form of `Λ₁` (r318) -/

/-- `G(v) = v·log v − v`: the smooth part of `log(v!)`. -/
noncomputable def stirlingMain (v : ℕ) : ℝ := (v:ℝ) * Real.log (v:ℝ) - (v:ℝ)

/-- `stirlingErr v = log(v!) − G(v)` (definitional). -/
lemma stirlingErr_eq_log_sub_main (v : ℕ) :
    stirlingErr v = Real.log ((v.factorial : ℕ) : ℝ) - stirlingMain v := rfl

/-- `log(v!) = Σ_{m≤v} log m`. -/
lemma log_factorial_eq_sum_log (v : ℕ) :
    Real.log ((v.factorial : ℕ) : ℝ) = ∑ m ∈ Finset.range (v + 1), Real.log (m : ℝ) := by
  induction v with
  | zero => simp
  | succ n ih =>
      rw [Nat.factorial_succ, Finset.sum_range_succ]
      push_cast
      have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((n.factorial : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero n
      rw [Real.log_mul h1 h2, ih]
      ring

/-- `Σ_{0<m≤v} log m = Σ_{m≤v} log m` (`log 0 = 0`). -/
lemma sum_filter_pos_log_range (v : ℕ) :
    (∑ m ∈ (Finset.range (v + 1)).filter (fun m => 0 < m), Real.log (m : ℝ))
      = ∑ m ∈ Finset.range (v + 1), Real.log (m : ℝ) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : 0 < m
  · simp [hm]
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

/-- For `u ≥ ⌊U⌋` the `Λ₁`-filter set is the full set of positive `d ≤ ⌊U⌋`. -/
lemma vaughanFilter_eq (N u : ℕ) (hu : ⌊vaughanU N⌋₊ ≤ u) :
    (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)
      = (Finset.range (⌊vaughanU N⌋₊ + 1)).filter (fun d : ℕ => 0 < d) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hdu, hd0, hdU⟩
    exact ⟨by have := Nat.le_floor hdU; omega, hd0⟩
  · rintro ⟨hdU, hd0⟩
    refine ⟨by omega, hd0, ?_⟩
    have hdle : d ≤ ⌊vaughanU N⌋₊ := by omega
    have h1 : (d : ℝ) ≤ (⌊vaughanU N⌋₊ : ℝ) := by exact_mod_cast hdle
    exact le_trans h1 (Nat.floor_le (vaughanU_nonneg N))

/-! ## V11/V31 Step-4: exact floor-main decomposition of `Λ₁` (r318) -/

/-- `log(v!) = G(v) + f(v)` (smooth part plus Stirling error). -/
lemma log_factorial_eq_main_add_err (v : ℕ) :
    Real.log ((v.factorial : ℕ) : ℝ) = stirlingMain v + stirlingErr v := by
  unfold stirlingMain stirlingErr
  ring

/-- Main decomposition of `Λ₁` into the floor main form plus the Stirling-error difference. -/
lemma vaughanLambda1_eq_lam1Floor_add_err (N u : ℕ) (hUu : ⌊vaughanU N⌋₊ + 1 ≤ u) :
    vaughanLambda1 N u
      = (∑ d ∈ (Finset.range (⌊vaughanU N⌋₊ + 1)).filter (fun d : ℕ => 0 < d),
          moebius d * (stirlingMain (u / d) - stirlingMain ((u - 1) / d)))
        + (∑ d ∈ (Finset.range (⌊vaughanU N⌋₊ + 1)).filter (fun d : ℕ => 0 < d),
          moebius d * (stirlingErr (u / d) - stirlingErr ((u - 1) / d))) := by
  have hu1 : ⌊vaughanU N⌋₊ ≤ u := by omega
  have hu2 : ⌊vaughanU N⌋₊ ≤ u - 1 := by omega
  rw [← Lambda1Sum_sub N u]
  unfold Lambda1Sum
  rw [sum_vaughanLambda1_partial N u, sum_vaughanLambda1_partial N (u - 1)]
  rw [vaughanFilter_eq N u hu1, vaughanFilter_eq N (u - 1) hu2]
  have hstep1 : ∀ d : ℕ,
      (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ))
        = stirlingMain (u / d) + stirlingErr (u / d) := by
    intro d
    rw [sum_filter_pos_log_range, ← log_factorial_eq_sum_log, log_factorial_eq_main_add_err]
  have hstep2 : ∀ d : ℕ,
      (∑ m ∈ (Finset.range ((u - 1) / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ))
        = stirlingMain ((u - 1) / d) + stirlingErr ((u - 1) / d) := by
    intro d
    rw [sum_filter_pos_log_range, ← log_factorial_eq_sum_log, log_factorial_eq_main_add_err]
  simp_rw [hstep1, hstep2]
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  ring

/-! ## V11/V31 Step-4: bound for the Stirling-error part of `Λ₁` (r319) -/

/-! ## Division predicates for `(u−1)/d` -/

/-- If `d ∤ u` then `⌊(u−1)/d⌋ = ⌊u/d⌋`. -/
lemma div_pred_eq_of_not_dvd (u d : ℕ) (hd : 0 < d) (hnd : ¬ d ∣ u) :
    (u - 1) / d = u / d := by
  have hq : d * (u / d) + u % d = u := Nat.div_add_mod u d
  have hrlt : u % d < d := Nat.mod_lt u hd
  have hrpos : 0 < u % d := by
    rcases Nat.eq_zero_or_pos (u % d) with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hnd
    · exact h
  have hsub : u - 1 = d * (u / d) + (u % d - 1) := by omega
  rw [hsub, add_comm (d * (u / d)) (u % d - 1)]
  rw [Nat.add_mul_div_left (y := d) (z := u / d) (H := hd)]
  rw [Nat.div_eq_of_lt (by omega : u % d - 1 < d), Nat.zero_add]

/-- If `d ∣ u` (`u > 0`) then `⌊(u−1)/d⌋ = ⌊u/d⌋ − 1`. -/
lemma div_pred_eq_pred_div_of_dvd (u d : ℕ) (hd : 0 < d) (hdvd : d ∣ u) (hu : 0 < u) :
    (u - 1) / d = u / d - 1 := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hu
    · exact h
  rw [Nat.mul_div_right q hd]
  rcases q with _ | q1
  · omega
  · rw [Nat.mul_succ]
    rw [show d * q1 + d - 1 = d * q1 + (d - 1) by omega]
    rw [add_comm (d * q1) (d - 1)]
    rw [Nat.add_mul_div_left (y := d) (z := q1) (H := hd)]
    rw [Nat.div_eq_of_lt (by omega : d - 1 < d), Nat.zero_add]
    omega

/-- Termwise bound: `|f(⌊u/d⌋) − f(⌊(u−1)/d⌋)| ≤ 2d/u` for `0 < d ≤ u`. -/
lemma abs_stirlingErr_diff_div_le (u d : ℕ) (hd : 0 < d) (hdu : d ≤ u) :
    |stirlingErr (u / d) - stirlingErr ((u - 1) / d)| ≤ 2 * (d:ℝ) / (u:ℝ) := by
  have hu : 0 < u := lt_of_lt_of_le hd hdu
  have huR : (0:ℝ) < (u:ℝ) := by exact_mod_cast hu
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  by_cases hdvd : d ∣ u
  · -- `d ∣ u`: reduce to the sharp difference bound at `v = u/d`
    have hv1 : (u - 1) / d = u / d - 1 := div_pred_eq_pred_div_of_dvd u d hd hdvd hu
    rw [hv1]
    set v : ℕ := u / d with hvdef
    have hvpos : 0 < v := Nat.div_pos (Nat.le_of_dvd hu hdvd) hd
    have hvd : v * d = u := Nat.div_mul_cancel hdvd
    rcases lt_or_ge v 2 with hv | hv
    · -- `v = 1`: `d = u`, and `f(1) − f(0) = 1 ≤ 2`
      have hv1' : v = 1 := by omega
      have hdvdu : d = u := by
        have : v * d = u := hvd
        rw [hv1'] at this
        omega
      have hvone : v = 1 := hv1'
      have hdvdu : d = u := by
        have h := hvd
        rw [hvone] at h
        omega
      rw [hvone]
      rw [show (1:ℕ) - 1 = 0 from rfl, stirlingErr_one, stirlingErr_zero, sub_zero, abs_one]
      have h2 : 2 * (d:ℝ) / (u:ℝ) = 2 := by
        rw [hdvdu]
        field_simp
      rw [h2]
      norm_num
    · have hv2 : 2 ≤ v := hv
      have hsharp := abs_stirlingErr_sub_le v hv2
      have hvR : (2:ℝ) ≤ (v:ℝ) := by exact_mod_cast hv2
      have hle : (1:ℝ) / ((v:ℝ) - 1) ≤ 2 * (d:ℝ) / (u:ℝ) := by
        have hv1pos : (0:ℝ) < (v:ℝ) - 1 := by linarith
        have hdvR : (v:ℝ) * (d:ℝ) = (u:ℝ) := by exact_mod_cast hvd
        rw [div_le_iff₀ hv1pos]
        rw [show 2 * (d:ℝ) / (u:ℝ) * ((v:ℝ) - 1) = 2 * (d:ℝ) * ((v:ℝ) - 1) / (u:ℝ) by ring]
        rw [le_div_iff₀ huR]
        nlinarith [hdR, hvR, hdvR, mul_nonneg hdR.le (by linarith : (0:ℝ) ≤ (v:ℝ) - 1)]
      exact hsharp.trans hle
  · -- `d ∤ u`: both floors agree
    rw [div_pred_eq_of_not_dvd u d hd hdvd, sub_self, abs_zero]
    positivity

/-- `Σ_{d∈u.divisors} d/u = Σ_{d∈u.divisors} 1/d`. -/
lemma sum_div_divisors_eq_sum_inv (u : ℕ) (hu : u ≠ 0) :
    (∑ d ∈ u.divisors, (d : ℝ) / (u : ℝ)) = ∑ d ∈ u.divisors, (1:ℝ) / (d : ℝ) := by
  have h1 : (∑ d ∈ u.divisors, (d : ℝ) / (u : ℝ))
      = ∑ d ∈ u.divisors, (1:ℝ) / ((u / d : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdvd, -⟩ := hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hu)
    have hvR : ((u / d : ℕ) : ℝ) = (u:ℝ) / (d:ℝ) := by
      have hv : (u / d) * d = u := Nat.div_mul_cancel hdvd
      have hv' : ((u / d : ℕ) : ℝ) * (d:ℝ) = (u:ℝ) := by exact_mod_cast hv
      exact (eq_div_iff (by exact_mod_cast (ne_of_gt hdpos))).mpr hv'
    rw [hvR]
    field_simp
  rw [h1, sum_inv_div_divisors u hu]

/-- Bound for the Stirling-error part of the decomposition of `Λ₁`. -/
lemma abs_lam1_err_le (N u : ℕ) (hUu : ⌊vaughanU N⌋₊ + 1 ≤ u) :
    |∑ d ∈ (Finset.range (⌊vaughanU N⌋₊ + 1)).filter (fun d : ℕ => 0 < d),
        moebius d * (stirlingErr (u / d) - stirlingErr ((u - 1) / d))|
      ≤ 4 * (1 + Real.log (u : ℝ)) := by
  set S : Finset ℕ := (Finset.range (⌊vaughanU N⌋₊ + 1)).filter (fun d : ℕ => 0 < d) with hS
  have hu1 : 1 ≤ u := by omega
  have hu0 : u ≠ 0 := by omega
  have huR : (0:ℝ) < (u:ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hlog_nonneg : (0:ℝ) ≤ Real.log (u:ℝ) := Real.log_nonneg (by exact_mod_cast hu1)
  -- membership facts
  have hmem : ∀ d ∈ S, 0 < d ∧ d ≤ u := by
    intro d hd
    rw [hS, Finset.mem_filter, Finset.mem_range] at hd
    exact ⟨hd.2, by omega⟩
  -- term bound
  have hterm : ∀ d ∈ S,
      |moebius d * (stirlingErr (u / d) - stirlingErr ((u - 1) / d))|
        ≤ 2 * ((d:ℝ) / (u:ℝ)) := by
    intro d hd
    obtain ⟨hdpos, hdle⟩ := hmem d hd
    rw [abs_mul]
    have hmu : |moebius d| ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := d)
      have h' : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ (1:ℝ) := by exact_mod_cast h
      simpa [moebius] using h'
    have hbound := abs_stirlingErr_diff_div_le u d hdpos hdle
    have hnonneg : (0:ℝ) ≤ |stirlingErr (u / d) - stirlingErr ((u - 1) / d)| := abs_nonneg _
    have h2 : 2 * ((d:ℝ) / (u:ℝ)) = 2 * (d:ℝ) / (u:ℝ) := by ring
    rw [h2]
    calc |moebius d| * |stirlingErr (u / d) - stirlingErr ((u - 1) / d)|
        ≤ 1 * (2 * (d:ℝ) / (u:ℝ)) := mul_le_mul hmu hbound hnonneg (by norm_num)
      _ = 2 * (d:ℝ) / (u:ℝ) := one_mul _
  -- restrict to divisors
  have hzero : ∀ d ∈ S, ¬ d ∣ u → |moebius d * (stirlingErr (u / d) - stirlingErr ((u - 1) / d))| = 0 := by
    intro d hd hnd
    obtain ⟨hdpos, -⟩ := hmem d hd
    rw [show (u - 1) / d = u / d from div_pred_eq_of_not_dvd u d hdpos hnd,
      sub_self, mul_zero, abs_zero]
  have hsum : |∑ d ∈ S, moebius d * (stirlingErr (u / d) - stirlingErr ((u - 1) / d))|
      ≤ ∑ d ∈ S.filter (fun d => d ∣ u), 2 * ((d:ℝ) / (u:ℝ)) := by
    have hptw : ∀ d ∈ S,
        |moebius d * (stirlingErr (u / d) - stirlingErr ((u - 1) / d))|
          ≤ if d ∣ u then 2 * ((d:ℝ) / (u:ℝ)) else 0 := by
      intro d hd
      by_cases h : d ∣ u
      · rw [if_pos h]
        exact hterm d hd
      · rw [if_neg h, hzero d hd h]
    calc |∑ d ∈ S, moebius d * (stirlingErr (u / d) - stirlingErr ((u - 1) / d))|
        ≤ ∑ d ∈ S, |moebius d * (stirlingErr (u / d) - stirlingErr ((u - 1) / d))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ S, (if d ∣ u then 2 * ((d:ℝ) / (u:ℝ)) else 0) := Finset.sum_le_sum hptw
      _ = ∑ d ∈ S.filter (fun d => d ∣ u), 2 * ((d:ℝ) / (u:ℝ)) :=
          (Finset.sum_filter (s := S) (p := fun d => d ∣ u)
            (f := fun d => 2 * ((d:ℝ) / (u:ℝ)))).symm
  -- subset of divisors
  have hsubset : S.filter (fun d => d ∣ u) ⊆ u.divisors := by
    intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨hdS, hdvd⟩ := hd
    obtain ⟨hdpos, -⟩ := hmem d hdS
    rw [Nat.mem_divisors]
    exact ⟨hdvd, hu0⟩
  have hle_div : (∑ d ∈ S.filter (fun d => d ∣ u), 2 * ((d:ℝ) / (u:ℝ)))
      ≤ ∑ d ∈ u.divisors, 2 * ((d:ℝ) / (u:ℝ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro d _ _
    positivity
  -- evaluate the divisor sum
  have hdiv : (∑ d ∈ u.divisors, 2 * ((d:ℝ) / (u:ℝ)))
      = 2 * (∑ d ∈ u.divisors, (1:ℝ) / (d:ℝ)) := by
    rw [← sum_div_divisors_eq_sum_inv u hu0, Finset.mul_sum]
  rw [hdiv] at hle_div
  have hharm := sum_inv_divisors_le u hu1
  linarith

/-! ## V11/V31 Step-4: the `U·P·L^O = o(N/L)` limit lemmas (r320) -/

/-- `U·P·L^c / N → 0` (recall `U = √P`, so `U·P = P^{3/2}`). -/
lemma tendsto_vaughanU_mul_paramP_mul_log_pow_div_N (c : ℕ) :
    Filter.Tendsto (fun N : ℕ => vaughanU N * paramP N * (logN N) ^ c / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hmain := Goldbach.CrossTerm.tendsto_P_pow_mul_poly_div_N (3 / 2 : ℝ) (c : ℝ)
    (by norm_num) (Nat.cast_nonneg c)
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1:ℕ)] with N hN
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hsqrt' : Real.sqrt (arcCutoff N) = (paramP N) ^ ((1:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow]
    rfl
  have hsplit : (paramP N) ^ (3/2 : ℝ) = (paramP N) ^ ((1:ℝ)/2) * paramP N := by
    rw [show (3/2 : ℝ) = (1:ℝ)/2 + 1 by norm_num, Real.rpow_add hPpos, Real.rpow_one]
  have hgoal : vaughanU N * paramP N * (logN N) ^ c / (N : ℝ)
      = (paramP N) ^ (3/2 : ℝ) * (Real.log (N:ℝ)) ^ ((c:ℝ)) / (N:ℝ) := by
    unfold vaughanU logN
    rw [hsqrt', hsplit, Real.rpow_natCast]
  rw [hgoal]

/-- Normalized form: `U·P·L^c / (N/L) → 0` (mirrors the `UPL^{O(1)} = o(N/L)` step). -/
lemma tendsto_vaughanU_mul_paramP_mul_log_pow_div_div_NL (c : ℕ) :
    Filter.Tendsto (fun N : ℕ => vaughanU N * paramP N * (logN N) ^ c / ((N : ℝ) / logN N))
      Filter.atTop (nhds 0) := by
  have h := tendsto_vaughanU_mul_paramP_mul_log_pow_div_N (c + 1)
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 1] with N hN
  have hLpos : 0 < logN N := by
    unfold logN
    exact Real.log_pos (by exact_mod_cast hN)
  have hLc : (logN N) ^ (c + 1) = (logN N) ^ c * logN N := pow_succ _ _
  rw [hLc]
  field_simp

/-! ## V11 Step-4: symmetric/actual `κ`-range bridge and `|κ| ≤ 1` (r321) -/

/-- The actual `κ`-support `Icc (2−N) N` differs from the symmetric range `Icc (−N) N`
by the two boundary points `−N` and `1−N` (for `N ≥ 1`). -/
lemma sum_Icc_eq_symPartialSum_sub (N : ℕ) (hN : 1 ≤ N) (f : ℤ → ℝ) :
    (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), f k)
      = symPartialSum N f - (f (-(N : ℤ)) + f ((1 : ℤ) - (N : ℤ))) := by
  rw [symPartialSum_eq_sum_Icc]
  have hsub : Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)
      ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    constructor <;> omega
  have hcompl : Finset.Icc (-(N : ℤ)) (N : ℤ) \ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)
      = {(-(N : ℤ)), (1 : ℤ) - (N : ℤ)} := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      by_cases hk : k = -(N : ℤ)
      · exact Or.inl hk
      · right
        have hgt : -(N : ℤ) < k := lt_of_le_of_ne h1 (Ne.symm hk)
        have hge : (1 : ℤ) - (N : ℤ) ≤ k := by omega
        have hlt : k < (2 : ℤ) - (N : ℤ) := by
          by_contra hcon
          push Not at hcon
          exact hnot ⟨hcon, h2⟩
        omega
    · rintro (rfl | rfl)
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro hc
        omega
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro hc
        omega
  have hsplit : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k)
      = (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), f k)
        + (f (-(N : ℤ)) + f ((1 : ℤ) - (N : ℤ))) := by
    rw [← Finset.sum_sdiff hsub, hcompl,
      Finset.sum_pair (by omega : (-(N : ℤ)) ≠ (1 : ℤ) - (N : ℤ))]
    ring
  rw [hsplit]
  ring

/-- `|κ(k)| ≤ 1` (κ is a minor-arc integral of `Re e(kα)`). -/
lemma abs_kappa_pointwise_le_one (N : ℕ) (k : ℤ) : |kappa N k| ≤ 1 := by
  have h := norm_kappaComplex_le_one N k
  rw [kappaComplex_eq_kappa] at h
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

/-! ## V11 Step-4 foundation: rho-sum expressed via theta and pi (r325) -/

/-- `Σ_{n∈Icc 1 x} ρ_n = Σ_{p≤x} weight N p` (the `ρ`-sum over primes). -/
lemma sum_rhoSeq_eq_weight_sum (N x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, rhoSeq N n)
      = ∑ n ∈ (Finset.range (x + 1)).filter (fun n : ℕ => n.Prime), weight N n := by
  unfold rhoSeq
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨Nat.le_trans (by norm_num) hp.two_le, by omega⟩, hp⟩

/-- The `ρ`-weighted prime sum `S(x) = Σ_{p≤x} ρ_p` equals `(log N · π(x) − θ(x)) / log N`. -/
lemma sum_rhoSeq_eq_theta_form (N x : ℕ) (hN : 1 < N) :
    (∑ n ∈ Finset.Icc 1 x, rhoSeq N n)
      = (1 / logN N) *
          ((logN N) * (∑ n ∈ (Finset.range (x + 1)).filter (fun n : ℕ => n.Prime), (1 : ℝ))
            - chebyshevTheta (x : ℝ)) := by
  have hLpos : 0 < logN N := by
    unfold logN
    exact Real.log_pos (by exact_mod_cast hN)
  have hLne : logN N ≠ 0 := ne_of_gt hLpos
  rw [sum_rhoSeq_eq_weight_sum]
  have hweight : ∀ n ∈ (Finset.range (x + 1)).filter (fun n : ℕ => n.Prime),
      weight N n = (logN N - Real.log (n : ℝ)) / logN N := by
    intro n hn
    have hp : n.Prime := (Finset.mem_filter.mp hn).2
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp.pos
    unfold weight logN
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [Real.log_div hNposR.ne' hnpos.ne']
  rw [Finset.sum_congr rfl (fun n hn => hweight n hn)]
  rw [← Finset.sum_div]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hθ : (∑ n ∈ (Finset.range (x + 1)).filter (fun n : ℕ => n.Prime), Real.log (n : ℝ))
      = chebyshevTheta (x : ℝ) := by
    unfold chebyshevTheta
    congr 1
    rw [Nat.floor_natCast]
  rw [hθ]
  have hcard : (∑ n ∈ (Finset.range (x + 1)).filter (fun n : ℕ => n.Prime), (1 : ℝ))
      = (((Finset.range (x + 1)).filter (fun n : ℕ => n.Prime)).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  rw [div_eq_mul_inv, sub_mul, mul_comm]
  ring

/-! ## V11 Step-4: theta increment (Abel-summation bridge) (r326) -/

/-- The increment `θ(n) − θ(n−1)` equals `log n` when `n` is prime, and `0` otherwise. -/
lemma chebyshevTheta_sub_pred (n : ℕ) :
    chebyshevTheta (n : ℝ) - chebyshevTheta ((n - 1 : ℕ) : ℝ)
      = if n.Prime then Real.log (n : ℝ) else 0 := by
  unfold chebyshevTheta
  rw [Nat.floor_natCast n, Nat.floor_natCast (n - 1)]
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · have hn1 : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
    rw [show n + 1 = ((n - 1) + 1) + 1 by omega]
    rw [hn1]
    -- first sum over `range (n+1)`, second over `range n`
    have h1 : (∑ p ∈ (Finset.range (n + 1)).filter (fun p => p.Prime), Real.log (p : ℝ))
        = (∑ p ∈ Finset.range n, (if p.Prime then Real.log (p : ℝ) else 0))
          + (if n.Prime then Real.log (n : ℝ) else 0) := by
      rw [Finset.sum_filter]
      rw [Finset.sum_range_succ]
    have h2 : (∑ p ∈ (Finset.range n).filter (fun p => p.Prime), Real.log (p : ℝ))
        = (∑ p ∈ Finset.range n, (if p.Prime then Real.log (p : ℝ) else 0)) := by
      rw [Finset.sum_filter]
    rw [h1, h2]
    ring

/-! ## V11 Step-4: theta Abel summation for the prime log-sum (r327) -/

/-- `θ(0) = 0`. -/
lemma chebyshevTheta_zero : chebyshevTheta (0 : ℝ) = 0 := by
  unfold chebyshevTheta
  rw [show ⌊(0:ℝ)⌋₊ = 0 from Nat.floor_zero]
  rw [show Finset.range (0 + 1) = {0} from Finset.range_one]
  rw [Finset.filter_singleton]
  simp [Nat.not_prime_zero]

/-- Telescoping: `Σ_{k≤j} (θ(k) − θ(k−1)) = θ(j)`. -/
lemma chebyshevTheta_telescope (j : ℕ) :
    (∑ k ∈ Finset.range (j + 1), (chebyshevTheta (k : ℝ) - chebyshevTheta ((k - 1 : ℕ) : ℝ)))
      = chebyshevTheta (j : ℝ) := by
  induction j with
  | zero =>
      rw [show Finset.range (0 + 1) = {0} from Finset.range_one, Finset.sum_singleton]
      rw [show (0 - 1 : ℕ) = 0 from rfl]
      simp [chebyshevTheta_zero]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h : (n + 1 - 1 : ℕ) = n := by omega
      have h' : ((n + 1 : ℕ) : ℝ) = ((n : ℝ) + 1) := by push_cast; ring
      rw [h]
      ring

/-- The `θ`-Abel form of the prime log-sum:
`Σ_{p≤x} log(N/p) = θ(x)·b(x) − Σ_{j<x} θ(j)·(b(j+1) − b(j))`, where `b(t) = log(N/t)/log t`. -/
lemma sum_prime_logN_div_eq_abel (N x : ℕ) :
    (∑ p ∈ (Finset.range (x + 1)).filter (fun p : ℕ => p.Prime),
        Real.log ((N : ℝ) / (p : ℝ)))
      = chebyshevTheta (x : ℝ)
          * (Real.log ((N : ℝ) / (x : ℝ)) / Real.log (x : ℝ))
        - ∑ j ∈ Finset.range x, chebyshevTheta (j : ℝ)
            * (Real.log ((N : ℝ) / ((j + 1 : ℕ) : ℝ)) / Real.log ((j + 1 : ℕ) : ℝ)
              - Real.log ((N : ℝ) / (j : ℝ)) / Real.log (j : ℝ)) := by
  set b : ℕ → ℝ := fun k => Real.log ((N : ℝ) / (k : ℝ)) / Real.log (k : ℝ) with hb
  set a : ℕ → ℝ := fun k => chebyshevTheta (k : ℝ) - chebyshevTheta ((k - 1 : ℕ) : ℝ) with ha
  have habel := abel_sum_range a b x
  have hA : ∀ j, (∑ k ∈ Finset.range (j + 1), a k) = chebyshevTheta (j : ℝ) := by
    intro j
    simpa [ha] using chebyshevTheta_telescope j
  have hleft : (∑ k ∈ Finset.range (x + 1), a k * b k)
      = (∑ p ∈ (Finset.range (x + 1)).filter (fun p : ℕ => p.Prime),
          Real.log ((N : ℝ) / (p : ℝ))) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k.Prime
    · have hsub : a k = Real.log (k : ℝ) := by
        simp only [ha]
        rw [chebyshevTheta_sub_pred k, if_pos hk]
      rw [hsub, if_pos hk]
      simp only [hb]
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk.one_lt
      have hlognz : Real.log (k : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hk1)
      field_simp
    · have hsub : a k = 0 := by
        simp only [ha]
        rw [chebyshevTheta_sub_pred k, if_neg hk]
      rw [hsub, if_neg hk, zero_mul]
  rw [← hleft, habel, hA x]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [hA j])

/-! ## V11 Step-4: pi-Abel form of the prime log-sum (r328) -/

/-- `π(0) = 0`. -/
lemma primeCount_zero : primeCount (0 : ℝ) = 0 := by
  rw [show (0:ℝ) = ((0:ℕ):ℝ) from (Nat.cast_zero).symm]
  rw [primeCount_eq_sum 0]
  simp [Nat.not_prime_zero]

/-- The `π`-Abel form (clean, no division by `log j`):
`Σ_{p≤x} log(N/p) = π(x)·log(N/x) + Σ_{j<x} π(j)·log((j+1)/j)`. -/
lemma sum_prime_logN_div_eq_pi_abel (N x : ℕ) (hN : 1 < N) :
    (∑ p ∈ (Finset.range (x + 1)).filter (fun p : ℕ => p.Prime),
        Real.log ((N : ℝ) / (p : ℝ)))
      = primeCount (x : ℝ) * Real.log ((N : ℝ) / (x : ℝ))
        + ∑ j ∈ Finset.range x,
            primeCount (j : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
  set a : ℕ → ℝ := fun k => if k.Prime then (1 : ℝ) else 0 with ha
  set b : ℕ → ℝ := fun k => Real.log ((N : ℝ) / (k : ℝ)) with hb
  have ha_sum : ∀ j, (∑ k ∈ Finset.range (j + 1), a k) = primeCount (j : ℝ) := by
    intro j
    simp [ha, primeCount_eq_sum j]
  have habel := abel_sum_range a b x
  have hleft : (∑ k ∈ Finset.range (x + 1), a k * b k)
      = (∑ p ∈ (Finset.range (x + 1)).filter (fun p : ℕ => p.Prime),
          Real.log ((N : ℝ) / (p : ℝ))) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun k _ => by
      by_cases hk : k.Prime <;> simp [ha, hb, hk])
  -- pointwise: `π(j)·(b(j+1) − b(j)) = −π(j)·log((j+1)/j)` (both sides vanish at `j = 0`)
  have hpt : ∀ j : ℕ,
      primeCount (j : ℝ) * (b (j + 1) - b j)
        = -(primeCount (j : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ))) := by
    intro j
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      rw [show ((0:ℕ):ℝ) = (0:ℝ) from by norm_num, primeCount_zero]
      ring
    · have hjposR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hjpos
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hdiff : b (j + 1) - b j = -Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)) := by
        simp only [hb]
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity)]
        ring
      rw [hdiff]
      ring
  rw [← hleft, habel]
  simp only [ha_sum]
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_neg_distrib]
  ring

/-! ## V11 Step-4: `∫ π(t)/t` on unit intervals (r329) -/

/-- `primeCount` is constant on `[j, j+1)`. -/
lemma primeCount_eq_of_floor (j : ℕ) {t : ℝ} (h1 : (j : ℝ) ≤ t) (h2 : t < (j : ℝ) + 1) :
    primeCount t = primeCount (j : ℝ) := by
  have htj : ⌊t⌋₊ = j := by
    rw [Nat.floor_eq_iff (by linarith : (0 : ℝ) ≤ t)]
    constructor
    · simpa using h1
    · simpa using h2
  have hjj : ⌊(j : ℝ)⌋₊ = j := Nat.floor_natCast j
  unfold primeCount
  rw [htj, hjj]
  have hset : (Finset.range (j + 1)).filter (fun p : ℕ => Nat.Prime p ∧ (p : ℝ) ≤ t)
      = (Finset.range (j + 1)).filter (fun p : ℕ => Nat.Prime p ∧ (p : ℝ) ≤ (j : ℝ)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp1, hpp, hple⟩
      have hplt : p ≤ j := by
        have h1' : (p : ℝ) < (j : ℝ) + 1 := lt_of_le_of_lt hple h2
        have h2' : p < j + 1 := by exact_mod_cast h1'
        omega
      exact ⟨hp1, hpp, by exact_mod_cast hplt⟩
    · rintro ⟨hp1, hpp, hple⟩
      exact ⟨hp1, hpp, le_trans hple h1⟩
  rw [hset]

/-- On `(j, j+1]` the function `t ↦ π(t)/t` agrees a.e. with `π(j)/t`. -/
lemma primeCount_div_ae_eq (j : ℕ) :
    ∀ᵐ t ∂(volume : MeasureTheory.Measure ℝ),
      t ∈ Set.Ioc (j : ℝ) ((j : ℝ) + 1) → primeCount t / t = primeCount (j : ℝ) / t := by
  have hnull : (volume : MeasureTheory.Measure ℝ) ({((j : ℝ) + 1)} : Set ℝ) = 0 := by simp
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null ?_ hnull
  intro t ht
  simp only [Set.mem_setOf_eq] at ht
  by_contra h
  apply ht
  intro hIoc
  have hlt : t < (j : ℝ) + 1 := lt_of_le_of_ne hIoc.2 (by simpa using h)
  rw [primeCount_eq_of_floor j hIoc.1.le hlt]

/-- On `(j, j+1]`, `∫ π(t)/t dt = π(j)·log((j+1)/j)` (for `j ≥ 2`). -/
lemma integral_pi_div_Ioc (j : ℕ) (hj : 2 ≤ j) :
    ∫ t in (j : ℝ)..((j : ℝ) + 1), primeCount t / t
      = primeCount (j : ℝ) * (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ)) := by
  have hcongr : ∫ t in (j : ℝ)..((j : ℝ) + 1), primeCount t / t
      = ∫ t in (j : ℝ)..((j : ℝ) + 1), primeCount (j : ℝ) / t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [primeCount_div_ae_eq j] with t ht hmem
    exact ht (by simpa [Set.uIcc_of_le (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)] using hmem)
  rw [hcongr]
  have hpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hne : (0 : ℝ) ∉ Set.uIcc (j : ℝ) ((j : ℝ) + 1) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h
    rw [Set.mem_Icc] at h
    linarith [h.1]
  rw [show (fun t : ℝ => primeCount (j : ℝ) / t) = (fun t : ℝ => primeCount (j : ℝ) * t⁻¹) from by
    funext t
    ring]
  rw [intervalIntegral.integral_const_mul, integral_inv hne, Real.log_div (by linarith) (ne_of_gt hpos)]

/-! ## V11 Step-4: `∫_2^x li(t)/t = li(x)log x - x + 2` (r330) -/

/-- **`∫_2^x li(t)/t dt = li(x)·log x − x + 2`** via the antiderivative `li(t)·log t − t`. -/
lemma integral_li_div (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, li t / t = li x * Real.log x - x + 2 := by
  have huIcc : Set.uIcc (2 : ℝ) x = Set.Icc 2 x := Set.uIcc_of_le hx
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun s : ℝ => li s * Real.log s - s) (li t / t) t := by
    intro t ht
    rw [huIcc] at ht
    have ht2 : 2 ≤ t := ht.1
    have hpos : (0 : ℝ) < t := by linarith
    have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
    have h1 : HasDerivAt li (1 / Real.log t) t := li_hasDerivAt t ht2
    have h2 : HasDerivAt Real.log (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hpos)
    have h3 : HasDerivAt (fun s : ℝ => li s * Real.log s)
        ((1 / Real.log t) * Real.log t + li t * (1 / t)) t := h1.mul h2
    have h4 : HasDerivAt (fun s : ℝ => li s * Real.log s - s)
        ((1 / Real.log t) * Real.log t + li t * (1 / t) - 1) t :=
      h3.sub (hasDerivAt_id t)
    have hlogne : Real.log t ≠ 0 := ne_of_gt hlogpos
    have heq : (1 / Real.log t) * Real.log t + li t * (1 / t) - 1 = li t / t := by
      field_simp
      ring
    rw [heq] at h4
    exact h4
  have hcont : ContinuousOn (fun t : ℝ => li t / t) (Set.uIcc (2 : ℝ) x) := by
    rw [huIcc]
    apply ContinuousOn.div
    · -- `li` is continuous on `[2, x]`
      apply ContinuousOn.mono _ (Set.Icc_subset_Ici_self)
      exact fun t ht => (li_hasDerivAt t ht).continuousAt.continuousWithinAt
    · exact continuousOn_id
    · intro t ht
      have hpos : (0 : ℝ) < t := by linarith [ht.1]
      exact ne_of_gt hpos
  have hint : IntervalIntegrable (fun t : ℝ => li t / t) volume (2 : ℝ) x :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [li_two]
  ring

/-! ## V11 Step-4: integrability of `pi(t)/t` (r331) -/

/-- `0 ≤ π(t) ≤ ⌊t⌋ + 1`. -/
lemma primeCount_bounds (t : ℝ) : 0 ≤ primeCount t ∧ primeCount t ≤ ((⌊t⌋₊ : ℝ) + 1) := by
  unfold primeCount
  constructor
  · positivity
  · have hcard : (((Finset.range (⌊t⌋₊ + 1)).filter
        (fun n => Nat.Prime n ∧ (n : ℝ) ≤ t)).card : ℝ)
        ≤ ((Finset.range (⌊t⌋₊ + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_range] at hcard
    simpa using hcard

/-- `π(t)/t` is integrable on `Ioc a b` when both endpoints are `≥ 1`. -/
lemma integrableOn_pi_div_Ioc (a b : ℝ) (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ => primeCount t / t) (Set.Ioc a b) volume := by
  apply MeasureTheory.IntegrableOn.of_bound (measure_Ioc_lt_top) ?_ 2 ?_
  · have h1 : AEStronglyMeasurable (fun t : ℝ => primeCount t)
        (volume.restrict (Set.Ioc a b)) := aeStronglyMeasurable_primeCount.restrict
    have h2 : AEStronglyMeasurable (fun t : ℝ => t⁻¹) (volume.restrict (Set.Ioc a b)) :=
      (show Measurable (fun t : ℝ => t⁻¹) from by fun_prop).aestronglyMeasurable.restrict
    have hdiv : (fun t : ℝ => primeCount t / t) = (fun t : ℝ => primeCount t * t⁻¹) := by
      funext t
      rw [div_eq_mul_inv]
    rw [hdiv]
    exact h1.mul h2
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : (1 : ℝ) < t := lt_of_le_of_lt ha ht.1
    have htpos : (0 : ℝ) < t := by linarith
    obtain ⟨hlo, hhi⟩ := primeCount_bounds t
    have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htpos, abs_of_nonneg hlo]
    rw [div_le_iff₀ htpos]
    nlinarith

/-- `IntervalIntegrable` version (both endpoints `≥ 1`). -/
lemma intervalIntegrable_pi_div (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable (fun t : ℝ => primeCount t / t) volume a b := by
  constructor
  · rcases le_or_gt a b with hab | hba
    · exact integrableOn_pi_div_Ioc a b ha
    · have hempty : Set.Ioc a b = (∅ : Set ℝ) := Set.Ioc_eq_empty (by linarith)
      rw [hempty]
      simp
  · rcases le_or_gt b a with hba | hab
    · exact integrableOn_pi_div_Ioc b a hb
    · have hempty : Set.Ioc b a = (∅ : Set ℝ) := Set.Ioc_eq_empty (by linarith)
      rw [hempty]
      simp

/-! ## V11 Step-4: pi(1) = 0 (r332) -/

/-- π(1) = 0. -/
lemma primeCount_one : primeCount (1 : ℝ) = 0 := by
  rw [show (1:ℝ) = ((1:ℕ):ℝ) from (Nat.cast_one).symm, primeCount_eq_sum 1]
  rw [show Finset.range (1+1) = ({0, 1} : Finset ℕ) from by decide]
  simp [Nat.not_prime_zero, Nat.not_prime_one]

/-! ## V11 Step-4: sum-integral identity for pi(j)log((j+1)/j) (r333) -/

/-- **`Σ_{j<x} π(j)·(log(j+1) − log j) = ∫_2^x π(t)/t dt`** (for `x ≥ 2`). -/
theorem sum_primeCount_logsub_eq_integral (x : ℕ) (hx : 2 ≤ x) :
    (∑ j ∈ Finset.range x, primeCount (j : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)))
      = ∫ t in (2 : ℝ)..(x : ℝ), primeCount t / t := by
  set f : ℕ → ℝ := fun j => primeCount (j : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) with hf
  have hsum : (∑ k ∈ Finset.range (x - 2),
        ∫ t in ((k : ℝ) + 2)..(((k + 1 : ℕ) : ℝ) + 2), primeCount t / t)
      = ∫ t in (2 : ℝ)..(x : ℝ), primeCount t / t := by
    have hint : ∀ k < x - 2, IntervalIntegrable (fun t : ℝ => primeCount t / t)
        volume ((k : ℝ) + 2) (((k + 1 : ℕ) : ℝ) + 2) := by
      intro k _
      have h1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have h2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 2 := by
        have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact intervalIntegrable_pi_div _ _ h1 h2
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) + 2) (n := x - 2)
      (f := fun t : ℝ => primeCount t / t) (μ := volume) hint
    rw [h]
    congr 1
    · norm_num
    · rw [Nat.cast_sub hx]
      norm_num
  have hterm : ∀ k ∈ Finset.range (x - 2),
      (∫ t in ((k : ℝ) + 2)..(((k + 1 : ℕ) : ℝ) + 2), primeCount t / t) = f (k + 2) := by
    intro k _
    have h := integral_pi_div_Ioc (k + 2) (by omega : 2 ≤ k + 2)
    have e1 : (((k + 2 : ℕ) : ℝ)) = (k : ℝ) + 2 := by push_cast; ring
    have e2 : (((k + 2 : ℕ) : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
    have e3 : (((k + 3 : ℕ) : ℝ)) = ((k + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [← e1, ← e2]
    rw [h]
    simp only [hf]
    rw [e3]
  have hsplit := Finset.sum_range_add f 2 (x - 2)
  rw [show 2 + (x - 2) = x from by omega] at hsplit
  have hzero : (∑ j ∈ Finset.range 2, f j) = 0 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hf]
    push_cast
    rw [primeCount_zero, primeCount_one]
    norm_num
  rw [hzero, zero_add] at hsplit
  rw [hsplit]
  simp_rw [show ∀ k : ℕ, (2 + k : ℕ) = k + 2 from fun k => by omega]
  rw [← hsum]
  exact Finset.sum_congr rfl (fun k hk => (hterm k hk).symm)


/-- **Σ_{j<x} π(j)·log((j+1)/j) = ∫_2^x π(t)/t dt** (for x ≥ 2, ratio form). -/
theorem sum_primeCount_log_eq_integral (x : ℕ) (hx : 2 ≤ x) :
    (∑ j ∈ Finset.range x, primeCount (j : ℝ) * Real.log (((j + 1 : ℕ) : ℝ) / (j : ℝ)))
      = ∫ t in (2 : ℝ)..(x : ℝ), primeCount t / t := by
  rw [← sum_primeCount_logsub_eq_integral x hx]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rcases Nat.eq_zero_or_pos j with h0 | hj
  · subst h0
    norm_num
  · rw [Real.log_div (by positivity) (by positivity)]

/-! ## V11 Step-4: rho-sum = li main term + error (r334) -/

/-- **`Σ_{p≤x} log(N/p) = li(x)·log N − x + 2 + E_total`**, where `E(t) = π(t) − li(t)` and
`E_total = E(x)·log(N/x) + ∫_2^x E(t)/t dt`. -/
theorem sum_prime_logN_div_eq_li_add_error (N x : ℕ) (hN : 1 < N) (hx : 2 ≤ x) :
    (∑ p ∈ (Finset.range (x + 1)).filter (fun p : ℕ => p.Prime),
        Real.log ((N : ℝ) / (p : ℝ)))
      = li (x : ℝ) * logN N - (x : ℝ) + 2
        + ((primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))
            + ∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  -- integrability of `li t / t` on `[2,x]`
  have hcont : ContinuousOn (fun t : ℝ => li t / t) (Set.uIcc (2 : ℝ) (x : ℝ)) := by
    rw [Set.uIcc_of_le hxR]
    apply ContinuousOn.div
    · intro t ht
      exact (li_hasDerivAt t ht.1).continuousAt.continuousWithinAt
    · exact continuousOn_id
    · intro t ht
      have hpos : (0 : ℝ) < t := by linarith [ht.1]
      exact ne_of_gt hpos
  have hli_int : IntervalIntegrable (fun t : ℝ => li t / t) volume (2 : ℝ) (x : ℝ) :=
    hcont.intervalIntegrable
  have hpi_int : IntervalIntegrable (fun t : ℝ => primeCount t / t) volume (2 : ℝ) (x : ℝ) :=
    intervalIntegrable_pi_div 2 (x : ℝ) (by norm_num) (by linarith)
  -- split the integral of the difference
  have hsplit : (∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t)
      = (∫ t in (2 : ℝ)..(x : ℝ), primeCount t / t) - ∫ t in (2 : ℝ)..(x : ℝ), li t / t := by
    rw [← intervalIntegral.integral_sub hpi_int hli_int]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hsplit, integral_li_div (x : ℝ) hxR]
  rw [sum_prime_logN_div_eq_pi_abel N x hN]
  rw [sum_primeCount_log_eq_integral x hx]
  have hlog : Real.log ((x : ℝ)) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  -- `log(N/x) + log x = log N`
  have hlogN : Real.log ((N : ℝ)) = Real.log ((N : ℝ) / (x : ℝ)) + Real.log (x : ℝ) := by
    rw [Real.log_div (by exact_mod_cast (by omega : N ≠ 0)) (ne_of_gt hxpos)]
    ring
  rw [logN, hlogN]
  ring


/-- **S(x) = (1/L)(li(x)·log N − x + 2) + E_total/L** — the ρ-sum with the li main term. -/
theorem sum_rhoSeq_eq_li_main_add_error (N x : ℕ) (hN : 1 < N) (hx : 2 ≤ x) :
    (∑ n ∈ Finset.Icc 1 x, rhoSeq N n)
      = (1 / logN N) * (li (x : ℝ) * logN N - (x : ℝ) + 2)
        + (1 / logN N) * ((primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))
            + ∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t) := by
  have h := sum_prime_logN_div_eq_li_add_error N x hN hx
  rw [sum_rhoSeq_eq_weight_sum] at *
  -- Σ weight = (1/L) Σ log(N/p)
  have hLpos : 0 < logN N := by
    unfold logN
    exact Real.log_pos (by exact_mod_cast hN)
  have hweight : ∀ n ∈ (Finset.range (x + 1)).filter (fun n : ℕ => n.Prime), weight N n
      = (1 / logN N) * Real.log ((N : ℝ) / (n : ℝ)) := by
    intro n hn
    have hp : n.Prime := (Finset.mem_filter.mp hn).2
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp.pos
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    unfold weight logN
    rw [Real.log_div hNpos.ne' hnpos.ne']
    field_simp
  rw [Finset.sum_congr rfl (fun n hn => hweight n hn), ← Finset.mul_sum]
  rw [h]
  ring

/-! ## V11 Step-4: high-block integral of exp(-c sqrt log) (r336) -/

/-- On `[√x, x]`, `t ↦ exp(−c√log t)` is bounded by its value at `√x`. -/
lemma integral_exp_neg_sqrt_log_high_block (c : ℝ) (hc : 0 < c) (x : ℝ) (hx : 4 ≤ x) :
    ∫ t in (Real.sqrt x)..x, Real.exp (-c * Real.sqrt (Real.log t))
      ≤ (x - Real.sqrt x) * Real.exp (-c * Real.sqrt (Real.log x / 2)) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hspos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hspos2 : (2 : ℝ) ≤ Real.sqrt x := by
    nlinarith [Real.sq_sqrt hxpos.le, Real.sqrt_nonneg x]
  have hsqrt_le : Real.sqrt x ≤ x := by
    nlinarith [Real.sq_sqrt hxpos.le, Real.sqrt_nonneg x, hx]
  -- pointwise bound on `[√x, x]`
  have hpoint : ∀ t ∈ Set.Icc (Real.sqrt x) x,
      Real.exp (-c * Real.sqrt (Real.log t))
        ≤ Real.exp (-c * Real.sqrt (Real.log x / 2)) := by
    intro t ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1, hspos2]
    have hlog_sqrt : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hxpos.le
    have hlogmono : Real.log (Real.sqrt x) ≤ Real.log t :=
      Real.log_le_log hspos ht.1
    rw [hlog_sqrt] at hlogmono
    have hsq : Real.sqrt (Real.log x / 2) ≤ Real.sqrt (Real.log t) :=
      Real.sqrt_le_sqrt hlogmono
    have hneg : -c * Real.sqrt (Real.log t) ≤ -c * Real.sqrt (Real.log x / 2) := by
      nlinarith
    exact Real.exp_le_exp.mpr hneg
  have hmono : ∫ t in (Real.sqrt x)..x, Real.exp (-c * Real.sqrt (Real.log t))
      ≤ ∫ _t in (Real.sqrt x)..x, Real.exp (-c * Real.sqrt (Real.log x / 2)) := by
    apply intervalIntegral.integral_mono_on hsqrt_le
    · apply ContinuousOn.intervalIntegrable
      apply Real.continuous_exp.comp_continuousOn
      apply continuousOn_const.mul
      apply Real.continuous_sqrt.comp_continuousOn
      apply Real.continuousOn_log.mono
      intro t ht
      rw [Set.uIcc_of_le hsqrt_le] at ht
      exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (by linarith [ht.1]))
    · exact intervalIntegrable_const
    · exact hpoint
  calc ∫ t in (Real.sqrt x)..x, Real.exp (-c * Real.sqrt (Real.log t))
      ≤ ∫ _t in (Real.sqrt x)..x, Real.exp (-c * Real.sqrt (Real.log x / 2)) := hmono
    _ = (x - Real.sqrt x) * Real.exp (-c * Real.sqrt (Real.log x / 2)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]

/-! ## V11 Step-4: combined integral bound for exp(-c sqrt log) (r337) -/

/-- **`∫_2^x exp(−c√log t) ≤ (√x−2) + (x−√x)·exp(−c√(log x/2))`** (for `x ≥ 4`). -/
lemma integral_exp_neg_sqrt_log_le (c : ℝ) (hc : 0 < c) (x : ℝ) (hx : 4 ≤ x) :
    ∫ t in (2 : ℝ)..x, Real.exp (-c * Real.sqrt (Real.log t))
      ≤ (Real.sqrt x - 2) + (x - Real.sqrt x) * Real.exp (-c * Real.sqrt (Real.log x / 2)) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hspos : (2 : ℝ) ≤ Real.sqrt x := by
    nlinarith [Real.sq_sqrt hxpos.le, Real.sqrt_nonneg x]
  have hsqrt_le : Real.sqrt x ≤ x := by
    nlinarith [Real.sq_sqrt hxpos.le, Real.sqrt_nonneg x, hx]
  have hcontIcc : ∀ a b : ℝ, 2 ≤ a →
      ContinuousOn (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t))) (Set.Icc a b) := by
    intro a b ha
    apply Real.continuous_exp.comp_continuousOn
    apply continuousOn_const.mul
    apply Real.continuous_sqrt.comp_continuousOn
    apply Real.continuousOn_log.mono
    intro t ht
    simp only [Set.mem_Icc] at ht
    exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (by linarith [ht.1, ha]))
  have hint1 : IntervalIntegrable (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t)))
      volume 2 (Real.sqrt x) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hspos]
    exact hcontIcc 2 (Real.sqrt x) le_rfl
  have hint2 : IntervalIntegrable (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t)))
      volume (Real.sqrt x) x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hsqrt_le]
    exact hcontIcc (Real.sqrt x) x hspos
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  apply add_le_add
  · calc ∫ t in (2 : ℝ)..(Real.sqrt x), Real.exp (-c * Real.sqrt (Real.log t))
        ≤ ∫ _t in (2 : ℝ)..(Real.sqrt x), (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on hspos hint1 intervalIntegrable_const
          intro t ht
          simp only [Set.mem_Icc] at ht
          have ht1 : (1 : ℝ) ≤ t := by linarith [ht.1]
          have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1
          have harg : -c * Real.sqrt (Real.log t) ≤ 0 := by
            have : 0 ≤ Real.sqrt (Real.log t) := Real.sqrt_nonneg _
            nlinarith
          simpa using Real.exp_le_exp.mpr harg
      _ = Real.sqrt x - 2 := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  · exact integral_exp_neg_sqrt_log_high_block c hc x hx

/-! ## V11 Step-4: quantitative integral bound, main form (r339) -/

/-- **Quantitative form**: `∫_2^x exp(−c√log t) ≤ C·x·exp(−(c/2)√log x)` for large `x`. -/
lemma integral_exp_neg_sqrt_log_le_main (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∫ t in (2 : ℝ)..x, Real.exp (-c * Real.sqrt (Real.log t))
        ≤ C * x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
  refine ⟨2, by norm_num, max 4 (Real.exp (c ^ 2)), ?_⟩
  intro x hx
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hxX : Real.exp (c ^ 2) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hbase := integral_exp_neg_sqrt_log_le c hc x hx4
  have hlogx : c ^ 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (c ^ 2)) hxX
    rwa [Real.log_exp] at h
  have hlogpos : 0 < Real.log x := by nlinarith [sq_pos_of_pos hc]
  have hc_le : c ≤ Real.sqrt (Real.log x) := by
    rw [show c = Real.sqrt (c ^ 2) from (Real.sqrt_sq hc.le).symm]
    exact Real.sqrt_le_sqrt hlogx
  -- (1) `e^{-c√(log x/2)} ≤ e^{-(c/2)√log x}`
  have hdecay : Real.exp (-c * Real.sqrt (Real.log x / 2))
      ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
    apply Real.exp_le_exp.mpr
    have hhalf : Real.sqrt (Real.log x) / 2 = Real.sqrt (Real.log x / 4) := by
      rw [show Real.log x / 4 = (Real.sqrt (Real.log x) / 2) ^ 2 from by
        rw [div_pow, Real.sq_sqrt hlogpos.le]
        ring]
      exact (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt (Real.log x) / 2)).symm
    have hle : Real.sqrt (Real.log x / 4) ≤ Real.sqrt (Real.log x / 2) := by
      apply Real.sqrt_le_sqrt
      linarith
    nlinarith [hle, hhalf, Real.sqrt_nonneg (Real.log x / 2), hc]
  -- (2) `e^{log x/2} = √x`
  have hexp_half : Real.exp (Real.log x / 2) = Real.sqrt x := by
    have hp1 : 0 ≤ Real.exp (Real.log x / 2) := (Real.exp_pos _).le
    have hp2 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hsq : (Real.exp (Real.log x / 2)) ^ 2 = (Real.sqrt x) ^ 2 := by
      rw [sq, sq, ← Real.exp_add,
        show Real.log x / 2 + Real.log x / 2 = Real.log x from by ring, Real.exp_log hxpos]
      exact (Real.mul_self_sqrt hxpos.le).symm
    nlinarith [hsq, hp1, hp2]
  -- (3) `e^{(c/2)√log x} ≤ √x`
  have hexp_ub : Real.exp ((c / 2) * Real.sqrt (Real.log x)) ≤ Real.sqrt x := by
    have h1 : Real.exp ((c / 2) * Real.sqrt (Real.log x)) ≤ Real.exp (Real.log x / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hc_le, Real.sq_sqrt hlogpos.le, Real.sqrt_nonneg (Real.log x), hc]
    rw [hexp_half] at h1
    exact h1
  have hsqrt_le : Real.sqrt x ≤ x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
    have hb : Real.exp (-(c / 2) * Real.sqrt (Real.log x))
        = (Real.exp ((c / 2) * Real.sqrt (Real.log x)))⁻¹ := by
      rw [show -(c / 2) * Real.sqrt (Real.log x) = -((c / 2) * Real.sqrt (Real.log x)) from by ring,
        Real.exp_neg]
    rw [hb]
    have h1 : 1 ≤ Real.sqrt x * (Real.exp ((c / 2) * Real.sqrt (Real.log x)))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul]
      exact hexp_ub
    calc Real.sqrt x = Real.sqrt x * 1 := by ring
      _ ≤ Real.sqrt x * (Real.sqrt x * (Real.exp ((c / 2) * Real.sqrt (Real.log x)))⁻¹) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x)
      _ = (Real.sqrt x * Real.sqrt x) * (Real.exp ((c / 2) * Real.sqrt (Real.log x)))⁻¹ := by ring
      _ = x * (Real.exp ((c / 2) * Real.sqrt (Real.log x)))⁻¹ := by
          rw [Real.mul_self_sqrt hxpos.le]
  have hcoef : (x - Real.sqrt x) ≤ x := by linarith [Real.sqrt_nonneg x]
  have step1 : ∫ t in (2 : ℝ)..x, Real.exp (-c * Real.sqrt (Real.log t))
      ≤ Real.sqrt x + (x - Real.sqrt x) * Real.exp (-c * Real.sqrt (Real.log x / 2)) := by
    linarith [hbase]
  have step2 : (x - Real.sqrt x) * Real.exp (-c * Real.sqrt (Real.log x / 2))
      ≤ x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
    apply mul_le_mul hcoef hdecay (Real.exp_pos _).le (by linarith [Real.sqrt_nonneg x])
  calc ∫ t in (2 : ℝ)..x, Real.exp (-c * Real.sqrt (Real.log t))
      ≤ Real.sqrt x + (x - Real.sqrt x) * Real.exp (-c * Real.sqrt (Real.log x / 2)) := step1
    _ ≤ x * Real.exp (-(c / 2) * Real.sqrt (Real.log x))
          + x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by linarith [step2, hsqrt_le]
    _ = 2 * x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by ring

/-! ## V11 Step-4: two comparison lemmas for E_total (r341) -/

/-- `|log(N/x)| ≤ log N` for `2 ≤ x ≤ 2N`, `N ≥ 2`. -/
lemma abs_log_div_le_logN (N x : ℕ) (hN : 1 < N) (hx : 2 ≤ x) (hx2N : (x : ℝ) ≤ 2 * (N : ℝ)) :
    |Real.log ((N : ℝ) / (x : ℝ))| ≤ logN N := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have h1 : Real.log ((N : ℝ) / (x : ℝ)) = logN N - Real.log (x : ℝ) := by
    unfold logN
    rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt hxpos)]
  rw [h1]
  have hxle : Real.log (x : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hxpos hx2N
  have h2N : Real.log (2 * (N : ℝ)) = Real.log 2 + logN N := by
    unfold logN
    rw [Real.log_mul (by norm_num) (ne_of_gt hNpos)]
  have hlog2 : Real.log 2 ≤ logN N := by
    unfold logN
    exact Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN2
  have hlogx0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
  rw [h2N] at hxle
  rw [abs_le]
  constructor <;> linarith

/-- `1 ≤ x·exp(−(c/2)√log x)·log N` for `x ≥ e^{c²}`. -/
lemma one_le_x_mul_exp_mul_logN (c : ℝ) (hc : 0 < c) (N x : ℕ) (hN : 1 < N) (hN3 : 3 ≤ N)
    (hxexp : Real.exp (c ^ 2) ≤ (x : ℝ)) (hxpos : 0 < (x : ℝ)) :
    1 ≤ (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) * logN N := by
  have hNpos : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlogx : c ^ 2 ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos (c ^ 2)) hxexp
    rwa [Real.log_exp] at h
  have hlogpos : 0 < Real.log (x : ℝ) := by nlinarith [sq_pos_of_pos hc]
  have hc_le : c ≤ Real.sqrt (Real.log (x : ℝ)) := by
    rw [show c = Real.sqrt (c ^ 2) from (Real.sqrt_sq hc.le).symm]
    exact Real.sqrt_le_sqrt hlogx
  have hexp_le : Real.exp ((c / 2) * Real.sqrt (Real.log (x : ℝ))) ≤ (x : ℝ) := by
    have h1 : Real.exp ((c / 2) * Real.sqrt (Real.log (x : ℝ)))
        ≤ Real.exp (Real.log (x : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hc_le, Real.sq_sqrt hlogpos.le, Real.sqrt_nonneg (Real.log (x : ℝ)), hc]
    rwa [Real.exp_log hxpos] at h1
  have hstep : (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))
      = (x : ℝ) / Real.exp ((c / 2) * Real.sqrt (Real.log (x : ℝ))) := by
    have harg : -(c / 2) * Real.sqrt (Real.log (x : ℝ))
        = -((c / 2) * Real.sqrt (Real.log (x : ℝ))) := by ring
    rw [harg, Real.exp_neg, div_eq_mul_inv]
    rw [div_eq_mul_inv]
  rw [hstep]
  have hge : 1 ≤ (x : ℝ) / Real.exp ((c / 2) * Real.sqrt (Real.log (x : ℝ))) := by
    rw [le_div_iff₀ (Real.exp_pos _), one_mul]
    exact hexp_le
  have hL1 : 1 ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hexp : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_three]
    exact (Real.le_log_iff_exp_le (show (0 : ℝ) < (N : ℝ) by linarith)).mpr hexp
  nlinarith [hge, hL1]

/-! ## V11 Step-4: high-block discrete sum bound (r346) -/

/-- **High-block sum bound**: `Σ_{⌈√x⌉₊ ≤ j < x} e^{−c√log j} ≤ x·e^{−c√(log x/2)}`. -/
lemma sum_exp_neg_sqrt_log_high_le (c : ℝ) (hc : 0 < c) (x : ℕ) (hx : 4 ≤ x) :
    (∑ j ∈ Finset.range x \ Finset.range ⌈Real.sqrt (x : ℝ)⌉₊,
        Real.exp (-c * Real.sqrt (Real.log (j : ℝ))))
      ≤ (x : ℝ) * Real.exp (-c * Real.sqrt (Real.log (x : ℝ) / 2)) := by
  have hx4R : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by linarith
  set s : ℕ := ⌈Real.sqrt (x : ℝ)⌉₊ with hs
  have hsR : Real.sqrt (x : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by
    have h : (2 : ℝ) ≤ Real.sqrt (x : ℝ) := by
      nlinarith [Real.sq_sqrt hxpos.le, Real.sqrt_nonneg (x : ℝ), hx4R]
    linarith
  have hterm : ∀ j ∈ Finset.range x \ Finset.range s,
      Real.exp (-c * Real.sqrt (Real.log (j : ℝ)))
        ≤ Real.exp (-c * Real.sqrt (Real.log (x : ℝ) / 2)) := by
    intro j hj
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
    obtain ⟨hjx, hjs⟩ := hj
    have hsj : s ≤ j := by omega
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by
      have h1 : (2 : ℝ) ≤ (s : ℝ) := hs2
      have h2 : (s : ℝ) ≤ (j : ℝ) := by exact_mod_cast hsj
      linarith
    have hlogj : Real.log (Real.sqrt (x : ℝ)) ≤ Real.log (j : ℝ) := by
      apply Real.log_le_log (Real.sqrt_pos.mpr hxpos)
      exact le_trans hsR (by exact_mod_cast hsj)
    rw [Real.log_sqrt hxpos.le] at hlogj
    have hsq : Real.sqrt (Real.log (x : ℝ) / 2) ≤ Real.sqrt (Real.log (j : ℝ)) :=
      Real.sqrt_le_sqrt hlogj
    have hm : c * Real.sqrt (Real.log (x : ℝ) / 2) ≤ c * Real.sqrt (Real.log (j : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq hc.le
    have hn : -(c * Real.sqrt (Real.log (j : ℝ)))
        ≤ -(c * Real.sqrt (Real.log (x : ℝ) / 2)) := neg_le_neg hm
    apply Real.exp_le_exp.mpr
    calc -c * Real.sqrt (Real.log (j : ℝ)) = -(c * Real.sqrt (Real.log (j : ℝ))) := by ring
      _ ≤ -(c * Real.sqrt (Real.log (x : ℝ) / 2)) := hn
      _ = -c * Real.sqrt (Real.log (x : ℝ) / 2) := by ring
  calc (∑ j ∈ Finset.range x \ Finset.range s, Real.exp (-c * Real.sqrt (Real.log (j : ℝ))))
      ≤ ∑ _j ∈ Finset.range x \ Finset.range s,
          Real.exp (-c * Real.sqrt (Real.log (x : ℝ) / 2)) := Finset.sum_le_sum hterm
    _ = ((Finset.range x \ Finset.range s).card : ℝ)
          * Real.exp (-c * Real.sqrt (Real.log (x : ℝ) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (x : ℝ) * Real.exp (-c * Real.sqrt (Real.log (x : ℝ) / 2)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have hc' : (Finset.range x \ Finset.range s).card ≤ x := by
          have h := Finset.card_le_card (Finset.sdiff_subset (s := Finset.range x) (t := Finset.range s))
          simpa using h
        exact_mod_cast hc'

/-! ## V11 Step-4: low-block and full discrete sum bound (r347) -/

lemma sum_exp_neg_sqrt_log_low_le (c : ℝ) (hc : 0 < c) (x : ℕ) (hx : 4 ≤ x) :
    (∑ j ∈ Finset.range ⌈Real.sqrt (x : ℝ)⌉₊, Real.exp (-c * Real.sqrt (Real.log (j : ℝ))))
       ≤ 2 * Real.sqrt (x : ℝ) := by
  have hx4R : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hs2 : (2 : ℝ) ≤ Real.sqrt (x : ℝ) := by
    nlinarith [Real.sq_sqrt hxpos.le, Real.sqrt_nonneg (x : ℝ)]
  have hterm : ∀ j ∈ Finset.range ⌈Real.sqrt (x : ℝ)⌉₊,
      Real.exp (-c * Real.sqrt (Real.log (j : ℝ))) ≤ 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    apply Real.exp_le_one_iff.mpr
    have hlog : 0 ≤ Real.log (j : ℝ) := by
      rcases Nat.eq_zero_or_pos j with h0 | hj0
      · subst h0
        norm_num
      · exact Real.log_nonneg (by exact_mod_cast hj0)
    have : 0 ≤ Real.sqrt (Real.log (j : ℝ)) := Real.sqrt_nonneg _
    nlinarith
  have hceil : (⌈Real.sqrt (x : ℝ)⌉₊ : ℝ) ≤ Real.sqrt (x : ℝ) + 1 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.sqrt (x : ℝ) from Real.sqrt_nonneg _)
    linarith
  calc (∑ j ∈ Finset.range ⌈Real.sqrt (x : ℝ)⌉₊, Real.exp (-c * Real.sqrt (Real.log (j : ℝ))))
       ≤ ∑ j ∈ Finset.range ⌈Real.sqrt (x : ℝ)⌉₊, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (⌈Real.sqrt (x : ℝ)⌉₊ : ℝ) := by simp
    _ ≤ 2 * Real.sqrt (x : ℝ) := by linarith

lemma one_le_sqrt_mul_exp (c : ℝ) (hc : 0 < c) (x : ℝ) (hx4 : 4 ≤ x)
    (hxexp : Real.exp (c ^ 2) ≤ x) :
    1 ≤ Real.sqrt x * Real.exp (-(c / 2) * Real.sqrt (Real.log x)) := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogx : c ^ 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (c ^ 2)) hxexp
    rwa [Real.log_exp] at h
  have hlogpos : 0 < Real.log x := by nlinarith [sq_pos_of_pos hc]
  have hc_le : c ≤ Real.sqrt (Real.log x) := by
    rw [show c = Real.sqrt (c ^ 2) from (Real.sqrt_sq hc.le).symm]
    exact Real.sqrt_le_sqrt hlogx
  have hexp_half : Real.exp (Real.log x / 2) = Real.sqrt x := by
    have hp1 : 0 ≤ Real.exp (Real.log x / 2) := (Real.exp_pos _).le
    have hp2 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hsq : (Real.exp (Real.log x / 2)) ^ 2 = (Real.sqrt x) ^ 2 := by
      rw [sq, sq, ← Real.exp_add,
        show Real.log x / 2 + Real.log x / 2 = Real.log x from by ring, Real.exp_log hxpos]
      exact (Real.mul_self_sqrt hxpos.le).symm
    nlinarith [hsq, hp1, hp2]
  have hexp_ub : Real.exp ((c / 2) * Real.sqrt (Real.log x)) ≤ Real.sqrt x := by
    have h1 : Real.exp ((c / 2) * Real.sqrt (Real.log x)) ≤ Real.exp (Real.log x / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hc_le, Real.sq_sqrt hlogpos.le, Real.sqrt_nonneg (Real.log x), hc]
    rwa [hexp_half] at h1
  have hstep : Real.sqrt x * Real.exp (-(c / 2) * Real.sqrt (Real.log x))
      = Real.sqrt x / Real.exp ((c / 2) * Real.sqrt (Real.log x)) := by
    have harg : -(c / 2) * Real.sqrt (Real.log x) = -((c / 2) * Real.sqrt (Real.log x)) := by ring
    rw [harg, Real.exp_neg, div_eq_mul_inv]
    rw [div_eq_mul_inv]
  rw [hstep]
  rw [le_div_iff₀ (Real.exp_pos _), one_mul]
  exact hexp_ub

lemma sum_exp_neg_sqrt_log_le_main (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℕ, X ≤ x →
      (∑ j ∈ Finset.range x, Real.exp (-c * Real.sqrt (Real.log (j : ℝ))))
        ≤ C * x * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) := by
  refine ⟨4, by norm_num, max 4 (Real.exp (c ^ 2)), ?_⟩
  intro x hx
  have hx4 : 4 ≤ x := by
    have h1 : (4 : ℝ) ≤ max 4 (Real.exp (c ^ 2)) := le_max_left _ _
    have h2 := le_trans h1 hx
    exact_mod_cast h2
  have hxexp : Real.exp (c ^ 2) ≤ (x : ℝ) := by
    have h1 : Real.exp (c ^ 2) ≤ max 4 (Real.exp (c ^ 2)) := le_max_right _ _
    exact le_trans h1 hx
  have hx4R : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx4
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hsx : ⌈Real.sqrt (x : ℝ)⌉₊ ≤ x := by
    have h1 : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
      nlinarith [Real.sq_sqrt hxpos.le, Real.sqrt_nonneg (x : ℝ)]
    have h2 : ⌈Real.sqrt (x : ℝ)⌉₊ ≤ ⌈(x : ℝ)⌉₊ := Nat.ceil_mono h1
    rw [Nat.ceil_natCast] at h2
    exact h2
  have hsub : Finset.range ⌈Real.sqrt (x : ℝ)⌉₊ ⊆ Finset.range x := Finset.range_mono hsx
  have hhigh := sum_exp_neg_sqrt_log_high_le c hc x hx4
  have hlow := sum_exp_neg_sqrt_log_low_le c hc x hx4
  have hone := one_le_sqrt_mul_exp c hc (x : ℝ) hx4R hxexp
  have hxE : 0 ≤ (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) := by positivity
  have h2sqrt : 2 * Real.sqrt (x : ℝ)
      ≤ 2 * ((x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))) := by
    have h1 : 2 * Real.sqrt (x : ℝ)
        ≤ 2 * Real.sqrt (x : ℝ)
          * (Real.sqrt (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))) := by
      nlinarith [hone, Real.sqrt_nonneg (x : ℝ)]
    have hq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hxpos.le
    nlinarith [h1, hq]
  have hsplit : (∑ j ∈ Finset.range x, Real.exp (-c * Real.sqrt (Real.log (j : ℝ))))
      = (∑ j ∈ Finset.range x \ Finset.range ⌈Real.sqrt (x : ℝ)⌉₊,
          Real.exp (-c * Real.sqrt (Real.log (j : ℝ))))
        + (∑ j ∈ Finset.range ⌈Real.sqrt (x : ℝ)⌉₊,
          Real.exp (-c * Real.sqrt (Real.log (j : ℝ)))) := by
    exact (Finset.sum_sdiff hsub).symm
  have hmain : (x : ℝ) * Real.exp (-c * Real.sqrt (Real.log (x : ℝ) / 2))
      ≤ (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ hxpos.le
    apply Real.exp_le_exp.mpr
    have hlogpos : 0 < Real.log (x : ℝ) := by
      have h2 : c ^ 2 ≤ Real.log (x : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos (c ^ 2)) hxexp
        rwa [Real.log_exp] at h
      nlinarith [sq_pos_of_pos hc]
    have hhalf : Real.sqrt (Real.log (x : ℝ) / 4) = Real.sqrt (Real.log (x : ℝ)) / 2 := by
      rw [show Real.log (x : ℝ) / 4 = (Real.sqrt (Real.log (x : ℝ)) / 2) ^ 2 from by
        rw [div_pow, Real.sq_sqrt hlogpos.le]
        ring]
      exact Real.sqrt_sq (by positivity)
    have hle : Real.sqrt (Real.log (x : ℝ) / 4) ≤ Real.sqrt (Real.log (x : ℝ) / 2) := by
      apply Real.sqrt_le_sqrt
      linarith
    nlinarith [hle, hhalf, Real.sqrt_nonneg (Real.log (x : ℝ) / 2), hc]
  rw [hsplit]
  calc (∑ j ∈ Finset.range x \ Finset.range ⌈Real.sqrt (x : ℝ)⌉₊,
          Real.exp (-c * Real.sqrt (Real.log (j : ℝ))))
        + (∑ j ∈ Finset.range ⌈Real.sqrt (x : ℝ)⌉₊,
          Real.exp (-c * Real.sqrt (Real.log (j : ℝ))))
      ≤ (x : ℝ) * Real.exp (-c * Real.sqrt (Real.log (x : ℝ) / 2)) + 2 * Real.sqrt (x : ℝ) := by
        linarith
    _ ≤ (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))
          + 2 * ((x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))) := by
        linarith
    _ = 3 * ((x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))) := by ring
    _ ≤ 4 * (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) := by
        nlinarith [hxE]


/-! ## V11 Step-4: tools for the discrete error `E_d` (r348) -/

/-- `j·log((j+1)/j) ≤ 1` for `j ≥ 1` (the `∑ log((j+1)/j)` Abel weight). -/
lemma nat_mul_log_succ_div_le (j : ℕ) (hj : 1 ≤ j) :
    (j : ℝ) * Real.log (((j : ℝ) + 1) / (j : ℝ)) ≤ 1 := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hlog : Real.log (((j : ℝ) + 1) / (j : ℝ))
      = Real.log (1 + 1 / (j : ℝ)) := by
    congr 1
    field_simp
  rw [hlog]
  have hu : (0 : ℝ) < 1 + 1 / (j : ℝ) := by positivity
  have h1 : Real.log (1 + 1 / (j : ℝ)) ≤ 1 / (j : ℝ) := by
    have h := Real.log_le_sub_one_of_pos hu
    linarith
  have := mul_le_mul_of_nonneg_left h1 hjpos.le
  rwa [mul_one_div, div_self (ne_of_gt hjpos)] at this

/-- `0 ≤ li M` for `M ≥ 2`. -/
lemma li_nonneg_of_two_le (M : ℝ) (hM : 2 ≤ M) : 0 ≤ li M := by
  have h := li_mono (le_refl (2 : ℝ)) hM
  rwa [li_two] at h

/-- `1/log t ≤ t` on `t ≥ 2`. -/
lemma inv_log_le_self {t : ℝ} (ht : 2 ≤ t) : 1 / Real.log t ≤ t := by
  have htpos : (0 : ℝ) < t := by linarith
  have hlog2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have hlog2' : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log t)]
  have h1 : 1 ≤ t * Real.log 2 := by nlinarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left hlog2 htpos.le]

/-- `li M ≤ M²/2` for `M ≥ 2`. -/
lemma li_le_sq_div_two (M : ℝ) (hM : 2 ≤ M) : li M ≤ M ^ 2 / 2 := by
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc (2 : ℝ) M) := by
    apply ContinuousOn.div continuousOn_const
    · apply Real.continuousOn_log.mono
      intro t ht
      rw [Set.uIcc_of_le hM] at ht
      exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (by linarith [ht.1]))
    · intro t ht
      rw [Set.uIcc_of_le hM] at ht
      exact ne_of_gt (Real.log_pos (by linarith [ht.1]))
  have hmono : ∫ t in (2 : ℝ)..M, 1 / Real.log t ≤ ∫ t in (2 : ℝ)..M, t := by
    apply intervalIntegral.integral_mono_on hM hcont.intervalIntegrable (continuous_id.intervalIntegrable 2 M)
    intro t ht
    exact inv_log_le_self ht.1
  have hval : ∫ t in (2 : ℝ)..M, t = M ^ 2 / 2 - 2 := by
    rw [integral_id]
    ring
  unfold li
  rw [hval] at hmono
  linarith


/-! ## V11 Step-4: quantitative bound for E_total (r349) -/

/-- `(π(t) − li(t))/t` is interval-integrable on `[a,b]` for natural `a, b ≥ 2`. -/
lemma intervalIntegrable_pi_sub_li_div (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => (primeCount t - li t) / t) volume (a : ℝ) (b : ℝ) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hpi : IntervalIntegrable (fun t : ℝ => primeCount t / t) volume (a : ℝ) (b : ℝ) :=
    intervalIntegrable_pi_div (a : ℝ) (b : ℝ) (by linarith) (by linarith)
  have hli : IntervalIntegrable (fun t : ℝ => li t / t) volume (a : ℝ) (b : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rcases le_or_gt (a : ℝ) (b : ℝ) with hab | hba
    · rw [Set.uIcc_of_le hab]
      apply ContinuousOn.div
      · intro t ht
        exact (li_hasDerivAt t (by linarith [ht.1])).continuousAt.continuousWithinAt
      · exact continuousOn_id
      · intro t ht
        exact ne_of_gt (by linarith [ht.1])
    · rw [Set.uIcc_of_ge hba.le]
      apply ContinuousOn.div
      · intro t ht
        exact (li_hasDerivAt t (by linarith [ht.1])).continuousAt.continuousWithinAt
      · exact continuousOn_id
      · intro t ht
        exact ne_of_gt (by linarith [ht.1])
  have hfun : (fun t : ℝ => primeCount t / t - li t / t)
      = (fun t : ℝ => (primeCount t - li t) / t) := by
    funext t
    rw [sub_div]
  have h := hpi.sub hli
  rw [hfun] at h
  exact h

set_option maxHeartbeats 2000000 in
/-- **Quantitative bound for the discrete error `E_total`** (paper Lemma 18.7a, error half):
`|E(x)·log(N/x) + ∫₂ˣ (π−li)/t| ≤ C'·(1+L)·x·e^{−(c/2)√log x}` for `x` large. -/
lemma abs_EdTotal_le_of_ge (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (x₀ : ℝ)
    (h : ∀ t : ℝ, x₀ ≤ t →
      |primeCount t - li t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t))) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ X : ℝ, 0 < X ∧ ∀ (N x : ℕ), 1 < N → X ≤ (x : ℝ) →
      (x : ℝ) ≤ 2 * (N : ℝ) →
      |(primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))
        + ∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t|
      ≤ C' * (1 + logN N) * (x : ℝ)
          * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) := by
  obtain ⟨C₂, hC₂pos, X₂, hX₂⟩ := integral_exp_neg_sqrt_log_le_main c hc
  set X : ℝ := max (max (max 4 (Real.exp (c ^ 2))) x₀) X₂ with hXdef
  have hX4 : (4 : ℝ) ≤ X :=
    le_trans (le_max_left 4 _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hXe : Real.exp (c ^ 2) ≤ X :=
    le_trans (le_max_right 4 _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hXx0 : x₀ ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hXX2 : X₂ ≤ X := le_max_right _ _
  have hXpos : (0 : ℝ) < X := by linarith
  set Xp : ℝ := X + 1 with hXp
  have hXppos : (0 : ℝ) < Xp := by rw [hXp]; linarith
  set K : ℝ := 1 + Xp + Xp ^ 2 / 2 with hK
  have hKpos : (0 : ℝ) < K := by rw [hK]; positivity
  refine ⟨C + C₂ * C + Xp * K / 2 + 1, by positivity, X, hXpos, ?_⟩
  intro N x hN hxX hx2N
  have hx4 : (4 : ℝ) ≤ (x : ℝ) := le_trans hX4 hxX
  have hx2 : (2 : ℝ) ≤ (x : ℝ) := by linarith
  have hx2nat : 2 ≤ x := by exact_mod_cast hx2
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hx0 : x₀ ≤ (x : ℝ) := le_trans hXx0 hxX
  have hxexp : Real.exp (c ^ 2) ≤ (x : ℝ) := le_trans hXe hxX
  have hxx2 : X₂ ≤ (x : ℝ) := le_trans hXX2 hxX
  have hLpos : 0 < logN N := logN_pos N (by omega)
  set L : ℝ := logN N with hL
  set E : ℝ := Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hone : 1 ≤ (x : ℝ) * E := by
    have hs := one_le_sqrt_mul_exp c hc (x : ℝ) hx4 hxexp
    have hq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hxpos.le
    rw [hE]
    have h1 : Real.sqrt (x : ℝ)
        ≤ (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) := by
      calc Real.sqrt (x : ℝ) = Real.sqrt (x : ℝ) * 1 := by ring
        _ ≤ Real.sqrt (x : ℝ) * (Real.sqrt (x : ℝ)
              * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))) :=
            mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = (Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ))
              * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) := by ring
        _ = (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) := by rw [hq]
    have hsq2 : (2 : ℝ) ≤ Real.sqrt (x : ℝ) := by
      nlinarith [Real.sq_sqrt hxpos.le, Real.sqrt_nonneg (x : ℝ)]
    linarith
  -- ## Part 1: the logarithmic term
  have hA : |(primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))|
      ≤ C * (1 + L) * (x : ℝ) * E := by
    have hpt := h (x : ℝ) hx0
    have hlogabs : |Real.log ((N : ℝ) / (x : ℝ))| ≤ L := abs_log_div_le_logN N x hN hx2nat hx2N
    have hdec : Real.exp (-c * Real.sqrt (Real.log (x : ℝ))) ≤ E := by
      rw [hE]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_nonneg (Real.log (x : ℝ)), hc]
    rw [abs_mul]
    calc |primeCount (x : ℝ) - li (x : ℝ)| * |Real.log ((N : ℝ) / (x : ℝ))|
        ≤ (C * (x : ℝ) * Real.exp (-c * Real.sqrt (Real.log (x : ℝ)))) * L := by
          apply mul_le_mul hpt hlogabs (abs_nonneg _)
          positivity
      _ ≤ (C * (x : ℝ) * E) * L := by
          apply mul_le_mul_of_nonneg_right _ hLpos.le
          exact mul_le_mul_of_nonneg_left hdec (by positivity)
      _ ≤ C * (x : ℝ) * E * (1 + L) := by
          apply mul_le_mul_of_nonneg_left (show L ≤ 1 + L by linarith) (by positivity)
      _ = C * (1 + L) * (x : ℝ) * E := by ring
  -- ## Part 2: the integral, split at `s = ⌈X⌉₊`
  set s : ℕ := ⌈X⌉₊ with hsdef
  have hsR : X ≤ (s : ℝ) := Nat.le_ceil X
  have hsR' : (s : ℝ) ≤ X + 1 := by
    have h := Nat.ceil_lt_add_one (le_of_lt hXpos)
    rw [hsdef]
    linarith
  have hs2 : 2 ≤ s := by
    have : (2 : ℝ) ≤ (s : ℝ) := by linarith
    exact_mod_cast this
  have hsx : s ≤ x := by
    have h1 : ⌈X⌉₊ ≤ ⌈(x : ℝ)⌉₊ := Nat.ceil_mono hxX
    rw [Nat.ceil_natCast] at h1
    rw [hsdef]
    exact h1
  have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hsxR : (s : ℝ) ≤ (x : ℝ) := by exact_mod_cast hsx
  -- continuity of `exp(−c√log)` on any `[a,b]` with `2 ≤ a ≤ b`
  have hexpcontIci : ContinuousOn (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t)))
      (Set.Ici 2) := by
    apply Real.continuous_exp.comp_continuousOn
    apply continuousOn_const.mul
    apply Real.continuous_sqrt.comp_continuousOn
    apply Real.continuousOn_log.mono
    intro t ht
    rw [Set.mem_Ici] at ht
    exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (by linarith))
  have hexpcont : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      ContinuousOn (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t))) (Set.uIcc a b) := by
    intro a b ha hab
    rw [Set.uIcc_of_le hab]
    exact hexpcontIci.mono (fun t ht => le_trans ha ht.1)
  -- crude bound on `[2, s]`
  have hpointK : ∀ t : ℝ, t ∈ Set.Icc (2 : ℝ) (s : ℝ)
      → |(primeCount t - li t) / t| ≤ K / 2 := by
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := ht.1
    have htpos : (0 : ℝ) < t := by linarith
    have htXp : t ≤ Xp := by
      rw [hXp]
      linarith [ht.2, hsR']
    have hpi_b := primeCount_bounds t
    have hli_nonneg := li_nonneg_of_two_le t ht2
    have hli_le : li t ≤ Xp ^ 2 / 2 := by
      have h1 : li t ≤ t ^ 2 / 2 := li_le_sq_div_two t ht2
      have h2 : t ^ 2 ≤ Xp ^ 2 := by nlinarith
      linarith
    have hpi_le : primeCount t ≤ t + 1 := by
      have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
      have h2 : primeCount t ≤ (⌊t⌋₊ : ℝ) + 1 := by
        have h3 := hpi_b.2
        push_cast at h3
        exact h3
      linarith
    have habs : |primeCount t - li t| ≤ K := by
      have h1 : |primeCount t - li t| ≤ primeCount t + li t := by
        calc |primeCount t - li t| = |primeCount t + (-li t)| := by ring_nf
          _ ≤ |primeCount t| + |(-li t)| := abs_add_le _ _
          _ = primeCount t + li t := by
              rw [abs_neg, abs_of_nonneg hpi_b.1, abs_of_nonneg hli_nonneg]
      have h2 : primeCount t + li t ≤ (t + 1) + Xp ^ 2 / 2 := by linarith
      have h3 : t + 1 + Xp ^ 2 / 2 ≤ K := by
        rw [hK]
        linarith
      linarith
    rw [abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
    have h1 : |primeCount t - li t| ≤ K / 2 * t := by
      have h2 : K ≤ K / 2 * t := by nlinarith
      linarith
    linarith
  have hcrude : |∫ t in (2 : ℝ)..(s : ℝ), (primeCount t - li t) / t| ≤ Xp * K / 2 := by
    have hI := intervalIntegrable_pi_sub_li_div 2 s (le_refl 2) hs2
    calc |∫ t in (2 : ℝ)..(s : ℝ), (primeCount t - li t) / t|
        ≤ ∫ t in (2 : ℝ)..(s : ℝ), |(primeCount t - li t) / t| :=
          intervalIntegral.abs_integral_le_integral_abs hs2R
      _ ≤ ∫ t in (2 : ℝ)..(s : ℝ), K / 2 := by
          apply intervalIntegral.integral_mono_on hs2R hI.abs intervalIntegrable_const
          exact hpointK
      _ = ((s : ℝ) - 2) * (K / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ Xp * K / 2 := by
          have h1 : (s : ℝ) - 2 ≤ Xp := by rw [hXp]; linarith [hsR']
          nlinarith [hKpos]
  -- fine bound on `[s, x]`
  have hpointF : ∀ t : ℝ, t ∈ Set.Icc (s : ℝ) (x : ℝ)
      → |(primeCount t - li t) / t|
        ≤ C * Real.exp (-c * Real.sqrt (Real.log t)) := by
    intro t ht
    have ht0 : x₀ ≤ t := le_trans hXx0 (le_trans hsR ht.1)
    have htpos : (0 : ℝ) < t := by linarith [ht.1, hs2R]
    have hb := h t ht0
    rw [abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
    calc |primeCount t - li t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t)) := hb
      _ = C * Real.exp (-c * Real.sqrt (Real.log t)) * t := by ring
  have hIfine : IntervalIntegrable (fun t : ℝ => C * Real.exp (-c * Real.sqrt (Real.log t)))
      volume (s : ℝ) (x : ℝ) := ((hexpcont hs2R hsxR).const_mul C).intervalIntegrable
  have hIcrude : IntervalIntegrable (fun t : ℝ => C * Real.exp (-c * Real.sqrt (Real.log t)))
      volume (2 : ℝ) (s : ℝ) :=
    ((hexpcont (by norm_num : (2 : ℝ) ≤ 2) hs2R).const_mul C).intervalIntegrable
  have hfine : |∫ t in (s : ℝ)..(x : ℝ), (primeCount t - li t) / t|
      ≤ C₂ * C * (x : ℝ) * E := by
    have hI := intervalIntegrable_pi_sub_li_div s x hs2 hx2nat
    have hstep1 : |∫ t in (s : ℝ)..(x : ℝ), (primeCount t - li t) / t|
        ≤ ∫ t in (s : ℝ)..(x : ℝ), C * Real.exp (-c * Real.sqrt (Real.log t)) := by
      calc |∫ t in (s : ℝ)..(x : ℝ), (primeCount t - li t) / t|
          ≤ ∫ t in (s : ℝ)..(x : ℝ), |(primeCount t - li t) / t| :=
            intervalIntegral.abs_integral_le_integral_abs hsxR
        _ ≤ ∫ t in (s : ℝ)..(x : ℝ), C * Real.exp (-c * Real.sqrt (Real.log t)) := by
            apply intervalIntegral.integral_mono_on hsxR hI.abs hIfine
            exact hpointF
    have hstep2 : ∫ t in (s : ℝ)..(x : ℝ), C * Real.exp (-c * Real.sqrt (Real.log t))
        ≤ ∫ t in (2 : ℝ)..(x : ℝ), C * Real.exp (-c * Real.sqrt (Real.log t)) := by
      have hsum := intervalIntegral.integral_add_adjacent_intervals hIcrude hIfine
      have hnonneg : 0 ≤ ∫ t in (2 : ℝ)..(s : ℝ),
          C * Real.exp (-c * Real.sqrt (Real.log t)) := by
        apply intervalIntegral.integral_nonneg hs2R
        intro t _
        positivity
      linarith [hsum]
    have hstep3 : ∫ t in (2 : ℝ)..(x : ℝ), C * Real.exp (-c * Real.sqrt (Real.log t))
        = C * ∫ t in (2 : ℝ)..(x : ℝ), Real.exp (-c * Real.sqrt (Real.log t)) :=
      intervalIntegral.integral_const_mul C _
    have hstep4 : ∫ t in (2 : ℝ)..(x : ℝ), Real.exp (-c * Real.sqrt (Real.log t))
        ≤ C₂ * (x : ℝ) * E := by
      have h4 := hX₂ (x : ℝ) hxx2
      rw [hE]
      exact h4
    calc |∫ t in (s : ℝ)..(x : ℝ), (primeCount t - li t) / t|
        ≤ ∫ t in (s : ℝ)..(x : ℝ), C * Real.exp (-c * Real.sqrt (Real.log t)) := hstep1
      _ ≤ ∫ t in (2 : ℝ)..(x : ℝ), C * Real.exp (-c * Real.sqrt (Real.log t)) := hstep2
      _ = C * ∫ t in (2 : ℝ)..(x : ℝ), Real.exp (-c * Real.sqrt (Real.log t)) := hstep3
      _ ≤ C * (C₂ * (x : ℝ) * E) := mul_le_mul_of_nonneg_left hstep4 hC.le
      _ = C₂ * C * (x : ℝ) * E := by ring
  -- ## Assembly
  have hsplitint : ∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t
      = (∫ t in (2 : ℝ)..(s : ℝ), (primeCount t - li t) / t)
        + (∫ t in (s : ℝ)..(x : ℝ), (primeCount t - li t) / t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_pi_sub_li_div 2 s (le_refl 2) hs2)
      (intervalIntegrable_pi_sub_li_div s x hs2 hx2nat)).symm
  rw [hsplitint]
  have hAB : |(primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))
        + ((∫ t in (2 : ℝ)..(s : ℝ), (primeCount t - li t) / t)
          + ∫ t in (s : ℝ)..(x : ℝ), (primeCount t - li t) / t)|
      ≤ C * (1 + L) * (x : ℝ) * E + Xp * K / 2 + C₂ * C * (x : ℝ) * E := by
    have h1 : |(primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))
          + ((∫ t in (2 : ℝ)..(s : ℝ), (primeCount t - li t) / t)
            + ∫ t in (s : ℝ)..(x : ℝ), (primeCount t - li t) / t)|
        ≤ |(primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))|
          + |(∫ t in (2 : ℝ)..(s : ℝ), (primeCount t - li t) / t)
            + ∫ t in (s : ℝ)..(x : ℝ), (primeCount t - li t) / t| := abs_add_le _ _
    have h2 : |(∫ t in (2 : ℝ)..(s : ℝ), (primeCount t - li t) / t)
          + ∫ t in (s : ℝ)..(x : ℝ), (primeCount t - li t) / t|
        ≤ |∫ t in (2 : ℝ)..(s : ℝ), (primeCount t - li t) / t|
          + |∫ t in (s : ℝ)..(x : ℝ), (primeCount t - li t) / t| := abs_add_le _ _
    linarith [hA, hcrude, hfine, h1, h2]
  have hfac1 : (1 : ℝ) ≤ 1 + L := by linarith
  have hfac2 : (1 : ℝ) ≤ (1 + L) * ((x : ℝ) * E) := by nlinarith [hfac1, hone]
  have hmid : Xp * K / 2 ≤ (Xp * K / 2) * (1 + L) * (x : ℝ) * E := by
    have h0 : 0 ≤ Xp * K / 2 := by positivity
    calc Xp * K / 2 = (Xp * K / 2) * 1 := by ring
      _ ≤ (Xp * K / 2) * ((1 + L) * ((x : ℝ) * E)) := mul_le_mul_of_nonneg_left hfac2 h0
      _ = (Xp * K / 2) * (1 + L) * (x : ℝ) * E := by ring
  have hlast : C₂ * C * (x : ℝ) * E ≤ C₂ * C * (1 + L) * (x : ℝ) * E := by
    have h0 : 0 ≤ C₂ * C * (x : ℝ) * E := by positivity
    calc C₂ * C * (x : ℝ) * E = (C₂ * C * (x : ℝ) * E) * 1 := by ring
      _ ≤ (C₂ * C * (x : ℝ) * E) * (1 + L) := mul_le_mul_of_nonneg_left hfac1 h0
      _ = C₂ * C * (1 + L) * (x : ℝ) * E := by ring
  calc |(primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))
        + ((∫ t in (2 : ℝ)..(s : ℝ), (primeCount t - li t) / t)
          + ∫ t in (s : ℝ)..(x : ℝ), (primeCount t - li t) / t)|
      ≤ C * (1 + L) * (x : ℝ) * E + Xp * K / 2 + C₂ * C * (x : ℝ) * E := hAB
    _ ≤ C * (1 + L) * (x : ℝ) * E + (Xp * K / 2) * (1 + L) * (x : ℝ) * E
          + C₂ * C * (1 + L) * (x : ℝ) * E := by linarith [hmid, hlast]
    _ = (C + Xp * K / 2 + C₂ * C) * (1 + L) * (x : ℝ) * E := by ring
    _ ≤ (C + C₂ * C + Xp * K / 2 + 1) * (1 + L) * (x : ℝ) * E := by
        have hcoef : C + Xp * K / 2 + C₂ * C ≤ C + C₂ * C + Xp * K / 2 + 1 := by linarith
        have hc : (0 : ℝ) ≤ (1 + L) * (x : ℝ) * E := by
          apply mul_nonneg (mul_nonneg (by linarith) hxpos.le) hEpos.le
        calc (C + Xp * K / 2 + C₂ * C) * (1 + L) * (x : ℝ) * E
            = (C + Xp * K / 2 + C₂ * C) * ((1 + L) * (x : ℝ) * E) := by ring
          _ ≤ (C + C₂ * C + Xp * K / 2 + 1) * ((1 + L) * (x : ℝ) * E) :=
              mul_le_mul_of_nonneg_right hcoef hc
          _ = (C + C₂ * C + Xp * K / 2 + 1) * (1 + L) * (x : ℝ) * E := by ring


/-! ## V11 Step-4: auxiliary bounds for the N-normalised `E_total` (r350) -/

/-- `√(a+b) ≤ √a + √b` for `a, b ≥ 0`. -/
lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h : (0 : ℝ) ≤ Real.sqrt a + Real.sqrt b := by positivity
  rw [Real.sqrt_le_left h]
  have h1 : (Real.sqrt a + Real.sqrt b) ^ 2
      = a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    ring
  have h2 : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
  linarith

/-- `1 ≤ N·e^{−(c/2)√(log N)}` for `log N ≥ c²/4`. -/
lemma one_le_mul_exp_neg_half_sqrt_log {c : ℝ} (hc : 0 < c) {N : ℝ} (hN : 0 < N)
    (hlog : c ^ 2 / 4 ≤ Real.log N) : 1 ≤ N * Real.exp (-(c / 2) * Real.sqrt (Real.log N)) := by
  have hlogpos : 0 < Real.log N := by nlinarith [sq_pos_of_pos hc]
  have hc2 : c / 2 ≤ Real.sqrt (Real.log N) := by
    rw [show c / 2 = Real.sqrt ((c / 2) ^ 2) from
      (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ c / 2)).symm]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hsq : Real.sqrt (Real.log N) * Real.sqrt (Real.log N) = Real.log N :=
    Real.mul_self_sqrt hlogpos.le
  have hsqle : (c / 2) * Real.sqrt (Real.log N) ≤ Real.log N := by
    nlinarith [hc2, Real.sqrt_nonneg (Real.log N), hsq]
  have hexp_le : Real.exp ((c / 2) * Real.sqrt (Real.log N)) ≤ N := by
    calc Real.exp ((c / 2) * Real.sqrt (Real.log N)) ≤ Real.exp (Real.log N) :=
          Real.exp_le_exp.mpr hsqle
      _ = N := Real.exp_log hN
  have harg : -(c / 2) * Real.sqrt (Real.log N) = -((c / 2) * Real.sqrt (Real.log N)) := by ring
  have hstep : N * Real.exp (-((c / 2) * Real.sqrt (Real.log N)))
      = N / Real.exp ((c / 2) * Real.sqrt (Real.log N)) := by
    rw [Real.exp_neg]
    exact (div_eq_mul_inv N _).symm
  rw [harg, hstep]
  rw [le_div_iff₀ (Real.exp_pos _), one_mul]
  exact hexp_le

/-- The constant bound `|π t − li t| ≤ 1 + Xp + Xp²/2` on `2 ≤ t ≤ Xp`. -/
lemma abs_pi_sub_li_le_const {Xp t : ℝ} (hXp : (1 : ℝ) ≤ Xp) (ht2 : 2 ≤ t) (htX : t ≤ Xp) :
    |primeCount t - li t| ≤ 1 + Xp + Xp ^ 2 / 2 := by
  have hpi_b := primeCount_bounds t
  have hli_nonneg := li_nonneg_of_two_le t ht2
  have hpi_le : primeCount t ≤ t + 1 := by
    have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    have h2 : primeCount t ≤ (⌊t⌋₊ : ℝ) + 1 := hpi_b.2
    linarith
  have hli_le : li t ≤ Xp ^ 2 / 2 := by
    have h1 : li t ≤ t ^ 2 / 2 := li_le_sq_div_two t ht2
    have h2 : t ^ 2 ≤ Xp ^ 2 := by nlinarith
    linarith
  have h1 : |primeCount t - li t| ≤ primeCount t + li t := by
    calc |primeCount t - li t| = |primeCount t + (-li t)| := by ring_nf
      _ ≤ |primeCount t| + |(-li t)| := abs_add_le _ _
      _ = primeCount t + li t := by
          rw [abs_neg, abs_of_nonneg hpi_b.1, abs_of_nonneg hli_nonneg]
  have h2 : primeCount t + li t ≤ (t + 1) + Xp ^ 2 / 2 := by linarith
  have h3 : t + 1 + Xp ^ 2 / 2 ≤ 1 + Xp + Xp ^ 2 / 2 := by linarith
  linarith


set_option maxHeartbeats 1600000 in
/-- **Uniform `N`-normalised bound for `E_total` on `2 ≤ x ≤ 2N`.** -/
lemma abs_EdTotal_le (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (x₀ : ℝ)
    (h : ∀ t : ℝ, x₀ ≤ t →
      |primeCount t - li t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t))) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N x : ℕ), N₀ ≤ N → 2 ≤ x →
      (x : ℝ) ≤ 2 * (N : ℝ) →
      |(primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))
        + ∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t|
      ≤ C' * (1 + logN N) * (N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by
  obtain ⟨C₁, hC₁pos, X₁, hX₁pos, hX₁⟩ := abs_EdTotal_le_of_ge C c hC hc x₀ h
  set S : ℕ := ⌈X₁⌉₊ with hS
  have hSR : X₁ ≤ (S : ℝ) := Nat.le_ceil X₁
  have hSR' : (S : ℝ) ≤ X₁ + 1 := by
    have h := Nat.ceil_lt_add_one (le_of_lt hX₁pos)
    rw [hS]
    linarith
  set Xp : ℝ := X₁ + 1 with hXp
  have hXp1 : (1 : ℝ) ≤ Xp := by rw [hXp]; linarith
  set K : ℝ := 1 + Xp + Xp ^ 2 / 2 with hKdef
  have hKpos : (0 : ℝ) < K := by rw [hKdef]; positivity
  refine ⟨max (2 * C₁) (K + (S : ℝ) * K / 2 + 1),
    lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 2) hC₁pos) (le_max_left _ _),
    max 3 ⌈Real.exp (c ^ 2 / 4)⌉₊, ?_⟩
  intro N x hN hx2 hx2N
  have hN1 : 1 < N := by
    have h3 : 3 ≤ N := le_trans (le_max_left 3 _) hN
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hx2R : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hexpN : Real.exp (c ^ 2 / 4) ≤ (N : ℝ) := by
    have h1 : Real.exp (c ^ 2 / 4) ≤ ((⌈Real.exp (c ^ 2 / 4)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp (c ^ 2 / 4)⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right 3 ⌈Real.exp (c ^ 2 / 4)⌉₊) hN
    linarith
  have hlogN4 : c ^ 2 / 4 ≤ Real.log (N : ℝ) := by
    have hh := Real.log_le_log (Real.exp_pos (c ^ 2 / 4)) hexpN
    rwa [Real.log_exp] at hh
  have hNEN : 1 ≤ (N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) :=
    one_le_mul_exp_neg_half_sqrt_log hc hNpos hlogN4
  -- ## the `x ↔ N` conversion
  have hconv : (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))
      ≤ 2 * ((N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))) := by
    have hU2 : c / 2 ≤ Real.sqrt (Real.log (N : ℝ)) := by
      have hlogposN : 0 < Real.log (N : ℝ) := by nlinarith [sq_pos_of_pos hc]
      rw [show c / 2 = Real.sqrt ((c / 2) ^ 2) from
        (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ c / 2)).symm]
      apply Real.sqrt_le_sqrt
      nlinarith
    have hlogNnn : (0 : ℝ) ≤ Real.log (N : ℝ) := by
      have hpos : 0 < c ^ 2 / 4 := by positivity
      linarith
    have hlogxnn : (0 : ℝ) ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
    by_cases hxN : (x : ℝ) ≤ (N : ℝ)
    · have hux : Real.sqrt (Real.log (x : ℝ)) ≤ Real.sqrt (Real.log (N : ℝ)) :=
        Real.sqrt_le_sqrt (Real.log_le_log hxpos hxN)
      have hUu : (0 : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) - Real.sqrt (Real.log (x : ℝ)) := by
        linarith
      have hsum : c / 2
          ≤ Real.sqrt (Real.log (N : ℝ)) + Real.sqrt (Real.log (x : ℝ)) := by
        linarith [hU2, Real.sqrt_nonneg (Real.log (x : ℝ))]
      have hsqN : Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ))
          = Real.log (N : ℝ) := Real.mul_self_sqrt hlogNnn
      have hsqx : Real.sqrt (Real.log (x : ℝ)) * Real.sqrt (Real.log (x : ℝ))
          = Real.log (x : ℝ) := Real.mul_self_sqrt hlogxnn
      have hkey : (c / 2) * (Real.sqrt (Real.log (N : ℝ)) - Real.sqrt (Real.log (x : ℝ)))
          ≤ Real.log ((N : ℝ) / (x : ℝ)) := by
        rw [Real.log_div hNpos.ne' hxpos.ne']
        have h1 : (c / 2) * (Real.sqrt (Real.log (N : ℝ)) - Real.sqrt (Real.log (x : ℝ)))
            ≤ (Real.sqrt (Real.log (N : ℝ)) + Real.sqrt (Real.log (x : ℝ)))
              * (Real.sqrt (Real.log (N : ℝ)) - Real.sqrt (Real.log (x : ℝ))) :=
          mul_le_mul_of_nonneg_right hsum hUu
        have h2 : (Real.sqrt (Real.log (N : ℝ)) + Real.sqrt (Real.log (x : ℝ)))
              * (Real.sqrt (Real.log (N : ℝ)) - Real.sqrt (Real.log (x : ℝ)))
            = Real.log (N : ℝ) - Real.log (x : ℝ) := by nlinarith [hsqN, hsqx]
        linarith
      have hlogratio : Real.log ((x : ℝ) / (N : ℝ))
          ≤ (c / 2) * (Real.sqrt (Real.log (x : ℝ)) - Real.sqrt (Real.log (N : ℝ))) := by
        rw [Real.log_div hxpos.ne' hNpos.ne']
        nlinarith [hkey]
      have hexpratio : (x : ℝ) / (N : ℝ)
          ≤ Real.exp ((c / 2)
              * (Real.sqrt (Real.log (x : ℝ)) - Real.sqrt (Real.log (N : ℝ)))) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (x : ℝ) / (N : ℝ))]
        exact Real.exp_le_exp.mpr hlogratio
      have hstep : Real.exp ((c / 2)
              * (Real.sqrt (Real.log (x : ℝ)) - Real.sqrt (Real.log (N : ℝ))))
            * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))
          = Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))
          = ((x : ℝ) / (N : ℝ))
              * ((N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))) := by
            field_simp
        _ ≤ Real.exp ((c / 2)
                * (Real.sqrt (Real.log (x : ℝ)) - Real.sqrt (Real.log (N : ℝ))))
              * ((N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))) :=
            mul_le_mul_of_nonneg_right hexpratio (by positivity)
        _ = (N : ℝ)
              * (Real.exp ((c / 2)
                  * (Real.sqrt (Real.log (x : ℝ)) - Real.sqrt (Real.log (N : ℝ))))
                * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))) := by ring
        _ = (N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by rw [hstep]
        _ ≤ 2 * ((N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))) := by
            nlinarith [hNEN]
    · push_neg at hxN
      have hux : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (x : ℝ)) :=
        Real.sqrt_le_sqrt (Real.log_le_log hNpos hxN.le)
      have hdec : Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))
          ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hux, hc]
      calc (x : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))
          ≤ (2 * (N : ℝ)) * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) :=
            mul_le_mul_of_nonneg_right hx2N (Real.exp_pos _).le
        _ ≤ (2 * (N : ℝ)) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hdec (by linarith)
        _ = 2 * ((N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))) := by ring
  -- ## case split at `S`
  by_cases hSx : S ≤ x
  · have hX1x : X₁ ≤ (x : ℝ) := le_trans hSR (by exact_mod_cast hSx)
    have hb := hX₁ N x hN1 hX1x hx2N
    have hCA : 2 * C₁ ≤ max (2 * C₁) (K + (S : ℝ) * K / 2 + 1) := le_max_left _ _
    have h0 : (0 : ℝ) ≤ (1 + logN N) * (N : ℝ)
        * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by positivity
    calc |(primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))
          + ∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t|
        ≤ C₁ * (1 + logN N) * (x : ℝ)
            * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ))) := hb
      _ = C₁ * (1 + logN N) * ((x : ℝ)
            * Real.exp (-(c / 2) * Real.sqrt (Real.log (x : ℝ)))) := by ring
      _ ≤ C₁ * (1 + logN N)
            * (2 * ((N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))))) :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
      _ = (2 * C₁) * (1 + logN N) * (N : ℝ)
            * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by ring
      _ ≤ max (2 * C₁) (K + (S : ℝ) * K / 2 + 1) * (1 + logN N) * (N : ℝ)
            * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by
          have h' := mul_le_mul_of_nonneg_right hCA h0
          calc (2 * C₁) * (1 + logN N) * (N : ℝ)
                * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))
              = (2 * C₁) * ((1 + logN N) * (N : ℝ)
                  * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))) := by ring
            _ ≤ max (2 * C₁) (K + (S : ℝ) * K / 2 + 1) * ((1 + logN N) * (N : ℝ)
                  * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))) := h'
            _ = max (2 * C₁) (K + (S : ℝ) * K / 2 + 1) * (1 + logN N) * (N : ℝ)
                  * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by ring
  · push_neg at hSx
    have hxSR : (x : ℝ) ≤ (S : ℝ) := by exact_mod_cast le_of_lt hSx
    have hxXp : (x : ℝ) ≤ Xp := le_trans hxSR hSR'
    have hcstx : |primeCount (x : ℝ) - li (x : ℝ)| ≤ K := by
      have h1 := abs_pi_sub_li_le_const hXp1 hx2R hxXp
      rw [hKdef]
      exact h1
    have hlogabs : |Real.log ((N : ℝ) / (x : ℝ))| ≤ logN N :=
      abs_log_div_le_logN N x hN1 hx2 hx2N
    have hEt : |(primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))|
        ≤ K * logN N := by
      rw [abs_mul]
      exact mul_le_mul hcstx hlogabs (abs_nonneg _) hKpos.le
    have hInt : |∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t| ≤ (S : ℝ) * K / 2 := by
      have hI := intervalIntegrable_pi_sub_li_div 2 x (le_refl 2) hx2
      have hpt : ∀ t : ℝ, t ∈ Set.Icc (2 : ℝ) (x : ℝ)
          → |(primeCount t - li t) / t| ≤ K / 2 := by
        intro t ht
        have ht2 : (2 : ℝ) ≤ t := ht.1
        have htpos : (0 : ℝ) < t := by linarith
        have htXp : t ≤ Xp := le_trans ht.2 hxXp
        have hcst : |primeCount t - li t| ≤ K := by
          have h1 := abs_pi_sub_li_le_const hXp1 ht2 htXp
          rw [hKdef]
          exact h1
        rw [abs_div, abs_of_pos htpos, div_le_iff₀ htpos]
        have h2 : |primeCount t - li t| ≤ K / 2 * t := by
          have h3 : K ≤ K / 2 * t := by nlinarith
          linarith
        linarith
      calc |∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t|
          ≤ ∫ t in (2 : ℝ)..(x : ℝ), |(primeCount t - li t) / t| :=
            intervalIntegral.abs_integral_le_integral_abs hx2R
        _ ≤ ∫ t in (2 : ℝ)..(x : ℝ), K / 2 := by
            apply intervalIntegral.integral_mono_on hx2R hI.abs intervalIntegrable_const
            exact hpt
        _ = ((x : ℝ) - 2) * (K / 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (S : ℝ) * K / 2 := by nlinarith [hKpos]
    calc |(primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))
          + ∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t|
        ≤ K * logN N + (S : ℝ) * K / 2 := by
          have h1 := abs_add_le
            ((primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ)))
            (∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t)
          linarith
      _ ≤ K * (1 + logN N) + (S : ℝ) * K / 2 * (1 + logN N) := by
          have h1 : K * logN N ≤ K * (1 + logN N) :=
            mul_le_mul_of_nonneg_left (by linarith) hKpos.le
          have h2 : (S : ℝ) * K / 2 ≤ (S : ℝ) * K / 2 * (1 + logN N) := by
            calc (S : ℝ) * K / 2 = (S : ℝ) * K / 2 * 1 := by ring
              _ ≤ (S : ℝ) * K / 2 * (1 + logN N) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
      _ = (K + (S : ℝ) * K / 2) * (1 + logN N) := by ring
      _ ≤ (K + (S : ℝ) * K / 2 + 1) * (1 + logN N) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = (K + (S : ℝ) * K / 2 + 1) * (1 + logN N) * 1 := by ring
      _ ≤ (K + (S : ℝ) * K / 2 + 1) * (1 + logN N)
            * ((N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left hNEN (by positivity)
      _ = (K + (S : ℝ) * K / 2 + 1) * (1 + logN N) * (N : ℝ)
            * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by ring
      _ ≤ max (2 * C₁) (K + (S : ℝ) * K / 2 + 1) * (1 + logN N) * (N : ℝ)
            * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by
          have hCA : K + (S : ℝ) * K / 2 + 1 ≤ max (2 * C₁) (K + (S : ℝ) * K / 2 + 1) :=
            le_max_right _ _
          have h0 : (0 : ℝ) ≤ (1 + logN N) * (N : ℝ)
              * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by positivity
          have h' := mul_le_mul_of_nonneg_right hCA h0
          calc (K + (S : ℝ) * K / 2 + 1) * (1 + logN N) * (N : ℝ)
                * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))
              = (K + (S : ℝ) * K / 2 + 1) * ((1 + logN N) * (N : ℝ)
                  * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))) := by ring
            _ ≤ max (2 * C₁) (K + (S : ℝ) * K / 2 + 1) * ((1 + logN N) * (N : ℝ)
                  * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))) := h'
            _ = max (2 * C₁) (K + (S : ℝ) * K / 2 + 1) * (1 + logN N) * (N : ℝ)
                  * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by ring


/-! ## V11 Step-4: vanishing of the E_total-side factor (r352) -/

/-- The `E_total`-side factor `(1+L)·P·L²·e^{−(c/2)√L}` tends to `0`. -/
lemma tendsto_EdTotal_factor (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => (1 + Real.log (N : ℝ)) * paramP N * (Real.log (N : ℝ)) ^ 2
        * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))) atTop (nhds 0) := by
  have hbase := Goldbach.CrossTerm.tendsto_P_pow_mul_poly_exp_neg_sqrt (1 : ℝ) (3 : ℝ) (c / 2)
    (by positivity) (by norm_num) (by norm_num)
  have h2 : Tendsto (fun N : ℕ => 2 * ((paramP N) ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ (3 : ℝ)
      * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))))) atTop (nhds 0) := by
    simpa using hbase.const_mul 2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_gt_atTop 2] with N hN
    have hPnn : (0 : ℝ) ≤ paramP N := by
      unfold paramP arcCutoff
      positivity
    have hLnn : (0 : ℝ) ≤ Real.log (N : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast (by omega : 1 ≤ N)
    have h1 : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ ((3 : ℝ)) := Real.rpow_nonneg hLnn 3
    have h3 : 0 < Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := Real.exp_pos _
    have h1' : (0 : ℝ) ≤ paramP N ^ (1 : ℝ) := Real.rpow_nonneg hPnn 1
    positivity
  · filter_upwards [eventually_gt_atTop 3] with N hN
    have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have h3 : (1 : ℝ) < Real.log 3 := by
        simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three)
      have h4 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      have h5 : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h4
      linarith
    have hPnn : (0 : ℝ) ≤ paramP N := by
      unfold paramP arcCutoff
      positivity
    have hrpow1 : (paramP N) ^ (1 : ℝ) = paramP N := Real.rpow_one _
    have hrpow3 : (Real.log (N : ℝ)) ^ (3 : ℝ) = (Real.log (N : ℝ)) ^ 3 :=
      Real.rpow_natCast _ 3
    rw [hrpow1, hrpow3]
    have h1 : (1 + Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2
        ≤ 2 * (Real.log (N : ℝ)) ^ 3 := by nlinarith
    have hE : (0 : ℝ) ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) :=
      (Real.exp_pos _).le
    calc (1 + Real.log (N : ℝ)) * paramP N * (Real.log (N : ℝ)) ^ 2
          * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))
        = (paramP N * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))))
            * ((1 + Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ (paramP N * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))))
            * (2 * (Real.log (N : ℝ)) ^ 3) := by
          apply mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * (paramP N * (Real.log (N : ℝ)) ^ 3
            * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))) := by ring


/-! ## V11 Step-4: κ-sum bound for the E_total part (r353) -/

/-- The exact error term `E_total` in the `li` main-term decomposition for `D11Diag`. -/
noncomputable def EdTotal (N x : ℕ) : ℝ :=
  (primeCount (x : ℝ) - li (x : ℝ)) * Real.log ((N : ℝ) / (x : ℝ))
    + ∫ t in (2 : ℝ)..(x : ℝ), (primeCount t - li t) / t

set_option maxHeartbeats 1200000 in
/-- **κ-sum bound for the `E_total` part**: `|Σ_k κ(k)E_total(N+k)| ≪ N·(1+L)P L² e^{−(c/2)√L}`. -/
lemma abs_sum_kappa_EdTotal_le (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (x₀ : ℝ)
    (h : ∀ t : ℝ, x₀ ≤ t →
      |primeCount t - li t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t))) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      |∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), kappa N k * EdTotal N ((N : ℤ) + k).toNat|
        ≤ K * (N : ℝ) * ((1 + logN N) * paramP N * (logN N) ^ 2
            * Real.exp (-(c / 2) * Real.sqrt (logN N))) := by
  obtain ⟨C', hC'pos, N₀, hN₀⟩ := abs_EdTotal_le C c hC hc x₀ h
  refine ⟨32 * C', by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 2,
    Goldbach.CrossTerm.eventually_two_paramP_sq_le_N] with N hNge hN2 hP
  have hN1 : 1 < N := by omega
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hEnn : 0 ≤ Real.exp (-(c / 2) * Real.sqrt (logN N)) := (Real.exp_pos _).le
  have hXnn : (0 : ℝ) ≤ C' * (1 + logN N) * (N : ℝ)
      * Real.exp (-(c / 2) * Real.sqrt (logN N)) := by positivity
  have hbound : ∀ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
      |kappa N k * EdTotal N ((N : ℤ) + k).toNat|
        ≤ |kappa N k| * (C' * (1 + logN N) * (N : ℝ)
            * Real.exp (-(c / 2) * Real.sqrt (logN N))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have hNkg : (0 : ℤ) ≤ (N : ℤ) + k := by omega
    have hMcast : ((((N : ℤ) + k).toNat : ℤ)) = (N : ℤ) + k := Int.toNat_of_nonneg hNkg
    have hM2 : 2 ≤ ((N : ℤ) + k).toNat := by omega
    have hM2N : ((((N : ℤ) + k).toNat : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have h1 : (((N : ℤ) + k).toNat : ℤ) ≤ 2 * (N : ℤ) := by omega
      have h2 : (((((N : ℤ) + k).toNat : ℤ)) : ℝ) ≤ ((2 * (N : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast h1
      push_cast at h2
      linarith
    have hb := hN₀ N ((N : ℤ) + k).toNat hNge hM2 hM2N
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  calc |∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), kappa N k * EdTotal N ((N : ℤ) + k).toNat|
      ≤ ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
          |kappa N k * EdTotal N ((N : ℤ) + k).toNat| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|
          * (C' * (1 + logN N) * (N : ℝ)
              * Real.exp (-(c / 2) * Real.sqrt (logN N))) := Finset.sum_le_sum hbound
    _ = (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
          * (C' * (1 + logN N) * (N : ℝ)
              * Real.exp (-(c / 2) * Real.sqrt (logN N))) := by
        rw [Finset.sum_mul]
    _ ≤ (32 * paramP N * (logN N) ^ 2)
          * (C' * (1 + logN N) * (N : ℝ)
              * Real.exp (-(c / 2) * Real.sqrt (logN N))) := by
        apply mul_le_mul_of_nonneg_right _ hXnn
        exact kappa_Icc_sum_le_two_P_log_sq N (by omega) hP
    _ = (32 * C') * (N : ℝ) * ((1 + logN N) * paramP N * (logN N) ^ 2
            * Real.exp (-(c / 2) * Real.sqrt (logN N))) := by ring


/-! ## V11 Step-4: the E_total part is o(N) (r354) -/

/-- **The `E_total` part of the `(1,1)` component is `o(N)`.** -/
lemma tendsto_sum_kappa_EdTotal_div_N (C c : ℝ) (hC : 0 < C) (hc : 0 < c) (x₀ : ℝ)
    (h : ∀ t : ℝ, x₀ ≤ t →
      |primeCount t - li t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t))) :
    Tendsto (fun N : ℕ =>
      |∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), kappa N k * EdTotal N ((N : ℤ) + k).toNat|
        / (N : ℝ)) atTop (nhds 0) := by
  obtain ⟨K, hKpos, hbound⟩ := abs_sum_kappa_EdTotal_le C c hC hc x₀ h
  have hupper : Tendsto (fun N : ℕ => K * ((1 + logN N) * paramP N * (logN N) ^ 2
      * Real.exp (-(c / 2) * Real.sqrt (logN N)))) atTop (nhds 0) := by
    simpa only [logN, mul_zero] using (tendsto_EdTotal_factor c hc).const_mul K
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_gt_atTop 0] with N hN
    positivity
  · filter_upwards [hbound, eventually_ge_atTop 2] with N hb hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hPnn : 0 ≤ paramP N := by
      unfold paramP arcCutoff
      positivity
    have hfnn : 0 ≤ (1 + logN N) * paramP N * (logN N) ^ 2
        * Real.exp (-(c / 2) * Real.sqrt (logN N)) := by positivity
    calc |∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), kappa N k * EdTotal N ((N : ℤ) + k).toNat|
          / (N : ℝ)
        ≤ (K * (N : ℝ) * ((1 + logN N) * paramP N * (logN N) ^ 2
              * Real.exp (-(c / 2) * Real.sqrt (logN N)))) / (N : ℝ) :=
          div_le_div_of_nonneg_right hb hNpos.le
      _ = K * ((1 + logN N) * paramP N * (logN N) ^ 2
              * Real.exp (-(c / 2) * Real.sqrt (logN N))) := by
          field_simp


/-! ## V11 Step-4: real-form and reindexed κ-sums (r361) -/

/-- **`V11` in real form**: the `(1,1)` minor-arc component is the complexification of the real
`κ`-weighted sum of the diagonal coefficients `D11DiagR`. -/
theorem V11_eq_ofReal_sum_D11DiagR (N : ℕ) :
    VminComp (majorArcs N) N 1 1
      = ((∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            kappa N k * D11DiagR N ((N : ℤ) + k).toNat : ℝ) : ℂ) := by
  rw [V11_eq_sum_D11Diag]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨hk1, hk2⟩ := hk
  have hnn : (0 : ℤ) ≤ (N : ℤ) + k := by omega
  have hcast : ((((N : ℤ) + k).toNat : ℤ)) = (N : ℤ) + k := Int.toNat_of_nonneg hnn
  have hM1 : 1 ≤ ((N : ℤ) + k).toNat := by omega
  rw [D11Diag_eq_ofReal_D11DiagR N _ hM1]
  push_cast
  ring

/-- The norm of `V11` is the absolute value of the real `κ`-sum. -/
theorem norm_V11_eq_abs_sum_D11DiagR (N : ℕ) :
    ‖VminComp (majorArcs N) N 1 1‖
      = |∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            kappa N k * D11DiagR N ((N : ℤ) + k).toNat| := by
  rw [V11_eq_ofReal_sum_D11DiagR, Complex.norm_real, Real.norm_eq_abs]

/-- **Reindexing by `M = N + k`**: the same `κ`-sum written over the diagonal index
`M ∈ ⟦2, 2N⟧`, where the weight is `κ(N, M − N)`. -/
theorem V11_eq_ofReal_sum_Icc_D11DiagR (N : ℕ) :
    VminComp (majorArcs N) N 1 1
      = ((∑ M ∈ Finset.Icc 2 (2 * N),
            kappa N ((M : ℤ) - (N : ℤ)) * D11DiagR N M : ℝ) : ℂ) := by
  rw [V11_eq_ofReal_sum_D11DiagR]
  congr 1
  refine Finset.sum_bij (fun k _ => ((N : ℤ) + k).toNat) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    have hnn : (0 : ℤ) ≤ (N : ℤ) + k := by omega
    have hcast : ((((N : ℤ) + k).toNat : ℤ)) = (N : ℤ) + k := Int.toNat_of_nonneg hnn
    omega
  · intro k1 hk1 k2 hk2 h
    rw [Finset.mem_Icc] at hk1 hk2
    have h1 : ((((N : ℤ) + k1).toNat : ℤ)) = (N : ℤ) + k1 :=
      Int.toNat_of_nonneg (by omega)
    have h2 : ((((N : ℤ) + k2).toNat : ℤ)) = (N : ℤ) + k2 :=
      Int.toNat_of_nonneg (by omega)
    omega
  · intro M hM
    rw [Finset.mem_Icc] at hM
    refine ⟨(M : ℤ) - (N : ℤ), ?_, ?_⟩
    · rw [Finset.mem_Icc]; omega
    · show (((N : ℤ) + ((M : ℤ) - (N : ℤ))).toNat) = M
      rw [show (N : ℤ) + ((M : ℤ) - (N : ℤ)) = (M : ℤ) by ring]
      simp
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hnn : (0 : ℤ) ≤ (N : ℤ) + k := by omega
    have hcast : ((((N : ℤ) + k).toNat : ℤ)) = (N : ℤ) + k := Int.toNat_of_nonneg hnn
    show kappa N k * D11DiagR N ((N : ℤ) + k).toNat
        = kappa N (((((N : ℤ) + k).toNat : ℤ)) - (N : ℤ)) * D11DiagR N ((N : ℤ) + k).toNat
    rw [hcast]
    ring_nf

/-- The norm form of the reindexed identity. -/
theorem norm_V11_eq_abs_sum_Icc_D11DiagR (N : ℕ) :
    ‖VminComp (majorArcs N) N 1 1‖
      = |∑ M ∈ Finset.Icc 2 (2 * N),
            kappa N ((M : ℤ) - (N : ℤ)) * D11DiagR N M| := by
  rw [V11_eq_ofReal_sum_Icc_D11DiagR, Complex.norm_real, Real.norm_eq_abs]
/-- Triangle-inequality form of 
orm_V11_eq_abs_sum_D11DiagR. -/
theorem norm_V11_le_sum_abs (N : ℕ) :
    ‖VminComp (majorArcs N) N 1 1‖
      ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          |kappa N k| * |D11DiagR N ((N : ℤ) + k).toNat| := by
  rw [norm_V11_eq_abs_sum_D11DiagR]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro k _
  exact abs_mul _ _


/-! ## V11 Step-4: quantitative coefficient decomposition (r362) -/

/-- **Quantitative decomposition of the diagonal coefficient** `c_M = D11DiagR N M`
(paper §15.3 Step 4 / Prop 18.4b, coefficient side): for large `N` there is a threshold `T` such that
the coefficient equals its `Λ₁^main` mean part minus the `(B+M₁)` correction, plus an error bounded by
`(24·U·(1+log(N+2)) + 2T·log T)·R` with `R = Σ_{n≤N} ρ_n`. -/
theorem eventually_exists_abs_D11DiagR_sub_main_le :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ T : ℕ, 1 ≤ T ∧ ∀ M : ℕ, 1 ≤ M → M ≤ 2 * N →
      |D11DiagR N M
        - (M1Nat ⌊vaughanU N⌋₊
              * (∑ n ∈ (Finset.Icc (max 1 (M - N)) (min N (M - 1))).filter
                    (fun n => T + 1 ≤ M - n), lam1MainCore (M - n) * rhoSeq N n)
            - (BNat ⌊vaughanU N⌋₊ + M1Nat ⌊vaughanU N⌋₊)
              * (∑ n ∈ (Finset.Icc (max 1 (M - N)) (min N (M - 1))).filter
                    (fun n => T + 1 ≤ M - n), rhoSeq N n))|
      ≤ (24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2)) + 2 * (T : ℝ) * Real.log (T : ℝ))
          * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) := by
  filter_upwards [eventually_D11DiagR_diff_bound, eventually_gt_atTop 1] with N hdiff hNbig
  have hN1 : 1 < N := hNbig
  obtain ⟨T, hT, hdiffT⟩ := hdiff
  refine ⟨T, hT, ?_⟩
  intro M hM hM2N
  set s : Finset ℕ := Finset.Icc (max 1 (M - N)) (min N (M - 1)) with hs
  set R : ℝ := ∑ n ∈ Finset.Icc 1 N, rhoSeq N n with hR
  have hRnn : 0 ≤ R := by
    rw [hR]
    refine Finset.sum_nonneg ?_
    intro n hn
    exact rhoSeq_nonneg N n hn hN1
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  set mainSum : ℝ := M1Nat ⌊vaughanU N⌋₊
      * (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), lam1MainCore (M - n) * rhoSeq N n)
      - (BNat ⌊vaughanU N⌋₊ + M1Nat ⌊vaughanU N⌋₊)
        * (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), rhoSeq N n) with hmain
  have hsmall' := D11DiagR_small_bound N M T hT hN1
  have hid : D11DiagR N M - mainSum
      = (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
              (vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n)
        + (∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n),
              vaughanLambda1 N (M - n) * rhoSeq N n) := by
    have hsplit := D11DiagR_split N M T
    have hrw := D11DiagR_main_rewrite N M T hT
    rw [hsplit, hrw]
    rw [hmain]
    ring
  rw [hid]
  have h1 : |(∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
        (vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n)
      + (∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n),
        vaughanLambda1 N (M - n) * rhoSeq N n)|
      ≤ |(∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
            (vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n)|
        + |(∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n),
            vaughanLambda1 N (M - n) * rhoSeq N n)| := abs_add_le _ _
  have h2 : |(∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
        (vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n)|
      ≤ 24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2)) * R := by
    rw [hs, hR]
    exact hdiffT M hM hM2N
  have h3 : |(∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n),
        vaughanLambda1 N (M - n) * rhoSeq N n)|
      ≤ 2 * (T : ℝ) * Real.log (T : ℝ) * R := by
    rw [hs, hR]
    exact hsmall'
  calc |(∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
          (vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n)
        + (∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n),
          vaughanLambda1 N (M - n) * rhoSeq N n)|
      ≤ |(∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
            (vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n)|
        + |(∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n),
            vaughanLambda1 N (M - n) * rhoSeq N n)| := h1
    _ ≤ 24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2)) * R
          + 2 * (T : ℝ) * Real.log (T : ℝ) * R := by linarith
    _ = (24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2)) + 2 * (T : ℝ) * Real.log (T : ℝ)) * R := by
        ring


/-! ## V11 Step-4: `lam1MainCore` pointwise bounds (r363) -/

/-- `|a − b| ≤ |a| + |b|`. -/
lemma abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- `lam1MainCore` is nonnegative on `u ≥ 2`. -/
lemma lam1MainCore_nonneg {u : ℕ} (hu : 2 ≤ u) : 0 ≤ lam1MainCore u := by
  have h := (lam1MainCore_bounds u hu).1
  have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
  have hlog : (0 : ℝ) ≤ Real.log (u : ℝ) := Real.log_nonneg hu1
  have hinv1 : 1 / (u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hu1
  linarith

/-- `lam1MainCore u ≤ log u + 1`. -/
lemma lam1MainCore_upper {u : ℕ} (hu : 2 ≤ u) : lam1MainCore u ≤ Real.log (u : ℝ) + 1 :=
  (lam1MainCore_bounds u hu).2

/-- `lam1MainCore u ≤ log 2 + log N + 1` for `2 ≤ u ≤ 2N`. -/
lemma lam1MainCore_le_log_two_add {u N : ℕ} (hu : 2 ≤ u) (huN : u ≤ 2 * N) :
    lam1MainCore u ≤ Real.log 2 + Real.log (N : ℝ) + 1 := by
  have h := lam1MainCore_upper hu
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < (u : ℝ) := by
    have : 0 < u := by omega
    exact_mod_cast this
  have h2N : (u : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast huN
  have hlog_le : Real.log (u : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hpos h2N
  have hlog2N : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hNpos)
  rw [hlog2N] at hlog_le
  linarith


/-! ## V11 Step-4: absolute bound on the diagonal coefficient (r364) -/

set_option maxHeartbeats 1200000 in
/-- **Absolute bound on the diagonal coefficient** `c_M`. -/
theorem eventually_abs_D11DiagR_le :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ T : ℕ, 1 ≤ T ∧ ∀ M : ℕ, 1 ≤ M → M ≤ 2 * N →
      |D11DiagR N M|
        ≤ (|M1Nat ⌊vaughanU N⌋₊| * (Real.log 2 + Real.log (N : ℝ) + 1)
            + |BNat ⌊vaughanU N⌋₊ + M1Nat ⌊vaughanU N⌋₊|
            + 24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2))
            + 2 * (T : ℝ) * Real.log (T : ℝ))
          * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) := by
  filter_upwards [eventually_exists_abs_D11DiagR_sub_main_le, eventually_gt_atTop 1]
    with N hmain hNbig
  have hN1 : 1 < N := hNbig
  obtain ⟨T, hT, hTb⟩ := hmain
  refine ⟨T, hT, ?_⟩
  intro M hM hM2N
  have hAnn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, rhoSeq N n :=
    Finset.sum_nonneg (fun n hn => rhoSeq_nonneg N n hn hN1)
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogN : (0 : ℝ) ≤ Real.log (N : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ N)
  set s : Finset ℕ := Finset.Icc (max 1 (M - N)) (min N (M - 1)) with hs
  have hsub : s ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [hs, Finset.mem_Icc] at hn
    rw [Finset.mem_Icc]
    omega
  have hrho_le : (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), rhoSeq N n)
      ≤ ∑ n ∈ Finset.Icc 1 N, rhoSeq N n := by
    have h1 : ∀ n ∈ Finset.Icc 1 N,
        n ∉ s.filter (fun n => T + 1 ≤ M - n) → 0 ≤ rhoSeq N n :=
      fun n hn _ => rhoSeq_nonneg N n hn hN1
    have h2 : (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), rhoSeq N n)
        ≤ ∑ n ∈ s, rhoSeq N n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n hn _ => rhoSeq_nonneg N n (hsub hn) hN1)
    have h3 : (∑ n ∈ s, rhoSeq N n) ≤ ∑ n ∈ Finset.Icc 1 N, rhoSeq N n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n hn _ => rhoSeq_nonneg N n hn hN1)
    linarith
  have hcore_sum : |(∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
        lam1MainCore (M - n) * rhoSeq N n)|
      ≤ (Real.log 2 + Real.log (N : ℝ) + 1) * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) := by
    have hnn : 0 ≤ (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
        lam1MainCore (M - n) * rhoSeq N n) := by
      refine Finset.sum_nonneg ?_
      intro n hn
      have hu2 : 2 ≤ M - n := by
        have hu : T + 1 ≤ M - n := (Finset.mem_filter.mp hn).2
        omega
      exact mul_nonneg (lam1MainCore_nonneg hu2)
        (rhoSeq_nonneg N n (hsub (Finset.mem_filter.mp hn).1) hN1)
    rw [abs_of_nonneg hnn]
    calc (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), lam1MainCore (M - n) * rhoSeq N n)
        ≤ ∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
            (Real.log 2 + Real.log (N : ℝ) + 1) * rhoSeq N n := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hu : T + 1 ≤ M - n := (Finset.mem_filter.mp hn).2
          have hu2 : 2 ≤ M - n := by omega
          have huM : M - n ≤ 2 * N := le_trans (Nat.sub_le M n) hM2N
          exact mul_le_mul_of_nonneg_right (lam1MainCore_le_log_two_add hu2 huM)
            (rhoSeq_nonneg N n (hsub (Finset.mem_filter.mp hn).1) hN1)
      _ = (Real.log 2 + Real.log (N : ℝ) + 1)
            * (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), rhoSeq N n) := by
          rw [Finset.mul_sum]
      _ ≤ (Real.log 2 + Real.log (N : ℝ) + 1) * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) :=
          mul_le_mul_of_nonneg_left hrho_le (by linarith)
  set c₁ : ℝ := M1Nat ⌊vaughanU N⌋₊ with hc₁
  set c₂ : ℝ := BNat ⌊vaughanU N⌋₊ + M1Nat ⌊vaughanU N⌋₊ with hc₂
  set mainSum : ℝ := c₁
      * (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), lam1MainCore (M - n) * rhoSeq N n)
      - c₂ * (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), rhoSeq N n) with hms
  have hrho_abs : |(∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), rhoSeq N n)|
      ≤ ∑ n ∈ Finset.Icc 1 N, rhoSeq N n := by
    rw [abs_of_nonneg (Finset.sum_nonneg (fun n hn =>
      rhoSeq_nonneg N n (hsub (Finset.mem_filter.mp hn).1) hN1))]
    exact hrho_le
  have hA := abs_sub_le_abs_add_abs
    (c₁ * (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), lam1MainCore (M - n) * rhoSeq N n))
    (c₂ * (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), rhoSeq N n))
  have hb1 : |c₁ * (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
        lam1MainCore (M - n) * rhoSeq N n)|
      ≤ |c₁| * ((Real.log 2 + Real.log (N : ℝ) + 1) * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hcore_sum (abs_nonneg _)
  have hb2 : |c₂ * (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), rhoSeq N n)|
      ≤ |c₂| * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hrho_abs (abs_nonneg _)
  have hmain_abs : |mainSum|
      ≤ |c₁| * ((Real.log 2 + Real.log (N : ℝ) + 1) * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n))
        + |c₂| * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) := by
    rw [hms]
    exact le_trans hA (by linarith)
  have herr_abs : |D11DiagR N M - mainSum|
      ≤ (24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2))
          + 2 * (T : ℝ) * Real.log (T : ℝ)) * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) := by
    rw [hms, hc₁, hc₂]
    exact hTb M hM hM2N
  have hdec : D11DiagR N M = mainSum + (D11DiagR N M - mainSum) := by ring
  rw [hdec]
  calc |mainSum + (D11DiagR N M - mainSum)|
      ≤ |mainSum| + |D11DiagR N M - mainSum| := abs_add_le _ _
    _ ≤ (|c₁| * ((Real.log 2 + Real.log (N : ℝ) + 1) * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n))
          + |c₂| * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n))
        + (24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2))
            + 2 * (T : ℝ) * Real.log (T : ℝ)) * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) := by
        linarith [hmain_abs, herr_abs]
    _ = (|M1Nat ⌊vaughanU N⌋₊| * (Real.log 2 + Real.log (N : ℝ) + 1)
          + |BNat ⌊vaughanU N⌋₊ + M1Nat ⌊vaughanU N⌋₊|
          + 24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2))
          + 2 * (T : ℝ) * Real.log (T : ℝ)) * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) := by
        rw [hc₁, hc₂]; ring


/-! ## V11 Step-5: final squeeze step (r365) -/

/-- **Final squeeze step** (generic form): if `‖V11‖` is eventually bounded by `f N` and
`f N / (N/L) → 0`, then `‖V11‖ / (N/L) → 0`. -/
theorem V11_target_of_le (f : ℕ → ℝ)
    (hle : ∀ᶠ N : ℕ in atTop, ‖VminComp (majorArcs N) N 1 1‖ ≤ f N)
    (hf : Tendsto (fun N : ℕ => f N / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 1 1‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ hf
  · filter_upwards [eventually_gt_atTop 2] with N hN
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  · filter_upwards [hle, eventually_gt_atTop 2] with N h1 hN
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hden : (0 : ℝ) < (N : ℝ) / logN N := by positivity
    exact div_le_div_of_nonneg_right h1 hden.le


/-! ## V11 Step-5: norm split, residue side and three-term assembly (r368) -/

/-- `‖a - b + c‖ ≤ ‖a - b‖ + ‖c‖` for complex numbers. -/
theorem norm_sub_add_le_complex (a b c : ℂ) : ‖a - b + c‖ ≤ ‖a - b‖ + ‖c‖ :=
  norm_add_le (a - b) c

/-- `‖a - b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖` for complex numbers. -/
theorem norm_sub_add_le_complex' (a b c : ℂ) : ‖a - b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have h1 : ‖a - b + c‖ ≤ ‖a - b‖ + ‖c‖ := norm_sub_add_le_complex a b c
  have h2 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  linarith

/-- **Split of `V11`** into the `κ`-weighted coefficient-difference sum and the two explicit
residue norms (from `V11_eq_kappa_eps_sub_Phi`). -/
theorem V11_norm_le_eps_add (N : ℕ) :
    ‖VminComp (majorArcs N) N 1 1‖
      ≤ ‖∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            (kappa N k : ℂ) * (D11Diag N ((N : ℤ) + k).toNat
              + (((N : ℝ) + (k : ℝ)) : ℂ) / (logN N : ℂ) - (constC3 : ℂ))‖
        + ‖residuePhi N 2 / (logN N : ℂ)‖ + ‖(constC3 : ℂ) * residuePhi N 1‖ := by
  rw [V11_eq_kappa_eps_sub_Phi]
  push_cast
  exact norm_sub_add_le_complex' _ _ _

/-- The two residue norms are o(N/L) (sum of 
esidue_cancellation_11_at_two/one). -/
theorem V11_res_norm_tendsto :
    Tendsto (fun N : ℕ => (‖-((1 : ℝ) / (logN N : ℝ)) * residuePhi N 2‖
        + ‖-(constC3 : ℂ) * residuePhi N 1‖) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have h := residue_cancellation_11_at_two.add residue_cancellation_11_at_one
  simpa [add_div] using h

/-- **Three-term assembly**: a bound on the κ-sum plus the vanishing of the two residue norms
give the target ‖V11‖/(N/L) → 0. -/
theorem V11_target_of_eps_sum (g : ℕ → ℝ)
    (hle : ∀ᶠ N : ℕ in atTop,
      ‖∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
            (kappa N k : ℂ) * (D11Diag N ((N : ℤ) + k).toNat
              + (((N : ℝ) + (k : ℝ)) : ℂ) / (logN N : ℂ) - (constC3 : ℂ))‖ ≤ g N)
    (hg : Tendsto (fun N : ℕ => g N / ((N : ℝ) / logN N)) atTop (nhds 0))
    (hres : Tendsto (fun N : ℕ =>
      (‖residuePhi N 2 / (logN N : ℂ)‖ + ‖(constC3 : ℂ) * residuePhi N 1‖)
        / ((N : ℝ) / logN N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 1 1‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  refine V11_target_of_le (fun N : ℕ =>
    g N + (‖residuePhi N 2 / (logN N : ℂ)‖ + ‖(constC3 : ℂ) * residuePhi N 1‖)) ?_ ?_
  · filter_upwards [hle] with N hN
    have h := V11_norm_le_eps_add N
    linarith
  · have h := hg.add hres
    simpa [add_div] using h


/-! ## V11 Step-4: subexponential factors are o(N) (r370) -/

/-- `P·(log N)^m / N → 0` for any fixed `m ≥ 0` (`P = e^{L^{1/4}}`). -/
theorem tendsto_paramP_poly_div_N (m : ℝ) (hm : 0 ≤ m) :
    Tendsto (fun N : ℕ => paramP N * (Real.log (N : ℝ)) ^ m / (N : ℝ)) atTop (nhds 0) := by
  have hbase := Goldbach.CrossTerm.tendsto_P_pow_mul_poly_div_N (1 : ℝ) m (by norm_num) hm
  refine hbase.congr' ?_
  filter_upwards with N
  rw [Real.rpow_one]

/-- `U·(log N)^m / N → 0` for any fixed `m ≥ 0` (`U = √P = e^{L^{1/4}/2}`). -/
theorem tendsto_vaughanU_poly_div_N (m : ℝ) (hm : 0 ≤ m) :
    Tendsto (fun N : ℕ => vaughanU N * (Real.log (N : ℝ)) ^ m / (N : ℝ)) atTop (nhds 0) := by
  have hbase := Goldbach.CrossTerm.tendsto_P_pow_mul_poly_div_N ((1 : ℝ) / 2) m
    (by norm_num) hm
  refine hbase.congr' ?_
  filter_upwards with N
  have h1 : vaughanU N = Real.sqrt (paramP N) := vaughanU_eq_sqrt_arcCutoffP N
  rw [h1, Real.sqrt_eq_rpow]

end
