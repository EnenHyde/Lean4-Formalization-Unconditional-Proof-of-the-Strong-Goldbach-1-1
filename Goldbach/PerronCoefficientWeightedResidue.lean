import Goldbach.PerronCoefficientError
import Goldbach.PerronCoefficientHorizontal
import Goldbach.PerronCenteredR1
import Goldbach.PerronCenteredTruncation

open Complex Filter MeasureTheory
open scoped Real Topology BigOperators

noncomputable section

lemma centeredCoeff_sum_eq_Icc (N : ℕ) (f : ℕ → ℂ) (g : ℤ → ℂ)
    (hfg : ∀ k ∈ centeredCoeffK N, f k = g ((k : ℤ) - (N : ℤ))) :
    (∑ k ∈ centeredCoeffK N, f k) = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), g k := by
  refine Finset.sum_bij (fun k _ => (k : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hkrange : k < 2 * N + 1 := Finset.mem_range.mp hk'.1
    have hk2 : 2 ≤ k := hk'.2
    exact Finset.mem_Icc.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    omega
  · intro b hb
    have hb' := Finset.mem_Icc.mp hb
    have hblo : (2 : ℤ) ≤ b + (N : ℤ) := by omega
    have hbhi : b + (N : ℤ) ≤ 2 * (N : ℤ) := by omega
    have hbnonneg : 0 ≤ b + (N : ℤ) := by omega
    let k : ℕ := (b + (N : ℤ)).toNat
    have hkint : (k : ℤ) = b + (N : ℤ) := by
      simp [k, Int.toNat_of_nonneg hbnonneg]
    have hk2 : 2 ≤ k := by omega
    have hkrange : k < 2 * N + 1 := by omega
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkrange, hk2⟩, ?_⟩
    omega
  · intro k hk
    exact hfg k hk

lemma centeredCoeff_sum_eq_Icc_real (N : ℕ) (f : ℕ → ℝ) (g : ℤ → ℝ)
    (hfg : ∀ k ∈ centeredCoeffK N, f k = g ((k : ℤ) - (N : ℤ))) :
    (∑ k ∈ centeredCoeffK N, f k) =
      ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), g k := by
  refine Finset.sum_bij (fun k _ => (k : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hkrange : k < 2 * N + 1 := Finset.mem_range.mp hk'.1
    have hk2 : 2 ≤ k := hk'.2
    exact Finset.mem_Icc.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    omega
  · intro b hb
    have hb' := Finset.mem_Icc.mp hb
    have hblo : (2 : ℤ) ≤ b + (N : ℤ) := by omega
    have hbhi : b + (N : ℤ) ≤ 2 * (N : ℤ) := by omega
    have hbnonneg : 0 ≤ b + (N : ℤ) := by omega
    let k : ℕ := (b + (N : ℤ)).toNat
    have hkint : (k : ℤ) = b + (N : ℤ) := by
      simp [k, Int.toNat_of_nonneg hbnonneg]
    have hk2 : 2 ≤ k := by omega
    have hkrange : k < 2 * N + 1 := by omega
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkrange, hk2⟩, ?_⟩
    omega
  · intro k hk
    exact hfg k hk

noncomputable def centeredCoeffWeightedPhi (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    centeredCoeffPhi k s

lemma centeredCoeffWeightedPhi_eq (N : ℕ) (s : ℂ) :
    centeredCoeffWeightedPhi N s = centeredResiduePhiExt N s := by
  unfold centeredCoeffWeightedPhi centeredResiduePhiExt
  apply centeredCoeff_sum_eq_Icc
  intro k hk
  have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
  rw [kappaComplex_eq_kappa]
  have hreal : (N : ℝ) + (((k : ℤ) - (N : ℤ) : ℤ) : ℝ) = (k : ℝ) := by
    push_cast
    ring
  rw [hreal]
  rfl

lemma hasDerivAt_centeredCoeffWeightedPhi (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (centeredCoeffWeightedPhi N)
      (∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        centeredCoeffPhiDeriv k s) s := by
  unfold centeredCoeffWeightedPhi
  apply HasDerivAt.fun_sum
  intro k hk
  have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
  have h := (hasDerivAt_centeredCoeffPhi k hk2 hs).const_mul
    (kappaComplex N ((k : ℤ) - (N : ℤ)))
  rwa [← centeredCoeffPhiDeriv_eq k hk2 hs] at h

noncomputable def centeredCoeffWeightedPhiDeriv (N : ℕ) (s : ℂ) : ℂ :=
  deriv (centeredCoeffWeightedPhi N) s

lemma centeredCoeffWeightedPhiDeriv_eq (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    centeredCoeffWeightedPhiDeriv N s = centeredResiduePhiDeriv N s := by
  have hfun : centeredCoeffWeightedPhi N = centeredResiduePhiExt N :=
    funext (centeredCoeffWeightedPhi_eq N)
  unfold centeredCoeffWeightedPhiDeriv
  rw [hfun]
  exact deriv_centeredResiduePhiExt_eq N hs

lemma centeredCoeffWeightedPhiDeriv_eq_sum (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    centeredCoeffWeightedPhiDeriv N s =
      ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        centeredCoeffPhiDeriv k s :=
  (hasDerivAt_centeredCoeffWeightedPhi N hs).deriv

noncomputable def centeredCoeffWeightedResidue (N : ℕ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    centeredCoeffPhiResidue N k

lemma centeredCoeffWeightedResidue_eq_explicit_add_sums (N : ℕ) :
    centeredCoeffWeightedResidue N =
      -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) *
          centeredCoeffWeightedPhi N 2
      + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) *
          centeredCoeffWeightedPhiDeriv N 2
      + (g0 : ℂ) * centeredCoeffWeightedPhi N 1
      + (-(constC3 : ℂ) * (M1U (paramP N : ℝ))) *
          centeredCoeffWeightedPhiDeriv N 1
      + (∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
            centeredCoeffWeightedPhi N (1 + ρ))
      + (∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
            centeredCoeffWeightedPhi N ρ) := by
  have hpoint : ∀ k : ℕ,
      kappaComplex N ((k : ℤ) - (N : ℤ)) * centeredCoeffPhiResidue N k =
        -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) *
          (kappaComplex N ((k : ℤ) - (N : ℤ)) * centeredCoeffPhi k 2)
      + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) *
          (kappaComplex N ((k : ℤ) - (N : ℤ)) * centeredCoeffPhiDeriv k 2)
      + (g0 : ℂ) * (kappaComplex N ((k : ℤ) - (N : ℤ)) * centeredCoeffPhi k 1)
      + (-(constC3 : ℂ) * (M1U (paramP N : ℝ))) *
          (kappaComplex N ((k : ℤ) - (N : ℤ)) * centeredCoeffPhiDeriv k 1)
      + (∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
            (kappaComplex N ((k : ℤ) - (N : ℤ)) * centeredCoeffPhi k (1 + ρ)))
      + (∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
            (kappaComplex N ((k : ℤ) - (N : ℤ)) * centeredCoeffPhi k ρ)) := by
    intro k
    unfold centeredCoeffPhiResidue
    simp only [mul_add, Finset.mul_sum]
    ring
  unfold centeredCoeffWeightedResidue
  simp_rw [hpoint]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := centeredCoeffK N) (t := zetaZeros)
    (f := fun k ρ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
      (kappaComplex N ((k : ℤ) - (N : ℤ)) * centeredCoeffPhi k ρ))]
  rw [centeredCoeffWeightedPhiDeriv_eq_sum N (by norm_num : (2 : ℂ) ≠ 0),
    centeredCoeffWeightedPhiDeriv_eq_sum N (by norm_num : (1 : ℂ) ≠ 0)]
  unfold centeredCoeffWeightedPhi
  simp only [← Finset.mul_sum]

lemma centeredCoeffWeightedResidue_eq (N : ℕ) :
    centeredCoeffWeightedResidue N =
      centeredExplicitResidue N + centeredR1 N + centeredRhoResidue N := by
  rw [centeredCoeffWeightedResidue_eq_explicit_add_sums]
  simp_rw [centeredCoeffWeightedPhi_eq,
    centeredCoeffWeightedPhiDeriv_eq N (by norm_num : (2 : ℂ) ≠ 0),
    centeredCoeffWeightedPhiDeriv_eq N (by norm_num : (1 : ℂ) ≠ 0)]
  unfold centeredExplicitResidue centeredR1 centeredRhoResidue
  ring

theorem centeredCoeffWeightedResidue_sub_R1_o_of_NL :
    Tendsto (fun N : ℕ => ‖centeredCoeffWeightedResidue N - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hnon := centeredNonR1_residue_o_of_NL
  have hzero := centeredR1_sub_R1_o_of_NL
  refine squeeze_zero_norm' (a := fun N : ℕ =>
    ‖centeredExplicitResidue N + centeredRhoResidue N‖ / ((N : ℝ) / logN N) +
      ‖centeredR1 N - R1 N‖ / ((N : ℝ) / logN N)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden.le)]
    calc
      _ ≤ (‖centeredExplicitResidue N + centeredRhoResidue N‖ + ‖centeredR1 N - R1 N‖) /
          ((N : ℝ) / logN N) := by
        apply div_le_div_of_nonneg_right _ hden.le
        rw [centeredCoeffWeightedResidue_eq]
        calc
          _ = ‖centeredExplicitResidue N + centeredRhoResidue N + (centeredR1 N - R1 N)‖ :=
            congrArg norm (by ring)
          _ ≤ _ := norm_add_le (centeredExplicitResidue N + centeredRhoResidue N)
            (centeredR1 N - R1 N)
      _ = _ := by ring
  · simpa only [zero_add] using hnon.add hzero

noncomputable def centeredCoeffWeightedContour (N : ℕ) (a b T : ℝ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    rectBoundary (fun s => tildeD31 N s * centeredCoeffPhi k s) a b T

lemma centeredCoeffWeightedContour_eq (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    centeredCoeffWeightedContour N a b T =
      rectBoundary (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) a b T := by
  norm_num at h2 h1
  simp only [Complex.add_re, Complex.one_re] at h1ρ
  let S : Set ℂ := {s : ℂ | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧
    (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)}
  have hbot : ∀ x ∈ Set.uIcc a b, (x : ℂ) + (-T) * I ∈ S := by
    intro x hx
    have him : ((x : ℂ) + (-T) * I).im = -T := by simp
    simp only [S, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      norm_num at this
      linarith [h2.2.2]
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      norm_num at this
      linarith [h1.2.2]
    · intro z hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(hρ z hm).2.2.1]
    · intro z hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(h1ρ z hm).2.2.1]
  have htop : ∀ x ∈ Set.uIcc a b, (x : ℂ) + T * I ∈ S := by
    intro x hx
    have him : ((x : ℂ) + T * I).im = T := by simp
    simp only [S, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      norm_num at this
      linarith [h2.2.2]
    · intro h
      have := congrArg Complex.im h
      rw [him] at this
      norm_num at this
      linarith [h1.2.2]
    · intro z hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(hρ z hm).2.2.2]
    · intro z hm h
      have := congrArg Complex.im h
      rw [him] at this
      linarith [(h1ρ z hm).2.2.2]
  have hright : ∀ t ∈ Set.uIcc (-T) T, (b : ℂ) + t * I ∈ S := by
    intro t ht
    have hre : ((b : ℂ) + t * I).re = b := by simp
    simp only [S, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
      linarith [h2.2.1]
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
      linarith [h1.2.1]
    · intro z hm h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [(hρ z hm).2.1]
    · intro z hm h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
      linarith [(h1ρ z hm).2.1]
  have hleft : ∀ t ∈ Set.uIcc (-T) T, (a : ℂ) + t * I ∈ S := by
    intro t ht
    have hre : ((a : ℂ) + t * I).re = a := by simp
    simp only [S, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
      linarith [h2.1]
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
      linarith [h1.1]
    · intro z hm h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [(hρ z hm).1]
    · intro z hm h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
      linarith [(h1ρ z hm).1]
  have hI : ∀ k ∈ centeredCoeffK N,
      IntervalIntegrable (fun x : ℝ => tildeD31 N (x + (-T) * I) * centeredCoeffPhi k (x + (-T) * I)) volume a b ∧
      IntervalIntegrable (fun x : ℝ => tildeD31 N (x + T * I) * centeredCoeffPhi k (x + T * I)) volume a b ∧
      IntervalIntegrable (fun t : ℝ => tildeD31 N (b + t * I) * centeredCoeffPhi k (b + t * I)) volume (-T) T ∧
      IntervalIntegrable (fun t : ℝ => tildeD31 N (a + t * I) * centeredCoeffPhi k (a + t * I)) volume (-T) T :=
    fun k hk => rectBoundary_edge_integrable
      (fun s => tildeD31 N s * centeredCoeffPhi k s) a b T S
      (continuousOn_tildeD31_coefficientPhi N k) hbot htop hright hleft
  unfold centeredCoeffWeightedContour
  calc
    _ = ∑ k ∈ centeredCoeffK N,
        rectBoundary (fun s => kappaComplex N ((k : ℤ) - (N : ℤ)) *
          (tildeD31 N s * centeredCoeffPhi k s)) a b T := by
      apply Finset.sum_congr rfl
      intro k hk
      simpa only [smul_eq_mul] using
        (rectBoundary_smul (kappaComplex N ((k : ℤ) - (N : ℤ)))
          (fun s => tildeD31 N s * centeredCoeffPhi k s) a b T).symm
    _ = rectBoundary (fun s => ∑ k ∈ centeredCoeffK N,
        kappaComplex N ((k : ℤ) - (N : ℤ)) *
          (tildeD31 N s * centeredCoeffPhi k s)) a b T := by
      rw [rectBoundary_finset_sum (centeredCoeffK N)
        (fun k s => kappaComplex N ((k : ℤ) - (N : ℤ)) *
          (tildeD31 N s * centeredCoeffPhi k s)) a b T
        (fun k hk => (hI k hk).1.const_mul _)
        (fun k hk => (hI k hk).2.1.const_mul _)
        (fun k hk => (hI k hk).2.2.1.const_mul _)
        (fun k hk => (hI k hk).2.2.2.const_mul _)]
    _ = _ := by
      apply rectBoundary_congr <;> intro s hs <;>
        unfold centeredCoeffWeightedPhi <;> rw [Finset.mul_sum] <;>
        apply Finset.sum_congr rfl <;> intro k hk <;> ring

lemma centeredCoeffWeightedTildeVert_eq (N : ℕ) {b T : ℝ}
    (hb2 : 2 < b) (hb1 : 1 < b)
    (hρ : ∀ ρ ∈ zetaZeros, ρ.re < b)
    (h1ρ : ∀ ρ ∈ zetaZeros, (1 + ρ).re < b) :
    (∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
      vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s) b T) =
      vertSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) b T := by
  simp only [Complex.add_re, Complex.one_re] at h1ρ
  let S : Set ℂ := {s : ℂ | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧
    (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)}
  have hright : ∀ t ∈ Set.uIcc (-T) T, (b : ℂ) + t * I ∈ S := by
    intro t ht
    have hre : ((b : ℂ) + t * I).re = b := by simp
    simp only [S, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
      linarith [hb2]
    · intro h
      have := congrArg Complex.re h
      rw [hre] at this
      norm_num at this
      linarith [hb1]
    · intro z hm h
      have := congrArg Complex.re h
      rw [hre] at this
      linarith [hρ z hm]
    · intro z hm h
      have := congrArg Complex.re h
      rw [hre, Complex.add_re, Complex.one_re] at this
      linarith [h1ρ z hm]
  have hI : ∀ k ∈ centeredCoeffK N, IntervalIntegrable
      (fun t : ℝ => kappaComplex N ((k : ℤ) - (N : ℤ)) *
        (tildeD31 N ((b : ℂ) + t * I) * centeredCoeffPhi k ((b : ℂ) + t * I)))
        volume (-T) T := by
    intro k hk
    have hmap : Continuous (fun t : ℝ => (b : ℂ) + t * I) := by fun_prop
    have hcont : ContinuousOn (fun t : ℝ =>
        tildeD31 N ((b : ℂ) + t * I) * centeredCoeffPhi k ((b : ℂ) + t * I))
        (Set.uIcc (-T) T) :=
      (continuousOn_tildeD31_coefficientPhi N k).comp hmap.continuousOn
        (fun t ht => hright t ht)
    exact hcont.intervalIntegrable.const_mul _
  have hvertSmul (c : ℂ) (f : ℂ → ℂ) :
      vertSeg (fun s => c * f s) b T = c * vertSeg f b T := by
    simp only [vertSeg, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [← hvertSmul]
  rw [← vertSeg_finset_sum (centeredCoeffK N)
    (fun k s => kappaComplex N ((k : ℤ) - (N : ℤ)) *
      (tildeD31 N s * centeredCoeffPhi k s)) b T hI]
  congr 1
  funext s
  unfold centeredCoeffWeightedPhi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma centeredCoeffWeightedD31Vert_eq (N : ℕ) {c T : ℝ} (hc : 0 < c) :
    (∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
      centeredPerronVert N k c T) =
      vertSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) c T := by
  have hM : ∀ k ∈ centeredCoeffK N, 2 ≤ k := by
    intro k hk
    exact (Finset.mem_filter.mp hk).2
  have hI : ∀ k ∈ centeredCoeffK N, IntervalIntegrable
      (fun t : ℝ => kappaComplex N ((k : ℤ) - (N : ℤ)) *
        (D31 N ((c : ℂ) + t * I) * centeredCoeffPhi k ((c : ℂ) + t * I)))
        volume (-T) T := by
    intro k hk
    have hedge : Continuous (fun t : ℝ => (c : ℂ) + t * I) := by fun_prop
    have hcont : Continuous (fun t : ℝ =>
        D31 N ((c : ℂ) + t * I) * centeredCoeffPhi k ((c : ℂ) + t * I)) :=
      ((differentiable_D31 N).continuous.mul (continuous_centeredCoeffPhi k)).comp hedge
    exact (hcont.const_mul (kappaComplex N ((k : ℤ) - (N : ℤ)))).intervalIntegrable
      (μ := volume) (-T) T
  have hvertSmul (d : ℂ) (f : ℂ → ℂ) :
      vertSeg (fun s => d * f s) c T = d * vertSeg f c T := by
    simp only [vertSeg, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul]
    ring
  calc
    (∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        centeredPerronVert N k c T) =
        ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
          vertSeg (fun s => D31 N s * centeredCoeffPhi k s) c T := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [centeredPerronVert_eq_vertSeg_of_pos N k (hM k hk) hc T]
    _ = ∑ k ∈ centeredCoeffK N,
        vertSeg (fun s => kappaComplex N ((k : ℤ) - (N : ℤ)) *
          (D31 N s * centeredCoeffPhi k s)) c T := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hvertSmul]
    _ = vertSeg (fun s => ∑ k ∈ centeredCoeffK N,
        kappaComplex N ((k : ℤ) - (N : ℤ)) *
          (D31 N s * centeredCoeffPhi k s)) c T :=
      (vertSeg_finset_sum (centeredCoeffK N)
        (fun k s => kappaComplex N ((k : ℤ) - (N : ℤ)) *
          (D31 N s * centeredCoeffPhi k s)) c T hI).symm
    _ = vertSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) c T := by
      congr 1
      funext s
      unfold centeredCoeffWeightedPhi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

lemma centeredCoeffWeightedVerticalDifference_eq (N : ℕ) {c T : ℝ}
    (hc : 0 < c) (hc2 : 2 < c)
    (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1) :
    (1 / (2 * Real.pi * Complex.I : ℂ)) *
        ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
          (centeredPerronVert N k c T -
            vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s) c T) =
      (vertSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) c T -
        vertSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) c T) /
          (2 * Real.pi * Complex.I : ℂ) := by
  have hb1 : 1 < c := by linarith
  have hρ : ∀ ρ ∈ zetaZeros, ρ.re < c := by
    intro ρ hρm
    linarith [(hZ ρ hρm).2]
  have h1ρ : ∀ ρ ∈ zetaZeros, (1 + ρ).re < c := by
    intro ρ hρm
    simp only [Complex.add_re, Complex.one_re]
    linarith [(hZ ρ hρm).2]
  have hsum :
      (∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        (centeredPerronVert N k c T -
          vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s) c T)) =
      (∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
          centeredPerronVert N k c T) -
        ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
          vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s) c T := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsum]
  rw [centeredCoeffWeightedD31Vert_eq N hc,
    centeredCoeffWeightedTildeVert_eq N hc2 hb1 hρ h1ρ]
  ring

lemma centeredCoeffWeightedVerticalDifference_eq_contour (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    (vertSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) b T -
        vertSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) b T) /
          (2 * Real.pi * Complex.I : ℂ) =
      (vertSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) a T -
        vertSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) a T) /
          (2 * Real.pi * Complex.I : ℂ) +
      (horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) T a b -
        horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) T a b) /
          (2 * Real.pi * Complex.I : ℂ) -
      (horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) (-T) a b -
        horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) (-T) a b) /
          (2 * Real.pi * Complex.I : ℂ) -
      centeredCoeffWeightedResidue N := by
  have h := centeredTildeD31_perron_error_identity N h2 h1 hρ h1ρ
  rw [← centeredCoeffWeightedResidue_eq N] at h
  simp_rw [← centeredCoeffWeightedPhi_eq N] at h
  linear_combination -h

lemma D31_summand_norm_le_of_zero_le_re (N a b : ℕ) (hN : 1 < N)
    (ha1 : 1 ≤ a) (haN : a ≤ N) (hb1 : 1 ≤ b) (hbN : b ≤ N)
    (s : ℂ) (hs : 0 ≤ s.re) :
    ‖(vaughanLambda3 N a : ℂ) * rhoWeight N b * ((a + b : ℕ) : ℂ) ^ (-s)‖
      ≤ (a.divisors.card : ℝ) * Real.log ((N : ℝ) + 1) := by
  have hLpos : 0 < Real.log ((N : ℝ) + 1) :=
    Real.log_pos (by linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN.le])
  have hLambda : ‖(vaughanLambda3 N a : ℂ)‖ ≤
      (a.divisors.card : ℝ) * Real.log ((N : ℝ) + 1) := by
    have h0 : ‖(vaughanLambda3 N a : ℂ)‖ ≤
        (a.divisors.card : ℝ) * Real.log (((a + 1 : ℕ)) : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact vaughanLambda3_bound N a
    have h1 : Real.log (((a + 1 : ℕ)) : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
      apply Real.log_le_log
      · positivity
      · have haN' : (a : ℝ) ≤ (N : ℝ) := by exact_mod_cast haN
        push_cast
        linarith
    exact h0.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hRho : ‖rhoWeight N b‖ ≤ 1 := abs_rhoWeight_le_one N b hb1 hbN hN
  have hbase1 : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + b)
  have hCpow : ‖((a + b : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [show ((a + b : ℕ) : ℂ) = (((a + b : ℕ) : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hbase1 (by simpa using neg_nonpos.mpr hs)
  calc
    ‖(vaughanLambda3 N a : ℂ) * rhoWeight N b * ((a + b : ℕ) : ℂ) ^ (-s)‖ =
        ‖(vaughanLambda3 N a : ℂ)‖ * ‖rhoWeight N b‖ * ‖((a + b : ℕ) : ℂ) ^ (-s)‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ (((a.divisors.card : ℝ) * Real.log ((N : ℝ) + 1)) * 1) *
        ‖((a + b : ℕ) : ℂ) ^ (-s)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hLambda hRho (norm_nonneg _) (mul_nonneg (by positivity) hLpos.le))
        (norm_nonneg _)
    _ ≤ (((a.divisors.card : ℝ) * Real.log ((N : ℝ) + 1)) * 1) * 1 :=
      mul_le_mul_of_nonneg_left hCpow (mul_nonneg (mul_nonneg (by positivity) hLpos.le) (by norm_num))
    _ = _ := by ring

lemma D31_norm_le_of_zero_le_re (N : ℕ) (hN : 1 < N) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖D31 N s‖ ≤ (N : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) *
      (1 + Real.log ((N : ℝ) + 1)) := by
  have hsum : ‖D31 N s‖ ≤ ∑ p ∈ D31Idx N,
      (p.1.divisors.card : ℝ) * Real.log ((N : ℝ) + 1) := by
    unfold D31
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_Icc] at ha hb
    exact D31_summand_norm_le_of_zero_le_re N a b hN ha.1 ha.2 hb.1 hb.2 s hs
  have hfac : (∑ p ∈ D31Idx N,
      (p.1.divisors.card : ℝ) * Real.log ((N : ℝ) + 1)) =
      Real.log ((N : ℝ) + 1) *
        (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)) * (N : ℝ) := by
    rw [show D31Idx N = (Finset.Icc 1 N).product (Finset.Icc 1 N) from rfl]
    calc
      _ = ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
          (a.divisors.card : ℝ) * Real.log ((N : ℝ) + 1) :=
        Finset.sum_product' (Finset.Icc 1 N) (Finset.Icc 1 N)
          (fun a b : ℕ => (a.divisors.card : ℝ) * Real.log ((N : ℝ) + 1))
      _ = ∑ a ∈ Finset.Icc 1 N, (N : ℝ) *
          ((a.divisors.card : ℝ) * Real.log ((N : ℝ) + 1)) := by simp
      _ = (N : ℝ) * (∑ a ∈ Finset.Icc 1 N, (a.divisors.card : ℝ)) *
          Real.log ((N : ℝ) + 1) := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ = _ := by ring
  have hA : (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)) ≤
      (N : ℝ) * (1 + Real.log ((N : ℝ) + 1)) := by
    have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]
      omega
    have hzero : ∀ m ∈ Finset.range (N + 1), m ∉ Finset.Icc 1 N →
        (m.divisors.card : ℝ) = 0 := by
      intro m hm hnot
      have hm0 : m = 0 := by
        rw [Finset.mem_range] at hm
        by_contra hne
        exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      simp [hm0]
    have heq : (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)) =
        ∑ m ∈ Finset.range (N + 1), (m.divisors.card : ℝ) :=
      Finset.sum_subset hsub hzero
    rw [heq]
    simpa only [Nat.cast_add, Nat.cast_one] using sum_tau_le N
  have hLnonneg : 0 ≤ Real.log ((N : ℝ) + 1) := by
    apply Real.log_nonneg
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  calc
    ‖D31 N s‖ ≤ _ := hsum
    _ = _ := hfac
    _ ≤ Real.log ((N : ℝ) + 1) *
        ((N : ℝ) * (1 + Real.log ((N : ℝ) + 1))) * (N : ℝ) := by
      gcongr
    _ = _ := by ring

lemma centeredCoeffWeightedPhi_moment_le (N : ℕ) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) {b : ℝ}
    (hb2 : 2 ≤ b) (hb3 : b ≤ 3) :
    (∑ k ∈ centeredCoeffK N,
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ((k : ℝ) + 1 / 2) ^ b) ≤
      432 * paramP N * (N : ℝ) ^ (b + 1) *
        (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbase : (∑ k ∈ centeredCoeffK N,
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ / ((k : ℝ) - 1 / 2)) ≤
      8 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
    rw [centeredCoeff_sum_eq_Icc_real N
      (fun k => ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ / ((k : ℝ) - 1 / 2))
      (fun k => |kappa N k| / (((N : ℝ) + (k : ℝ)) - 1 / 2))]
    · exact centered_weighted_kappa_sum_le N hN hP
    · intro k hk
      rw [kappaComplex_eq_kappa]
      simp only [Complex.norm_real, Real.norm_eq_abs]
      congr 2
      push_cast
      ring
  have hpoint : ∀ k ∈ centeredCoeffK N,
      ((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2) ^ b ≤
        54 * (N : ℝ) ^ (b + 1) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    have hkrange : k < 2 * N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk2NR : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * N)
    have hleft : (k : ℝ) - 1 / 2 ≤ 2 * (N : ℝ) := by linarith
    have hright : (k : ℝ) + 1 / 2 ≤ 3 * (N : ℝ) := by linarith
    have hbase0 : (0 : ℝ) ≤ (k : ℝ) + 1 / 2 := by linarith
    have hrpow : ((k : ℝ) + 1 / 2) ^ b ≤ (3 * (N : ℝ)) ^ b :=
      Real.rpow_le_rpow hbase0 hright (by linarith)
    have h3 : (3 : ℝ) ^ b ≤ 27 := by
      calc
        _ ≤ (3 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hb3
        _ = 27 := by norm_num
    calc
      ((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2) ^ b ≤
          (2 * (N : ℝ)) * (3 * (N : ℝ)) ^ b :=
        mul_le_mul hleft hrpow (Real.rpow_nonneg hbase0 b) (by positivity)
      _ = (2 * (3 : ℝ) ^ b) * (N : ℝ) ^ b * (N : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)]
        ring
      _ = (2 * (3 : ℝ) ^ b) * (N : ℝ) ^ (b + 1) := by
        rw [Real.rpow_add hNpos, Real.rpow_one]
        ring
      _ ≤ 54 * (N : ℝ) ^ (b + 1) := by
        gcongr
        nlinarith [h3]
  calc
    _ = ∑ k ∈ centeredCoeffK N,
        (‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ / ((k : ℝ) - 1 / 2)) *
          (((k : ℝ) - 1 / 2) * ((k : ℝ) + 1 / 2) ^ b) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hden : (k : ℝ) - 1 / 2 ≠ 0 := by linarith
      have hden' : (k : ℝ) * 2 - 1 ≠ 0 := by linarith
      field_simp [hden, hden']
    _ ≤ ∑ k ∈ centeredCoeffK N,
        (‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ / ((k : ℝ) - 1 / 2)) *
          (54 * (N : ℝ) ^ (b + 1)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      exact mul_le_mul_of_nonneg_left (hpoint k hk)
        (div_nonneg (norm_nonneg _) (by
          have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith))
    _ = (∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ / ((k : ℝ) - 1 / 2)) *
          (54 * (N : ℝ) ^ (b + 1)) := by rw [Finset.sum_mul]
    _ ≤ (8 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ))) *
        (54 * (N : ℝ) ^ (b + 1)) :=
      mul_le_mul_of_nonneg_right hbase
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
    _ = _ := by ring

lemma centeredCoeffWeightedPhi_norm_le_high_line (N : ℕ) {x T : ℝ}
    (hT : 0 < T) {b : ℝ} (hb : 2 ≤ b) (hxb : x ≤ b) :
    ‖centeredCoeffWeightedPhi N ((x : ℂ) + T * Complex.I)‖ ≤
      (2 / T) * ∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ((k : ℝ) + 1 / 2) ^ b := by
  unfold centeredCoeffWeightedPhi
  calc
    _ ≤ ∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
          (2 * ((k : ℝ) + 1 / 2) ^ b / T) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (centeredCoeffPhi_norm_le_high_line k (Finset.mem_filter.mp hk).2 hT
          (by linarith) hxb) (norm_nonneg _)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

lemma centeredCoeffWeightedPhi_norm_le_high_line_abs (N : ℕ) {x T : ℝ}
    (hT : T ≠ 0) {b : ℝ} (hb : 2 ≤ b) (hxb : x ≤ b) :
    ‖centeredCoeffWeightedPhi N ((x : ℂ) + T * Complex.I)‖ ≤
      (2 / |T|) * ∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ((k : ℝ) + 1 / 2) ^ b := by
  unfold centeredCoeffWeightedPhi
  calc
    _ ≤ ∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
          (2 * ((k : ℝ) + 1 / 2) ^ b / |T|) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (centeredCoeffPhi_norm_le_high_line_abs k (Finset.mem_filter.mp hk).2 hT
          (by linarith) hxb) (norm_nonneg _)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

lemma centeredCoeffWeightedPhi_horizSeg_norm_le_high_line (N : ℕ) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ))
    {x y T b : ℝ} (hT : 0 < T) (hb2 : 2 ≤ b) (hb3 : b ≤ 3)
    (hxy : x ≤ y) (hyb : y ≤ b) :
    ‖horizSeg (centeredCoeffWeightedPhi N) T x y‖ ≤
      864 * paramP N * (N : ℝ) ^ (b + 1) *
        (1 + Real.log ((N + 1 : ℕ) : ℝ)) * (y - x) / T := by
  have hmoment := centeredCoeffWeightedPhi_moment_le N hN hP hb2 hb3
  unfold horizSeg
  calc
    _ ≤ ((2 / T) * ∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ((k : ℝ) + 1 / 2) ^ b) *
          |y - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht =>
        centeredCoeffWeightedPhi_norm_le_high_line N hT hb2 (by
          rw [Set.uIoc_of_le hxy] at ht
          exact ht.2.trans hyb))
    _ ≤ ((2 / T) * (432 * paramP N * (N : ℝ) ^ (b + 1) *
        (1 + Real.log ((N + 1 : ℕ) : ℝ)))) * |y - x| := by
      gcongr
    _ = _ := by
      rw [abs_of_nonneg (by linarith : 0 ≤ y - x)]
      ring

lemma D31_centeredCoeffWeightedPhi_horizSeg_norm_le_high_line
    (N : ℕ) (hN : 2 ≤ N) (hP : 2 * paramP N * paramP N ≤ (N : ℝ))
    {x y T b : ℝ} (hT : 0 < T) (hb2 : 2 ≤ b) (hb3 : b ≤ 3)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) T x y‖ ≤
      864 * paramP N * (N : ℝ) ^ (b + 3) * Real.log ((N : ℝ) + 1) *
        (1 + Real.log ((N : ℝ) + 1)) ^ 2 * (y - x) / T := by
  have hN1 : 1 < N := by omega
  have hfun : centeredCoeffWeightedPhi N = centeredResiduePhiExt N :=
    funext (centeredCoeffWeightedPhi_eq N)
  have hcont : Continuous (fun t : ℝ =>
      D31 N ((t : ℂ) + T * Complex.I) *
        centeredCoeffWeightedPhi N ((t : ℂ) + T * Complex.I)) := by
    rw [hfun]
    exact ((differentiable_D31 N).continuous.mul
      (continuous_centeredResiduePhiExt N)).comp (by fun_prop)
  have hmoment := centeredCoeffWeightedPhi_moment_le N hN hP hb2 hb3
  unfold horizSeg
  calc
    _ ≤ ((N : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) *
        (1 + Real.log ((N : ℝ) + 1)) *
        (864 * paramP N * (N : ℝ) ^ (b + 1) *
          (1 + Real.log ((N : ℝ) + 1)) / T)) * |y - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
        have htb : t ≤ b := by
          rw [Set.uIoc_of_le hxy] at ht
          exact ht.2.trans hyb
        rw [Set.uIoc_of_le hxy] at ht
        have hxt : x ≤ t := ht.1.le
        have hD := D31_norm_le_of_zero_le_re N hN1
          ((t : ℂ) + T * Complex.I) (by simpa using hx.trans hxt)
        have hΦ0 := centeredCoeffWeightedPhi_norm_le_high_line N hT hb2 htb
        have hΦ : ‖centeredCoeffWeightedPhi N ((t : ℂ) + T * Complex.I)‖ ≤
            864 * paramP N * (N : ℝ) ^ (b + 1) *
              (1 + Real.log ((N : ℝ) + 1)) / T := by
          have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_cast
          rw [hcast] at hmoment
          calc
            _ ≤ (2 / T) * ∑ k ∈ centeredCoeffK N,
                ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ((k : ℝ) + 1 / 2) ^ b := hΦ0
            _ ≤ (2 / T) * (432 * paramP N * (N : ℝ) ^ (b + 1) *
                (1 + Real.log ((N : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hmoment (by positivity)
            _ = _ := by ring
        calc
          _ = ‖D31 N ((t : ℂ) + T * Complex.I)‖ *
              ‖centeredCoeffWeightedPhi N ((t : ℂ) + T * Complex.I)‖ := norm_mul _ _
          _ ≤ ((N : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) *
              (1 + Real.log ((N : ℝ) + 1))) *
              (864 * paramP N * (N : ℝ) ^ (b + 1) *
                (1 + Real.log ((N : ℝ) + 1)) / T) :=
            mul_le_mul hD hΦ (norm_nonneg _) (by
              have hL : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by
                exact_mod_cast (by omega : 1 ≤ N + 1))
              positivity)
          _ ≤ _ := le_rfl)
    _ = _ := by
      rw [abs_of_nonneg (by linarith : 0 ≤ y - x)]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      simp only [Real.rpow_add hNpos]
      norm_num
      ring

lemma D31_centeredCoeffWeightedPhi_horizSeg_norm_le_high_line_abs
    (N : ℕ) (hN : 2 ≤ N) (hP : 2 * paramP N * paramP N ≤ (N : ℝ))
    {x y T b : ℝ} (hT : T ≠ 0) (hb2 : 2 ≤ b) (hb3 : b ≤ 3)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) T x y‖ ≤
      864 * paramP N * (N : ℝ) ^ (b + 3) * Real.log ((N : ℝ) + 1) *
        (1 + Real.log ((N : ℝ) + 1)) ^ 2 * (y - x) / |T| := by
  have hN1 : 1 < N := by omega
  have hTabs : 0 < |T| := abs_pos.mpr hT
  have hfun : centeredCoeffWeightedPhi N = centeredResiduePhiExt N :=
    funext (centeredCoeffWeightedPhi_eq N)
  have hcont : Continuous (fun t : ℝ =>
      D31 N ((t : ℂ) + T * Complex.I) *
        centeredCoeffWeightedPhi N ((t : ℂ) + T * Complex.I)) := by
    rw [hfun]
    exact ((differentiable_D31 N).continuous.mul
      (continuous_centeredResiduePhiExt N)).comp (by fun_prop)
  have hmoment := centeredCoeffWeightedPhi_moment_le N hN hP hb2 hb3
  unfold horizSeg
  calc
    _ ≤ ((N : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) *
        (1 + Real.log ((N : ℝ) + 1)) *
        (864 * paramP N * (N : ℝ) ^ (b + 1) *
          (1 + Real.log ((N : ℝ) + 1)) / |T|)) * |y - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => by
        have htb : t ≤ b := by
          rw [Set.uIoc_of_le hxy] at ht
          exact ht.2.trans hyb
        rw [Set.uIoc_of_le hxy] at ht
        have hxt : x ≤ t := ht.1.le
        have hD := D31_norm_le_of_zero_le_re N hN1
          ((t : ℂ) + T * Complex.I) (by simpa using hx.trans hxt)
        have hΦ0 := centeredCoeffWeightedPhi_norm_le_high_line_abs N hT hb2 htb
        have hΦ : ‖centeredCoeffWeightedPhi N ((t : ℂ) + T * Complex.I)‖ ≤
            864 * paramP N * (N : ℝ) ^ (b + 1) *
              (1 + Real.log ((N : ℝ) + 1)) / |T| := by
          have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_cast
          rw [hcast] at hmoment
          calc
            _ ≤ (2 / |T|) * ∑ k ∈ centeredCoeffK N,
                ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ((k : ℝ) + 1 / 2) ^ b := hΦ0
            _ ≤ (2 / |T|) * (432 * paramP N * (N : ℝ) ^ (b + 1) *
                (1 + Real.log ((N : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hmoment (by positivity)
            _ = _ := by ring
        calc
          _ = ‖D31 N ((t : ℂ) + T * Complex.I)‖ *
              ‖centeredCoeffWeightedPhi N ((t : ℂ) + T * Complex.I)‖ := norm_mul _ _
          _ ≤ ((N : ℝ) ^ 2 * Real.log ((N : ℝ) + 1) *
              (1 + Real.log ((N : ℝ) + 1))) *
              (864 * paramP N * (N : ℝ) ^ (b + 1) *
                (1 + Real.log ((N : ℝ) + 1)) / |T|) :=
            mul_le_mul hD hΦ (norm_nonneg _) (by
              have hL : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by
                exact_mod_cast (by omega : 1 ≤ N + 1))
              positivity)
          _ ≤ _ := le_rfl)
    _ = _ := by
      rw [abs_of_nonneg (by linarith : 0 ≤ y - x)]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      simp only [Real.rpow_add hNpos]
      norm_num
      ring

theorem D31_centeredCoeffWeightedPhi_of_height_normalized_tendsto_zero
    (T : ℕ → ℝ) (hTeq : ∀ N : ℕ, 1 ≤ N → |T N| = (N : ℝ) ^ (4 + perronEps N))
    (hTne : ∀ N : ℕ, 1 ≤ N → T N ≠ 0) :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
        (T N) 0 (2 + perronEps N / 2)‖ /
        ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ =>
      46656 * (10 * Real.exp (-(1 / 4 : ℝ) *
        ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ))))))
      atTop (nhds 0) := by
    simpa using tendsto_perron_normalized_factor.const_mul (46656 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    have hN1 : 1 < N := hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : (0 : ℝ) < logN N := Real.log_pos (by exact_mod_cast hN1)
    exact div_nonneg (norm_nonneg _) (div_pos hNpos hLpos).le
  filter_upwards [eventually_perron_normalized_factor_bound,
    eventually_perronEps_pos, eventually_perronEps_lt_one,
    eventually_two_mul_paramP_sq_lt,
    hLinf.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (2 : ℕ)] with N hfactor hepspos hepslt hP hL1 hN2
  have hN1 : 1 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  have hTne : T N ≠ 0 := hTne N (by omega)
  have hTabs : 0 < |T N| := abs_pos.mpr hTne
  have hden : (0 : ℝ) < (N : ℝ) / logN N := div_pos hNpos hLpos
  have hc2 : (2 : ℝ) ≤ 2 + perronEps N / 2 := by linarith
  have hc3 : (2 + perronEps N / 2 : ℝ) ≤ 3 := by linarith
  have hbound := D31_centeredCoeffWeightedPhi_horizSeg_norm_le_high_line_abs N
    (by omega : 2 ≤ N) hP.le hTne hc2 hc3 (by norm_num : (0 : ℝ) ≤ 0)
    (by linarith : (0 : ℝ) ≤ 2 + perronEps N / 2) le_rfl
  have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_cast
  have hfactor' : (1 + paramP N * (1 + Real.log ((N : ℝ) + 1)) ^ 2) *
      (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℝ) ≤
      10 * Real.exp (-(1 / 4 : ℝ) *
        ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ)))) := by
    simpa only [hcast] using hfactor
  have hratio : ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
        (T N) 0 (2 + perronEps N / 2)‖ /
        ((N : ℝ) / logN N) ≤
      864 * (2 + perronEps N / 2) * paramP N *
        (N : ℝ) ^ (-perronEps N / 2) * Real.log ((N : ℝ) + 1) *
        Real.log (N : ℝ) * (1 + Real.log ((N : ℝ) + 1)) ^ 2 := by
    simp only [logN]
    calc
      _ ≤ (864 * paramP N * (N : ℝ) ^ ((2 + perronEps N / 2) + 3) *
          Real.log ((N : ℝ) + 1) *
          (1 + Real.log ((N : ℝ) + 1)) ^ 2 *
          (2 + perronEps N / 2 - 0) /
          (|T N|)) / ((N : ℝ) / Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_right hbound hden.le
      _ = _ := by
        rw [hcast] at hfactor
        have hr : (N : ℝ) ^ ((2 + perronEps N / 2) + 3) /
            (|T N|) / (N : ℝ) =
            (N : ℝ) ^ (-perronEps N / 2) := by
          rw [hTeq N (by omega)]
          calc
            _ = (N : ℝ) ^ (((2 + perronEps N / 2) + 3) - (4 + perronEps N)) /
                (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_sub hNpos, Real.rpow_one]
            _ = (N : ℝ) ^ ((((2 + perronEps N / 2) + 3) - (4 + perronEps N)) - 1) :=
              (Real.rpow_sub hNpos _ 1).symm
            _ = _ := by congr 1; ring
        rw [div_div_eq_mul_div, div_eq_iff hNpos.ne']
        calc
          _ = 864 * (2 + perronEps N / 2) * paramP N *
              (Real.log ((N : ℝ) + 1)) *
              (1 + Real.log ((N : ℝ) + 1)) ^ 2 *
              ((N : ℝ) ^ ((2 + perronEps N / 2) + 3) /
                (|T N|) / (N : ℝ)) *
              Real.log (N : ℝ) * (N : ℝ) := by
            field_simp [hNpos.ne', hTabs.ne']
            ring
          _ = _ := by rw [hr]; ring
  have hlog : Real.log ((N : ℝ) + 1) ≤ 2 * Real.log (N : ℝ) := by
    have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
    calc
      _ ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlognonneg : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlogsq : (Real.log ((N : ℝ) + 1)) ^ 2 ≤
      (2 * Real.log (N : ℝ)) ^ 2 := pow_le_pow_left₀ hlognonneg hlog 2
  have hLadd : (1 + Real.log ((N : ℝ) + 1)) ^ 2 ≤
      (3 * Real.log (N : ℝ)) ^ 2 := by
    exact pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log ((N : ℝ) + 1))
      (by linarith) 2
  have hR : 0 ≤ (N : ℝ) ^ (-perronEps N / 2) :=
    Real.rpow_nonneg hNpos.le _
  have hPnonneg : 0 ≤ paramP N := (paramP_pos N).le
  have hPR : 0 ≤ paramP N * (N : ℝ) ^ (-perronEps N / 2) :=
    mul_nonneg hPnonneg hR
  have hFnonneg : 0 ≤ (1 + paramP N * (1 + Real.log ((N : ℝ) + 1)) ^ 2) *
      (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℝ) := by
    have hL5nonneg : 0 ≤ (Real.log (N : ℝ)) ^ (5 : ℝ) :=
      Real.rpow_nonneg hLpos.le _
    have hbase : 0 ≤ 1 + paramP N * (1 + Real.log ((N : ℝ) + 1)) ^ 2 := by
      positivity
    exact mul_nonneg (mul_nonneg hbase hR) hL5nonneg
  have hsmall : paramP N * (N : ℝ) ^ (-perronEps N / 2) *
      Real.log (N : ℝ) * Real.log ((N : ℝ) + 1) *
      (1 + Real.log ((N : ℝ) + 1)) ^ 2 ≤
      18 * ((1 + paramP N * (1 + Real.log ((N : ℝ) + 1)) ^ 2) *
        (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℝ)) := by
    have hL5cast : (Real.log (N : ℝ)) ^ (5 : ℕ) =
        (Real.log (N : ℝ)) ^ (5 : ℝ) := (Real.rpow_natCast _ 5).symm
    have hLle : Real.log (N : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) := by
      have h := Real.log_le_log (x := (N : ℝ)) hNpos
        (by linarith : (N : ℝ) ≤ (N : ℝ) + 1)
      linarith
    have hL2le : (Real.log (N : ℝ)) ^ 2 ≤
        (1 + Real.log ((N : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ hLpos.le hLle 2
    have hlogL : Real.log ((N : ℝ) + 1) * Real.log (N : ℝ) ≤
        2 * (Real.log (N : ℝ)) ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hlog hLpos.le
      simpa only [pow_two, mul_assoc] using h
    calc
      _ ≤ paramP N * (N : ℝ) ^ (-perronEps N / 2) *
          (2 * (Real.log (N : ℝ)) ^ 2) * (3 * Real.log (N : ℝ)) ^ 2 := by
        have h := mul_le_mul (mul_le_mul_of_nonneg_left hlogL hPR) hLadd
          (sq_nonneg (1 + Real.log ((N : ℝ) + 1))) (by positivity)
        simpa only [mul_assoc, mul_comm, mul_left_comm] using h
      _ = 18 * (paramP N * (N : ℝ) ^ (-perronEps N / 2) *
          (Real.log (N : ℝ)) ^ (4 : ℕ)) := by ring
      _ ≤ 18 * ((1 + paramP N * (1 + Real.log ((N : ℝ) + 1)) ^ 2) *
          (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℕ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hh : paramP N * (Real.log (N : ℝ)) ^ 2 ≤
            1 + paramP N * (1 + Real.log ((N : ℝ) + 1)) ^ 2 := by
          calc
            _ ≤ paramP N * (1 + Real.log ((N : ℝ) + 1)) ^ 2 :=
              mul_le_mul_of_nonneg_left hL2le hPnonneg
            _ ≤ _ := by linarith
        calc
          _ = ((paramP N * (Real.log (N : ℝ)) ^ 2) *
              (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ 2) := by ring
          _ ≤ ((paramP N * (Real.log (N : ℝ)) ^ 2) *
              (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℕ)) := by
            apply mul_le_mul_of_nonneg_left _
              (mul_nonneg (mul_nonneg hPnonneg (sq_nonneg _)) hR)
            exact pow_le_pow_right₀ hL1 (by norm_num : (2 : ℕ) ≤ 5)
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hh hR) (by positivity)
      _ = _ := by rw [hL5cast]
  calc
    _ ≤ 864 * (2 + perronEps N / 2) * paramP N *
        (N : ℝ) ^ (-perronEps N / 2) * Real.log ((N : ℝ) + 1) *
        Real.log (N : ℝ) * (1 + Real.log ((N : ℝ) + 1)) ^ 2 := hratio
    _ ≤ 864 * (2 + perronEps N / 2) *
        (18 * ((1 + paramP N * (1 + Real.log ((N : ℝ) + 1)) ^ 2) *
          (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℝ))) :=
      by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsmall
            (by linarith [hepspos] : (0 : ℝ) ≤ 2 + perronEps N / 2))
          (by norm_num : (0 : ℝ) ≤ 864)
        simpa only [mul_assoc, mul_comm, mul_left_comm] using h
    _ ≤ 864 * 3 *
        (18 * ((1 + paramP N * (1 + Real.log ((N : ℝ) + 1)) ^ 2) *
          (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℝ))) :=
      by
        have h := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc3
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) hFnonneg))
          (by norm_num : (0 : ℝ) ≤ 864)
        simpa only [mul_assoc, mul_comm, mul_left_comm] using h
    _ = 46656 * ((1 + paramP N * (1 + Real.log ((N : ℝ) + 1)) ^ 2) *
        (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor' (by norm_num)

theorem D31_centeredCoeffWeightedPhi_top_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖ /
        ((N : ℝ) / logN N)) atTop (nhds 0) := by
  exact D31_centeredCoeffWeightedPhi_of_height_normalized_tendsto_zero
    (fun N => (N : ℝ) ^ (4 + perronEps N))
    (fun N hN => by rw [abs_of_pos (Real.rpow_pos_of_pos
      (show (0 : ℝ) < (N : ℝ) by exact_mod_cast (show 0 < N by omega)) _)])
    (fun N hN => ne_of_gt (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (by omega)) _))

theorem D31_centeredCoeffWeightedPhi_bottom_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖ /
        ((N : ℝ) / logN N)) atTop (nhds 0) := by
  exact D31_centeredCoeffWeightedPhi_of_height_normalized_tendsto_zero
    (fun N => -((N : ℝ) ^ (4 + perronEps N)))
    (fun N hN => by
      rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos
        (show (0 : ℝ) < (N : ℝ) by exact_mod_cast (show 0 < N by omega)) _)])
    (fun N hN => by
      have hpos : (0 : ℝ) < (N : ℝ) ^ (4 + perronEps N) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
      exact ne_of_lt (neg_lt_zero.mpr hpos))

theorem tildeD31_centeredCoeffWeightedPhi_top_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 2‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  simpa only [centeredCoeffWeightedPhi_eq] using
    centeredHorizontal_truncation_positive_tendsto_div_NL

theorem tildeD31_centeredCoeffWeightedPhi_bottom_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 2‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  simpa only [centeredCoeffWeightedPhi_eq] using
    centeredHorizontal_truncation_negative_tendsto_div_NL

theorem tildeD31_centeredCoeffWeightedPhi_top_full_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖ /
        ((N : ℝ) / logN N)) atTop (nhds 0) := by
  simpa only [centeredCoeffWeightedPhi_eq] using
    centeredHorizontal_general_positive_tendsto_div_NL

theorem tildeD31_centeredCoeffWeightedPhi_bottom_full_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖ /
        ((N : ℝ) / logN N)) atTop (nhds 0) := by
  simpa only [centeredCoeffWeightedPhi_eq] using
    centeredHorizontal_general_negative_tendsto_div_NL

theorem D31_sub_tildeD31_centeredCoeffWeightedPhi_top_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖(horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2) -
        horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)) /
        ((N : ℝ) / logN N)‖) atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖ /
          ((N : ℝ) / logN N) +
        ‖horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖ /
          ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using D31_centeredCoeffWeightedPhi_top_normalized_tendsto_zero.add
      tildeD31_centeredCoeffWeightedPhi_top_full_normalized_tendsto_zero
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
  calc
    _ = ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2) -
        horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖ /
        ((N : ℝ) / logN N) := by
      rw [norm_div]
      congr 1
      simp [Complex.norm_div, Real.norm_eq_abs, abs_of_nonneg hLpos.le]
    _ ≤ (‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖ +
        ‖horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖) /
        ((N : ℝ) / logN N) := by
      exact div_le_div_of_nonneg_right (norm_sub_le _ _) hden.le
    _ = _ := by ring

theorem D31_sub_tildeD31_centeredCoeffWeightedPhi_bottom_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖(horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2) -
        horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)) /
        ((N : ℝ) / logN N)‖) atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖ /
          ((N : ℝ) / logN N) +
        ‖horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖ /
          ((N : ℝ) / logN N)) atTop (nhds 0) := by
    simpa using D31_centeredCoeffWeightedPhi_bottom_normalized_tendsto_zero.add
      tildeD31_centeredCoeffWeightedPhi_bottom_full_normalized_tendsto_zero
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
  calc
    _ = ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2) -
        horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖ /
        ((N : ℝ) / logN N) := by
      rw [norm_div]
      congr 1
      simp [Complex.norm_div, Real.norm_eq_abs, abs_of_nonneg hLpos.le]
    _ ≤ (‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖ +
        ‖horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖) /
        ((N : ℝ) / logN N) := by
      exact div_le_div_of_nonneg_right (norm_sub_le _ _) hden.le
    _ = _ := by ring

lemma centeredCoeffWeightedContour_normalized_sub_R1 (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    centeredCoeffWeightedContour N a b T / (2 * Real.pi * Complex.I) - R1 N =
      centeredExplicitResidue N + centeredRhoResidue N + (centeredR1 N - R1 N) := by
  have hinv : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  rw [centeredCoeffWeightedContour_eq N h2 h1 hρ h1ρ]
  have hfun : centeredCoeffWeightedPhi N = centeredResiduePhiExt N :=
    funext (centeredCoeffWeightedPhi_eq N)
  rw [hfun, centeredTildeD31_full_residue N h2 h1 hρ h1ρ]
  simp only [mul_div_cancel_left₀ _ hinv]
  unfold centeredExplicitResidue centeredRhoResidue centeredR1
  ring

theorem centeredCoeffWeightedContour_sub_R1_o_of_NL {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedContour N a b T / (2 * Real.pi * Complex.I) - R1 N‖ /
        ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hnon := centeredNonR1_residue_o_of_NL
  have hzero := centeredR1_sub_R1_o_of_NL
  refine squeeze_zero_norm' (a := fun N : ℕ =>
    ‖centeredExplicitResidue N + centeredRhoResidue N‖ / ((N : ℝ) / logN N) +
      ‖centeredR1 N - R1 N‖ / ((N : ℝ) / logN N)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
    rw [centeredCoeffWeightedContour_normalized_sub_R1 N h2 h1 hρ h1ρ,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden.le)]
    calc
      _ ≤ (‖centeredExplicitResidue N + centeredRhoResidue N‖ + ‖centeredR1 N - R1 N‖) /
          ((N : ℝ) / logN N) := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact norm_add_le _ _
      _ = _ := by ring
  · simpa only [zero_add] using hnon.add hzero

lemma centeredCoeffPhiTruncationBound_paper_normalized_uniform_two_N_of (N M : ℕ)
    (hN : 2 < N) (hM : 2 ≤ M) (hM2 : M ≤ 2 * N)
    (hepspos : 0 < perronEps N) (hepslt : perronEps N ≤ 1)
    (hL1 : 1 ≤ Real.log (N : ℝ))
    (hbound : centeredCoeffPhiTruncationBound N M (2 + perronEps N / 2)
        ((N : ℝ) ^ (4 + perronEps N)) ≤
      128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) /
            Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) +
        128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (3 / 2 : ℝ) ^ (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) - 1) *
          Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) :
    centeredCoeffPhiTruncationBound N M (2 + perronEps N / 2)
        ((N : ℝ) ^ (4 + perronEps N)) / ((N : ℝ) / Real.log (N : ℝ)) ≤
      1056 * centeredCoeffPhiTruncationConstant ^ 2 * (Real.log (N : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hden : 0 < (N : ℝ) / Real.log (N : ℝ) := div_pos hNpos hLpos
  have hMbase : (1 : ℝ) ≤ (M : ℝ) + 1 / 2 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hM2R : (M : ℝ) + 1 / 2 ≤ 5 / 2 * (N : ℝ) := by
    have : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hM2
    linarith
  have hexp : (2 + perronEps N / 2) - 1 ≤ 2 := by linarith
  have hQ : ((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) ≤
      (5 / 2 * (N : ℝ)) ^ (2 : ℝ) := by
    calc
      _ ≤ ((M : ℝ) + 1 / 2) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hMbase hexp
      _ ≤ _ := Real.rpow_le_rpow (by linarith) hM2R (by norm_num)
  have hQ' : ((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) ≤
      25 / 4 * (N : ℝ) ^ 2 := by
    calc
      _ ≤ (5 / 2 * (N : ℝ)) ^ (2 : ℝ) := hQ
      _ = _ := by norm_num [mul_pow]
  have hpow := paper_power_bounds_aux N N hN (by omega) le_rfl hepspos.le hepslt
  calc
    _ ≤ (128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) /
            Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) +
        128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (3 / 2 : ℝ) ^ (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) - 1) *
          Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) /
          ((N : ℝ) / Real.log (N : ℝ)) :=
      div_le_div_of_nonneg_right hbound hden.le
    _ ≤ 1056 * centeredCoeffPhiTruncationConstant ^ 2 * Real.log (N : ℝ) / (N : ℝ) := by
      have hS0 : 0 < Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) :=
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hNpos _)
      have hfrac : ((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) /
          Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) ≤ 25 / 4 := by
        calc
          _ ≤ (25 / 4 * (N : ℝ) ^ 2) /
              Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) :=
            div_le_div_of_nonneg_right hQ' hS0.le
          _ ≤ (25 / 4 * (N : ℝ) ^ 2) / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow.2.1
          _ = 25 / 4 := by field_simp
      have hES := rpow_three_halves_mul_sqrt_le_two hpow.2.2
      have hLn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) := by positivity
      calc
        _ = 128 * centeredCoeffPhiTruncationConstant ^ 2 *
              (((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) /
                Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) *
              (Real.log (N : ℝ) / (N : ℝ)) +
            128 * centeredCoeffPhiTruncationConstant ^ 2 *
              ((3 / 2 : ℝ) ^ (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) - 1) *
                Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) *
              (Real.log (N : ℝ) / (N : ℝ)) := by field_simp
        _ ≤ 128 * centeredCoeffPhiTruncationConstant ^ 2 * (25 / 4) *
              (Real.log (N : ℝ) / (N : ℝ)) +
            128 * centeredCoeffPhiTruncationConstant ^ 2 * 2 *
              (Real.log (N : ℝ) / (N : ℝ)) := by
          gcongr
        _ = _ := by ring
    _ = _ := by ring

lemma centeredCoeffPhiTruncationBound_paper_normalized_uniform_two_N (M : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ N : ℕ in atTop, M ≤ 2 * N →
      centeredCoeffPhiTruncationBound N M (2 + perronEps N / 2)
          ((N : ℝ) ^ (4 + perronEps N)) / ((N : ℝ) / Real.log (N : ℝ)) ≤
        1056 * centeredCoeffPhiTruncationConstant ^ 2 * (Real.log (N : ℝ) / (N : ℝ)) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (2 : ℕ), eventually_perronEps_pos,
    eventually_perronEps_lt_one, hLinf.eventually (eventually_ge_atTop (1 : ℝ)),
    centeredCoeffPhiTruncationBound_paper_eventually] with N hN hepspos hepslt hL1 hbound
  intro hM2
  exact centeredCoeffPhiTruncationBound_paper_normalized_uniform_two_N_of
    N M hN hM hM2 hepspos hepslt.le hL1 (hbound M hM)

lemma centeredCoeffPhi_tildeD31_truncation_normalized_uniform_two_N_of (N M : ℕ)
    (hN : 2 < N) (hM : 2 ≤ M) (hM2 : M ≤ 2 * N)
    (hepspos : 0 < perronEps N) (hepslt : perronEps N ≤ 1)
    (hL1 : 1 ≤ Real.log (N : ℝ))
    (hbound : centeredCoeffPhiTruncationBound N M (2 + perronEps N / 2)
        ((N : ℝ) ^ (4 + perronEps N)) ≤
      128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (((M : ℝ) + 1 / 2) ^ ((2 + perronEps N / 2) - 1) /
            Real.sqrt ((N : ℝ) ^ (4 + perronEps N))) +
        128 * centeredCoeffPhiTruncationConstant ^ 2 *
          (3 / 2 : ℝ) ^ (-Real.sqrt ((N : ℝ) ^ (4 + perronEps N)) - 1) *
          Real.sqrt ((N : ℝ) ^ (4 + perronEps N)))
    (hheight : ∀ ρ ∈ zetaZeros, 2 * |ρ.im| ≤ (N : ℝ) ^ (4 + perronEps N)) :
    ‖vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s)
        (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) -
      (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N M‖ /
        ((N : ℝ) / Real.log (N : ℝ)) ≤
      1056 * centeredCoeffPhiTruncationConstant ^ 2 * (Real.log (N : ℝ) / (N : ℝ)) := by
  have hpow := paper_power_bounds_aux N N hN (by omega) le_rfl hepspos.le hepslt
  have hT0 : 0 ≤ (N : ℝ) ^ (4 + perronEps N) := Real.rpow_nonneg (by positivity) _
  have hT4 : (4 : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) := by
    have hsq := Real.sq_sqrt hT0
    nlinarith [hpow.2.2]
  have huniform := centeredCoeffPhi_tildeD31_truncation_uniform N M hM
    (2 + perronEps N / 2) (by linarith) (by linarith)
    ((N : ℝ) ^ (4 + perronEps N)) hT4 hheight
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hden : 0 < (N : ℝ) / Real.log (N : ℝ) := div_pos hNpos hLpos
  exact (div_le_div_of_nonneg_right huniform hden.le).trans
    (centeredCoeffPhiTruncationBound_paper_normalized_uniform_two_N_of
      N M hN hM hM2 hepspos hepslt hL1 hbound)

lemma centeredCoeffPhi_tildeD31_truncation_normalized_uniform_two_N (M : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ N : ℕ in atTop, M ≤ 2 * N →
      ‖vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s)
          (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) -
        (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N M‖ /
          ((N : ℝ) / Real.log (N : ℝ)) ≤
        1056 * centeredCoeffPhiTruncationConstant ^ 2 * (Real.log (N : ℝ) / (N : ℝ)) := by
  have hT40 : ∀ᶠ N : ℕ in atTop, 40 ≤ (N : ℝ) ^ (4 + perronEps N) := by
    filter_upwards [eventually_gt_atTop (2 : ℕ), eventually_perronEps_pos]
      with N hN hepspos
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hN4nat : (81 : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
      have hNsq : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((N : ℝ) ^ 2 - 9)]
    calc
      (40 : ℝ) ≤ 81 := by norm_num
      _ ≤ (N : ℝ) ^ (4 : ℕ) := hN4nat
      _ = (N : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast N 4).symm
      _ ≤ (N : ℝ) ^ (4 + perronEps N) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop M,
    centeredCoeffPhiTruncationBound_paper_normalized_uniform_two_N M hM,
    centeredCoeffPhiTruncationBound_paper_eventually,
    eventually_zetaZeros_height_le hT40, eventually_perronEps_pos,
    eventually_perronEps_lt_one, eventually_gt_atTop (2 : ℕ),
    hLinf.eventually (eventually_ge_atTop (1 : ℝ))] with N hMN hnorm hbound hheight hepspos hepslt hN2 hL1
  intro _
  have hM2 : M ≤ 2 * N := by omega
  have hL1' : 1 ≤ Real.log (N : ℝ) := by
    simpa only [Function.comp_apply] using hL1
  exact centeredCoeffPhi_tildeD31_truncation_normalized_uniform_two_N_of
    N M hN2 hM hM2 hepspos hepslt.le hL1' (hbound M hM) hheight

noncomputable def centeredCoeffWeightedPaperVerticalRemainder (N : ℕ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    (vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) -
      (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N k)

lemma centeredCoeffWeightedPaperVerticalRemainder_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedPaperVerticalRemainder N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ =>
      33792 * centeredCoeffPhiTruncationConstant ^ 2 *
        (paramP N * Real.log (N : ℝ) ^ 4 / (N : ℝ))) atTop (nhds 0) := by
    simpa using tendsto_paramP_log4_div_N.const_mul
      (33792 * centeredCoeffPhiTruncationConstant ^ 2)
  have hT40 : ∀ᶠ N : ℕ in atTop, 40 ≤ (N : ℝ) ^ (4 + perronEps N) := by
    filter_upwards [eventually_gt_atTop (2 : ℕ), eventually_perronEps_pos]
      with N hN hepspos
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hN4nat : (81 : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
      have hNsq : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((N : ℝ) ^ 2 - 9)]
    calc
      (40 : ℝ) ≤ 81 := by norm_num
      _ ≤ (N : ℝ) ^ (4 : ℕ) := hN4nat
      _ = (N : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast N 4).symm
      _ ≤ (N : ℝ) ^ (4 + perronEps N) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℕ),
      hLinf.eventually (eventually_ge_atTop (1 : ℝ))] with N hN hL
    have hL' : 1 ≤ Real.log (N : ℝ) := by
      simpa only [Function.comp_apply] using hL
    exact div_nonneg (norm_nonneg _)
      (div_nonneg (Nat.cast_nonneg N) (by simp only [logN]; linarith [hL']))
  · filter_upwards [eventually_ge_atTop 3, eventually_two_mul_paramP_sq_lt,
      hLinf.eventually (eventually_ge_atTop (1 : ℝ)), eventually_perronEps_pos,
      eventually_perronEps_lt_one, centeredCoeffPhiTruncationBound_paper_eventually,
      eventually_zetaZeros_height_le hT40] with N hN hP hL1 hepspos hepslt hbound hheight
    have hL1' : 1 ≤ Real.log (N : ℝ) := by
      simpa only [Function.comp_apply] using hL1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < Real.log (N : ℝ) := by linarith
    have hden : 0 < (N : ℝ) / Real.log (N : ℝ) := div_pos hNpos hLpos
    have hpoint : ∀ k ∈ centeredCoeffK N,
        ‖vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s)
            (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) -
          (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N k‖ /
            ((N : ℝ) / Real.log (N : ℝ)) ≤
          1056 * centeredCoeffPhiTruncationConstant ^ 2 * (Real.log (N : ℝ) / (N : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      have hkrange : k < 2 * N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact centeredCoeffPhi_tildeD31_truncation_normalized_uniform_two_N_of
        N k (by omega) hk2 (by omega) hepspos hepslt.le hL1' (hbound k hk2) hheight
    have hK : (∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) ≤
        32 * paramP N * logN N ^ 2 := by
      have heq : (∑ k ∈ centeredCoeffK N,
          ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) =
          ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by
        apply centeredCoeff_sum_eq_Icc_real
        intro k hk
        rw [kappaComplex_eq_kappa]
        simp [Complex.norm_real]
      rw [heq]
      simpa only [logN] using kappa_Icc_sum_le_two_P_log_sq N (by omega) hP.le
    have hsum : ‖centeredCoeffWeightedPaperVerticalRemainder N‖ /
        ((N : ℝ) / Real.log (N : ℝ)) ≤
        (1056 * centeredCoeffPhiTruncationConstant ^ 2 * (Real.log (N : ℝ) / (N : ℝ))) *
          (∑ k ∈ centeredCoeffK N, ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) := by
      unfold centeredCoeffWeightedPaperVerticalRemainder
      calc
        _ ≤ (∑ k ∈ centeredCoeffK N,
            ‖kappaComplex N ((k : ℤ) - (N : ℤ)) *
              (vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s)
                (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) -
                (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N k)‖) /
              ((N : ℝ) / Real.log (N : ℝ)) :=
          div_le_div_of_nonneg_right (norm_sum_le _ _) hden.le
        _ ≤ (∑ k ∈ centeredCoeffK N,
            ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
              (‖vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s)
                (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) -
                (2 * Real.pi * Complex.I : ℂ) * centeredCoeffPhiResidue N k‖ /
                ((N : ℝ) / Real.log (N : ℝ)))) := by
          rw [Finset.sum_div]
          apply Finset.sum_le_sum
          intro k hk
          rw [norm_mul, mul_div_assoc]
        _ ≤ _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro k hk
          calc
            _ ≤ ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
                (1056 * centeredCoeffPhiTruncationConstant ^ 2 *
                  (Real.log (N : ℝ) / (N : ℝ))) :=
              mul_le_mul_of_nonneg_left (hpoint k hk) (norm_nonneg _)
            _ = _ := by ring
    calc
      _ ≤ _ := hsum
      _ ≤ (1056 * centeredCoeffPhiTruncationConstant ^ 2 * (Real.log (N : ℝ) / (N : ℝ))) *
          (32 * paramP N * logN N ^ 2) :=
        mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 33792 * centeredCoeffPhiTruncationConstant ^ 2 *
          (paramP N * Real.log (N : ℝ) ^ 3 / (N : ℝ)) := by
        simp only [logN]
        field_simp
        ring
      _ ≤ _ := by
        have hP0 : 0 ≤ paramP N := (paramP_pos N).le
        have hL4 : Real.log (N : ℝ) ^ 3 ≤ Real.log (N : ℝ) ^ 4 := by
          nlinarith [mul_le_mul_of_nonneg_left hL1' (pow_nonneg hLpos.le 3)]
        gcongr

noncomputable def centeredCoeffWeightedPaperEndpointRemainder (N : ℕ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
      (centeredPerronVert N k (2 + perronEps N / 2)
          ((N : ℝ) ^ (4 + perronEps N)) -
        (2 * Real.pi * Complex.I : ℂ) * rConv N ((k : ℤ) - (N : ℤ)))

lemma centeredCoeffWeightedPaperEndpointRemainder_eq (N : ℕ) :
    centeredCoeffWeightedPaperEndpointRemainder N =
      centeredPerronPhi N (2 + perronEps N / 2)
        ((N : ℝ) ^ (4 + perronEps N)) - V31 N := by
  have hK : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [V31_eq_centeredCoeffWeightedR]
  unfold centeredCoeffWeightedPaperEndpointRemainder centeredPerronPhi
  simp only [centeredCoeffK]
  calc
    _ = ∑ k ∈ (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k),
        (1 / (2 * Real.pi * Complex.I : ℂ)) *
          (kappaComplex N ((k : ℤ) - (N : ℤ)) *
            (centeredPerronVert N k (2 + perronEps N / 2)
                ((N : ℝ) ^ (4 + perronEps N)) -
              (2 * Real.pi * Complex.I : ℂ) * rConv N ((k : ℤ) - (N : ℤ)))) :=
      Finset.mul_sum _ _ _
    _ = ∑ k ∈ (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k),
        ((1 / (2 * Real.pi * Complex.I : ℂ)) *
          (kappaComplex N ((k : ℤ) - (N : ℤ)) * centeredPerronVert N k
            (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))) -
          kappaComplex N ((k : ℤ) - (N : ℤ)) * rConv N ((k : ℤ) - (N : ℤ))) := by
      apply Finset.sum_congr rfl
      intro k hk
      field_simp
    _ = (∑ k ∈ (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k),
        (1 / (2 * Real.pi * Complex.I : ℂ)) *
          (kappaComplex N ((k : ℤ) - (N : ℤ)) * centeredPerronVert N k
            (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)))) -
        ∑ k ∈ (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k),
          kappaComplex N ((k : ℤ) - (N : ℤ)) * rConv N ((k : ℤ) - (N : ℤ)) := by
      rw [Finset.sum_sub_distrib]
    _ = _ := by rw [Finset.mul_sum]

lemma centeredCoeffWeightedPaperEndpointRemainder_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedPaperEndpointRemainder N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  simpa only [centeredCoeffWeightedPaperEndpointRemainder_eq, logN] using
    centeredPerronPhi_truncation_endpoint_paper_tendsto

lemma centeredCoeff_weighted_sub_scaled (N : ℕ) (f g : ℕ → ℂ) :
    (1 / (2 * Real.pi * Complex.I : ℂ)) *
        ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
          (f k - (2 * Real.pi * Complex.I : ℂ) * g k) =
      (1 / (2 * Real.pi * Complex.I : ℂ)) *
          ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) * f k -
        ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) * g k := by
  have hK : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  calc
    _ = ∑ k ∈ centeredCoeffK N, (1 / (2 * Real.pi * Complex.I : ℂ)) *
        (kappaComplex N ((k : ℤ) - (N : ℤ)) *
          (f k - (2 * Real.pi * Complex.I : ℂ) * g k)) := Finset.mul_sum _ _ _
    _ = ∑ k ∈ centeredCoeffK N,
        ((1 / (2 * Real.pi * Complex.I : ℂ)) *
          (kappaComplex N ((k : ℤ) - (N : ℤ)) * f k) -
          kappaComplex N ((k : ℤ) - (N : ℤ)) * g k) := by
      apply Finset.sum_congr rfl
      intro k hk
      field_simp
    _ = (∑ k ∈ centeredCoeffK N, (1 / (2 * Real.pi * Complex.I : ℂ)) *
        (kappaComplex N ((k : ℤ) - (N : ℤ)) * f k)) -
        ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) * g k := by
      rw [Finset.sum_sub_distrib]
    _ = _ := by rw [Finset.mul_sum]

lemma centeredCoeff_weighted_sub (N : ℕ) (f g : ℕ → ℂ) :
    (1 / (2 * Real.pi * Complex.I : ℂ)) *
        ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) * (f k - g k) =
      (1 / (2 * Real.pi * Complex.I : ℂ)) *
          ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) * f k -
        (1 / (2 * Real.pi * Complex.I : ℂ)) *
          ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) * g k := by
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

noncomputable def centeredCoeffWeightedPaperDifferenceRemainder (N : ℕ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
      (centeredPerronVert N k (2 + perronEps N / 2)
          ((N : ℝ) ^ (4 + perronEps N)) -
        vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s)
          (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)))

lemma centeredCoeffWeightedPaperDifferenceRemainder_eq_vertSeg (N : ℕ)
    (heps : 0 < perronEps N) :
    centeredCoeffWeightedPaperDifferenceRemainder N =
      (vertSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)) -
        vertSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N))) /
        (2 * Real.pi * Complex.I : ℂ) := by
  unfold centeredCoeffWeightedPaperDifferenceRemainder
  exact centeredCoeffWeightedVerticalDifference_eq N (by linarith) (by linarith) zetaZeros_strip

theorem centeredCoeffWeightedPaperDifferenceRemainder_eq_contour_eventually :
    ∀ᶠ N : ℕ in atTop,
      centeredCoeffWeightedPaperDifferenceRemainder N =
        (vertSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) 0
            ((N : ℝ) ^ (4 + perronEps N)) -
          vertSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) 0
            ((N : ℝ) ^ (4 + perronEps N))) /
            (2 * Real.pi * Complex.I : ℂ) +
        (horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
            ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2) -
          horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
            ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)) /
            (2 * Real.pi * Complex.I : ℂ) -
        (horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
            (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2) -
          horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
            (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)) /
            (2 * Real.pi * Complex.I : ℂ) -
        centeredCoeffWeightedResidue N := by
  have hT40 : ∀ᶠ N : ℕ in atTop, 40 ≤ (N : ℝ) ^ (4 + perronEps N) := by
    filter_upwards [eventually_gt_atTop (2 : ℕ), eventually_perronEps_pos]
      with N hN hepspos
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hN4nat : (81 : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
      have hNsq : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((N : ℝ) ^ 2 - 9)]
    calc
      (40 : ℝ) ≤ 81 := by norm_num
      _ ≤ (N : ℝ) ^ (4 : ℕ) := hN4nat
      _ = (N : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast N 4).symm
      _ ≤ (N : ℝ) ^ (4 + perronEps N) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  filter_upwards [eventually_ge_atTop 3, eventually_perronEps_pos,
    eventually_zetaZeros_height_le hT40] with N hN heps hheight
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTpos : 0 < (N : ℝ) ^ (4 + perronEps N) := Real.rpow_pos_of_pos hNpos _
  have hb2 : (2 : ℝ) < 2 + perronEps N / 2 := by linarith
  have h2 : (0 : ℝ) < (2 : ℂ).re ∧ (2 : ℂ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < (2 : ℂ).im ∧
        (2 : ℂ).im < (N : ℝ) ^ (4 + perronEps N) := by
    refine ⟨?_, hb2, ?_, ?_⟩ <;> norm_num <;> linarith
  have h1 : (0 : ℝ) < (1 : ℂ).re ∧ (1 : ℂ).re < 2 + perronEps N / 2 ∧
      -((N : ℝ) ^ (4 + perronEps N)) < (1 : ℂ).im ∧
        (1 : ℂ).im < (N : ℝ) ^ (4 + perronEps N) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  have hρ : ∀ ρ ∈ zetaZeros,
      (0 : ℝ) < ρ.re ∧ ρ.re < 2 + perronEps N / 2 ∧
        -((N : ℝ) ^ (4 + perronEps N)) < ρ.im ∧
          ρ.im < (N : ℝ) ^ (4 + perronEps N) := by
    intro ρ hρm
    have hstrip := zetaZeros_strip ρ hρm
    have habs := hheight ρ hρm
    have him := abs_le.mp (show |ρ.im| ≤ (N : ℝ) ^ (4 + perronEps N) / 2 by linarith)
    exact ⟨hstrip.1, by linarith [hstrip.2], by linarith [him.1], by linarith [him.2]⟩
  have h1ρ : ∀ ρ ∈ zetaZeros,
      (0 : ℝ) < (1 + ρ).re ∧ (1 + ρ).re < 2 + perronEps N / 2 ∧
        -((N : ℝ) ^ (4 + perronEps N)) < (1 + ρ).im ∧
          (1 + ρ).im < (N : ℝ) ^ (4 + perronEps N) := by
    intro ρ hρm
    have hstrip := zetaZeros_strip ρ hρm
    have habs := hheight ρ hρm
    have him := abs_le.mp (show |ρ.im| ≤ (N : ℝ) ^ (4 + perronEps N) / 2 by linarith)
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    exact ⟨by linarith [hstrip.1], by linarith [hstrip.2], by linarith [him.1],
      by linarith [him.2]⟩
  rw [centeredCoeffWeightedPaperDifferenceRemainder_eq_vertSeg N heps]
  exact centeredCoeffWeightedVerticalDifference_eq_contour N h2 h1 hρ h1ρ

theorem tildeD31_centeredCoeffWeightedPhi_left_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖vertSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) 0
        ((N : ℝ) ^ (4 + perronEps N))‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
  simpa only [centeredCoeffWeightedPhi_eq] using
    centeredVertical_left_truncation_tendsto_div_NL

noncomputable def centeredCoeffWeightedRawLeftRemainder (N : ℕ) : ℂ :=
  vertSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) 0
      ((N : ℝ) ^ (4 + perronEps N)) / (2 * Real.pi * Complex.I : ℂ) - R1 N

noncomputable def centeredCoeffWeightedKnownContourRemainder (N : ℕ) : ℂ :=
  R1 N - centeredCoeffWeightedResidue N -
    vertSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) 0
      ((N : ℝ) ^ (4 + perronEps N)) / (2 * Real.pi * Complex.I : ℂ) +
    (horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2) -
      horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)) /
        (2 * Real.pi * Complex.I : ℂ) -
    (horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2) -
      horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)) /
        (2 * Real.pi * Complex.I : ℂ)

lemma centeredCoeffWeightedPaperDifferenceRemainder_eq_rawLeft_add_known_eventually :
    ∀ᶠ N : ℕ in atTop,
      centeredCoeffWeightedPaperDifferenceRemainder N =
        centeredCoeffWeightedRawLeftRemainder N + centeredCoeffWeightedKnownContourRemainder N := by
  filter_upwards [centeredCoeffWeightedPaperDifferenceRemainder_eq_contour_eventually]
    with N hN
  rw [hN]
  unfold centeredCoeffWeightedRawLeftRemainder centeredCoeffWeightedKnownContourRemainder
  ring

lemma tendsto_norm_div_const_normalized {f : ℕ → ℂ} {d : ℕ → ℝ}
    (hd : ∀ᶠ N : ℕ in atTop, 0 ≤ d N) (q : ℂ)
    (h : Tendsto (fun N => ‖f N‖ / d N) atTop (𝓝 0)) :
    Tendsto (fun N => ‖f N / q‖ / d N) atTop (𝓝 0) := by
  have hc : Tendsto (fun N => ((‖f N‖ / d N : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp h
  have hq : Tendsto (fun N => ((‖f N‖ / d N : ℝ) : ℂ) / (‖q‖ : ℂ)) atTop (𝓝 0) := by
    simpa only [zero_div] using hc.div_const (‖q‖ : ℂ)
  have hq' : Tendsto (fun N => ((‖f N / q‖ / d N : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine Filter.Tendsto.congr'
      (f₁ := fun N : ℕ => ((‖f N‖ / d N : ℝ) : ℂ) / (‖q‖ : ℂ))
      (f₂ := fun N : ℕ => ((‖f N / q‖ / d N : ℝ) : ℂ)) ?_ hq
    filter_upwards [hd] with N hN
    rw [norm_div]
    push_cast
    ring
  have hr : Tendsto (fun N => ((‖f N / q‖ / d N : ℝ) : ℂ).re) atTop (𝓝 (0 : ℂ).re) :=
    (Complex.continuous_re.tendsto 0).comp hq'
  simpa only [Complex.ofReal_re, Complex.zero_re] using hr

lemma centeredCoeffWeightedKnownContourRemainder_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedKnownContourRemainder N‖ / ((N : ℝ) / logN N))
      atTop (𝓝 0) := by
  have hd : ∀ᶠ N : ℕ in atTop, 0 ≤ (N : ℝ) / logN N := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_nonneg (Nat.cast_nonneg N)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  have hres : Tendsto (fun N : ℕ =>
      ‖R1 N - centeredCoeffWeightedResidue N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    refine (tendsto_congr'
      (f₁ := fun N : ℕ => ‖centeredCoeffWeightedResidue N - R1 N‖ / ((N : ℝ) / logN N))
      (f₂ := fun N : ℕ => ‖R1 N - centeredCoeffWeightedResidue N‖ / ((N : ℝ) / logN N))
      (l₂ := 𝓝 0) ?_).1 centeredCoeffWeightedResidue_sub_R1_o_of_NL
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact congrArg (fun z : ℝ => z / ((N : ℝ) / logN N)) (norm_sub_rev _ _)
  have htilde := tendsto_norm_div_const_normalized hd (2 * Real.pi * Complex.I : ℂ)
    tildeD31_centeredCoeffWeightedPhi_left_normalized_tendsto_zero
  have htop0 := D31_sub_tildeD31_centeredCoeffWeightedPhi_top_normalized_tendsto_zero
  have htop : Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2) -
        horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖ /
        ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    refine htop0.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hd : 0 ≤ (N : ℝ) / logN N :=
      div_nonneg (Nat.cast_nonneg N)
        (Real.log_nonneg (by exact_mod_cast (show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))))
    have hlog : 0 ≤ logN N := (logN_pos N (by omega)).le
    have hdC : ‖(((N : ℝ) / logN N : ℝ) : ℂ)‖ = (N : ℝ) / logN N := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
    simpa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd,
      abs_of_nonneg hlog]
  have hbottom0 := D31_sub_tildeD31_centeredCoeffWeightedPhi_bottom_normalized_tendsto_zero
  have hbottom : Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2) -
        horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖ /
        ((N : ℝ) / logN N)) atTop (𝓝 0) := by
    refine hbottom0.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hd : 0 ≤ (N : ℝ) / logN N :=
      div_nonneg (Nat.cast_nonneg N)
        (Real.log_nonneg (by exact_mod_cast (show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))))
    have hlog : 0 ≤ logN N := (logN_pos N (by omega)).le
    have hdC : ‖(((N : ℝ) / logN N : ℝ) : ℂ)‖ = (N : ℝ) / logN N := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
    simpa [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd,
      abs_of_nonneg hlog]
  have htop' := tendsto_norm_div_const_normalized hd (2 * Real.pi * Complex.I : ℂ) htop
  have hbottom' := tendsto_norm_div_const_normalized hd (2 * Real.pi * Complex.I : ℂ) hbottom
  have hlim := ((hres.add htilde).add htop').add hbottom'
  refine squeeze_zero' (g := fun N : ℕ =>
    ‖R1 N - centeredCoeffWeightedResidue N‖ / ((N : ℝ) / logN N) +
      ‖vertSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) 0
        ((N : ℝ) ^ (4 + perronEps N)) / (2 * Real.pi * Complex.I : ℂ)‖ /
          ((N : ℝ) / logN N) +
      ‖(horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2) -
        horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)) /
            (2 * Real.pi * Complex.I : ℂ)‖ / ((N : ℝ) / logN N) +
      ‖(horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2) -
        horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
          (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)) /
            (2 * Real.pi * Complex.I : ℂ)‖ / ((N : ℝ) / logN N))
    (hd.mono fun N hN => div_nonneg (norm_nonneg _) hN) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hden : 0 < (N : ℝ) / logN N :=
      div_pos (by exact_mod_cast (by omega : 0 < N)) (logN_pos N (by omega))
    unfold centeredCoeffWeightedKnownContourRemainder
    let A : ℂ := R1 N - centeredCoeffWeightedResidue N
    let B : ℂ := vertSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s) 0
      ((N : ℝ) ^ (4 + perronEps N)) / (2 * Real.pi * Complex.I : ℂ)
    let C : ℂ := (horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2) -
      horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)) /
        (2 * Real.pi * Complex.I : ℂ)
    let D : ℂ := (horizSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2) -
      horizSeg (fun s => tildeD31 N s * centeredCoeffWeightedPhi N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)) /
        (2 * Real.pi * Complex.I : ℂ)
    have hle : ‖(A - B + C) - D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
      have hABC : ‖A - B + C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ :=
        (norm_add_le (A - B) C).trans (add_le_add_left (norm_sub_le A B) ‖C‖)
      exact (norm_sub_le (A - B + C) D).trans (add_le_add_left hABC ‖D‖)
    change ‖(A - B + C) - D‖ / ((N : ℝ) / logN N) ≤ _
    exact (div_le_div_of_nonneg_right hle hden.le).trans_eq (by ring)
  · simpa using hlim

lemma centeredCoeffWeightedPaperDifferenceRemainder_tendsto_zero_iff_rawLeft :
    Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedPaperDifferenceRemainder N‖ / ((N : ℝ) / logN N))
      atTop (𝓝 0) ↔
    Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedRawLeftRemainder N‖ / ((N : ℝ) / logN N))
      atTop (𝓝 0) := by
  have heq := centeredCoeffWeightedPaperDifferenceRemainder_eq_rawLeft_add_known_eventually
  have hknown := centeredCoeffWeightedKnownContourRemainder_normalized_tendsto_zero
  have hnonneg : ∀ᶠ N : ℕ in atTop,
      0 ≤ ‖centeredCoeffWeightedPaperDifferenceRemainder N‖ / ((N : ℝ) / logN N) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hL : 0 ≤ logN N := (logN_pos N (by omega)).le
    exact div_nonneg (norm_nonneg _) (div_nonneg (Nat.cast_nonneg N) hL)
  constructor
  · intro h
    have hsum : Tendsto (fun N : ℕ =>
        ‖centeredCoeffWeightedRawLeftRemainder N + centeredCoeffWeightedKnownContourRemainder N‖ /
          ((N : ℝ) / logN N)) atTop (𝓝 0) :=
      h.congr' (heq.mono fun N hN => by rw [hN])
    have htarget : ∀ᶠ N : ℕ in atTop,
        0 ≤ ‖centeredCoeffWeightedRawLeftRemainder N‖ / ((N : ℝ) / logN N) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hL : 0 ≤ logN N := (logN_pos N (by omega)).le
      exact div_nonneg (norm_nonneg _) (div_nonneg (Nat.cast_nonneg N) hL)
    refine squeeze_zero' (g := fun N : ℕ =>
      ‖centeredCoeffWeightedRawLeftRemainder N + centeredCoeffWeightedKnownContourRemainder N‖ /
          ((N : ℝ) / logN N) +
        ‖centeredCoeffWeightedKnownContourRemainder N‖ / ((N : ℝ) / logN N)) htarget ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have hden : 0 < (N : ℝ) / logN N :=
        div_pos (by exact_mod_cast (by omega : 0 < N)) (logN_pos N (by omega))
      have htri : ‖centeredCoeffWeightedRawLeftRemainder N‖ ≤
          ‖centeredCoeffWeightedRawLeftRemainder N + centeredCoeffWeightedKnownContourRemainder N‖ +
            ‖centeredCoeffWeightedKnownContourRemainder N‖ := by
        simpa only [add_neg_cancel_right, norm_neg] using
          norm_add_le
            (centeredCoeffWeightedRawLeftRemainder N + centeredCoeffWeightedKnownContourRemainder N)
            (-centeredCoeffWeightedKnownContourRemainder N)
      exact (div_le_div_of_nonneg_right htri hden.le).trans_eq (by ring)
    · simpa only [zero_add] using hsum.add hknown
  · intro h
    refine squeeze_zero' (g := fun N : ℕ =>
      ‖centeredCoeffWeightedRawLeftRemainder N‖ / ((N : ℝ) / logN N) +
        ‖centeredCoeffWeightedKnownContourRemainder N‖ / ((N : ℝ) / logN N)) hnonneg ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, heq] with N hN hEq
      have hden : 0 < (N : ℝ) / logN N :=
        div_pos (by exact_mod_cast (by omega : 0 < N)) (logN_pos N (by omega))
      rw [hEq]
      exact (div_le_div_of_nonneg_right (norm_add_le _ _) hden.le).trans_eq (by ring)
    · simpa only [zero_add] using h.add hknown

lemma centeredCoeffWeightedRawDifference_eq_paper (N : ℕ) :
    centeredCoeffWeightedRawDifference N =
      (1 / (2 * Real.pi * Complex.I : ℂ)) *
          centeredCoeffWeightedPaperVerticalRemainder N -
        centeredCoeffWeightedPaperEndpointRemainder N +
        centeredCoeffWeightedPaperDifferenceRemainder N := by
  have hE := centeredCoeff_weighted_sub_scaled N
    (fun k => centeredPerronVert N k (2 + perronEps N / 2)
      ((N : ℝ) ^ (4 + perronEps N)))
    (fun k => rConv N ((k : ℤ) - (N : ℤ)))
  have hV := centeredCoeff_weighted_sub_scaled N
    (fun k => vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)))
    (fun k => centeredCoeffPhiResidue N k)
  have hD := centeredCoeff_weighted_sub N
    (fun k => centeredPerronVert N k (2 + perronEps N / 2)
      ((N : ℝ) ^ (4 + perronEps N)))
    (fun k => vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s)
      (2 + perronEps N / 2) ((N : ℝ) ^ (4 + perronEps N)))
  unfold centeredCoeffWeightedRawDifference centeredCoeffRawDifference
    centeredCoeffWeightedPaperEndpointRemainder centeredCoeffWeightedPaperVerticalRemainder
    centeredCoeffWeightedPaperDifferenceRemainder
  rw [hE, hV, hD]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hidx (x : ℕ) : (x : ℤ) - (N : ℤ) = -(N : ℤ) + (x : ℤ) := by omega
  simp_rw [hidx]
  ring

lemma centeredCoeffWeightedRawDifference_eq_V31_sub_residue (N : ℕ) :
    centeredCoeffWeightedRawDifference N = V31 N - centeredCoeffWeightedResidue N := by
  unfold centeredCoeffWeightedRawDifference centeredCoeffRawDifference
    centeredCoeffWeightedResidue
  rw [V31_eq_centeredCoeffWeightedR]
  rw [← Finset.sum_sub_distrib]
  simp_rw [mul_sub]

lemma centeredCoeffWeightedPaperDifferenceRemainder_tendsto_zero_iff :
    Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedPaperDifferenceRemainder N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) ↔
    Tendsto (fun N : ℕ => ‖V31 N - R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  let q : ℂ := 2 * Real.pi * Complex.I
  let V : ℕ → ℂ := centeredCoeffWeightedPaperVerticalRemainder
  let E : ℕ → ℂ := centeredCoeffWeightedPaperEndpointRemainder
  let D : ℕ → ℂ := centeredCoeffWeightedPaperDifferenceRemainder
  let W : ℕ → ℂ := centeredCoeffWeightedResidue
  have hV : Tendsto (fun N => ‖(1 / q) * V N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    have h := centeredCoeffWeightedPaperVerticalRemainder_normalized_tendsto_zero
    simpa only [norm_mul, mul_div_assoc, mul_zero] using h.const_mul ‖(1 / q : ℂ)‖
  have hE : Tendsto (fun N => ‖E N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
    centeredCoeffWeightedPaperEndpointRemainder_normalized_tendsto_zero
  have hW : Tendsto (fun N => ‖W N - R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
    centeredCoeffWeightedResidue_sub_R1_o_of_NL
  have hraw (N : ℕ) : centeredCoeffWeightedRawDifference N = (V31 N - R1 N) - (W N - R1 N) := by
    rw [centeredCoeffWeightedRawDifference_eq_V31_sub_residue]
    dsimp [W]
    ring
  have hpaper (N : ℕ) : centeredCoeffWeightedRawDifference N = (1 / q) * V N - E N + D N := by
    simpa only [q, V, E, D] using centeredCoeffWeightedRawDifference_eq_paper N
  have hden : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) / logN N := by
    have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop 2, hlog.eventually (eventually_ge_atTop 1)] with N hN hL
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact div_pos hNpos (by
      have : 1 ≤ logN N := by simpa only [logN] using hL
      linarith)
  constructor
  · intro hD
    have hsum : Tendsto (fun N =>
        (‖(1 / q) * V N‖ / ((N : ℝ) / logN N) +
          ‖E N‖ / ((N : ℝ) / logN N) +
          ‖D N‖ / ((N : ℝ) / logN N) +
          ‖W N - R1 N‖ / ((N : ℝ) / logN N))) atTop (nhds 0) := by
      simpa only [zero_add] using ((hV.add hE).add hD).add hW
    refine squeeze_zero' ?_ ?_ hsum
    · filter_upwards [hden] with N hNden
      exact div_nonneg (norm_nonneg _) hNden.le
    · filter_upwards [hden] with N hNden
      have hid : V31 N - R1 N = ((1 / q) * V N - E N + D N) + (W N - R1 N) := by
        rw [← hpaper, hraw]
        ring
      rw [hid]
      calc
        ‖((1 / q) * V N - E N + D N) + (W N - R1 N)‖ /
            ((N : ℝ) / logN N) ≤
          (‖(1 / q) * V N - E N + D N‖ + ‖W N - R1 N‖) /
            ((N : ℝ) / logN N) :=
          div_le_div_of_nonneg_right (norm_add_le _ _) hNden.le
        _ ≤ ((‖(1 / q) * V N‖ + ‖E N‖) + ‖D N‖ + ‖W N - R1 N‖) /
            ((N : ℝ) / logN N) := by
          apply div_le_div_of_nonneg_right _ hNden.le
          linarith [norm_add_le ((1 / q) * V N - E N) (D N),
            norm_sub_le ((1 / q) * V N) (E N)]
        _ = (‖(1 / q) * V N‖ / ((N : ℝ) / logN N) +
            ‖E N‖ / ((N : ℝ) / logN N) +
            ‖D N‖ / ((N : ℝ) / logN N) +
            ‖W N - R1 N‖ / ((N : ℝ) / logN N)) := by ring
  · intro htarget
    have hrawT : Tendsto (fun N => ‖centeredCoeffWeightedRawDifference N‖ /
        ((N : ℝ) / logN N)) atTop (nhds 0) := by
      have hsum : Tendsto (fun N =>
          (‖V31 N - R1 N‖ / ((N : ℝ) / logN N) +
            ‖W N - R1 N‖ / ((N : ℝ) / logN N))) atTop (nhds 0) := by
        simpa only [zero_add] using htarget.add hW
      refine squeeze_zero' ?_ ?_ hsum
      · filter_upwards [hden] with N hNden
        exact div_nonneg (norm_nonneg _) hNden.le
      · filter_upwards [hden] with N hNden
        rw [hraw N]
        simpa only [add_div] using div_le_div_of_nonneg_right
          (norm_sub_le (V31 N - R1 N) (W N - R1 N)) hNden.le
    have hsum : Tendsto (fun N =>
        (‖centeredCoeffWeightedRawDifference N‖ / ((N : ℝ) / logN N) +
          ‖(1 / q) * V N‖ / ((N : ℝ) / logN N) +
          ‖E N‖ / ((N : ℝ) / logN N))) atTop (nhds 0) := by
      simpa only [zero_add] using (hrawT.add hV).add hE
    refine squeeze_zero' ?_ ?_ hsum
    · filter_upwards [hden] with N hNden
      exact div_nonneg (norm_nonneg _) hNden.le
    · filter_upwards [hden] with N hNden
      change ‖D N‖ / ((N : ℝ) / logN N) ≤
        ‖centeredCoeffWeightedRawDifference N‖ / ((N : ℝ) / logN N) +
          ‖(1 / q) * V N‖ / ((N : ℝ) / logN N) +
          ‖E N‖ / ((N : ℝ) / logN N)
      have hid : D N = centeredCoeffWeightedRawDifference N - (1 / q) * V N + E N := by
        dsimp [D]
        rw [hpaper N]
        ring
      rw [hid]
      calc
        ‖(centeredCoeffWeightedRawDifference N - (1 / q) * V N) + E N‖ /
            ((N : ℝ) / logN N) ≤
          (‖centeredCoeffWeightedRawDifference N - (1 / q) * V N‖ + ‖E N‖) /
            ((N : ℝ) / logN N) :=
          div_le_div_of_nonneg_right (norm_add_le _ _) hNden.le
        _ ≤ ((‖centeredCoeffWeightedRawDifference N‖ + ‖(1 / q) * V N‖) + ‖E N‖) /
            ((N : ℝ) / logN N) := by
          apply div_le_div_of_nonneg_right _ hNden.le
          linarith [norm_sub_le (centeredCoeffWeightedRawDifference N) ((1 / q) * V N)]
        _ = (‖centeredCoeffWeightedRawDifference N‖ / ((N : ℝ) / logN N) +
            ‖(1 / q) * V N‖ / ((N : ℝ) / logN N) +
            ‖E N‖ / ((N : ℝ) / logN N)) := by ring

lemma V31_sub_R1_tendsto_zero_iff_rawLeft :
    Tendsto (fun N : ℕ => ‖V31 N - R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) ↔
    Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedRawLeftRemainder N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) :=
  (centeredCoeffWeightedPaperDifferenceRemainder_tendsto_zero_iff).symm.trans
    centeredCoeffWeightedPaperDifferenceRemainder_tendsto_zero_iff_rawLeft

lemma V31_sub_R1_o_of_rawLeft
    (h : Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedRawLeftRemainder N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ‖V31 N - R1 N‖ / ((N : ℝ) / logN N)) atTop (𝓝 0) :=
  V31_sub_R1_tendsto_zero_iff_rawLeft.mpr h

end
