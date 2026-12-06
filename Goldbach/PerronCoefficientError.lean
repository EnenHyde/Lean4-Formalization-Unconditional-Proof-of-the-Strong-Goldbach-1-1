import Goldbach.PerronCoefficientKernel
import Goldbach.PerronCoefficientDictionary
import Goldbach.PerronLogMellinRealCoefficient

open Complex Filter
open scoped Real Topology BigOperators

noncomputable section

abbrev centeredCoeffK (N : ℕ) : Finset ℕ :=
  (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k)

/-- The raw centered coefficient difference obtained by subtracting the full centered
residue from the actual `D31` diagonal coefficient. -/
noncomputable def centeredCoeffRawDifference (N M : ℕ) : ℂ :=
  rConv N ((M : ℤ) - (N : ℤ)) - centeredCoeffPhiResidue N M

/-- The pole-corrected coefficient difference. The smoothing term corrects the centered
kernel inversion; it is not identified here with the paper's smooth error layer. -/
noncomputable def centeredCoeffPoleCorrectedDifference (N M : ℕ) : ℂ :=
  centeredCoeffRawDifference N M + centeredCoeffSmoothingError N M

lemma centeredCoeffRawDifference_normalized_tendsto (N M : ℕ) (hM : 2 ≤ M) :
    Tendsto (fun T : ℝ => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (centeredPerronVert N M 3 T -
        vertSeg (fun s => tildeD31 N s * centeredCoeffPhi M s) 3 T))
      atTop (𝓝 (centeredCoeffRawDifference N M)) :=
  centeredVertDifference_normalized_tendsto N M hM

lemma centeredCoeffPoleCorrectedDifference_eq (N M : ℕ) :
    centeredCoeffPoleCorrectedDifference N M =
      rConv N ((M : ℤ) - (N : ℤ)) - epsilonMPole N M := by
  unfold centeredCoeffPoleCorrectedDifference centeredCoeffRawDifference
    centeredCoeffSmoothingError
  abel

lemma centeredCoeffPoleCorrectedDifference_add_pole (N M : ℕ) :
    centeredCoeffPoleCorrectedDifference N M + epsilonMPole N M =
      rConv N ((M : ℤ) - (N : ℤ)) := by
  rw [centeredCoeffPoleCorrectedDifference_eq]
  abel

lemma centeredCoeffPhiResidue_eq_pole_add_smoothing (N M : ℕ) :
    centeredCoeffPhiResidue N M =
      epsilonMPole N M + centeredCoeffSmoothingError N M := by
  unfold centeredCoeffSmoothingError
  abel

noncomputable def centeredCoeffWeightedTilde (N : ℕ) (T : ℝ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    vertSeg (fun s => tildeD31 N s * centeredCoeffPhi k s) 3 T

noncomputable def centeredCoeffWeightedRawIntegral (N : ℕ) (T : ℝ) : ℂ :=
  (1 / (2 * Real.pi * Complex.I : ℂ)) *
    ((∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        centeredPerronVert N k 3 T) - centeredCoeffWeightedTilde N T)

noncomputable def centeredCoeffWeightedRawDifference (N : ℕ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    centeredCoeffRawDifference N k

noncomputable def centeredCoeffWeightedSmoothing (N : ℕ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    centeredCoeffSmoothingError N k

noncomputable def centeredCoeffWeightedPoleCorrectedDifference (N : ℕ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    centeredCoeffPoleCorrectedDifference N k

lemma centeredCoeffWeightedTilde_tendsto (N : ℕ) :
    Tendsto (centeredCoeffWeightedTilde N) atTop
      (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
          centeredCoeffPhiResidue N k)) := by
  have h := tendsto_finsetSum (centeredCoeffK N) (fun k hk =>
    (centeredVertSeg_tildeD31_tendsto N k
      (by have hk2 := (Finset.mem_filter.mp hk).2; omega : 2 ≤ k)).const_mul
        (kappaComplex N ((k : ℤ) - (N : ℤ))))
  convert h using 1
  · unfold centeredCoeffWeightedTilde
    rfl
  · congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [centeredCoeffPhiResidue]
    ring

lemma V31_eq_centeredCoeffWeightedR (N : ℕ) :
    V31 N = ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
      rConv N ((k : ℤ) - (N : ℤ)) := by
  rw [spectral_representation_complex N]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk hnot
  have hknot : ¬ 2 ≤ k := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with hk0 | hk1
  · subst k
    simp [rConv_neg_N]
  · subst k
    simp [rConv_one_N]

lemma centeredCoeffWeightedRawIntegral_tendsto (N : ℕ) :
    Tendsto (centeredCoeffWeightedRawIntegral N) atTop
      (𝓝 (centeredCoeffWeightedRawDifference N)) := by
  have hK : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
  have hP : Tendsto (fun T : ℝ => ∑ k ∈ centeredCoeffK N,
      kappaComplex N ((k : ℤ) - (N : ℤ)) * centeredPerronVert N k 3 T) atTop
      (𝓝 ((2 * Real.pi * Complex.I : ℂ) * V31 N)) := by
    have h := V31_tendsto_centeredPerronPhi N (by norm_num : (0 : ℝ) < 3)
    unfold centeredPerronPhi at h
    convert h.const_mul (2 * Real.pi * Complex.I : ℂ) using 1
    ext T
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    field_simp
  have h := (hP.sub (centeredCoeffWeightedTilde_tendsto N)).const_mul
    (2 * Real.pi * Complex.I : ℂ)⁻¹
  convert h using 1
  · ext T
    unfold centeredCoeffWeightedRawIntegral
    ring
  · rw [V31_eq_centeredCoeffWeightedR]
    simp only [mul_sub, ← mul_assoc, inv_mul_cancel₀ hK, one_mul]
    unfold centeredCoeffWeightedRawDifference centeredCoeffRawDifference
    congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring

lemma centeredCoeffWeightedPoleCorrectedDifference_eq (N : ℕ) :
    centeredCoeffWeightedPoleCorrectedDifference N =
      centeredCoeffWeightedRawDifference N + centeredCoeffWeightedSmoothing N := by
  unfold centeredCoeffWeightedPoleCorrectedDifference centeredCoeffWeightedRawDifference
    centeredCoeffWeightedSmoothing centeredCoeffPoleCorrectedDifference
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma centeredCoeffWeightedPoleCorrectedDifference_eq' (N : ℕ) :
    centeredCoeffWeightedPoleCorrectedDifference N =
      (∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        rConv N ((k : ℤ) - (N : ℤ))) -
      ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        epsilonMPole N k := by
  unfold centeredCoeffWeightedPoleCorrectedDifference
  simp_rw [centeredCoeffPoleCorrectedDifference_eq, mul_sub]
  rw [Finset.sum_sub_distrib]

noncomputable def centeredCoeffSmoothingConst : ℝ :=
  3 + 2 * |constC3| +
    8 * (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖) +
    2 * (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖)

lemma centeredCoeffSmoothingConst_nonneg : 0 ≤ centeredCoeffSmoothingConst := by
  unfold centeredCoeffSmoothingConst
  positivity

lemma centeredCoeffSmoothingError_norm_le_uniform (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hMN : M ≤ 2 * N) (hL : 1 ≤ Real.log (N : ℝ))
    (hM1 : ‖(M1U (paramP N : ℝ) : ℂ)‖ ≤ 1) :
    ‖centeredCoeffSmoothingError N M‖ ≤
      centeredCoeffSmoothingConst * (2 + 8 * (N : ℝ) / Real.log (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL
  have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM2N : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hMN
  have hM1real : |M1U (paramP N : ℝ)| ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hM1
  have hA : ‖(M1U (paramP N : ℝ) : ℂ) / (Real.log (N : ℝ) : ℂ)‖ ≤
      |M1U (paramP N : ℝ)| / Real.log (N : ℝ) := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hLpos]
  have hB : ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))‖ ≤
      |constC3| * |M1U (paramP N : ℝ)| := by
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hMlog : Real.log ((M : ℝ) + 1 / 2) ≤ 3 * Real.log (N : ℝ) := by
    have hbase : (M : ℝ) + 1 / 2 ≤ 3 * (N : ℝ) := by linarith
    calc
      Real.log ((M : ℝ) + 1 / 2) ≤ Real.log (3 * (N : ℝ)) :=
        Real.log_le_log (by linarith) hbase
      _ = Real.log 3 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hNpos.ne'
      _ ≤ 3 * Real.log (N : ℝ) := by
        have hlog3 : Real.log 3 ≤ 2 := by
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        linarith
  have htermA : ‖(M1U (paramP N : ℝ) : ℂ) / (Real.log (N : ℝ) : ℂ)‖ *
      (1 + (1 / 2) * Real.log ((M : ℝ) + 1 / 2)) ≤
      3 * |M1U (paramP N : ℝ)| := by
    calc
      _ ≤ (|M1U (paramP N : ℝ)| / Real.log (N : ℝ)) *
          (1 + (1 / 2) * (3 * Real.log (N : ℝ))) := by
        have hlogM : 0 ≤ Real.log ((M : ℝ) + 1 / 2) :=
          Real.log_nonneg (by linarith)
        have hRnonneg : 0 ≤ |M1U (paramP N : ℝ)| / Real.log (N : ℝ) :=
          div_nonneg (abs_nonneg _) hLpos.le
        apply mul_le_mul hA _ (by positivity) hRnonneg
        nlinarith
      _ = |M1U (paramP N : ℝ)| * ((1 + (3 / 2) * Real.log (N : ℝ)) /
          Real.log (N : ℝ)) := by ring
      _ ≤ |M1U (paramP N : ℝ)| * 3 := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply (div_le_iff₀ hLpos).mpr
        linarith
      _ = _ := by ring
  have htermB : ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))‖ *
      (1 / (2 * ((M : ℝ) - 1 / 2))) ≤ |constC3| * |M1U (paramP N : ℝ)| := by
    have hden : (1 : ℝ) ≤ 2 * ((M : ℝ) - 1 / 2) := by linarith
    have hinv : 1 / (2 * ((M : ℝ) - 1 / 2)) ≤ 1 := by
      exact (div_le_one (by linarith : (0 : ℝ) < 2 * ((M : ℝ) - 1 / 2))).mpr hden
    exact (mul_le_mul_of_nonneg_left hinv (norm_nonneg _)).trans
      (by simpa only [mul_one] using hB)
  have htermC : (∑ ρ ∈ zetaZeros,
      ‖(zetaZeroMult ρ : ℂ) / ((Real.log (N : ℝ) : ℂ) * (ρ : ℂ))‖ *
        (2 * (2 * (M : ℝ)) ^ ρ.re)) ≤
      8 * ((N : ℝ) / Real.log (N : ℝ)) *
        (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖) := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          (‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖ / Real.log (N : ℝ)) *
            (2 * (4 * (N : ℝ))) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hstrip := zetaZeros_strip ρ hρ
        have hρre : ρ.re ≤ 1 := hstrip.2.le
        have hbase1 : (1 : ℝ) ≤ 2 * (M : ℝ) := by linarith
        have hpow : (2 * (M : ℝ)) ^ ρ.re ≤ 2 * (M : ℝ) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hbase1 hρre
        have hbaseN : 2 * (M : ℝ) ≤ 4 * (N : ℝ) := by linarith [hM2N]
        have hpowN : (2 * (M : ℝ)) ^ ρ.re ≤ 4 * (N : ℝ) :=
          hpow.trans hbaseN
        have hcoeff : ‖(zetaZeroMult ρ : ℂ) / ((Real.log (N : ℝ) : ℂ) * (ρ : ℂ))‖ =
            ‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖ / Real.log (N : ℝ) := by
          rw [norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hLpos]
          ring
        rw [hcoeff]
        gcongr
      _ = _ := by
        calc
          _ = ∑ ρ ∈ zetaZeros,
              (8 * (N : ℝ) / Real.log (N : ℝ)) *
                ‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖ := by
            apply Finset.sum_congr rfl
            intro ρ hρ
            ring
          _ = _ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ρ hρ
            ring
  have htermD : (∑ ρ ∈ zetaZeros,
      ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ *
        (2 * ((M : ℝ) / 2) ^ (ρ.re - 1))) ≤
      2 * (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖) := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          2 * ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hstrip := zetaZeros_strip ρ hρ
        have hρre : ρ.re - 1 ≤ 0 := by linarith [hstrip.2]
        have hbase1 : (1 : ℝ) ≤ (M : ℝ) / 2 := by linarith
        have hpow : ((M : ℝ) / 2) ^ (ρ.re - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hbase1 hρre
        calc
          _ = 2 * (‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ *
              ((M : ℝ) / 2) ^ (ρ.re - 1)) := by
            simp only [neg_mul, norm_neg]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow
              (norm_nonneg ((constC3 : ℂ) * (zetaZeroMult ρ : ℂ)))) (by norm_num)
          _ ≤ _ := by simp
      _ = _ := by rw [Finset.mul_sum]
  have hmain := centeredCoeffSmoothingError_norm_le N M hM
  change ‖centeredCoeffSmoothingError N M‖ ≤
      ‖(M1U (paramP N : ℝ) : ℂ) / (Real.log (N : ℝ) : ℂ)‖ *
          (1 + (1 / 2) * Real.log ((M : ℝ) + 1 / 2)) +
      ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))‖ *
          (1 / (2 * ((M : ℝ) - 1 / 2))) +
      (∑ ρ ∈ zetaZeros,
          ‖(zetaZeroMult ρ : ℂ) / ((Real.log (N : ℝ) : ℂ) * (ρ : ℂ))‖ *
            (2 * (2 * (M : ℝ)) ^ ρ.re)) +
      (∑ ρ ∈ zetaZeros,
          ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ *
            (2 * ((M : ℝ) / 2) ^ (ρ.re - 1))) at hmain
  have hsum := add_le_add (add_le_add htermA htermB)
    (add_le_add htermC htermD)
  have hM1three : 3 * |M1U (paramP N : ℝ)| ≤ 3 := by linarith
  have hconst : 3 + 2 * |constC3| +
      8 * (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖) +
      2 * (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖) =
      centeredCoeffSmoothingConst := by unfold centeredCoeffSmoothingConst; ring
  calc
    ‖centeredCoeffSmoothingError N M‖ ≤ _ := hmain
    _ ≤ 3 * |M1U (paramP N : ℝ)| + |constC3| * |M1U (paramP N : ℝ)| +
        8 * ((N : ℝ) / Real.log (N : ℝ)) *
          (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖) +
        2 * (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖) := by
      simpa only [add_assoc] using hsum
    _ ≤ 3 + |constC3| +
        8 * ((N : ℝ) / Real.log (N : ℝ)) *
          (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖) +
        2 * (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖) := by
      have hb := mul_le_mul_of_nonneg_left hM1real (abs_nonneg (constC3 : ℝ))
      have hc := add_le_add hM1three hb
      have hd := add_le_add hc (le_refl
        (8 * ((N : ℝ) / Real.log (N : ℝ)) *
          (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖)))
      simpa only [mul_one] using add_le_add hd (le_refl
        (2 * (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖)))
    _ ≤ centeredCoeffSmoothingConst * (2 + 8 * (N : ℝ) / Real.log (N : ℝ)) := by
      rw [← hconst]
      have hCρ : 0 ≤ ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖ := by positivity
      have hCD : 0 ≤ ∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ := by positivity
      have hratio : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := by positivity
      have hrc : 0 ≤ ((N : ℝ) / Real.log (N : ℝ)) * |constC3| :=
        mul_nonneg hratio (abs_nonneg _)
      have hrs : 0 ≤ ((N : ℝ) / Real.log (N : ℝ)) *
          (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖) :=
        mul_nonneg hratio hCρ
      have hr : 0 ≤ (N : ℝ) * (Real.log (N : ℝ))⁻¹ := by positivity
      have hrd : 0 ≤ ((N : ℝ) / Real.log (N : ℝ)) *
          (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖) :=
        mul_nonneg hratio hCD
      calc
        _ ≤ 2 * centeredCoeffSmoothingConst +
            8 * ((N : ℝ) / Real.log (N : ℝ)) * centeredCoeffSmoothingConst := by
          rw [← hconst]
          let r : ℝ := (N : ℝ) / Real.log (N : ℝ)
          let S : ℝ := ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / (ρ : ℂ)‖
          let D : ℝ := ∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖
          have hr0 : 0 ≤ r := hratio
          have hrc0 : 0 ≤ r * |constC3| := hrc
          have hrs0 : 0 ≤ r * S := hrs
          have hrd0 : 0 ≤ r * D := hrd
          have hdiff : 0 ≤ 3 + 3 * |constC3| + 16 * S + 2 * D + 24 * r +
              16 * (r * |constC3|) + 56 * (r * S) + 16 * (r * D) := by
            have h1 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) hr0
            have h2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hrc0
            have h3 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 56) hrs0
            have h4 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hrd0
            have hS : 0 ≤ S := hCρ
            have hD : 0 ≤ D := hCD
            positivity
          have heq : 2 * centeredCoeffSmoothingConst +
              8 * r * centeredCoeffSmoothingConst -
              (3 + |constC3| + 8 * r * S + 2 * D) =
              3 + 3 * |constC3| + 16 * S + 2 * D + 24 * r +
                16 * (r * |constC3|) + 56 * (r * S) + 16 * (r * D) := by
            rw [← hconst]
            dsimp only [r, S, D]
            ring
          change 3 + |constC3| + 8 * r * S + 2 * D ≤
            2 * centeredCoeffSmoothingConst + 8 * r * centeredCoeffSmoothingConst
          linarith
        _ = centeredCoeffSmoothingConst *
            (2 + 8 * ((N : ℝ) / Real.log (N : ℝ))) := by ring
        _ = _ := by
          apply congrArg (fun x : ℝ => centeredCoeffSmoothingConst * x)
          ring

noncomputable def centeredCoeffWeightedTruncatedPower (N : ℕ) (a : ℝ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    truncatedPowerCoeff N k a

lemma centeredCoeffWeightedTruncatedPower_norm_le (N : ℕ) (a : ℝ)
    (ha : 0 ≤ a) (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredCoeffWeightedTruncatedPower N a‖ ≤
      2 * (2 * (N : ℝ)) ^ a *
        (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have hPpos : 0 < paramP N := paramP_pos N
    have hPP : 0 < paramP N * paramP N := mul_pos hPpos hPpos
    nlinarith
  have hterm : ∀ k ∈ centeredCoeffK N,
      ‖kappaComplex N ((k : ℤ) - (N : ℤ)) * truncatedPowerCoeff N k a‖ ≤
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
          (2 * (2 * (N : ℝ)) ^ a) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    have hkrange : k < 2 * N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hk2N : k ≤ 2 * N := by omega
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk2NR : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk2N
    have hpow : (k : ℝ) ^ a ≤ (2 * (N : ℝ)) ^ a :=
      Real.rpow_le_rpow (by linarith) hk2NR ha
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_truncatedPowerCoeff_le_two_mul_rpow N k a (by omega)).trans
        (mul_le_mul_of_nonneg_left hpow (by norm_num))) (norm_nonneg _)
  have hsum : (∑ k ∈ centeredCoeffK N,
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) ≤
      1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    have hsub : centeredCoeffK N ⊆ Finset.range (2 * N + 1) :=
      Finset.filter_subset _ _
    have hle : (∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) ≤
        ∑ k ∈ Finset.range (2 * N + 1),
          ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    have heq : (∑ k ∈ Finset.range (2 * N + 1),
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) =
        ∑ k ∈ Finset.range (2 * N + 1), |kappa N ((k : ℤ) - (N : ℤ))| := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [kappaComplex_eq_kappa, Complex.norm_real, Real.norm_eq_abs]
    exact hle.trans (by rw [heq]; exact sum_kappa_le N hP)
  unfold centeredCoeffWeightedTruncatedPower
  calc
    ‖∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        truncatedPowerCoeff N k a‖ ≤
        ∑ k ∈ centeredCoeffK N, ‖kappaComplex N ((k : ℤ) - (N : ℤ)) *
          truncatedPowerCoeff N k a‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ centeredCoeffK N, ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
        (2 * (2 * (N : ℝ)) ^ a) := Finset.sum_le_sum hterm
    _ = (∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) * (2 * (2 * (N : ℝ)) ^ a) := by
      rw [Finset.sum_mul]
    _ ≤ (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
        (2 * (2 * (N : ℝ)) ^ a) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

lemma centeredCoeffWeightedTruncatedPower_normalized_le (N : ℕ) (a : ℝ)
    (ha : 0 ≤ a) (hN : 2 ≤ N) (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredCoeffWeightedTruncatedPower N a‖ / ((N : ℝ) / logN N) ≤
      2 * 2 ^ a * (N : ℝ) ^ (a - 1) * logN N *
        (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hB : 0 ≤ 1 + paramP N * (2 / Real.pi) *
      (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    have hPnonneg : 0 ≤ paramP N := (paramP_pos N).le
    positivity
  have h := centeredCoeffWeightedTruncatedPower_norm_le N a ha hP
  have hpow : (2 * (N : ℝ)) ^ a = (2 : ℝ) ^ a * (N : ℝ) ^ a :=
    Real.mul_rpow (by norm_num) hNpos.le
  calc
    ‖centeredCoeffWeightedTruncatedPower N a‖ / ((N : ℝ) / logN N) =
        ‖centeredCoeffWeightedTruncatedPower N a‖ * logN N / (N : ℝ) := by
      field_simp
    _ ≤ (2 * (2 * (N : ℝ)) ^ a *
        (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) *
          logN N / (N : ℝ) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h hLpos.le) hNpos.le
    _ = 2 * 2 ^ a * (N : ℝ) ^ (a - 1) * logN N *
        (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      rw [hpow]
      have hdiv : (N : ℝ) ^ a / (N : ℝ) = (N : ℝ) ^ (a - 1) := by
        rw [Real.rpow_sub hNpos]
        simp
      calc
        _ = 2 * 2 ^ a * ((N : ℝ) ^ a / (N : ℝ)) * logN N *
            (1 + paramP N * (2 / Real.pi) *
              (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by ring
        _ = _ := by rw [hdiv]

lemma eventually_perronEps_quarter_log_ge_eight_log :
    ∀ᶠ N : ℕ in atTop,
      8 * Real.log (logN N) ≤ (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N) := by
  have hLinf : Tendsto (fun N : ℕ => logN N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloginf : Tendsto (fun N : ℕ => Real.log (logN N)) atTop atTop :=
    Real.tendsto_log_atTop.comp hLinf
  have hratio : Tendsto (fun N : ℕ =>
      Real.log (logN N) / (logN N) ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
      have hlo := isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 4)
      simpa only [Real.rpow_one] using hlo.tendsto_div_nhds_zero
    simpa [logN, Function.comp_def] using h.comp hLinf
  filter_upwards [hratio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    hLinf.eventually_gt_atTop 0, hloginf.eventually_ge_atTop 16] with N hratioN hL hlogN
  have hq : 0 < (logN N) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL _
  have hlogLq : 8 * Real.log (logN N) ≤ (logN N) ^ (1 / 4 : ℝ) := by
    have h := (div_lt_iff₀ hq).mp hratioN
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlogN hq.le
  nlinarith [hlogLq]

lemma tendsto_perronEps_quarter_log_div_four :
    Tendsto (fun N : ℕ =>
      Real.exp (-(1 / 4 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))))
      atTop (nhds 0) := by
  have hLinf : Tendsto (fun N : ℕ => logN N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloginf : Tendsto (fun N : ℕ => Real.log (logN N)) atTop atTop :=
    Real.tendsto_log_atTop.comp hLinf
  have hq : Tendsto (fun N : ℕ => (logN N) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hLinf
  have hQ : Tendsto (fun N : ℕ =>
      (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)) atTop atTop := by
    apply Filter.tendsto_atTop_mono' atTop
      (f₁ := fun N : ℕ => Real.log (logN N)) _ hloginf
    filter_upwards [hLinf.eventually_ge_atTop 1,
      hloginf.eventually_ge_atTop 0] with N hN hlogN
    have hq : (1 : ℝ) ≤ (logN N) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow hN (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hq hlogN]
  convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hQ.atTop_div_const (by norm_num : (0 : ℝ) < 4)) using 1
  ext N
  simp [Function.comp_def]
  ring

noncomputable def centeredCoeffWeightedTruncatedPowerPole (N : ℕ) (a : ℝ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    ((k : ℂ) ^ (((a - 1 : ℝ) : ℝ) : ℂ))

noncomputable def centeredCoeffWeightedTruncatedPowerBoundary (N : ℕ) (a : ℝ) : ℂ :=
  kappaComplex N 0 * (N : ℂ) ^ (a : ℂ)

lemma centeredCoeffWeightedTruncatedPower_eq_pole_sub_boundary (N : ℕ) (a : ℝ)
    (hN : 2 ≤ N) :
    centeredCoeffWeightedTruncatedPower N a =
      centeredCoeffWeightedTruncatedPowerPole N a -
        centeredCoeffWeightedTruncatedPowerBoundary N a := by
  unfold centeredCoeffWeightedTruncatedPower centeredCoeffWeightedTruncatedPowerPole
    centeredCoeffWeightedTruncatedPowerBoundary
  simp_rw [truncatedPowerCoeff, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_eq_single N]
  · simp
  · intro b hb hbN
    simp [hbN]
  · intro hN
    exact (hN (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)).elim

lemma centeredCoeffWeightedTruncatedPowerPole_norm_le (N : ℕ) (a : ℝ)
    (ha : 1 ≤ a) (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredCoeffWeightedTruncatedPowerPole N a‖ ≤
      2 * (2 * (N : ℝ)) ^ (a - 1) *
        (1 + paramP N * (2 / Real.pi) *
          (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have hPpos : 0 < paramP N := paramP_pos N
    have hPP : 0 < paramP N * paramP N := mul_pos hPpos hPpos
    nlinarith
  have hterm : ∀ k ∈ centeredCoeffK N,
      ‖kappaComplex N ((k : ℤ) - (N : ℤ)) *
        ((k : ℂ) ^ (((a - 1 : ℝ) : ℝ) : ℂ))‖ ≤
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
        (2 * (2 * (N : ℝ)) ^ (a - 1)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    have hkrange : k < 2 * N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hk2N : k ≤ 2 * N := by omega
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk2NR : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk2N
    have hpow : (k : ℝ) ^ (a - 1) ≤ (2 * (N : ℝ)) ^ (a - 1) :=
      Real.rpow_le_rpow (by linarith) hk2NR (by linarith)
    have hcpow : ‖(k : ℂ) ^ (((a - 1 : ℝ) : ℝ) : ℂ)‖ = (k : ℝ) ^ (a - 1) := by
      rw [Complex.norm_natCast_cpow_of_pos (by exact_mod_cast (by omega : 0 < k))]
      simp
    rw [norm_mul, hcpow]
    calc
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * (k : ℝ) ^ (a - 1) ≤
          ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * (2 * (N : ℝ)) ^ (a - 1) :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ ≤ ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
          (2 * (2 * (N : ℝ)) ^ (a - 1)) :=
        mul_le_mul_of_nonneg_left (by
          nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)) (a - 1)])
          (norm_nonneg _)
  have hsum : (∑ k ∈ centeredCoeffK N,
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) ≤
      1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    have hsub : centeredCoeffK N ⊆ Finset.range (2 * N + 1) :=
      Finset.filter_subset _ _
    have hle : (∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) ≤
        ∑ k ∈ Finset.range (2 * N + 1),
          ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    have heq : (∑ k ∈ Finset.range (2 * N + 1),
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) =
        ∑ k ∈ Finset.range (2 * N + 1), |kappa N ((k : ℤ) - (N : ℤ))| := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [kappaComplex_eq_kappa, Complex.norm_real, Real.norm_eq_abs]
    exact hle.trans (by rw [heq]; exact sum_kappa_le N hP)
  unfold centeredCoeffWeightedTruncatedPowerPole
  calc
    ‖∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        ((k : ℂ) ^ (((a - 1 : ℝ) : ℝ) : ℂ))‖ ≤
        ∑ k ∈ centeredCoeffK N, ‖kappaComplex N ((k : ℤ) - (N : ℤ)) *
          ((k : ℂ) ^ (((a - 1 : ℝ) : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ centeredCoeffK N, ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
        (2 * (2 * (N : ℝ)) ^ (a - 1)) := Finset.sum_le_sum hterm
    _ = (∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) * (2 * (2 * (N : ℝ)) ^ (a - 1)) := by
      rw [Finset.sum_mul]
    _ ≤ (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
        (2 * (2 * (N : ℝ)) ^ (a - 1)) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring

lemma centeredCoeffWeightedTruncatedPowerPole_normalized_le (N : ℕ) (a : ℝ)
    (ha : 1 ≤ a) (hN : 2 ≤ N) (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredCoeffWeightedTruncatedPowerPole N a‖ / ((N : ℝ) / logN N) ≤
      2 * 2 ^ (a - 1) * (N : ℝ) ^ (a - 2) * logN N *
        (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hB : 0 ≤ 1 + paramP N * (2 / Real.pi) *
      (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    have hPnonneg : 0 ≤ paramP N := (paramP_pos N).le
    positivity
  have h := centeredCoeffWeightedTruncatedPowerPole_norm_le N a ha hP
  have hpow : (2 * (N : ℝ)) ^ (a - 1) = (2 : ℝ) ^ (a - 1) * (N : ℝ) ^ (a - 1) :=
    Real.mul_rpow (by norm_num) hNpos.le
  calc
    ‖centeredCoeffWeightedTruncatedPowerPole N a‖ / ((N : ℝ) / logN N) =
        ‖centeredCoeffWeightedTruncatedPowerPole N a‖ * logN N / (N : ℝ) := by
      field_simp
    _ ≤ (2 * (2 * (N : ℝ)) ^ (a - 1) *
        (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) *
          logN N / (N : ℝ) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h hLpos.le) hNpos.le
    _ = 2 * 2 ^ (a - 1) * (N : ℝ) ^ (a - 2) * logN N *
        (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      rw [hpow]
      have hdiv : (N : ℝ) ^ (a - 1) / (N : ℝ) = (N : ℝ) ^ (a - 2) := by
        calc
          (N : ℝ) ^ (a - 1) / (N : ℝ) = (N : ℝ) ^ (a - 1) / (N : ℝ) ^ (1 : ℝ) := by
            rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((a - 1) - 1) := (Real.rpow_sub hNpos (a - 1) 1).symm
          _ = (N : ℝ) ^ (a - 2) := by congr 1; ring
      calc
        _ = 2 * 2 ^ (a - 1) * ((N : ℝ) ^ (a - 1) / (N : ℝ)) * logN N *
            (1 + paramP N * (2 / Real.pi) *
              (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by ring
        _ = _ := by rw [hdiv]

lemma centeredCoeffWeightedTruncatedPowerPole_perronEps_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedTruncatedPowerPole N (2 - perronEps N)‖ /
        ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ => 128 * Real.exp (-(1 / 4 : ℝ) *
      ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))) atTop (nhds 0) := by
    convert tendsto_perronEps_quarter_log_div_four.const_mul 128 using 1 <;> norm_num
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hLpos : 0 < logN N := logN_pos N (by omega)
    positivity
  filter_upwards [eventually_ge_atTop 3, eventually_perronEps_pos,
    eventually_perronEps_lt_one, eventually_perronEps_quarter_log_ge_eight_log,
    eventually_perron_factor_bound, paramP_sq_le_eventually] with N hN heps heps1 hQ hfactor hP
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hL1 : (1 : ℝ) ≤ logN N := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog3 : Real.log 3 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) hN3
    change 1 ≤ Real.log (N : ℝ)
    linarith [Real.log_three_gt_d9]
  have hlogNp1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * logN N := by
    have hle : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hnat : N + 1 ≤ N ^ 2 := by nlinarith
      exact_mod_cast hnat
    calc
      Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hle
      _ = 2 * logN N := by rw [Real.log_pow]; rfl
  have hpow : (N : ℝ) ^ ((2 - perronEps N) - 2) =
      Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
    rw [show (2 - perronEps N) - 2 = -perronEps N by ring,
      Real.rpow_def_of_pos hNpos]
    congr 1
    unfold perronEps
    change Real.log (N : ℝ) *
      -(Real.log (Real.log (N : ℝ)) / (logN N) ^ (3 / 4 : ℝ)) = _
    have hpow34 : (logN N) ^ (3 / 4 : ℝ) =
        (logN N) ^ (1 / 4 : ℝ) * Real.sqrt (logN N) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hLpos]
      norm_num
    rw [hpow34]
    have hsplit : logN N =
        ((logN N) ^ (1 / 4 : ℝ)) ^ 2 * Real.sqrt (logN N) := by
      calc
        logN N = ((logN N) ^ (1 / 4 : ℝ) * (logN N) ^ (1 / 4 : ℝ)) *
            Real.sqrt (logN N) := by
          rw [show (logN N) ^ (1 / 4 : ℝ) * (logN N) ^ (1 / 4 : ℝ) =
            Real.sqrt (logN N) by
              rw [← Real.rpow_add hLpos]
              norm_num
              exact (Real.sqrt_eq_rpow (logN N)).symm,
            Real.mul_self_sqrt hLpos.le]
        _ = _ := by ring
    field_simp [Real.rpow_pos_of_pos hLpos (1 / 4 : ℝ), Real.sqrt_pos.mpr hLpos]
    exact congrArg Neg.neg
      (congrArg (fun x : ℝ => x * Real.log (Real.log (N : ℝ))) hsplit)
  have h2a : (2 : ℝ) ^ ((2 - perronEps N) - 1) ≤ 2 := by
    calc
      (2 : ℝ) ^ ((2 - perronEps N) - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := by norm_num
  have hbr : 1 + paramP N * (2 / Real.pi) *
      (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
      16 * paramP N * (logN N) ^ 2 := by
    have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hPnonneg : 0 ≤ paramP N := (paramP_pos N).le
    have hP1 : (1 : ℝ) ≤ paramP N := by
      unfold paramP arcCutoff
      exact Real.one_le_exp_iff.mpr (Real.rpow_nonneg hLpos.le (1 / 4 : ℝ))
    have hL2 : (1 : ℝ) ≤ (logN N) ^ 2 := by nlinarith
    have hPL2 : (1 : ℝ) ≤ paramP N * (logN N) ^ 2 := by
      nlinarith [mul_le_mul hP1 hL2 (by norm_num) hPnonneg]
    have hlogNp1nonneg : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
    have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * logN N + 1) ^ 2 := by
      have hbase : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * logN N + 1 := by
        linarith
      exact pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ))
        hbase 2
    have hsq2 : (2 * logN N + 1) ^ 2 ≤ 9 * (logN N) ^ 2 := by nlinarith
    have hcoef : (2 : ℝ) / Real.pi ≤ 1 := (div_le_one (by linarith)).mpr hpi
    have hterm : paramP N * (2 / Real.pi) *
        (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
        9 * paramP N * (logN N) ^ 2 := by
      calc
        paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
            paramP N * 1 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by gcongr
        _ ≤ paramP N * 1 * (9 * (logN N) ^ 2) := by
          rw [mul_assoc]
          simpa only [mul_one, one_mul] using
            mul_le_mul_of_nonneg_left (hsq.trans hsq2) hPnonneg
        _ = _ := by ring
    nlinarith
  have hbound := centeredCoeffWeightedTruncatedPowerPole_normalized_le N
    (2 - perronEps N) (by linarith) (by omega) hP
  have hL4 : (logN N) ^ 4 ≤
      Real.exp ((1 / 2 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
    calc
      (logN N) ^ 4 = (Real.exp (Real.log (logN N))) ^ 4 := by
        rw [Real.exp_log hLpos]
      _ = Real.exp (4 * Real.log (logN N)) := by
        rw [← Real.exp_nat_mul]
        norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [hQ])
  have hmain : paramP N * (logN N) ^ 3 *
      Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) ≤
      paramP N * (logN N) ^ 7 *
        Real.exp (-(1 / 2 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
    have hratio : (logN N) ^ 3 *
        Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) ≤
        (logN N) ^ 7 *
          Real.exp (-(1 / 2 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
      have hinv : Real.exp (-(1 / 2 : ℝ) *
          ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) ≤ (logN N) ^ 4 := by
        have h := mul_le_mul_of_nonneg_right hL4
          (Real.exp_pos (-(1 / 2 : ℝ) *
            ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))).le
        rw [← Real.exp_add] at h
        have hsum : (1 / 2 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)) +
            -(1 / 2 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)) = 0 := by
          ring
        have h' : (logN N) ^ 4 * Real.exp (-(1 / 2 : ℝ) *
            ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) ≤ 1 := by
          simpa only [hsum, Real.exp_zero, mul_one] using h
        have hL4one : (1 : ℝ) ≤ (logN N) ^ 4 := by
          calc
            (1 : ℝ) = 1 ^ 4 := by norm_num
            _ ≤ (logN N) ^ 4 := pow_le_pow_left₀ (by norm_num) hL1 4
        have he1 : Real.exp (-(1 / 2 : ℝ) *
            ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) ≤ 1 := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right hL4one (Real.exp_pos _).le).trans h'
        exact he1.trans hL4one
      have hexp : Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) =
          Real.exp (-(1 / 2 : ℝ) *
            ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) *
          Real.exp (-(1 / 2 : ℝ) *
            ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = (logN N) ^ 3 * (Real.exp (-(1 / 2 : ℝ) *
            ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))) ^ 2 := by
          rw [hexp]
          ring
        _ = (logN N) ^ 3 * (Real.exp (-(1 / 2 : ℝ) *
            ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) *
            Real.exp (-(1 / 2 : ℝ) *
              ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))) := by ring
        _ ≤ (logN N) ^ 3 * ((logN N) ^ 4 *
            Real.exp (-(1 / 2 : ℝ) *
              ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))) := by
          gcongr
        _ = _ := by ring
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hratio (paramP_pos N).le
  have hfac : paramP N * (logN N) ^ 7 *
      Real.exp (-(1 / 2 : ℝ) *
        ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) ≤
      Real.exp (-(1 / 4 : ℝ) *
        ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
    have hneg : (N : ℝ) ^ (-perronEps N) =
        Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
      convert hpow using 1 <;> ring
    rw [Real.rpow_def_of_pos hNpos] at hneg
    have hexp : (-perronEps N) * Real.log (N : ℝ) =
        -((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ))) := by
      simp only [logN] at hneg
      convert Real.exp_injective hneg using 1 <;> ring
    have hhalf : (N : ℝ) ^ (-perronEps N / 2) =
        Real.exp (-(1 / 2 : ℝ) *
          ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ)))) := by
      rw [Real.rpow_def_of_pos hNpos]
      congr 1
      nlinarith [hexp]
    have hhalf' : (N : ℝ) ^ (-perronEps N / 2) =
        Real.exp (-(1 / 2 : ℝ) *
          ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
      simpa only [logN] using hhalf
    calc
      _ = paramP N * (logN N) ^ 7 * (N : ℝ) ^ (-perronEps N / 2) := by
        rw [hhalf']
      _ = (paramP N * (N : ℝ) ^ (-perronEps N / 2) * (logN N) ^ 7) := by ring
      _ ≤ _ := by
        convert hfactor using 1 <;> norm_num [logN, Real.rpow_natCast]
  have hBnonneg : 0 ≤ 1 + paramP N * (2 / Real.pi) *
      (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    have hPnonneg : 0 ≤ paramP N := (paramP_pos N).le
    positivity
  have hELnonneg : 0 ≤ Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) *
      logN N := mul_nonneg (Real.exp_pos _).le hLpos.le
  have hEnonneg : 0 ≤ 2 * 2 * Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) *
      logN N := mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hLpos.le
  have hELBnonneg : 0 ≤ Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) *
      logN N * (1 + paramP N * (2 / Real.pi) *
        (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
    mul_nonneg hELnonneg hBnonneg
  calc
    ‖centeredCoeffWeightedTruncatedPowerPole N (2 - perronEps N)‖ /
        ((N : ℝ) / logN N) ≤
        2 * 2 ^ ((2 - perronEps N) - 1) *
          (N : ℝ) ^ ((2 - perronEps N) - 2) * logN N *
          (1 + paramP N * (2 / Real.pi) *
            (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := hbound
    _ ≤ 2 * 2 * Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) *
          logN N * (1 + paramP N * (2 / Real.pi) *
            (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      rw [hpow]
      calc
        _ = (2 * 2 ^ ((2 - perronEps N) - 1)) *
            (Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) *
              logN N * (1 + paramP N * (2 / Real.pi) *
                (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) := by ring
        _ ≤ (2 * 2) * (Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) *
              logN N * (1 + paramP N * (2 / Real.pi) *
                (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by nlinarith [h2a]) hELBnonneg
        _ = _ := by ring
    _ ≤ 2 * 2 * Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) *
          logN N * (16 * paramP N * (logN N) ^ 2) :=
      mul_le_mul_of_nonneg_left hbr hEnonneg
    _ = 64 * (paramP N * (logN N) ^ 3 *
        Real.exp (-((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))) := by ring
    _ ≤ 64 * (paramP N * (logN N) ^ 7 *
        Real.exp (-(1 / 2 : ℝ) * ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)))) :=
      mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ ≤ 64 * Real.exp (-(1 / 4 : ℝ) *
        ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) :=
      mul_le_mul_of_nonneg_left hfac (by norm_num)
    _ ≤ 128 * Real.exp (-(1 / 4 : ℝ) *
        ((logN N) ^ (1 / 4 : ℝ) * Real.log (logN N))) := by
      gcongr
      norm_num

noncomputable def centeredCoeffWeightedLogMellinFinitePartZero (N : ℕ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    logMellinParameterFinitePartCoeff N k 0

lemma norm_logMellinParameterFinitePartCoeff_zero_le (N k : ℕ) (hN : 2 ≤ N)
    (hk : 2 ≤ k) :
    ‖logMellinParameterFinitePartCoeff N k 0‖ ≤ (N : ℝ) / Real.log 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk : Real.log 2 ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k))
  unfold logMellinParameterFinitePartCoeff
  simp only [sub_zero, Complex.ofReal_one, Complex.cpow_one]
  split_ifs with hkN hNk
  · have hlogkpos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlog2 hlogk
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
      abs_of_pos hlogkpos]
    apply (div_le_div_iff₀ hlogkpos hlog2).mpr
    have hkNr : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN.le
    nlinarith
  · simp
    positivity
  · have hEq : N = k := by omega
    subst k
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    change ‖(1 / 2 : ℂ) * ((N : ℂ) / (Real.log (N : ℝ) : ℂ))‖ ≤ _
    simp only [norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast]
    norm_num [abs_of_pos hlogN]
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hlogN hlog2).mpr
    nlinarith

lemma centeredCoeffWeightedLogMellinFinitePartZero_norm_le (N : ℕ) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredCoeffWeightedLogMellinFinitePartZero N‖ ≤
      ((N : ℝ) / Real.log 2) *
        (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  have hterm : ∀ k ∈ centeredCoeffK N,
      ‖kappaComplex N ((k : ℤ) - (N : ℤ)) *
        logMellinParameterFinitePartCoeff N k 0‖ ≤
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ * ((N : ℝ) / Real.log 2) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_logMellinParameterFinitePartCoeff_zero_le N k hN hk2) (norm_nonneg _)
  have hsum : (∑ k ∈ centeredCoeffK N,
      ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) ≤
      1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    have hsub : centeredCoeffK N ⊆ Finset.range (2 * N + 1) :=
      Finset.filter_subset _ _
    have hle : (∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) ≤
        ∑ k ∈ Finset.range (2 * N + 1),
          ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    have heq : (∑ k ∈ Finset.range (2 * N + 1),
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) =
        ∑ k ∈ Finset.range (2 * N + 1), |kappa N ((k : ℤ) - (N : ℤ))| := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [kappaComplex_eq_kappa, Complex.norm_real, Real.norm_eq_abs]
    exact hle.trans (by rw [heq]; exact sum_kappa_le N hP)
  unfold centeredCoeffWeightedLogMellinFinitePartZero
  calc
    ‖∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        logMellinParameterFinitePartCoeff N k 0‖ ≤
        ∑ k ∈ centeredCoeffK N, ‖kappaComplex N ((k : ℤ) - (N : ℤ)) *
          logMellinParameterFinitePartCoeff N k 0‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ centeredCoeffK N, ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
        ((N : ℝ) / Real.log 2) := Finset.sum_le_sum hterm
    _ = (∑ k ∈ centeredCoeffK N,
        ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖) * ((N : ℝ) / Real.log 2) := by
      rw [Finset.sum_mul]
    _ ≤ (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
        ((N : ℝ) / Real.log 2) :=
      mul_le_mul_of_nonneg_right hsum (div_nonneg (Nat.cast_nonneg N) (Real.log_pos (by norm_num)).le)
    _ = _ := by ring

lemma centeredCoeffWeightedLogMellinFinitePartZero_normalized_le (N : ℕ)
    (hN : 3 ≤ N) (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredCoeffWeightedLogMellinFinitePartZero N‖ / ((N : ℝ) / logN N) ≤
      18 * (logN N + paramP N * (logN N) ^ 3) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hlog2half : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hpi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL1 : (1 : ℝ) ≤ logN N := by
    change 1 ≤ Real.log (N : ℝ)
    have h3 : Real.log 3 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) hN3
    linarith [Real.log_three_gt_d9]
  have hlogNp1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * logN N := by
    have hle : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hnat : N + 1 ≤ N ^ 2 := by nlinarith
      exact_mod_cast hnat
    calc
      Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
      _ = _ := rfl
  have hB : 1 + paramP N * (2 / Real.pi) *
      (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
      1 + 9 * paramP N * (logN N) ^ 2 := by
    have htwo_pi : (2 : ℝ) / Real.pi ≤ 1 := (div_le_one (by linarith)).mpr hpi
    have hone : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * logN N := by
      linarith
    have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
        9 * (logN N) ^ 2 := by
      calc
        _ ≤ (3 * logN N) ^ 2 := pow_le_pow_left₀ (by positivity) hone 2
        _ = _ := by ring
    have hPnonneg : 0 ≤ paramP N := (paramP_pos N).le
    calc
      _ ≤ 1 + paramP N * 1 * (9 * (logN N) ^ 2) := by
        gcongr
      _ = _ := by ring
  have hcoef : (1 : ℝ) / Real.log 2 ≤ 2 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    linarith
  calc
    ‖centeredCoeffWeightedLogMellinFinitePartZero N‖ / ((N : ℝ) / logN N) ≤
        (((N : ℝ) / Real.log 2) *
          (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) /
            ((N : ℝ) / logN N) :=
      div_le_div_of_nonneg_right
        (centeredCoeffWeightedLogMellinFinitePartZero_norm_le N (by omega) hP)
        (div_pos hNpos hLpos).le
    _ = (logN N / Real.log 2) *
        (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
      field_simp
    _ ≤ (2 * logN N) * (1 + 9 * paramP N * (logN N) ^ 2) := by
      apply mul_le_mul
      · simpa [div_eq_mul_inv, mul_comm] using
          mul_le_mul_of_nonneg_right hcoef hLpos.le
      · exact hB
      · exact (by have hPnonneg : 0 ≤ paramP N := (paramP_pos N).le; positivity)
      · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hLpos.le
    _ ≤ 18 * (logN N + paramP N * (logN N) ^ 3) := by
      have hPnonneg : 0 ≤ paramP N := (paramP_pos N).le
      nlinarith [pow_nonneg hLpos.le 3]
    _ = _ := by ring

noncomputable def centeredCoeffWeightedLogMellinFinitePartZeroScaled (N : ℕ) : ℂ :=
  (M1U (paramP N : ℝ) : ℂ) * centeredCoeffWeightedLogMellinFinitePartZero N

lemma centeredCoeffWeightedLogMellinFinitePartZeroScaled_normalized_tendsto_zero
    (hM1L : Tendsto (fun N : ℕ => |M1U (paramP N : ℝ)| * logN N) atTop (nhds 0))
    (hM1PL3 : Tendsto (fun N : ℕ =>
      |M1U (paramP N : ℝ)| * (paramP N * (logN N) ^ 3)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedLogMellinFinitePartZeroScaled N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hfirst : Tendsto (fun N : ℕ => 18 * |M1U (paramP N : ℝ)| * logN N)
      atTop (nhds 0) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hM1L.const_mul 18
  have hsecond : Tendsto (fun N : ℕ =>
      18 * |M1U (paramP N : ℝ)| * (paramP N * (logN N) ^ 3)) atTop (nhds 0) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hM1PL3.const_mul 18
  have hlim : Tendsto (fun N : ℕ =>
      18 * |M1U (paramP N : ℝ)| * (logN N + paramP N * (logN N) ^ 3))
      atTop (nhds 0) := by
    simpa only [mul_add, add_zero] using hfirst.add hsecond
  refine squeeze_zero_norm' (a := fun N : ℕ =>
    18 * |M1U (paramP N : ℝ)| * (logN N + paramP N * (logN N) ^ 3)) ?_ hlim
  filter_upwards [eventually_gt_atTop (2 : ℕ),
      eventually_two_mul_paramP_sq_lt] with N hN hP
  have hdenpos : 0 < (N : ℝ) / logN N :=
    div_pos (by exact_mod_cast (by omega : 0 < N)) (logN_pos N (by omega))
  rw [Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg _) hdenpos.le),
    centeredCoeffWeightedLogMellinFinitePartZeroScaled, norm_mul,
    Complex.norm_real, Real.norm_eq_abs,
    show (N : ℝ) / logN N = ‖(N : ℝ) / logN N‖ from
      (Real.norm_of_nonneg hdenpos.le).symm]
  simp only [Real.norm_eq_abs, abs_of_pos hdenpos]
  calc
    |M1U (paramP N : ℝ)| * ‖centeredCoeffWeightedLogMellinFinitePartZero N‖ /
        ((N : ℝ) / logN N) =
        |M1U (paramP N : ℝ)| *
          (‖centeredCoeffWeightedLogMellinFinitePartZero N‖ / ((N : ℝ) / logN N)) := by
      ring
    _ ≤ |M1U (paramP N : ℝ)| *
          (18 * (logN N + paramP N * (logN N) ^ 3)) :=
      mul_le_mul_of_nonneg_left
        (centeredCoeffWeightedLogMellinFinitePartZero_normalized_le N (by omega)
          (le_of_lt hP)) (abs_nonneg _)
    _ = _ := by ring

noncomputable def logMellinSecondClassCoeff (N M : ℕ) : ℝ :=
  Real.log (1 + (N : ℝ) / (M : ℝ)) / (Real.log (M : ℝ)) ^ 2

noncomputable def centeredCoeffWeightedLogMellinSecondClass (N : ℕ) : ℂ :=
  ∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
    (logMellinSecondClassCoeff N k : ℂ)

lemma logMellinSecondClassCoeff_nonneg (N M : ℕ) (hM : 1 ≤ M) :
    0 ≤ logMellinSecondClassCoeff N M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hratio : (1 : ℝ) ≤ 1 + (N : ℝ) / (M : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (N : ℝ) / (M : ℝ) := by positivity
    linarith
  exact div_nonneg (Real.log_nonneg hratio) (sq_nonneg _)

lemma centeredCoeffWeightedLogMellinSecondClass_norm_le (N : ℕ) :
    ‖centeredCoeffWeightedLogMellinSecondClass N‖ ≤
      ∑ k ∈ centeredCoeffK N,
        |kappa N ((k : ℤ) - (N : ℤ))| * logMellinSecondClassCoeff N k := by
  unfold centeredCoeffWeightedLogMellinSecondClass
  calc
    ‖∑ k ∈ centeredCoeffK N, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        (logMellinSecondClassCoeff N k : ℂ)‖ ≤
        ∑ k ∈ centeredCoeffK N, ‖kappaComplex N ((k : ℤ) - (N : ℤ)) *
          (logMellinSecondClassCoeff N k : ℂ)‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [norm_mul, kappaComplex_eq_kappa, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (logMellinSecondClassCoeff_nonneg N k (by
          have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
          omega))]

lemma logMellinSecondClassCoeff_le_of_half (N M : ℕ) (hN : 4 ≤ N)
    (hM : 2 ≤ M) (hNM : (N : ℝ) / 2 ≤ (M : ℝ)) :
    logMellinSecondClassCoeff N M ≤ 4 * Real.log 3 / (logN N) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hlog2 : Real.log 2 ≤ logN N / 2 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 2 ≤ N))
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hN4 : Real.log (4 : ℝ) ≤ logN N :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    linarith
  have hlogM : logN N / 2 ≤ Real.log (M : ℝ) := by
    have hNM' : (N : ℝ) / 2 ≤ (M : ℝ) := hNM
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) / 2) hNM'
    have hloghalf : Real.log ((N : ℝ) / 2) = logN N - Real.log 2 := by
      rw [Real.log_div hNpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      rfl
    rw [hloghalf] at hlog
    linarith
  have hnum : Real.log (1 + (N : ℝ) / (M : ℝ)) ≤ Real.log 3 := by
    apply Real.log_le_log (by positivity)
    have hratio : (N : ℝ) / (M : ℝ) ≤ 2 := (div_le_iff₀ hMpos).mpr (by linarith)
    linarith
  have hden : (logN N / 2) ^ 2 ≤ (Real.log (M : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlogM 2
  unfold logMellinSecondClassCoeff
  calc
    _ ≤ Real.log 3 / (logN N / 2) ^ 2 :=
      div_le_div₀ (Real.log_nonneg (by norm_num)) hnum
        (sq_pos_of_pos (by positivity : 0 < logN N / 2)) hden
    _ = _ := by
      have hsq : (logN N / 2) ^ 2 = (logN N) ^ 2 / 4 := by ring
      rw [hsq, div_div_eq_mul_div]
      ring

lemma logMellinSecondClassCoeff_le_of_lt_half (N M : ℕ) (hN : 2 ≤ N)
    (hM : 2 ≤ M) (hMN : (M : ℝ) < (N : ℝ) / 2) :
    logMellinSecondClassCoeff N M ≤ logN N / (Real.log 2) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : Real.log (1 + (N : ℝ) / (M : ℝ)) ≤ logN N := by
    apply Real.log_le_log (by positivity)
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hdiv : (N : ℝ) / (M : ℝ) ≤ (N : ℝ) / 2 :=
      div_le_div_of_nonneg_left hNpos.le (by norm_num) hM2
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlogM : Real.log 2 ≤ Real.log (M : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hM)
  have hden : (Real.log 2) ^ 2 ≤ (Real.log (M : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog2.le hlogM 2
  unfold logMellinSecondClassCoeff
  calc
    _ ≤ logN N / (Real.log 2) ^ 2 :=
      div_le_div₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) hnum
        (sq_pos_of_pos hlog2) hden
    _ = _ := rfl

lemma sum_abs_kappa_centered_low_le_tail (N : ℕ) :
    (∑ k ∈ (centeredCoeffK N).filter (fun k => 2 * k < N),
      |kappa N ((k : ℤ) - (N : ℤ))|) ≤
      1 + ∑ n ∈ Finset.Ioc ((N : ℤ) / 2) (N : ℤ), |kappa N (n : ℤ)| := by
  let s := (centeredCoeffK N).filter (fun k => 2 * k < N)
  have hinj : Set.InjOn (fun k : ℕ => N - k) s := by
    intro a ha b hb hab
    have haK := Finset.mem_filter.mp ha
    have hbK := Finset.mem_filter.mp hb
    have haN : a ≤ N := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp haK.1).1
      omega
    have hbN : b ≤ N := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hbK.1).1
      omega
    change N - a = N - b at hab
    omega
  have heq : (∑ k ∈ s, |kappa N ((k : ℤ) - (N : ℤ))|) =
      ∑ m ∈ Finset.image (fun k : ℕ => ((N - k : ℕ) : ℤ)) s,
        |kappa N m| := by
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb (Int.ofNat_inj.mp h))]
    apply Finset.sum_congr rfl
    intro k hk
    have hkK := Finset.mem_filter.mp hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hkK.1).1
      omega
    have hcast : ((k : ℤ) - (N : ℤ)) = -(((N - k : ℕ) : ℤ)) := by
      rw [Int.ofNat_sub hkN]
      ring
    rw [hcast, kappa_even]
  have hsub : (∑ m ∈ Finset.image (fun k : ℕ => ((N - k : ℕ) : ℤ)) s,
      |kappa N m|) ≤
      ∑ m ∈ Finset.Icc ((N : ℤ) / 2) (N : ℤ), |kappa N m| := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      have hkK := Finset.mem_filter.mp hk
      have hklo : 2 * k < N := hkK.2
      have hkN : k ≤ N := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hkK.1).1
        omega
      apply Finset.mem_Icc.mpr
      constructor <;> omega
    · intro m hm hnot
      exact abs_nonneg _
  have hIcc : (∑ m ∈ Finset.Icc ((N : ℤ) / 2) (N : ℤ), |kappa N (m : ℤ)|) ≤
      1 + ∑ n ∈ Finset.Ioc ((N : ℤ) / 2) (N : ℤ), |kappa N (n : ℤ)| := by
    have hmem : (N : ℤ) / 2 ∈ Finset.Icc ((N : ℤ) / 2) (N : ℤ) :=
      Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.sum_erase_add _ _ hmem]
    have hsub' : (Finset.Icc ((N : ℤ) / 2) (N : ℤ)).erase ((N : ℤ) / 2) ⊆
        Finset.Ioc ((N : ℤ) / 2) (N : ℤ) := by
      intro n hn
      have hn' := Finset.mem_erase.mp hn
      exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne (Finset.mem_Icc.mp hn'.2).1
        (Ne.symm hn'.1), (Finset.mem_Icc.mp hn'.2).2⟩
    have hle' : (∑ m ∈ (Finset.Icc ((N : ℤ) / 2) (N : ℤ)).erase ((N : ℤ) / 2),
        |kappa N (m : ℤ)|) ≤
        ∑ n ∈ Finset.Ioc ((N : ℤ) / 2) (N : ℤ), |kappa N (n : ℤ)| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => abs_nonneg _)
    have hbound : |kappa N ((N : ℤ) / 2)| ≤ 1 := abs_kappa_le_one' N _
    linarith
  dsimp [s] at heq
  exact heq.trans_le (hsub.trans hIcc)

lemma centeredCoeffWeightedLogMellinSecondClass_norm_le_split (N : ℕ)
    (hN : 4 ≤ N) (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredCoeffWeightedLogMellinSecondClass N‖ ≤
      (logN N / (Real.log 2) ^ 2) *
        (1 + (2 / Real.pi) * paramP N * (1 + logN N)) +
      (4 * Real.log 3 / (logN N) ^ 2) *
        (1 + paramP N * (2 / Real.pi) *
          (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  let f : ℕ → ℝ := fun k =>
    |kappa N ((k : ℤ) - (N : ℤ))| * logMellinSecondClassCoeff N k
  have hsplit := Finset.sum_filter_add_sum_filter_not (centeredCoeffK N)
    (fun k => 2 * k < N) f
  have hnorm : ‖centeredCoeffWeightedLogMellinSecondClass N‖ ≤
      ∑ k ∈ centeredCoeffK N, f k :=
    centeredCoeffWeightedLogMellinSecondClass_norm_le N
  have hlow : (∑ k ∈ (centeredCoeffK N).filter (fun k => 2 * k < N), f k) ≤
      (logN N / (Real.log 2) ^ 2) *
        (1 + (2 / Real.pi) * paramP N * (1 + logN N)) := by
    have hpoint : (∑ k ∈ (centeredCoeffK N).filter (fun k => 2 * k < N), f k) ≤
        ∑ k ∈ (centeredCoeffK N).filter (fun k => 2 * k < N),
          |kappa N ((k : ℤ) - (N : ℤ))| *
            (logN N / (Real.log 2) ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkK := Finset.mem_filter.mp hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hkK.1).2
      have hMN : (k : ℝ) < (N : ℝ) / 2 := by
        have h2 : 2 * k < N := hkK.2
        have h2r : (2 : ℝ) * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2
        linarith
      exact mul_le_mul_of_nonneg_left
        (logMellinSecondClassCoeff_le_of_lt_half N k (by omega) hk2 hMN)
        (abs_nonneg _)
    have hmass : (∑ k ∈ (centeredCoeffK N).filter (fun k => 2 * k < N),
        |kappa N ((k : ℤ) - (N : ℤ))|) ≤
        1 + (2 / Real.pi) * paramP N * (1 + logN N) := by
      have htail := kappa_Ioc_tail_bound N hP
      have hlowmass := sum_abs_kappa_centered_low_le_tail N
      have hlog : Real.log (N : ℝ) = logN N := rfl
      rw [hlog] at htail
      exact hlowmass.trans (by linarith)
    calc
      _ ≤ _ := hpoint
      _ = (∑ k ∈ (centeredCoeffK N).filter (fun k => 2 * k < N),
          |kappa N ((k : ℤ) - (N : ℤ))|) *
          (logN N / (Real.log 2) ^ 2) := by rw [Finset.sum_mul]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hmass
          (div_nonneg (logN_pos N (by omega)).le (sq_nonneg (Real.log 2)))
        nlinarith only [h]
  have hhigh : (∑ k ∈ (centeredCoeffK N).filter (fun k => ¬ 2 * k < N), f k) ≤
      (4 * Real.log 3 / (logN N) ^ 2) *
        (1 + paramP N * (2 / Real.pi) *
          (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
    have hpoint : (∑ k ∈ (centeredCoeffK N).filter (fun k => ¬ 2 * k < N), f k) ≤
        ∑ k ∈ (centeredCoeffK N).filter (fun k => ¬ 2 * k < N),
          |kappa N ((k : ℤ) - (N : ℤ))| *
            (4 * Real.log 3 / (logN N) ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkK := Finset.mem_filter.mp hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hkK.1).2
      have hNM : (N : ℝ) / 2 ≤ (k : ℝ) := by
        have h2 : ¬ 2 * k < N := hkK.2
        have h2r : ¬ (2 : ℝ) * (k : ℝ) < (N : ℝ) := by exact_mod_cast h2
        linarith
      exact mul_le_mul_of_nonneg_left
        (logMellinSecondClassCoeff_le_of_half N k hN hk2 hNM) (abs_nonneg _)
    have hmass : (∑ k ∈ (centeredCoeffK N).filter (fun k => ¬ 2 * k < N),
        |kappa N ((k : ℤ) - (N : ℤ))|) ≤
        1 + paramP N * (2 / Real.pi) *
          (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
      have hsub : (centeredCoeffK N).filter (fun k => ¬ 2 * k < N) ⊆
          Finset.range (2 * N + 1) :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => abs_nonneg (kappa N ((k : ℤ) - (N : ℤ))))
      exact hle.trans (sum_kappa_le N hP)
    calc
      _ ≤ _ := hpoint
      _ = (∑ k ∈ (centeredCoeffK N).filter (fun k => ¬ 2 * k < N),
          |kappa N ((k : ℤ) - (N : ℤ))|) *
          (4 * Real.log 3 / (logN N) ^ 2) := by rw [Finset.sum_mul]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hmass
          (div_nonneg (by positivity : 0 ≤ 4 * Real.log 3) (sq_nonneg (logN N)))
        nlinarith only [h]
  calc
    ‖centeredCoeffWeightedLogMellinSecondClass N‖ ≤ ∑ k ∈ centeredCoeffK N, f k := hnorm
    _ = _ := hsplit.symm
    _ ≤ _ := add_le_add hlow hhigh
    _ = _ := by ring

lemma centeredCoeffWeightedLogMellinSecondClass_norm_le_128 (N : ℕ)
    (hN : 4 ≤ N) (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredCoeffWeightedLogMellinSecondClass N‖ ≤
      128 * paramP N * (logN N) ^ 2 := by
  have hsplit := centeredCoeffWeightedLogMellinSecondClass_norm_le_split N hN hP
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hL1 : (1 : ℝ) ≤ logN N := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4)
      (show (4 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    change Real.log (4 : ℝ) ≤ logN N at h
    linarith [Real.log_two_gt_d9]
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * logN N := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hNpos.ne'] at h2
    change Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log 2 + logN N at h2
    have hlog2N : Real.log 2 ≤ logN N :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
    linarith
  have hlogsum : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * logN N := by
    linarith
  have hlogsumnonneg : 0 ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by
      exact_mod_cast (by omega : 1 ≤ N + 1))
    linarith
  have hlogsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
      9 * (logN N) ^ 2 := by
    have h := pow_le_pow_left₀ hlogsumnonneg hlogsum 2
    nlinarith only [h]
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hcoef : (2 : ℝ) / Real.pi ≤ 1 :=
    (div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  have hlowmass : 1 + (2 / Real.pi) * paramP N * (1 + logN N) ≤
      3 * paramP N * logN N := by
    have h1 : (1 : ℝ) ≤ paramP N * logN N := by nlinarith
    have h2 : (2 / Real.pi) * paramP N * (1 + logN N) ≤
        2 * (paramP N * logN N) := by
      calc
        _ ≤ 1 * paramP N * (1 + logN N) := by gcongr
        _ ≤ paramP N * (2 * logN N) := by gcongr <;> linarith
        _ = _ := by ring
    linarith
  have hhighmass : 1 + paramP N * (2 / Real.pi) *
      (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
      10 * (paramP N * (logN N) ^ 2) := by
    have h1 : (1 : ℝ) ≤ paramP N * (logN N) ^ 2 := by nlinarith
    have h2 : paramP N * (2 / Real.pi) *
        (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤
        9 * (paramP N * (logN N) ^ 2) := by
      calc
        _ ≤ paramP N * 1 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by gcongr
        _ ≤ paramP N * (9 * (logN N) ^ 2) := by gcongr <;> nlinarith
        _ = _ := by ring
    linarith
  have hlow : (logN N / (Real.log 2) ^ 2) *
      (1 + (2 / Real.pi) * paramP N * (1 + logN N)) ≤
      12 * (paramP N * (logN N) ^ 2) := by
    calc
      _ ≤ (logN N / (Real.log 2) ^ 2) * (3 * paramP N * logN N) := by
        gcongr
      _ = (3 / (Real.log 2) ^ 2) * (paramP N * (logN N) ^ 2) := by
        field_simp
      _ ≤ 12 * (paramP N * (logN N) ^ 2) := by
        gcongr
        apply (div_le_iff₀ (sq_pos_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)))).2
        nlinarith [Real.log_two_gt_d9]
  have hhigh : (4 * Real.log 3 / (logN N) ^ 2) *
      (1 + paramP N * (2 / Real.pi) *
        (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) ≤
      80 * (paramP N * (logN N) ^ 2) := by
    calc
      _ ≤ (4 * Real.log 3 / (logN N) ^ 2) *
          (10 * (paramP N * (logN N) ^ 2)) := by
        gcongr
      _ = 40 * Real.log 3 * paramP N := by
        field_simp
        <;> ring
      _ ≤ 80 * (paramP N * (logN N) ^ 2) := by
        have hlog3 : Real.log 3 ≤ 2 := by
          linarith [Real.log_three_lt_d9]
        have h2nonneg : 0 ≤ (logN N) ^ 2 := sq_nonneg _
        calc
          40 * Real.log 3 * paramP N ≤ 80 * paramP N := by
            nlinarith [mul_le_mul_of_nonneg_right hlog3
              (show 0 ≤ paramP N by linarith)]
          _ ≤ 80 * (paramP N * (logN N) ^ 2) := by
            nlinarith [mul_le_mul_of_nonneg_right hP1 h2nonneg]
  calc
    ‖centeredCoeffWeightedLogMellinSecondClass N‖ ≤ _ := hsplit
    _ ≤ 12 * (paramP N * (logN N) ^ 2) +
        80 * (paramP N * (logN N) ^ 2) := add_le_add hlow hhigh
    _ ≤ 128 * paramP N * (logN N) ^ 2 := by
      have hnonneg : 0 ≤ paramP N * (logN N) ^ 2 := by positivity
      nlinarith

lemma paramP_mul_log_pow_three_div_tendsto :
    Tendsto (fun N : ℕ => paramP N * (logN N) ^ 3 / (N : ℝ))
      atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ => (arcCutoff N) ^ 2 * (logN N) ^ (5 : ℝ) / (N : ℝ))
      atTop (nhds 0) := arcCutoff_sq_mul_log_pow_div_tendsto
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hPnonneg : 0 ≤ paramP N := by
      unfold paramP arcCutoff
      positivity
    exact div_nonneg (mul_nonneg hPnonneg (pow_nonneg hLpos.le 3)) (Nat.cast_nonneg N)
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
    have hL1 : (1 : ℝ) ≤ logN N := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
        (show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
      change Real.log (3 : ℝ) ≤ logN N at h
      linarith [Real.log_three_gt_d9]
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
    have hL3 : (logN N) ^ 3 ≤ (logN N) ^ (5 : ℝ) := by
      rw [show (5 : ℝ) = 3 + 2 by norm_num, Real.rpow_add (by linarith)]
      have hL2 : (1 : ℝ) ≤ (logN N) ^ 2 := by nlinarith
      simpa using mul_le_mul_of_nonneg_left hL2 (pow_nonneg hLpos.le 3)
    have hP : paramP N ≤ (arcCutoff N) ^ 2 := by
      change paramP N ≤ paramP N ^ 2
      nlinarith
    calc
      paramP N * (logN N) ^ 3 / (N : ℝ) ≤
          ((arcCutoff N) ^ 2 * (logN N) ^ (5 : ℝ)) / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul hP hL3 (by positivity) (by positivity)

lemma centeredCoeffWeightedLogMellinSecondClass_mul_M1U_normalized_tendsto_zero :
    Tendsto (fun N : ℕ =>
      ‖(M1U (paramP N : ℝ) : ℂ) * centeredCoeffWeightedLogMellinSecondClass N‖ /
        ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hMlim : Tendsto (fun N : ℕ => M1U (paramP N : ℝ)) atTop (nhds 0) :=
    M1U_tendsto_zero_real.comp arcCutoff_tendsto_atTop
  have hMabs : Tendsto (fun N : ℕ => |M1U (paramP N : ℝ)|) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.norm_eq_abs, abs_zero] using
      (continuous_abs.tendsto (0 : ℝ)).comp hMlim
  have hbase := paramP_mul_log_pow_three_div_tendsto
  have hprod : Tendsto (fun N : ℕ =>
      |M1U (paramP N : ℝ)| * (paramP N * (logN N) ^ 3 / (N : ℝ)))
      atTop (nhds 0) := by simpa using hMabs.mul hbase
  refine squeeze_zero' ?_ ?_ (by simpa using hprod.const_mul 128)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hLpos : 0 < logN N := logN_pos N (by omega)
    positivity
  · filter_upwards [eventually_ge_atTop (4 : ℕ), paramP_sq_le_eventually] with N hN hP
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hnorm := centeredCoeffWeightedLogMellinSecondClass_norm_le_128 N hN hP
    calc
      ‖(M1U (paramP N : ℝ) : ℂ) * centeredCoeffWeightedLogMellinSecondClass N‖ /
          ((N : ℝ) / logN N) =
          (|M1U (paramP N : ℝ)| *
            ‖centeredCoeffWeightedLogMellinSecondClass N‖) / ((N : ℝ) / logN N) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (|M1U (paramP N : ℝ)| * (128 * paramP N * (logN N) ^ 2)) /
          ((N : ℝ) / logN N) := by
        gcongr
      _ = 128 * (|M1U (paramP N : ℝ)| *
          (paramP N * (logN N) ^ 3 / (N : ℝ))) := by
        field_simp

lemma kappa_zero_tendsto_one :
    Tendsto (fun N : ℕ => kappa N 0) atTop (nhds 1) := by
  have hP2base : Tendsto (fun N : ℕ => (paramP N) ^ 2 / (N : ℝ)) atTop (nhds 0) := by
    have hlim := arcCutoff_sq_mul_log_pow_div_tendsto
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
      have hPnonneg : 0 ≤ paramP N := by unfold paramP arcCutoff; positivity
      positivity
    · filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN
      have hL1 : (1 : ℝ) ≤ logN N := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
          (show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
        change Real.log (3 : ℝ) ≤ logN N at h
        linarith [Real.log_three_gt_d9]
      rw [show (5 : ℝ) = 2 + 3 by norm_num, Real.rpow_add (by linarith : 0 < logN N)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      simp only [paramP]
      have hL2 : 1 ≤ (logN N) ^ 2 := by nlinarith
      have hL3 : 1 ≤ (logN N) ^ 3 := by
        calc
          1 = (1 : ℝ) ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL1 3
      have hfac : 1 ≤ (logN N) ^ 2 * (logN N) ^ 3 := by
        calc
          1 = (1 : ℝ) * 1 := by norm_num
          _ ≤ _ := mul_le_mul hL2 hL3 (by norm_num) (sq_nonneg _)
      simpa using mul_le_mul_of_nonneg_left hfac (sq_nonneg (arcCutoff N))
  have hP1lim : Tendsto (fun N : ℕ => 1 / paramP N) atTop (nhds 0) :=
    tendsto_one_div_paramP_zero
  obtain ⟨C, hC, happrox⟩ := majorArcsMeasure_approx
  have hClim : Tendsto (fun N : ℕ => C / paramP N) atTop (nhds 0) := by
    simpa only [mul_zero, div_eq_mul_inv, one_mul] using hP1lim.const_mul C
  have hMlim : Tendsto (fun N : ℕ => majorArcsMeasure N) atTop (nhds 0) := by
    refine squeeze_zero' (g := fun N : ℕ => C / paramP N +
      (12 / Real.pi ^ 2) * ((paramP N) ^ 2 / (N : ℝ))) ?_ ?_ ?_
    · filter_upwards [paramP_sq_le_eventually] with N hNle
      have hQ : 0 < paramQ N := by
        have := paramQ_gt_one N hNle
        linarith
      unfold majorArcsMeasure
      apply mul_nonneg (by positivity)
      apply Finset.sum_nonneg
      intro q hq
      rw [Finset.mem_filter] at hq
      positivity
    · filter_upwards [happrox] with N hN
      calc
        majorArcsMeasure N ≤ |majorArcsMeasure N| := le_abs_self _
        _ ≤ |majorArcsMeasure N - 12 * (paramP N)^2 / (Real.pi^2*(N:ℝ))| +
            |12 * (paramP N)^2 / (Real.pi^2*(N:ℝ))| := by
              simpa using abs_sub_le (majorArcsMeasure N)
                (12 * (paramP N)^2 / (Real.pi^2*(N:ℝ))) 0
        _ ≤ C / paramP N + (12 / Real.pi ^ 2) * ((paramP N)^2 / (N:ℝ)) := by
          have hnonneg : 0 ≤ 12 * (paramP N)^2 / (Real.pi^2*(N:ℝ)) := by positivity
          rw [abs_of_nonneg hnonneg]
          have heq : 12 * (paramP N)^2 / (Real.pi^2*(N:ℝ)) =
              (12 / Real.pi ^ 2) * ((paramP N)^2 / (N:ℝ)) := by ring
          rw [heq] at hN ⊢
          exact add_le_add hN le_rfl
    · simpa only [mul_zero, zero_add] using
        (hClim.add (hP2base.const_mul (12 / Real.pi ^ 2)))
  have hQlim : Tendsto (fun N : ℕ => 4 / paramQ N) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hP2base.const_mul 4)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hPpos : 0 < paramP N := paramP_pos N
      have hNpos : 0 < (N:ℝ) := by exact_mod_cast hN
      change 0 ≤ 4 / ((N:ℝ) / paramP N)
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hP1 : 1 ≤ paramP N := paramP_ge_one N
      have hPpos : 0 < paramP N := paramP_pos N
      have hNpos : 0 < (N:ℝ) := by exact_mod_cast hN
      change 4 / ((N:ℝ) / paramP N) ≤ 4 * ((paramP N)^2 / (N:ℝ))
      rw [div_div_eq_mul_div]
      calc
        4 * paramP N / (N:ℝ) ≤ 4 * (paramP N)^2 / (N:ℝ) := by
          apply div_le_div_of_nonneg_right _ hNpos.le
          nlinarith
        _ = 4 * ((paramP N)^2 / (N:ℝ)) := by ring
  have hdifflim : Tendsto (fun N : ℕ =>
      kappa N 0 - (1 - majorArcsMeasure N)) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => 4 / paramQ N) ?_ ?_
    · filter_upwards [eventually_two_mul_paramP_sq_lt] with N hN
      exact kappa_zero_approx N hN
    · simpa only [Real.norm_eq_abs] using hQlim
  have h : Tendsto (fun N : ℕ => (1 : ℝ) - majorArcsMeasure N +
      (kappa N 0 - (1 - majorArcsMeasure N))) atTop (nhds 1) := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    simpa only [sub_zero, zero_add, add_zero] using (hc.sub hMlim).add hdifflim
  have heq : (fun N : ℕ => (1 : ℝ) - majorArcsMeasure N +
      (kappa N 0 - (1 - majorArcsMeasure N))) = (fun N : ℕ => kappa N 0) := by
    funext N
    ring
  rw [heq] at h
  exact h

lemma tendsto_perron_boundary_scale :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - perronEps N) * logN N) atTop atTop := by
  have hLinf : Tendsto (fun N : ℕ => logN N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloginf : Tendsto (fun N : ℕ => Real.log (logN N)) atTop atTop :=
    Real.tendsto_log_atTop.comp hLinf
  have hhalf : Tendsto (fun N : ℕ => logN N / 2) atTop atTop := by
    simpa only [div_eq_mul_inv, one_mul] using
      hLinf.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
        (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have harg : Tendsto (fun N : ℕ => logN N + Real.log (logN N) -
      (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards [eventually_perronEps_pos,
      perronEps_tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      hloginf.eventually_ge_atTop 0, hLinf.eventually_ge_atTop 2] with N heps heps2 hlog hL
    have hLpos : 0 < logN N := by linarith
    have hLnonneg : 0 ≤ logN N := hLpos.le
    have hQeq : (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N) =
        perronEps N * logN N := by
      unfold perronEps logN
      have hpow : Real.log (N : ℝ) ^ (3 / 4 : ℝ) *
          Real.log (N : ℝ) ^ (1 / 4 : ℝ) = Real.log (N : ℝ) := by
        have hpos : 0 < Real.log (N : ℝ) := hLpos
        rw [← Real.rpow_add hpos]
        norm_num
      have hL3 : Real.log (N : ℝ) ^ (3 / 4 : ℝ) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos hLpos _)
      calc
        Real.log (N : ℝ) ^ (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ)) =
            (Real.log (N : ℝ) ^ (3 / 4 : ℝ) * Real.log (N : ℝ) ^ (1 / 4 : ℝ)) *
              Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ^ (3 / 4 : ℝ) := by
                field_simp [hL3]
        _ = _ := by rw [hpow]; field_simp [hL3]
    have hQle : (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N) ≤ logN N / 2 := by
      rw [hQeq]
      have := mul_le_mul_of_nonneg_right heps2.le hLnonneg
      nlinarith
    linarith
  have hexp := Real.tendsto_exp_atTop.comp harg
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  simp only [Function.comp_apply]
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hexpid : logN N * (1 - perronEps N) + Real.log (logN N) =
      logN N + Real.log (logN N) -
        (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N) := by
    rw [show (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N) =
      perronEps N * logN N by
        unfold perronEps logN
        have hpow : Real.log (N : ℝ) ^ (3 / 4 : ℝ) *
            Real.log (N : ℝ) ^ (1 / 4 : ℝ) = Real.log (N : ℝ) := by
          have hpos : 0 < Real.log (N : ℝ) := hLpos
          rw [← Real.rpow_add hpos]
          norm_num
        have hL3 : Real.log (N : ℝ) ^ (3 / 4 : ℝ) ≠ 0 :=
          ne_of_gt (Real.rpow_pos_of_pos hLpos _)
        calc
          Real.log (N : ℝ) ^ (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ)) =
              (Real.log (N : ℝ) ^ (3 / 4 : ℝ) * Real.log (N : ℝ) ^ (1 / 4 : ℝ)) *
                Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ^ (3 / 4 : ℝ) := by
                  field_simp [hL3]
          _ = _ := by rw [hpow]; field_simp [hL3]]
    ring
  rw [Real.rpow_def_of_pos hNpos]
  calc
    Real.exp (logN N + Real.log (logN N) -
        (logN N) ^ (1 / 4 : ℝ) * Real.log (logN N)) =
        Real.exp (logN N * (1 - perronEps N) + Real.log (logN N)) :=
      congrArg Real.exp hexpid.symm
    _ = Real.exp (logN N * (1 - perronEps N)) * Real.exp (Real.log (logN N)) :=
      Real.exp_add _ _
    _ = Real.exp (logN N * (1 - perronEps N)) * logN N := by
      rw [Real.exp_log hLpos]
    _ = _ := by simp only [logN]

lemma centeredCoeffWeightedTruncatedPowerBoundary_normalized_eq (N : ℕ) (hN : 2 ≤ N) :
    ‖centeredCoeffWeightedTruncatedPowerBoundary N (2 - perronEps N)‖ /
      ((N : ℝ) / logN N) =
      |kappa N 0| * (N : ℝ) ^ (1 - perronEps N) * logN N := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := logN_pos N (by omega)
  rw [centeredCoeffWeightedTruncatedPowerBoundary, kappaComplex_eq_kappa,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < N)]
  simp only [Complex.ofReal_re]
  field_simp [ne_of_gt hNpos, ne_of_gt hLpos]
  have hpow : (N : ℝ) ^ (2 - perronEps N) =
      (N : ℝ) * (N : ℝ) ^ (1 - perronEps N) := by
    calc
      (N : ℝ) ^ (2 - perronEps N) = (N : ℝ) ^ (1 + (1 - perronEps N)) := by
        congr 1
        ring
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 - perronEps N) :=
        Real.rpow_add hNpos _ _
      _ = _ := by rw [Real.rpow_one]
  rw [hpow]
  ring

lemma centeredCoeffWeightedTruncatedPowerBoundary_normalized_tendsto :
    Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedTruncatedPowerBoundary N (2 - perronEps N)‖ /
        ((N : ℝ) / logN N)) atTop atTop := by
  have habs : Tendsto (fun N : ℕ => |kappa N 0|) atTop (nhds 1) := by
    simpa only [Function.comp_def, abs_one] using
      (continuous_abs.tendsto (1 : ℝ)).comp kappa_zero_tendsto_one
  have h := tendsto_perron_boundary_scale.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) habs
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  rw [centeredCoeffWeightedTruncatedPowerBoundary_normalized_eq N hN]
  ring

lemma centeredCoeffWeightedTruncatedPower_normalized_eventually_ge_one :
    ∀ᶠ N : ℕ in atTop,
      1 ≤ ‖centeredCoeffWeightedTruncatedPower N (2 - perronEps N)‖ /
        ((N : ℝ) / logN N) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    centeredCoeffWeightedTruncatedPowerBoundary_normalized_tendsto.eventually_ge_atTop 2,
    centeredCoeffWeightedTruncatedPowerPole_perronEps_normalized_tendsto_zero.eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with N hN hB hP
  have hB' : (2 : ℝ) ≤ ‖centeredCoeffWeightedTruncatedPowerBoundary N (2 - perronEps N)‖ /
      ((N : ℝ) / logN N) := hB
  have hP' : ‖centeredCoeffWeightedTruncatedPowerPole N (2 - perronEps N)‖ /
      ((N : ℝ) / logN N) ≤ 1 / 2 := le_of_lt hP
  have hscale : 0 < (N : ℝ) / logN N := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact div_pos hNpos (logN_pos N (by omega))
  have hPsmall : ‖centeredCoeffWeightedTruncatedPowerPole N (2 - perronEps N)‖ ≤
      ((N : ℝ) / logN N) / 2 := by
    have := (div_le_iff₀ hscale).mp hP'
    linarith
  have hBlarge : 2 * ((N : ℝ) / logN N) ≤
      ‖centeredCoeffWeightedTruncatedPowerBoundary N (2 - perronEps N)‖ := by
    have := (le_div_iff₀ hscale).mp hB'
    linarith
  rw [centeredCoeffWeightedTruncatedPower_eq_pole_sub_boundary N (2 - perronEps N) hN]
  apply (le_div_iff₀ hscale).mpr
  have htri := norm_sub_norm_le
    (centeredCoeffWeightedTruncatedPowerBoundary N (2 - perronEps N))
    (centeredCoeffWeightedTruncatedPowerPole N (2 - perronEps N))
  have hneg : centeredCoeffWeightedTruncatedPowerBoundary N (2 - perronEps N) -
      centeredCoeffWeightedTruncatedPowerPole N (2 - perronEps N) =
      -(centeredCoeffWeightedTruncatedPowerPole N (2 - perronEps N) -
        centeredCoeffWeightedTruncatedPowerBoundary N (2 - perronEps N)) := by abel
  rw [hneg, norm_neg] at htri
  have hdiff : (N : ℝ) / logN N ≤
      ‖centeredCoeffWeightedTruncatedPowerBoundary N (2 - perronEps N)‖ -
        ‖centeredCoeffWeightedTruncatedPowerPole N (2 - perronEps N)‖ := by
    linarith
  calc
    1 * ((N : ℝ) / logN N) = (N : ℝ) / logN N := one_mul _
    _ ≤ ‖centeredCoeffWeightedTruncatedPowerBoundary N (2 - perronEps N)‖ -
        ‖centeredCoeffWeightedTruncatedPowerPole N (2 - perronEps N)‖ := hdiff
    _ ≤ ‖centeredCoeffWeightedTruncatedPowerPole N (2 - perronEps N) -
        centeredCoeffWeightedTruncatedPowerBoundary N (2 - perronEps N)‖ := htri

lemma centeredCoeffWeightedTruncatedPower_normalized_not_tendsto_zero :
    ¬ Tendsto (fun N : ℕ =>
      ‖centeredCoeffWeightedTruncatedPower N (2 - perronEps N)‖ /
        ((N : ℝ) / logN N)) atTop (nhds 0) := by
  intro h
  have hsmall := h.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have hlarge := centeredCoeffWeightedTruncatedPower_normalized_eventually_ge_one
  obtain ⟨N, hN₁, hN₂⟩ := (hsmall.and hlarge).exists
  linarith

end
