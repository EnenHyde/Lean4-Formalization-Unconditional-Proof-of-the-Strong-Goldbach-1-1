import Goldbach.PerronCenteredResidue

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

set_option maxHeartbeats 800000

lemma centeredHorizSeg_phi_pole_norm_le_abs (N : ℕ) (c w : ℂ) (T a b : ℝ)
    (hb : 1 ≤ b) (hN : 2 ≤ N) (hT : w.im ≠ T) (hab : a ≤ b) :
    ‖horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) T a b‖
      ≤ ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
          * (b - a) / |T - w.im| := by
  set K := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| with hK
  set M := ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1) * K) with hM
  have hMnn : 0 ≤ M :=
    mul_nonneg (norm_nonneg _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun x _ => abs_nonneg _)))
  have hg : ∀ x ∈ uIcc a b, ‖c * centeredResiduePhiExt N ((x : ℂ) + T * I)‖ ≤ M := by
    intro x hx
    have hxb : x ≤ b := by rw [Set.uIcc_of_le hab] at hx; exact hx.2
    have hre : ((x : ℂ) + T * I).re = x := by simp
    have hPhi := centeredResiduePhiExt_norm_le_strip N hN ((x : ℂ) + T * I) b hb
      (by rw [hre]; exact hxb)
    calc
      ‖c * centeredResiduePhiExt N ((x : ℂ) + T * I)‖
          = ‖c‖ * ‖centeredResiduePhiExt N ((x : ℂ) + T * I)‖ := norm_mul _ _
      _ ≤ ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1) * K) :=
        mul_le_mul_of_nonneg_left hPhi (norm_nonneg _)
      _ = M := by rw [hM]
  have h := horizSeg_div_sub_norm_le_abs (fun s => c * centeredResiduePhiExt N s) w M T a b
    hT hab hMnn hg
  rw [hM] at h
  convert h using 1 <;> ring

lemma sqrt_left_horiz_error_tendsto_zero (C b : ℝ) :
    Tendsto (fun T : ℝ => C * (b + Real.sqrt T) / T) atTop (nhds 0) := by
  have h1 : Tendsto (fun T : ℝ => C * b / T) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun T : ℝ => C * (1 / Real.sqrt T)) atTop (nhds 0) := by
    simpa only [Pi.inv_apply, one_div, mul_zero] using
      (tendsto_const_nhds (x := C)).mul Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  have h12 := h1.add h2
  rw [zero_add] at h12
  refine Tendsto.congr' ?_ h12
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hs : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  field_simp [hT.ne', hs]
  calc
    C * (b * Real.sqrt T + T) = C * (b * Real.sqrt T + (Real.sqrt T) ^ 2) := by
      rw [Real.sq_sqrt hT.le]
    _ = _ := by ring

lemma centeredHorizSeg_phi_pole_sqrt_left_top_norm_tendsto_zero (N : ℕ) (c w : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N) :
    Tendsto (fun T : ℝ =>
      ‖horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) T (-Real.sqrt T) b‖)
      atTop (nhds 0) := by
  let C : ℝ := ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1)) *
    (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlim : Tendsto (fun T : ℝ => 2 * C * (b + Real.sqrt T) / T) atTop (nhds 0) :=
    sqrt_left_horiz_error_tendsto_zero (2 * C) b
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (max 4 (2 * |w.im|))] with T hT
  have hT1 : 1 ≤ T := by linarith [le_max_left (4 : ℝ) (2 * |w.im|)]
  have hT4 : 4 ≤ T := (le_max_left _ _).trans hT
  have hTim : 2 * |w.im| ≤ T := (le_max_right _ _).trans hT
  have hne : w.im ≠ T := by
    intro heq
    have hnonneg : 0 ≤ |w.im| := abs_nonneg _
    rw [heq] at hTim
    have hle : T ≤ |T| := le_abs_self T
    linarith
  have hab : -Real.sqrt T ≤ b := by
    have hs := Real.sqrt_nonneg T
    linarith
  have hden : T / 2 ≤ |T - w.im| := by
    have h1 : T - |w.im| ≤ T - w.im := by linarith [le_abs_self w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hbound := centeredHorizSeg_phi_pole_norm_le_abs N c w T (-Real.sqrt T) b hb hN hne hab
  apply hbound.trans
  change C * (b - -Real.sqrt T) / |T - w.im| ≤ 2 * C * (b + Real.sqrt T) / T
  calc
    _ ≤ C * (b + Real.sqrt T) / (T / 2) := by
      simpa only [sub_neg_eq_add] using
        (div_le_div_of_nonneg_left (a := C * (b - -Real.sqrt T))
          (mul_nonneg hC (by simp only [sub_neg_eq_add]; linarith [Real.sqrt_nonneg T]))
          (by linarith) hden)
    _ = _ := by ring

lemma centeredHorizSeg_phi_pole_sqrt_left_bottom_norm_tendsto_zero (N : ℕ) (c w : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N) :
    Tendsto (fun T : ℝ =>
      ‖horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) (-T) (-Real.sqrt T) b‖)
      atTop (nhds 0) := by
  let C : ℝ := ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1)) *
    (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlim : Tendsto (fun T : ℝ => 2 * C * (b + Real.sqrt T) / T) atTop (nhds 0) :=
    sqrt_left_horiz_error_tendsto_zero (2 * C) b
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (max 4 (2 * |w.im|))] with T hT
  have hT1 : 1 ≤ T := by linarith [le_max_left (4 : ℝ) (2 * |w.im|)]
  have hT4 : 4 ≤ T := (le_max_left _ _).trans hT
  have hTim : 2 * |w.im| ≤ T := (le_max_right _ _).trans hT
  have hne : w.im ≠ -T := by
    intro heq
    have hnonneg : 0 ≤ |w.im| := abs_nonneg _
    rw [heq, abs_neg] at hTim
    have hle : T ≤ |T| := le_abs_self T
    linarith
  have hab : -Real.sqrt T ≤ b := by
    have hs := Real.sqrt_nonneg T
    linarith
  have hden : T / 2 ≤ |-T - w.im| := by
    have habs : |-T - w.im| = |T + w.im| := by
      rw [show -T - w.im = -(T + w.im) by ring, abs_neg]
    rw [habs]
    have h1 : T - |w.im| ≤ T + w.im := by linarith [neg_abs_le w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hbound := centeredHorizSeg_phi_pole_norm_le_abs N c w (-T) (-Real.sqrt T) b hb hN hne hab
  apply hbound.trans
  change C * (b - -Real.sqrt T) / |-T - w.im| ≤ 2 * C * (b + Real.sqrt T) / T
  calc
    _ ≤ C * (b + Real.sqrt T) / (T / 2) := by
      simpa only [sub_neg_eq_add] using
        (div_le_div_of_nonneg_left (a := C * (b - -Real.sqrt T))
          (mul_nonneg hC (by simp only [sub_neg_eq_add]; linarith [Real.sqrt_nonneg T]))
          (by linarith) hden)
    _ = _ := by ring

lemma centeredHorizSeg_phi_pole_sqrt_left_top_tendsto_zero (N : ℕ) (c w : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N) :
    Tendsto (fun T : ℝ =>
      horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) T (-Real.sqrt T) b)
      atTop (nhds 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_zero_right] using
    centeredHorizSeg_phi_pole_sqrt_left_top_norm_tendsto_zero N c w b hb hN

lemma centeredHorizSeg_phi_pole_sqrt_left_bottom_tendsto_zero (N : ℕ) (c w : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N) :
    Tendsto (fun T : ℝ =>
      horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) (-T) (-Real.sqrt T) b)
      atTop (nhds 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_zero_right] using
    centeredHorizSeg_phi_pole_sqrt_left_bottom_norm_tendsto_zero N c w b hb hN

theorem centeredPerronPhi_simple_pole_full_vertical (N : ℕ) (c w : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N) (hw : 0 ≤ w.re) (hwb : w.re < b) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) b T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * (c * centeredResiduePhiExt N w))) := by
  have hleft := centeredVertSeg_phi_pole_sqrt_left_tendsto_zero N c w hN hw
  have htop := centeredHorizSeg_phi_pole_sqrt_left_top_tendsto_zero N c w b hb hN
  have hbottom := centeredHorizSeg_phi_pole_sqrt_left_bottom_tendsto_zero N c w b hb hN
  have hsum : Tendsto (fun T : ℝ =>
      (2 * Real.pi * Complex.I : ℂ) * (c * centeredResiduePhiExt N w) -
        horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) (-T) (-Real.sqrt T) b +
        horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) T (-Real.sqrt T) b +
        vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w)) (-Real.sqrt T) T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * (c * centeredResiduePhiExt N w))) := by
    simpa only [add_zero, sub_zero] using
      (((tendsto_const_nhds.sub hbottom).add htop).add hleft)
  refine Tendsto.congr' ?_ hsum
  filter_upwards [eventually_ge_atTop (max 1 (max |w.im| (-w.re)) + 1)] with T hT
  have hT1 : 1 ≤ T := by linarith [le_max_left (1 : ℝ) (max |w.im| (-w.re))]
  have hTim : |w.im| < T := by
    linarith [le_max_left |w.im| (-w.re), le_max_right (1 : ℝ) (max |w.im| (-w.re))]
  have hTre : -w.re < T := by
    linarith [le_max_right |w.im| (-w.re), le_max_right (1 : ℝ) (max |w.im| (-w.re))]
  have ha : -Real.sqrt T < w.re := by
    have hs := Real.sqrt_le_sqrt hT1
    have hs1 : 1 ≤ Real.sqrt T := by simpa using hs
    nlinarith
  have hT1' : -T < w.im := by linarith [neg_abs_le w.im]
  have hT2' : w.im < T := by linarith [le_abs_self w.im]
  have h := centeredSimplePole_summand_residue N c w ha hwb hT1' hT2'
  simp only [rectBoundary] at h
  dsimp only [vertSeg, horizSeg] at h ⊢
  norm_num only [Complex.ofReal_neg] at h ⊢
  let B : ℂ := ∫ x : ℝ in -Real.sqrt T..b,
    c * centeredResiduePhiExt N ((x : ℂ) + -(T : ℂ) * Complex.I) /
      ((x : ℂ) + -(T : ℂ) * Complex.I - w)
  let C : ℂ := ∫ x : ℝ in -Real.sqrt T..b,
    c * centeredResiduePhiExt N ((x : ℂ) + (T : ℂ) * Complex.I) /
      ((x : ℂ) + (T : ℂ) * Complex.I - w)
  let D : ℂ := Complex.I • ∫ t : ℝ in -T..T,
    c * centeredResiduePhiExt N ((b : ℂ) + (t : ℂ) * Complex.I) /
      ((b : ℂ) + (t : ℂ) * Complex.I - w)
  let E : ℂ := Complex.I • ∫ t : ℝ in -T..T,
    c * centeredResiduePhiExt N (-(Real.sqrt T : ℂ) + (t : ℂ) * Complex.I) /
      (-(Real.sqrt T : ℂ) + (t : ℂ) * Complex.I - w)
  change ((B - C) + D - E) = _ at h
  change (_ - B + C + E) = D
  rw [← h]
  ring

lemma centeredHorizSeg_phi_double_pole_norm_le (N : ℕ) (c w : ℂ) (T a b : ℝ)
    (hb : 1 ≤ b) (hN : 2 ≤ N) (hT : w.im ≠ T) (hab : a ≤ b) :
    ‖horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2) T a b‖
      ≤ ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
          * (b - a) / |T - w.im| ^ 2 := by
  set K := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| with hK
  set M := ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1) * K) with hM
  have hMnn : 0 ≤ M :=
    mul_nonneg (norm_nonneg _)
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun x _ => abs_nonneg _)))
  have hg : ∀ x ∈ uIcc a b, ‖c * centeredResiduePhiExt N ((x : ℂ) + T * I)‖ ≤ M := by
    intro x hx
    have hxb : x ≤ b := by rw [Set.uIcc_of_le hab] at hx; exact hx.2
    have hre : ((x : ℂ) + T * I).re = x := by simp
    have hPhi := centeredResiduePhiExt_norm_le_strip N hN ((x : ℂ) + T * I) b hb
      (by rw [hre]; exact hxb)
    calc
      ‖c * centeredResiduePhiExt N ((x : ℂ) + T * I)‖
          = ‖c‖ * ‖centeredResiduePhiExt N ((x : ℂ) + T * I)‖ := norm_mul _ _
      _ ≤ ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1) * K) :=
        mul_le_mul_of_nonneg_left hPhi (norm_nonneg _)
      _ = M := by rw [hM]
  have hpoint : ∀ x ∈ uIcc a b,
      ‖c * centeredResiduePhiExt N ((x : ℂ) + T * I) /
        ((x : ℂ) + T * I - w) ^ 2‖ ≤ M / |T - w.im| ^ 2 := by
    intro x hx
    have hden : 0 < |T - w.im| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hT))
    have him : ((x : ℂ) + T * I - w).im = T - w.im := by simp
    have habs : |T - w.im| ≤ ‖(x : ℂ) + T * I - w‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + T * I - w)
      simpa [him] using this
    have hsq : |T - w.im| ^ 2 ≤ ‖(x : ℂ) + T * I - w‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc
      ‖c * centeredResiduePhiExt N ((x : ℂ) + T * I) /
          ((x : ℂ) + T * I - w) ^ 2‖
          = ‖c * centeredResiduePhiExt N ((x : ℂ) + T * I)‖ /
            ‖(x : ℂ) + T * I - w‖ ^ 2 := by rw [norm_div, norm_pow]
      _ ≤ M / ‖(x : ℂ) + T * I - w‖ ^ 2 :=
        div_le_div_of_nonneg_right (hg x hx) (sq_nonneg _)
      _ ≤ M / |T - w.im| ^ 2 := div_le_div_of_nonneg_left hMnn (sq_pos_of_pos hden) hsq
  have hcont : Continuous (fun x : ℝ => c * centeredResiduePhiExt N ((x : ℂ) + T * I) /
      ((x : ℂ) + T * I - w) ^ 2) := by
    have hedge : Continuous (fun x : ℝ => (x : ℂ) + T * I) :=
      Complex.continuous_ofReal.add continuous_const
    apply Continuous.div
    · exact continuous_const.mul ((continuous_centeredResiduePhiExt N).comp hedge)
    · exact (hedge.sub continuous_const).pow 2
    · intro x
      apply pow_ne_zero
      apply sub_ne_zero.mpr
      intro h
      exact hT (by simpa [eq_comm] using congrArg Complex.im h)
  simp only [horizSeg]
  calc
    ‖∫ x : ℝ in a..b, c * centeredResiduePhiExt N ((x : ℂ) + T * I) /
        ((x : ℂ) + T * I - w) ^ 2‖
        ≤ ∫ x : ℝ in a..b, M / |T - w.im| ^ 2 :=
      intervalIntegral.norm_integral_le_of_norm_le hab
        (Eventually.of_forall (fun x hx =>
          hpoint x (by rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self hx)))
        (continuous_const.intervalIntegrable a b)
    _ = M * (b - a) / |T - w.im| ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ = _ := by rw [hM]; ring

lemma centeredHorizSeg_phi_pole_sum_norm_le_abs {ι : Type*} (N : ℕ) (S : Finset ι)
    (c : ι → ℂ) (w : ι → ℂ) (T a b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N)
    (hT : ∀ i ∈ S, (w i).im ≠ T) (hab : a ≤ b) :
    ‖horizSeg (fun s => ∑ i ∈ S, c i * centeredResiduePhiExt N s / (s - w i)) T a b‖
      ≤ ∑ i ∈ S, ‖c i‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) * (b - a)
          / |T - (w i).im| := by
  have hsum : horizSeg (fun s => ∑ i ∈ S, c i * centeredResiduePhiExt N s / (s - w i)) T a b
      = ∑ i ∈ S, horizSeg (fun s => c i * centeredResiduePhiExt N s / (s - w i)) T a b := by
    apply horizSeg_finset_sum
    intro i hi
    have hedge : Continuous (fun x : ℝ => (x : ℂ) + T * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hne : ∀ x : ℝ, (x : ℂ) + T * I ≠ w i := by
      intro x h
      exact hT i hi (by simpa [eq_comm] using congrArg Complex.im h)
    apply Continuous.intervalIntegrable
    apply Continuous.div
    · exact continuous_const.mul ((continuous_centeredResiduePhiExt N).comp hedge)
    · exact hedge.sub continuous_const
    · intro x
      exact sub_ne_zero.mpr (hne x)
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun i hi =>
    centeredHorizSeg_phi_pole_norm_le_abs N (c i) (w i) T a b hb hN (hT i hi) hab

lemma tildeD31_explicitPart_mul_centeredPhi (N : ℕ) (s : ℂ) :
    tildeD31_explicitPart N s * centeredResiduePhiExt N s =
      (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) *
          centeredResiduePhiExt N s / (s - 2)
        + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) *
          centeredResiduePhiExt N s / (s - 2) ^ 2
        + (g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)
        + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) *
          centeredResiduePhiExt N s / (s - 1) ^ 2 := by
  simp only [tildeD31_explicitPart, add_mul, sub_mul,
    div_eq_mul_inv, mul_inv]
  ring

lemma tildeD31_zeroLayer_mul_centeredPhi (N : ℕ) (s : ℂ) :
    tildeD31_zeroLayer N s * centeredResiduePhiExt N s =
      ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        centeredResiduePhiExt N s / (s - (1 + ρ)) := by
  simp only [tildeD31_zeroLayer, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hden : s - 1 - ρ = s - (1 + ρ) := by ring
  rw [div_mul_eq_mul_div₀, hden]

lemma tildeD31_rhoLayer_mul_centeredPhi (N : ℕ) (s : ℂ) :
    tildeD31_rhoLayer N s * centeredResiduePhiExt N s =
      ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        centeredResiduePhiExt N s / (s - ρ) := by
  simp only [tildeD31_rhoLayer, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [div_mul_eq_mul_div₀]

lemma centeredHorizSeg_explicitPart_phi_norm_le (N : ℕ) {h a b : ℝ}
    (hh : h ≠ 0) (hb : 1 ≤ b) (hN : 2 ≤ N) (hab : a ≤ b) :
    ‖horizSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) h a b‖
      ≤ (((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
          + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
            + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2)
          * (4 * (4 * (N : ℝ)) ^ (b - 1))
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)) * (b - a) := by
  set c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) with hc1
  set c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ) with hc2
  set c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) with hc4
  set K := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| with hK
  set B0 := (4 * (4 * (N : ℝ)) ^ (b - 1)) * K with hB0
  set Bpt := ((‖c1‖ + ‖(g0 : ℂ)‖) / |h| + (‖c2‖ + ‖c4‖) / |h| ^ 2) * B0 with hBpt
  have hB0nn : 0 ≤ B0 := by
    unfold B0 K
    positivity
  have hPhi : ∀ x ∈ uIcc a b, ‖centeredResiduePhiExt N ((x : ℂ) + h * I)‖ ≤ B0 := by
    intro x hx
    have hxb : x ≤ b := by rw [Set.uIcc_of_le hab] at hx; exact hx.2
    have hre : ((x : ℂ) + h * I).re = x := by simp
    simpa only [hB0, hK] using
      centeredResiduePhiExt_norm_le_strip N hN ((x : ℂ) + h * I) b hb (by rw [hre]; exact hxb)
  have hpoint : ∀ x ∈ uIcc a b,
      ‖tildeD31_explicitPart N ((x : ℂ) + h * I) * centeredResiduePhiExt N ((x : ℂ) + h * I)‖ ≤ Bpt := by
    intro x hx
    let s : ℂ := (x : ℂ) + h * I
    have hs2 : |h| ≤ ‖s - 2‖ := by
      have hi := Complex.abs_im_le_norm (s - 2)
      have him : (s - 2).im = h := by simp [s]
      simpa [him] using hi
    have hs1 : |h| ≤ ‖s - 1‖ := by
      have hi := Complex.abs_im_le_norm (s - 1)
      have him : (s - 1).im = h := by simp [s]
      simpa [him] using hi
    have hs2sq : |h| ^ 2 ≤ ‖s - 2‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg h) hs2 2
    have hs1sq : |h| ^ 2 ≤ ‖s - 1‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg h) hs1 2
    have h1 : ‖c1 * centeredResiduePhiExt N s / (s - 2)‖ ≤ ‖c1‖ * B0 / |h| := by
      calc
        ‖c1 * centeredResiduePhiExt N s / (s - 2)‖ = ‖c1‖ * ‖centeredResiduePhiExt N s‖ / ‖s - 2‖ := by
          rw [norm_div, norm_mul]
        _ ≤ ‖c1‖ * B0 / ‖s - 2‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hPhi x hx) (norm_nonneg _))
            (norm_nonneg _)
        _ ≤ ‖c1‖ * B0 / |h| :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hB0nn) (abs_pos.mpr hh) hs2
    have h2 : ‖c2 * centeredResiduePhiExt N s / (s - 2) ^ 2‖ ≤ ‖c2‖ * B0 / |h| ^ 2 := by
      calc
        ‖c2 * centeredResiduePhiExt N s / (s - 2) ^ 2‖ = ‖c2‖ * ‖centeredResiduePhiExt N s‖ / ‖s - 2‖ ^ 2 := by
          rw [norm_div, norm_mul, norm_pow]
        _ ≤ ‖c2‖ * B0 / ‖s - 2‖ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hPhi x hx) (norm_nonneg _))
            (sq_nonneg _)
        _ ≤ ‖c2‖ * B0 / |h| ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hB0nn) (sq_pos_of_pos (abs_pos.mpr hh)) hs2sq
    have h3 : ‖(g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)‖ ≤ ‖(g0 : ℂ)‖ * B0 / |h| := by
      calc
        ‖(g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)‖ = ‖(g0 : ℂ)‖ * ‖centeredResiduePhiExt N s‖ / ‖s - 1‖ := by
          rw [norm_div, norm_mul]
        _ ≤ ‖(g0 : ℂ)‖ * B0 / ‖s - 1‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hPhi x hx) (norm_nonneg _))
            (norm_nonneg _)
        _ ≤ ‖(g0 : ℂ)‖ * B0 / |h| :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hB0nn) (abs_pos.mpr hh) hs1
    have h4 : ‖c4 * centeredResiduePhiExt N s / (s - 1) ^ 2‖ ≤ ‖c4‖ * B0 / |h| ^ 2 := by
      calc
        ‖c4 * centeredResiduePhiExt N s / (s - 1) ^ 2‖ = ‖c4‖ * ‖centeredResiduePhiExt N s‖ / ‖s - 1‖ ^ 2 := by
          rw [norm_div, norm_mul, norm_pow]
        _ ≤ ‖c4‖ * B0 / ‖s - 1‖ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hPhi x hx) (norm_nonneg _))
            (sq_nonneg _)
        _ ≤ ‖c4‖ * B0 / |h| ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hB0nn) (sq_pos_of_pos (abs_pos.mpr hh)) hs1sq
    change ‖tildeD31_explicitPart N s * centeredResiduePhiExt N s‖ ≤ Bpt
    rw [tildeD31_explicitPart_mul_centeredPhi]
    change ‖c1 * centeredResiduePhiExt N s / (s - 2) + c2 * centeredResiduePhiExt N s / (s - 2) ^ 2
      + (g0 : ℂ) * centeredResiduePhiExt N s / (s - 1) + c4 * centeredResiduePhiExt N s / (s - 1) ^ 2‖ ≤ Bpt
    calc
      _ ≤ ‖c1 * centeredResiduePhiExt N s / (s - 2)‖ + ‖c2 * centeredResiduePhiExt N s / (s - 2) ^ 2‖
          + ‖(g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)‖ + ‖c4 * centeredResiduePhiExt N s / (s - 1) ^ 2‖ := by
            have h12 := norm_add_le (c1 * centeredResiduePhiExt N s / (s - 2))
              (c2 * centeredResiduePhiExt N s / (s - 2) ^ 2)
            have h123 := norm_add_le (c1 * centeredResiduePhiExt N s / (s - 2) + c2 * centeredResiduePhiExt N s / (s - 2) ^ 2)
              ((g0 : ℂ) * centeredResiduePhiExt N s / (s - 1))
            have hAll := norm_add_le
              (c1 * centeredResiduePhiExt N s / (s - 2) + c2 * centeredResiduePhiExt N s / (s - 2) ^ 2
                + (g0 : ℂ) * centeredResiduePhiExt N s / (s - 1))
              (c4 * centeredResiduePhiExt N s / (s - 1) ^ 2)
            linarith
      _ ≤ ‖c1‖ * B0 / |h| + ‖c2‖ * B0 / |h| ^ 2
          + ‖(g0 : ℂ)‖ * B0 / |h| + ‖c4‖ * B0 / |h| ^ 2 :=
            add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ = Bpt := by
        rw [hBpt]
        ring
  have hboundI : IntervalIntegrable (fun _ : ℝ => Bpt) volume a b :=
    continuous_const.intervalIntegrable a b
  simp only [horizSeg]
  calc
    ‖∫ x : ℝ in a..b, tildeD31_explicitPart N ((x : ℂ) + h * I) * centeredResiduePhiExt N ((x : ℂ) + h * I)‖
        ≤ ∫ x : ℝ in a..b, Bpt :=
          intervalIntegral.norm_integral_le_of_norm_le hab
            (Eventually.of_forall (fun x hx =>
              hpoint x (by rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self hx))) hboundI
    _ = Bpt * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ = (((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
          + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
            + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2)
          * (4 * (4 * (N : ℝ)) ^ (b - 1))
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)) * (b - a) := by
      rw [hBpt, hB0, hK]
      dsimp only [c1, c2, c4]
      ring


lemma centeredContinuous_horizSeg_phi_pole (N : ℕ) (c w : ℂ) (k : ℕ) (h : ℝ) (hne : h ≠ w.im) :
    Continuous (fun x : ℝ => c * centeredResiduePhiExt N ((x : ℂ) + h * I)
      / (((x : ℂ) + h * I) - w) ^ k) := by
  have hsw : ∀ x : ℝ, (x : ℂ) + h * I ≠ w := by
    intro x hx
    apply hne
    have := congrArg Complex.im hx
    simpa [eq_comm] using this
  have hedge : Continuous (fun x : ℝ => (x : ℂ) + h * I) :=
    Complex.continuous_ofReal.add continuous_const
  apply Continuous.div
  · exact continuous_const.mul ((differentiable_centeredResiduePhiExt N).continuous.comp hedge)
  · exact (hedge.sub continuous_const).pow k
  · intro x
    exact pow_ne_zero k (sub_ne_zero.mpr (hsw x))

lemma centeredHorizSeg_rhoLayer_phi_norm_le_abs (N : ℕ) {T a b : ℝ} (hb : 1 ≤ b) (hN : 2 ≤ N)
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im ≠ T) (hab : a ≤ b) :
    ‖horizSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) T a b‖
      ≤ ∑ ρ ∈ zetaZeros, ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖
          * (4 * (4 * (N : ℝ)) ^ (b - 1))
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) * (b - a)
          / |T - ρ.im| := by
  have hcong : (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s)
      = (fun s => ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredResiduePhiExt N s / (s - ρ)) := by
    funext s; rw [tildeD31_rhoLayer_mul_centeredPhi]
  rw [hcong]
  exact centeredHorizSeg_phi_pole_sum_norm_le_abs N zetaZeros
    (fun ρ => -(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) (fun ρ => ρ) T a b hb hN hρ hab

lemma centeredHorizSeg_zeroLayer_phi_norm_le_abs (N : ℕ) {T a b : ℝ} (hb : 1 ≤ b) (hN : 2 ≤ N)
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im ≠ T) (hab : a ≤ b) :
    ‖horizSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) T a b‖
      ≤ ∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖
          * (4 * (4 * (N : ℝ)) ^ (b - 1))
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) * (b - a)
          / |T - (1 + ρ).im| := by
  have hcong : (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s)
      = (fun s => ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * centeredResiduePhiExt N s / (s - (1 + ρ))) := by
    funext s; rw [tildeD31_zeroLayer_mul_centeredPhi]
  rw [hcong]
  have hT : ∀ ρ ∈ zetaZeros, (1 + ρ).im ≠ T := by
    intro ρ hρmem
    simpa using hρ ρ hρmem
  exact centeredHorizSeg_phi_pole_sum_norm_le_abs N zetaZeros
    (fun ρ => (zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (fun ρ => 1 + ρ)
    T a b hb hN hT hab


set_option maxHeartbeats 800000 in
lemma centeredHorizSeg_tildeD31_phi_norm_le_abs (N : ℕ) {h a b : ℝ}
    (hh : h ≠ 0) (hb : 1 ≤ b) (hN : 2 ≤ N)
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im ≠ h) (hab : a ≤ b) :
    ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) h a b‖
      ≤ (((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
          + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
            + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2)
          * (4 * (4 * (N : ℝ)) ^ (b - 1))
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)) * (b - a)
        + (∑ ρ ∈ zetaZeros,
            ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
              * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) * (b - a) / |h - (1 + ρ).im|)
        + (∑ ρ ∈ zetaZeros,
            ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (4 * (4 * (N : ℝ)) ^ (b - 1))
              * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) * (b - a) / |h - ρ.im|) := by
  have hIexp : IntervalIntegrable
      (fun x : ℝ => tildeD31_explicitPart N ((x : ℂ) + h * I) * centeredResiduePhiExt N ((x : ℂ) + h * I))
      volume a b := by
    apply Continuous.intervalIntegrable
    have hcong : (fun x : ℝ => tildeD31_explicitPart N ((x : ℂ) + h * I) * centeredResiduePhiExt N ((x : ℂ) + h * I))
        = (fun x : ℝ =>
          (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))
            * centeredResiduePhiExt N ((x : ℂ) + h * I) / ((x : ℂ) + h * I - 2)
          + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ))
            * centeredResiduePhiExt N ((x : ℂ) + h * I) / ((x : ℂ) + h * I - 2) ^ 2
          + (g0 : ℂ) * centeredResiduePhiExt N ((x : ℂ) + h * I) / ((x : ℂ) + h * I - 1)
          + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))
            * centeredResiduePhiExt N ((x : ℂ) + h * I) / ((x : ℂ) + h * I - 1) ^ 2) := by
      funext x
      exact tildeD31_explicitPart_mul_centeredPhi N ((x : ℂ) + h * I)
    rw [hcong]
    have hc := ((((centeredContinuous_horizSeg_phi_pole N
        (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) 2 1 h (by simpa using hh)).add
      (centeredContinuous_horizSeg_phi_pole N ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) 2 2 h (by simpa using hh))).add
      (centeredContinuous_horizSeg_phi_pole N (g0 : ℂ) 1 1 h (by simpa using hh))).add
      (centeredContinuous_horizSeg_phi_pole N (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) 1 2 h (by simpa using hh)))
    convert hc using 1
    ext x
    simp only [Pi.add_apply, pow_one]
  have hIzero : IntervalIntegrable
      (fun x : ℝ => tildeD31_zeroLayer N ((x : ℂ) + h * I) * centeredResiduePhiExt N ((x : ℂ) + h * I))
      volume a b := by
    apply Continuous.intervalIntegrable
    have hcong : (fun x : ℝ => tildeD31_zeroLayer N ((x : ℂ) + h * I) * centeredResiduePhiExt N ((x : ℂ) + h * I))
        = (fun x : ℝ => ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * centeredResiduePhiExt N ((x : ℂ) + h * I)
            / ((x : ℂ) + h * I - (1 + ρ))) := by
      funext x
      exact tildeD31_zeroLayer_mul_centeredPhi N ((x : ℂ) + h * I)
    rw [hcong]
    apply continuous_finsetSum
    intro ρ hρmem
    have hne : h ≠ (1 + ρ).im := by simpa [eq_comm] using hρ ρ hρmem
    simpa only [pow_one] using
      (centeredContinuous_horizSeg_phi_pole N ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (1 + ρ) 1 h
        (by simpa using hne))
  have hIrho : IntervalIntegrable
      (fun x : ℝ => tildeD31_rhoLayer N ((x : ℂ) + h * I) * centeredResiduePhiExt N ((x : ℂ) + h * I))
      volume a b := by
    apply Continuous.intervalIntegrable
    have hcong : (fun x : ℝ => tildeD31_rhoLayer N ((x : ℂ) + h * I) * centeredResiduePhiExt N ((x : ℂ) + h * I))
        = (fun x : ℝ => ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * centeredResiduePhiExt N ((x : ℂ) + h * I)
            / ((x : ℂ) + h * I - ρ)) := by
      funext x
      exact tildeD31_rhoLayer_mul_centeredPhi N ((x : ℂ) + h * I)
    rw [hcong]
    apply continuous_finsetSum
    intro ρ hρmem
    have hne : h ≠ ρ.im := Ne.symm (hρ ρ hρmem)
    simpa only [pow_one] using
      (centeredContinuous_horizSeg_phi_pole N (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) ρ 1 h
        (by simpa using hne))
  have hEq : horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) h a b
      = horizSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) h a b
        + horizSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) h a b
        + horizSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) h a b := by
    have hfun : (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        = (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s
          + tildeD31_zeroLayer N s * centeredResiduePhiExt N s
          + tildeD31_rhoLayer N s * centeredResiduePhiExt N s) := by
      funext s
      rw [tildeD31_layer_decomp]
      ring
    rw [hfun, horizSeg_add _ _ h a b (hIexp.add hIzero) hIrho,
      horizSeg_add _ _ h a b hIexp hIzero]
  rw [hEq]
  have htri :
      ‖horizSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) h a b
        + horizSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) h a b
        + horizSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) h a b‖
      ≤ ‖horizSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) h a b‖
        + ‖horizSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) h a b‖
        + ‖horizSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) h a b‖ := by
    have h12 := norm_add_le (horizSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) h a b)
      (horizSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) h a b)
    have hAll := norm_add_le
      (horizSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) h a b
        + horizSeg (fun s => tildeD31_zeroLayer N s * centeredResiduePhiExt N s) h a b)
      (horizSeg (fun s => tildeD31_rhoLayer N s * centeredResiduePhiExt N s) h a b)
    linarith
  exact htri.trans (add_le_add
    (add_le_add (centeredHorizSeg_explicitPart_phi_norm_le N hh hb hN hab)
      (centeredHorizSeg_zeroLayer_phi_norm_le_abs N hb hN hρ hab))
    (centeredHorizSeg_rhoLayer_phi_norm_le_abs N hb hN hρ hab))
noncomputable def centeredHorizontalAsymConst : ℝ := 8 * horizontalAsymConst

lemma centeredHorizontalAsymConst_nonneg : 0 ≤ centeredHorizontalAsymConst := by
  exact mul_nonneg (by norm_num) horizontalAsymConst_nonneg

lemma centeredHorizontal_bound_of_height (N : ℕ) {h : ℝ}
    (hN : 3 ≤ N) (hL1 : (1 : ℝ) ≤ logN N) (hhpos : 0 < h)
    (hhge : (N : ℝ) * logN N ≤ h) (hhN : 2 * (N : ℝ) ≤ h)
    (hzero : ∀ ρ ∈ zetaZeros, |ρ.im| ≤ (N : ℝ) ∧ |(1 + ρ).im| ≤ (N : ℝ))
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im < h)
    (hc1 : ‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ ≤ 1 + |constC0|)
    (hc2 : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ ≤ 1)
    (hc4 : ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ ≤ |constC3|)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) h 0 2‖
      ≤ centeredHorizontalAsymConst * paramP N * logN N := by
  have hhpos' : 0 < h := hhpos
  have hh1 : 1 ≤ h := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hab : (0 : ℝ) ≤ 2 := by norm_num
  have hbound := centeredHorizSeg_tildeD31_phi_norm_le_abs N (h := h) hhpos.ne' (by norm_num) (by omega)
    (fun ρ hρmem => ne_of_lt (hρ ρ hρmem)) hab
  rw [abs_of_pos hhpos] at hbound
  let K : ℝ := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|
  have hKnn : 0 ≤ K := by dsimp [K]; positivity
  have hK : K ≤ 32 * paramP N * logN N ^ 2 := by
    simpa only [K, logN] using kappa_Icc_sum_le_two_P_log_sq N (by omega) hP
  have hbase : (4 * (4 * (N : ℝ))) ^ ((2 : ℝ) - 1) = 4 * (4 * (N : ℝ)) := by norm_num
  have hhalf : ∀ ρ ∈ zetaZeros, h / 2 ≤ h - (1 + ρ).im := by
    intro ρ hρ
    have hi := (hzero ρ hρ).2
    have h1 : (1 + ρ).im ≤ |(1 + ρ).im| := le_abs_self _
    have h2 : |(1 + ρ).im| ≤ h / 2 := by linarith
    have h3 : -|(1 + ρ).im| ≤ (1 + ρ).im := neg_abs_le _
    linarith [hhN]
  have hhalf' : ∀ ρ ∈ zetaZeros, h / 2 ≤ h - ρ.im := by
    intro ρ hρ
    have hi := (hzero ρ hρ).1
    have h1 : ρ.im ≤ |ρ.im| := le_abs_self _
    have h2 : |ρ.im| ≤ h / 2 := by linarith
    have h3 : -|ρ.im| ≤ ρ.im := neg_abs_le _
    linarith [hhN]
  have hE : (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / h
      + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / h ^ 2
      ≤ horizontalExplicitConst / h := by
    have h1 : (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / h
        ≤ (1 + |constC0| + ‖(g0 : ℂ)‖) / h := by
      apply div_le_div_of_nonneg_right _ hhpos.le
      linarith [abs_nonneg constC0, norm_nonneg (g0 : ℂ)]
    have hhsq : h ≤ h ^ 2 := by nlinarith
    have h2 : (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / h ^ 2
        ≤ (1 + |constC3|) / h := by
      calc
        _ ≤ (1 + |constC3|) / h ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          linarith [abs_nonneg constC3, norm_nonneg (M1U (paramP N : ℝ) : ℂ)]
        _ ≤ (1 + |constC3|) / h := by
          apply div_le_div_of_nonneg_left (by positivity) hhpos hhsq
    calc
      _ ≤ (1 + |constC0| + ‖(g0 : ℂ)‖) / h + (1 + |constC3|) / h := add_le_add h1 h2
      _ = horizontalExplicitConst / h := by unfold horizontalExplicitConst; ring
  have hZterm : ∀ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (4 * (4 * (N : ℝ))) ^ ((2 : ℝ) - 1)
        * K * ((2 : ℝ) - 0) / (h - (1 + ρ).im)
      ≤ 4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K / h := by
    intro ρ hρ
    have hρpos := zetaZero_norm_pos hρ
    have hLpos : 0 < logN N := by linarith
    have hnorm : ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖
        ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hLpos, mul_comm (logN N) ‖ρ‖]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (zetaZero_norm_pos hρ)
        (by nlinarith [hL1])
    rw [hbase]
    have hden := hhalf ρ hρ
    have hdenpos : 0 < h - (1 + ρ).im := by linarith
    have hd := div_le_div_of_nonneg_left
      (show 0 ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K * 2 by positivity)
      (by linarith : 0 < h / 2) hden
    calc
      _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K * 2
          / (h - (1 + ρ).im) := by
        apply div_le_div_of_nonneg_right _ hdenpos.le
        nlinarith [mul_le_mul_of_nonneg_right hnorm (by positivity :
          0 ≤ (4 * (4 * (N : ℝ))) * K * 2)]
      _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K * 2 / (h / 2) := hd
      _ = 4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K / h := by
        field_simp [hhpos.ne']
        ring_nf
  have hRterm : ∀ ρ ∈ zetaZeros,
      ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (4 * (4 * (N : ℝ))) ^ ((2 : ℝ) - 1)
        * K * ((2 : ℝ) - 0) / (h - ρ.im)
      ≤ 4 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K / h := by
    intro ρ hρ
    have hnorm : ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖
        = |constC3| * ‖(zetaZeroMult ρ : ℂ)‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hden := hhalf' ρ hρ
    have hdenpos : 0 < h - ρ.im := by linarith
    rw [hbase, hnorm]
    have hd := div_le_div_of_nonneg_left
      (show 0 ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K * 2 by positivity)
      (by linarith : 0 < h / 2) hden
    calc
      _ ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K * 2
          / (h - ρ.im) := by
        apply div_le_div_of_nonneg_right _ hdenpos.le
        norm_num
      _ ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K * 2 / (h / 2) := hd
      _ = 4 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K / h := by
        field_simp [hhpos.ne']
        ring_nf
  have hZsum : (∑ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (4 * (4 * (N : ℝ))) ^ ((2 : ℝ) - 1)
        * K * ((2 : ℝ) - 0) / (h - (1 + ρ).im))
      ≤ 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / h := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K / h :=
        Finset.sum_le_sum hZterm
      _ = 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / h := by
        calc
          _ = (∑ ρ ∈ zetaZeros,
              (4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)) * (4 * (4 * (N : ℝ))) * K) / h := by
            rw [Finset.sum_div]
          _ = 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / h := by
            simp only [horizontalZeroConst, Finset.sum_mul, Finset.mul_sum]
  have hRsum : (∑ ρ ∈ zetaZeros,
      ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (4 * (4 * (N : ℝ))) ^ ((2 : ℝ) - 1)
        * K * ((2 : ℝ) - 0) / (h - ρ.im))
      ≤ 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / h := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          4 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K / h :=
        Finset.sum_le_sum hRterm
      _ = 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / h := by
        calc
          _ = (∑ ρ ∈ zetaZeros,
              (4 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖)) * (4 * (4 * (N : ℝ))) * K) / h := by
            rw [Finset.sum_div]
          _ = 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / h := by
            simp only [horizontalRhoConst, Finset.sum_mul, Finset.mul_sum]
  have hZsumAbs : (∑ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (4 * (4 * (N : ℝ))) * K * ((2 : ℝ) - 0)
        / |h - (1 + ρ).im|)
      ≤ 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / h := by
    calc
      _ = ∑ ρ ∈ zetaZeros,
          ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (4 * (4 * (N : ℝ))) * K * ((2 : ℝ) - 0)
            / (h - (1 + ρ).im) := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        rw [abs_of_pos (by linarith [hhalf ρ hρ])]
      _ ≤ _ := by
        have hz := hZsum
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hz
        simpa only [K, mul_assoc] using hz
  have hRsumAbs : (∑ ρ ∈ zetaZeros,
      ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (4 * (4 * (N : ℝ))) * K * ((2 : ℝ) - 0)
        / |h - ρ.im|)
      ≤ 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / h := by
    calc
      _ = ∑ ρ ∈ zetaZeros,
          ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (4 * (4 * (N : ℝ))) * K * ((2 : ℝ) - 0)
            / (h - ρ.im) := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        rw [abs_of_pos (by linarith [hhalf' ρ hρ])]
      _ ≤ _ := by
        have hr := hRsum
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hr
        simpa only [K, mul_assoc] using hr
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hbound
  simp only [hbase] at hZsum hRsum
  have hfirst : (((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / h
      + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / h ^ 2)
      * (4 * (4 * (N : ℝ))) * K * ((2 : ℝ) - 0))
      ≤ horizontalExplicitConst / h * (4 * (4 * (N : ℝ))) * K * 2 := by
    have hcoef : 0 ≤ (4 * (4 * (N : ℝ))) * K * 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hE hcoef
    have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hmain := hbound.trans (add_le_add (add_le_add hfirst
    (by simpa only [mul_assoc] using hZsumAbs))
    (by simpa only [mul_assoc] using hRsumAbs))
  have hbig : (horizontalExplicitConst / h * (4 * (4 * (N : ℝ))) * K * 2
      + 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / h
      + 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / h)
      ≤ (2 * horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst)
        * (4 * (4 * (N : ℝ))) * (32 * paramP N * logN N ^ 2) / h := by
    have hnn : 0 ≤ (4 * (4 * (N : ℝ))) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hK
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) horizontalExplicitConst_nonneg)
        (div_nonneg hnn hhpos.le))
    have h2 := mul_le_mul_of_nonneg_left hK
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) horizontalZeroConst_nonneg)
        (div_nonneg hnn hhpos.le))
    have h3 := mul_le_mul_of_nonneg_left hK
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) horizontalRhoConst_nonneg)
        (div_nonneg hnn hhpos.le))
    ring_nf at h1 h2 h3 ⊢
    nlinarith
  have heq0 : (2 * horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst)
        * (4 * (4 * (N : ℝ))) * (32 * paramP N * logN N ^ 2) /
          ((N : ℝ) * logN N)
        = centeredHorizontalAsymConst * paramP N * logN N := by
    unfold centeredHorizontalAsymConst horizontalAsymConst
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hLne : logN N ≠ 0 := ne_of_gt (by linarith : 0 < logN N)
    field_simp [hNne, hLne]
    ring
  calc
    _ ≤ horizontalExplicitConst / h * (4 * (4 * (N : ℝ))) * K * 2
        + 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / h
        + 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / h := by
      simpa only [mul_assoc] using hmain
    _ ≤ (2 * horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst)
        * (4 * (4 * (N : ℝ))) * (32 * paramP N * logN N ^ 2) / h := hbig
    _ ≤ (2 * horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst)
        * (4 * (4 * (N : ℝ))) * (32 * paramP N * logN N ^ 2) /
          ((N : ℝ) * logN N) := by
      have hnum : 0 ≤ (2 * horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst)
          * (4 * (4 * (N : ℝ))) * (32 * paramP N * logN N ^ 2) := by
        have hE := horizontalExplicitConst_nonneg
        have hZ := horizontalZeroConst_nonneg
        have hR := horizontalRhoConst_nonneg
        have hP := (paramP_pos N).le
        positivity
      exact div_le_div_of_nonneg_left hnum
        (mul_pos (by exact_mod_cast (by omega : 0 < N)) (by linarith)) hhge
    _ ≤ centeredHorizontalAsymConst * paramP N * logN N := heq0.le

lemma centeredHorizontal_bound_of_height_general (N : ℕ) {h b : ℝ}
    (hN : 3 ≤ N) (hL1 : (1 : ℝ) ≤ logN N) (hh : h ≠ 0)
    (hhge : (N : ℝ) * logN N ≤ |h|) (hhN : 2 * (N : ℝ) ≤ |h|)
    (hb2 : 2 ≤ b) (hb3 : b ≤ 3)
    (hzero : ∀ ρ ∈ zetaZeros, |ρ.im| ≤ (N : ℝ) ∧ |(1 + ρ).im| ≤ (N : ℝ))
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im ≠ h)
    (hc1 : ‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ ≤ 1 + |constC0|)
    (hc2 : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ ≤ 1)
    (hc4 : ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖ ≤ |constC3|)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) h 0 b‖
      ≤ 12288 * centeredHorizontalAsymConst * paramP N * (N : ℝ) ^ (b - 1) *
        logN N ^ 2 / |h| := by
  have hbound := centeredHorizSeg_tildeD31_phi_norm_le_abs N (h := h) hh
    (by linarith) (by omega) hρ (a := 0) (b := b) (by linarith)
  have habspos : 0 < |h| := abs_pos.mpr hh
  let K : ℝ := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|
  let B : ℝ := 4 * (4 * (N : ℝ)) ^ (b - 1)
  have hKnn : 0 ≤ K := by dsimp [K]; positivity
  have hK : K ≤ 32 * paramP N * logN N ^ 2 := by
    simpa only [K, logN] using kappa_Icc_sum_le_two_P_log_sq N (by omega) hP
  have hBnn : 0 ≤ B := by dsimp [B]; positivity
  have hB : B ≤ 64 * (N : ℝ) ^ 2 := by
    have hbase1 : (1 : ℝ) ≤ 4 * (N : ℝ) := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    dsimp [B]
    calc
      4 * (4 * (N : ℝ)) ^ (b - 1) ≤ 4 * (4 * (N : ℝ)) ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)) (by norm_num)
      _ = _ := by rw [Real.rpow_two]; ring
  have hhalf : ∀ ρ ∈ zetaZeros, |h| / 2 ≤ |h - (1 + ρ).im| := by
    intro ρ hρmem
    have hi := (hzero ρ hρmem).2
    have h1 : (1 + ρ).im ≤ |(1 + ρ).im| := le_abs_self _
    have h2 : -|(1 + ρ).im| ≤ (1 + ρ).im := neg_abs_le _
    rcases le_total 0 h with hhpos | hhneg
    · rw [abs_of_nonneg hhpos] at hhN
      rw [abs_of_nonneg hhpos]
      rw [abs_of_nonneg (by linarith : 0 ≤ h - (1 + ρ).im)]
      linarith
    · rw [abs_of_nonpos hhneg] at hhN
      rw [abs_of_nonpos hhneg]
      rw [abs_of_nonpos (by linarith : h - (1 + ρ).im ≤ 0)]
      linarith
  have hhalf' : ∀ ρ ∈ zetaZeros, |h| / 2 ≤ |h - ρ.im| := by
    intro ρ hρmem
    have hi := (hzero ρ hρmem).1
    have h1 : ρ.im ≤ |ρ.im| := le_abs_self _
    have h2 : -|ρ.im| ≤ ρ.im := neg_abs_le _
    rcases le_total 0 h with hhpos | hhneg
    · rw [abs_of_nonneg hhpos] at hhN
      rw [abs_of_nonneg hhpos]
      rw [abs_of_nonneg (by linarith : 0 ≤ h - ρ.im)]
      linarith
    · rw [abs_of_nonpos hhneg] at hhN
      rw [abs_of_nonpos hhneg]
      rw [abs_of_nonpos (by linarith : h - ρ.im ≤ 0)]
      linarith
  have hE : (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
      + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) / |h| ^ 2
      ≤ horizontalExplicitConst / |h| := by
    have h1 : (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
        ≤ (1 + |constC0| + ‖(g0 : ℂ)‖) / |h| := by
      apply div_le_div_of_nonneg_right _ habspos.le
      linarith [abs_nonneg constC0, norm_nonneg (g0 : ℂ)]
    have hhsq : |h| ≤ |h| ^ 2 := by
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have habs1 : 1 ≤ |h| := by nlinarith
      nlinarith
    have h2 : (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) / |h| ^ 2 ≤ (1 + |constC3|) / |h| := by
      calc
        _ ≤ (1 + |constC3|) / |h| ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          linarith [abs_nonneg constC3]
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) habspos hhsq
    calc
      _ ≤ (1 + |constC0| + ‖(g0 : ℂ)‖) / |h| + (1 + |constC3|) / |h| := add_le_add h1 h2
      _ = _ := by unfold horizontalExplicitConst; ring
  have hfirst :
      ((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
        + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
          + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) / |h| ^ 2) * B * K * b
      ≤ horizontalExplicitConst * B * K * b / |h| := by
    have hcoef : 0 ≤ B * K * b := by positivity
    have hh := mul_le_mul_of_nonneg_right hE hcoef
    calc
      _ = ((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
          + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
            + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ))‖) / |h| ^ 2) * (B * K * b) := by ring
      _ ≤ (horizontalExplicitConst / |h|) * (B * K * b) := hh
      _ = _ := by ring
  have hZterm : ∀ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * B * K * b / |h - (1 + ρ).im|
      ≤ 4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * B * K * b / |h| := by
    intro ρ hρmem
    have hρpos := zetaZero_norm_pos hρmem
    have hLpos : 0 < logN N := by linarith
    have hnorm : ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖
        ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hLpos, mul_comm (logN N) ‖ρ‖]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hρpos (by nlinarith [hL1])
    have hden := hhalf ρ hρmem
    have hne : h - (1 + ρ).im ≠ 0 := by
      intro heq
      rw [heq, abs_zero] at hden
      linarith [abs_pos.mpr hh]
    have hdenpos : 0 < |h - (1 + ρ).im| := abs_pos.mpr hne
    calc
      _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * B * K * b / |h - (1 + ρ).im| := by
        apply div_le_div_of_nonneg_right _ hdenpos.le
        nlinarith [mul_le_mul_of_nonneg_right hnorm (by positivity : 0 ≤ B * K * b)]
      _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * B * K * b / (|h| / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hden
      _ = 2 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * B * K * b / |h| := by
        field_simp [habspos.ne']
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ habspos.le
        have hb : 0 ≤ b := by linarith
        have hcoef : 0 ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * B * K * b := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hcoef (by norm_num : (0 : ℝ) ≤ 2)]
  have hRterm : ∀ ρ ∈ zetaZeros,
      ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * B * K * b / |h - ρ.im|
      ≤ 4 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * B * K * b / |h| := by
    intro ρ hρmem
    have hnorm : ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖
        = |constC3| * ‖(zetaZeroMult ρ : ℂ)‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hden := hhalf' ρ hρmem
    have hne : h - ρ.im ≠ 0 := by
      intro heq
      rw [heq, abs_zero] at hden
      linarith [abs_pos.mpr hh]
    have hdenpos : 0 < |h - ρ.im| := abs_pos.mpr hne
    rw [hnorm]
    calc
      _ ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * B * K * b / |h - ρ.im| :=
        div_le_div_of_nonneg_right le_rfl hdenpos.le
      _ ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * B * K * b / (|h| / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hden
      _ = 2 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * B * K * b / |h| := by
        field_simp [habspos.ne']
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ habspos.le
        have hb : 0 ≤ b := by linarith
        have hcoef : 0 ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * B * K * b := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hcoef (by norm_num : (0 : ℝ) ≤ 2)]
  have hZsum : (∑ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * B * K * b / |h - (1 + ρ).im|)
      ≤ 4 * horizontalZeroConst * B * K * b / |h| := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros, 4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * B * K * b / |h| :=
        Finset.sum_le_sum hZterm
      _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        simp only [horizontalZeroConst, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ρ hρ
        ring
  have hRsum : (∑ ρ ∈ zetaZeros,
      ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * B * K * b / |h - ρ.im|)
      ≤ 4 * horizontalRhoConst * B * K * b / |h| := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros, 4 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * B * K * b / |h| :=
        Finset.sum_le_sum hRterm
      _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        simp only [horizontalRhoConst, Finset.sum_mul, Finset.mul_sum]
  simp only [sub_zero] at hbound
  dsimp only [B, K] at hfirst hZsum hRsum
  have hmain := hbound.trans (add_le_add (add_le_add hfirst hZsum) hRsum)
  have hbig : horizontalExplicitConst * B * K * b / |h|
      + 4 * horizontalZeroConst * B * K * b / |h| + 4 * horizontalRhoConst * B * K * b / |h|
      ≤ (horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst)
        * (64 * (N : ℝ) ^ 2) * (32 * paramP N * logN N ^ 2) * 3 / |h| := by
    have hC : 0 ≤ horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst := by
      have := horizontalExplicitConst_nonneg
      have := horizontalZeroConst_nonneg
      have := horizontalRhoConst_nonneg
      positivity
    have hP0 : 0 ≤ paramP N := (paramP_pos N).le
    have hL0 : 0 ≤ logN N := by linarith
    have h1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hC (by positivity : 0 ≤ K * b / |h|))
    have h2 := mul_le_mul_of_nonneg_left hK
      (mul_nonneg (mul_nonneg hC (by positivity : 0 ≤ (64 * (N : ℝ) ^ 2) * b / |h|))
        (by positivity : 0 ≤ (32 : ℝ)))
    have h3 := mul_le_mul_of_nonneg_left hb3 (by positivity :
      0 ≤ (horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst) *
        (64 * (N : ℝ) ^ 2) * K / |h|)
    calc
      _ = (horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst) *
          B * K * b / |h| := by ring
      _ ≤ (horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst) *
          (64 * (N : ℝ) ^ 2) * (32 * paramP N * logN N ^ 2) * 3 / |h| := by
        gcongr
  have hBsharp : B ≤ 64 * (N : ℝ) ^ (b - 1) := by
    have hN4 : (0 : ℝ) ≤ 4 * (N : ℝ) := by positivity
    have h4 : (4 : ℝ) ^ (b - 1) ≤ 16 := by
      calc
        (4 : ℝ) ^ (b - 1) ≤ (4 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 16 := by norm_num
    dsimp [B]
    rw [Real.mul_rpow (x := (4 : ℝ)) (y := (N : ℝ)) (by norm_num) (Nat.cast_nonneg N)]
    calc
      4 * ((4 : ℝ) ^ (b - 1) * (N : ℝ) ^ (b - 1)) ≤
          4 * (16 * (N : ℝ) ^ (b - 1)) := by gcongr
      _ = _ := by ring
  have hCsum : horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst
      ≤ 2 * centeredHorizontalAsymConst := by
    unfold centeredHorizontalAsymConst horizontalAsymConst
    have hE0 := horizontalExplicitConst_nonneg
    have hZ0 := horizontalZeroConst_nonneg
    have hR0 := horizontalRhoConst_nonneg
    nlinarith
  have hC : 0 ≤ horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst := by
    have hE0 := horizontalExplicitConst_nonneg
    have hZ0 := horizontalZeroConst_nonneg
    have hR0 := horizontalRhoConst_nonneg
    positivity
  have hAnn := centeredHorizontalAsymConst_nonneg
  calc
    _ ≤ horizontalExplicitConst * B * K * b / |h| + 4 * horizontalZeroConst * B * K * b / |h|
        + 4 * horizontalRhoConst * B * K * b / |h| := by simpa only [B, K] using hmain
    _ = (horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst) *
        B * K * b / |h| := by ring
    _ ≤ (horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst) *
        B * K * 3 / |h| := by gcongr
    _ ≤ (2 * centeredHorizontalAsymConst) * (64 * (N : ℝ) ^ (b - 1)) *
        K * 3 / |h| := by gcongr
    _ ≤ (2 * centeredHorizontalAsymConst) * (64 * (N : ℝ) ^ (b - 1)) *
        (32 * paramP N * logN N ^ 2) * 3 / |h| := by gcongr
    _ = _ := by ring

lemma centeredHorizontal_positive_bound_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        ((N : ℝ) * logN N) 0 2‖
        ≤ centeredHorizontalAsymConst * paramP N * logN N := by
  filter_upwards [horizontal_height_eventually, horizontal_coeff_bound_eventually,
    eventually_ge_atTop 3, eventually_two_mul_paramP_sq_lt] with N hheight hcoeff hN hP
  rcases hheight with ⟨hL1, hhN, hzero⟩
  rcases hcoeff with ⟨hc1, hc2, hc4, hg⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by linarith
  apply centeredHorizontal_bound_of_height N hN (by linarith) (mul_pos hNpos hLpos) (le_refl _) hhN hzero _ hc1 hc2 hc4 hP.le
  intro ρ hρ
  have hi := (hzero ρ hρ).1
  have hri : ρ.im ≤ |ρ.im| := le_abs_self _
  nlinarith [hhN]

lemma centeredHorizontal_bound_div_NL_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
          ((N : ℝ) * logN N) 0 2‖ / ((N : ℝ) / logN N)
        ≤ centeredHorizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
  filter_upwards [centeredHorizontal_positive_bound_eventually,
    eventually_ge_atTop 3] with N hp hN
  have hL1 : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hLnn : 0 ≤ logN N := by linarith
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos (by linarith)
  calc
    _ ≤ (centeredHorizontalAsymConst * paramP N * logN N)
        / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hp hden.le
    _ = centeredHorizontalAsymConst * (paramP N * logN N ^ 2 / (N : ℝ)) := by
      field_simp [hNpos.ne', (by linarith : logN N ≠ 0)]
    _ ≤ centeredHorizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ centeredHorizontalAsymConst_nonneg
      apply (div_le_div_iff₀ hNpos hNpos).2
      have hL4 : logN N ^ 2 ≤ logN N ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left hL1 (sq_nonneg (logN N))
        have h2 := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ logN N ^ 3)
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hL4 (paramP_pos N).le
      nlinarith

lemma centeredHorizontal_positive_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        ((N : ℝ) * logN N) 0 2‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  apply squeeze_zero' ?_ _
    (by simpa using tendsto_paramP_log4_div_N.const_mul centeredHorizontalAsymConst)
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  filter_upwards [centeredHorizontal_bound_div_NL_eventually] with N hN
  exact hN


lemma centeredHorizontal_bound_of_negative_height (N : ℕ) {h : ℝ}
    (hN : 3 ≤ N) (hL1 : (1 : ℝ) ≤ logN N) (hhneg : h < 0)
    (hhge : h ≤ -((N : ℝ) * logN N)) (hhN : h ≤ -2 * (N : ℝ))
    (hzero : ∀ ρ ∈ zetaZeros, |ρ.im| ≤ (N : ℝ) ∧ |(1 + ρ).im| ≤ (N : ℝ))
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im ≠ h)
    (hc1 : ‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ ≤ 1 + |constC0|)
    (hc2 : ‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖ ≤ 1)
    (hc4 : ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ ≤ |constC3|)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) h 0 2‖
      ≤ centeredHorizontalAsymConst * paramP N * logN N := by
  have hhpos' : 0 < -h := neg_pos.mpr hhneg
  have hh1 : 1 ≤ -h := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    linarith
  have hab : (0 : ℝ) ≤ 2 := by norm_num
  have hbound := centeredHorizSeg_tildeD31_phi_norm_le_abs N (h := h) (by linarith) (by norm_num) (by omega)
    hρ hab
  rw [abs_of_neg hhneg] at hbound
  let K : ℝ := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|
  have hKnn : 0 ≤ K := by dsimp [K]; positivity
  have hK : K ≤ 32 * paramP N * logN N ^ 2 := by
    simpa only [K, logN] using kappa_Icc_sum_le_two_P_log_sq N (by omega) hP
  have hbase : (4 * (4 * (N : ℝ))) ^ ((2 : ℝ) - 1) = 4 * (4 * (N : ℝ)) := by norm_num
  have hhalf : ∀ ρ ∈ zetaZeros, (-h) / 2 ≤ (1 + ρ).im - h := by
    intro ρ hρ
    have hi := (hzero ρ hρ).2
    have h1 : (1 + ρ).im ≤ |(1 + ρ).im| := le_abs_self _
    have h2 : |(1 + ρ).im| ≤ -h / 2 := by linarith
    have h3 : -|(1 + ρ).im| ≤ (1 + ρ).im := neg_abs_le _
    linarith [hhN]
  have hhalf' : ∀ ρ ∈ zetaZeros, (-h) / 2 ≤ ρ.im - h := by
    intro ρ hρ
    have hi := (hzero ρ hρ).1
    have h1 : ρ.im ≤ |ρ.im| := le_abs_self _
    have h2 : |ρ.im| ≤ -h / 2 := by linarith
    have h3 : -|ρ.im| ≤ ρ.im := neg_abs_le _
    linarith [hhN]
  have hE : (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
      + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2
      ≤ horizontalExplicitConst / |h| := by
    have h1 : (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
        ≤ (1 + |constC0| + ‖(g0 : ℂ)‖) / |h| := by
      apply div_le_div_of_nonneg_right _ (abs_nonneg h)
      linarith [abs_nonneg constC0, norm_nonneg (g0 : ℂ)]
    have hhsq : |h| ≤ |h| ^ 2 := by rw [abs_of_neg hhneg]; nlinarith [sq_nonneg (-h)]
    have h2 : (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2
        ≤ (1 + |constC3|) / |h| := by
      calc
        _ ≤ (1 + |constC3|) / |h| ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          linarith [abs_nonneg constC3, norm_nonneg (M1U (paramP N : ℝ) : ℂ)]
        _ ≤ (1 + |constC3|) / |h| := by
          apply div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr (by linarith : h ≠ 0)) hhsq
    calc
      _ ≤ (1 + |constC0| + ‖(g0 : ℂ)‖) / |h| + (1 + |constC3|) / |h| := add_le_add h1 h2
      _ = horizontalExplicitConst / |h| := by unfold horizontalExplicitConst; ring
  have hZterm : ∀ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (4 * (4 * (N : ℝ))) ^ ((2 : ℝ) - 1)
        * K * ((2 : ℝ) - 0) / |h - (1 + ρ).im|
      ≤ 4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K / |h| := by
    intro ρ hρ
    have hρpos := zetaZero_norm_pos hρ
    have hLpos : 0 < logN N := by linarith
    have hnorm : ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖
        ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hLpos, mul_comm (logN N) ‖ρ‖]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (zetaZero_norm_pos hρ)
        (by nlinarith [hL1])
    rw [hbase]
    have hden := hhalf ρ hρ
    have hdenpos : 0 < |h - (1 + ρ).im| := by rw [abs_of_neg (by linarith : h - (1 + ρ).im < 0)]; linarith
    have hd := div_le_div_of_nonneg_left
      (show 0 ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K * 2 by positivity)
      (by linarith : 0 < -h / 2) hden
    calc
      _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K * 2
          / |h - (1 + ρ).im| := by
        apply div_le_div_of_nonneg_right _ hdenpos.le
        nlinarith [mul_le_mul_of_nonneg_right hnorm (by positivity :
          0 ≤ (4 * (4 * (N : ℝ))) * K * 2)]
      _ ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K * 2 / ((-h) / 2) := by
        rw [abs_of_neg (by linarith : h - (1 + ρ).im < 0)]
        simpa only [neg_sub] using hd
      _ = 4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K / |h| := by
        rw [abs_of_neg hhneg]
        field_simp [(by linarith : h ≠ 0), (by linarith : -h ≠ 0)]
        ring_nf
  have hRterm : ∀ ρ ∈ zetaZeros,
      ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (4 * (4 * (N : ℝ))) ^ ((2 : ℝ) - 1)
        * K * ((2 : ℝ) - 0) / |h - ρ.im|
      ≤ 4 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K / |h| := by
    intro ρ hρ
    have hnorm : ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖
        = |constC3| * ‖(zetaZeroMult ρ : ℂ)‖ := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hden := hhalf' ρ hρ
    have hdenpos : 0 < |h - ρ.im| := by rw [abs_of_neg (by linarith : h - ρ.im < 0)]; linarith
    rw [hbase, hnorm]
    have hd := div_le_div_of_nonneg_left
      (show 0 ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K * 2 by positivity)
      (by linarith : 0 < -h / 2) hden
    calc
      _ ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K * 2
          / |h - ρ.im| := by
        apply div_le_div_of_nonneg_right _ hdenpos.le
        norm_num
      _ ≤ (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K * 2 / ((-h) / 2) := by
        rw [abs_of_neg (by linarith : h - ρ.im < 0)]
        simpa only [neg_sub] using hd
      _ = 4 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K / |h| := by
        rw [abs_of_neg hhneg]
        field_simp [(by linarith : h ≠ 0), (by linarith : -h ≠ 0)]
        ring_nf
  have hZsum : (∑ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (4 * (4 * (N : ℝ))) ^ ((2 : ℝ) - 1)
        * K * ((2 : ℝ) - 0) / |h - (1 + ρ).im|)
      ≤ 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / |h| := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (4 * (4 * (N : ℝ))) * K / |h| :=
        Finset.sum_le_sum hZterm
      _ = 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / |h| := by
        calc
          _ = (∑ ρ ∈ zetaZeros,
              (4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)) * (4 * (4 * (N : ℝ))) * K) / |h| := by
            rw [Finset.sum_div]
          _ = 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / |h| := by
            simp only [horizontalZeroConst, Finset.sum_mul, Finset.mul_sum]
  have hRsum : (∑ ρ ∈ zetaZeros,
      ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (4 * (4 * (N : ℝ))) ^ ((2 : ℝ) - 1)
        * K * ((2 : ℝ) - 0) / |h - ρ.im|)
      ≤ 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / |h| := by
    calc
      _ ≤ ∑ ρ ∈ zetaZeros,
          4 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖) * (4 * (4 * (N : ℝ))) * K / |h| :=
        Finset.sum_le_sum hRterm
      _ = 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / |h| := by
        calc
          _ = (∑ ρ ∈ zetaZeros,
              (4 * (|constC3| * ‖(zetaZeroMult ρ : ℂ)‖)) * (4 * (4 * (N : ℝ))) * K) / |h| := by
            rw [Finset.sum_div]
          _ = 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / |h| := by
            simp only [horizontalRhoConst, Finset.sum_mul, Finset.mul_sum]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hbound
  simp only [hbase] at hZsum hRsum
  have hfirst : (((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
      + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
        + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2)
      * (4 * (4 * (N : ℝ))) * K * ((2 : ℝ) - 0))
      ≤ horizontalExplicitConst / |h| * (4 * (4 * (N : ℝ))) * K * 2 := by
    have hcoef : 0 ≤ (4 * (4 * (N : ℝ))) * K * 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hE hcoef
    have h2 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hfirst' := hfirst
  rw [abs_of_neg hhneg] at hfirst'
  have hmain := hbound.trans (add_le_add (add_le_add hfirst'
    (by simpa only [mul_assoc] using hZsum))
    (by simpa only [mul_assoc] using hRsum))
  have hmain' : ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s) h 0 2‖
      ≤ horizontalExplicitConst / |h| * (4 * (4 * (N : ℝ))) * K * 2
        + 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / |h|
        + 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / |h| := by
    simpa only [abs_of_neg hhneg, mul_assoc] using hmain
  have hbig : (horizontalExplicitConst / |h| * (4 * (4 * (N : ℝ))) * K * 2
      + 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / |h|
      + 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / |h|)
      ≤ (2 * horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst)
        * (4 * (4 * (N : ℝ))) * (32 * paramP N * logN N ^ 2) / |h| := by
    have hnn : 0 ≤ (4 * (4 * (N : ℝ))) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hK
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) horizontalExplicitConst_nonneg)
        (div_nonneg hnn (abs_nonneg h)))
    have h2 := mul_le_mul_of_nonneg_left hK
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) horizontalZeroConst_nonneg)
        (div_nonneg hnn (abs_nonneg h)))
    have h3 := mul_le_mul_of_nonneg_left hK
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) horizontalRhoConst_nonneg)
        (div_nonneg hnn (abs_nonneg h)))
    ring_nf at h1 h2 h3 ⊢
    nlinarith
  have heq0 : (2 * horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst)
        * (4 * (4 * (N : ℝ))) * (32 * paramP N * logN N ^ 2) /
          ((N : ℝ) * logN N)
        = centeredHorizontalAsymConst * paramP N * logN N := by
    unfold centeredHorizontalAsymConst horizontalAsymConst
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hLne : logN N ≠ 0 := ne_of_gt (by linarith : 0 < logN N)
    field_simp [hNne, hLne]
    ring
  calc
    _ ≤ horizontalExplicitConst / |h| * (4 * (4 * (N : ℝ))) * K * 2
        + 4 * horizontalZeroConst * (4 * (4 * (N : ℝ))) * K / |h|
        + 4 * horizontalRhoConst * (4 * (4 * (N : ℝ))) * K / |h| := hmain'
    _ ≤ (2 * horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst)
        * (4 * (4 * (N : ℝ))) * (32 * paramP N * logN N ^ 2) / |h| := hbig
    _ ≤ (2 * horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst)
        * (4 * (4 * (N : ℝ))) * (32 * paramP N * logN N ^ 2) /
          ((N : ℝ) * logN N) := by
      rw [abs_of_neg hhneg]
      have hnum : 0 ≤ (2 * horizontalExplicitConst + 4 * horizontalZeroConst + 4 * horizontalRhoConst)
          * (4 * (4 * (N : ℝ))) * (32 * paramP N * logN N ^ 2) := by
        have hE := horizontalExplicitConst_nonneg
        have hZ := horizontalZeroConst_nonneg
        have hR := horizontalRhoConst_nonneg
        have hP := (paramP_pos N).le
        positivity
      exact div_le_div_of_nonneg_left hnum
        (mul_pos (by exact_mod_cast (by omega : 0 < N)) (by linarith))
        (by linarith)
    _ ≤ centeredHorizontalAsymConst * paramP N * logN N := heq0.le


lemma centeredHorizontal_negative_bound_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (-((N : ℝ) * logN N)) 0 2‖
        ≤ centeredHorizontalAsymConst * paramP N * logN N := by
  filter_upwards [horizontal_height_eventually, horizontal_coeff_bound_eventually,
    eventually_ge_atTop 3, eventually_two_mul_paramP_sq_lt] with N hheight hcoeff hN hP
  rcases hheight with ⟨hL1, hhN, hzero⟩
  rcases hcoeff with ⟨hc1, hc2, hc4, hg⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by linarith
  apply centeredHorizontal_bound_of_negative_height N hN (h := -((N : ℝ) * logN N)) (by linarith) (by linarith)
    (le_refl _) (by linarith) hzero _ hc1 hc2 hc4 hP.le
  intro ρ hρ
  have hi := (hzero ρ hρ).1
  have hri : ρ.im ≤ |ρ.im| := le_abs_self _
  have hrneg : -|ρ.im| ≤ ρ.im := neg_abs_le _
  intro heq
  have hi := (hzero ρ hρ).1
  have hH : (N : ℝ) < (N : ℝ) * logN N := by nlinarith
  linarith

lemma centeredHorizontal_negative_bound_div_NL_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
          (-((N : ℝ) * logN N)) 0 2‖ / ((N : ℝ) / logN N)
        ≤ centeredHorizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
  filter_upwards [centeredHorizontal_negative_bound_eventually,
    eventually_ge_atTop 3] with N hp hN
  have hL1 : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hLnn : 0 ≤ logN N := by linarith
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos (by linarith)
  calc
    _ ≤ (centeredHorizontalAsymConst * paramP N * logN N)
        / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hp hden.le
    _ = centeredHorizontalAsymConst * (paramP N * logN N ^ 2 / (N : ℝ)) := by
      field_simp [hNpos.ne', (by linarith : logN N ≠ 0)]
    _ ≤ centeredHorizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ centeredHorizontalAsymConst_nonneg
      apply (div_le_div_iff₀ hNpos hNpos).2
      have hL4 : logN N ^ 2 ≤ logN N ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left hL1 (sq_nonneg (logN N))
        have h2 := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ logN N ^ 3)
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hL4 (paramP_pos N).le
      nlinarith

lemma centeredHorizontal_negative_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (-((N : ℝ) * logN N)) 0 2‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  apply squeeze_zero' ?_ _
    (by simpa using tendsto_paramP_log4_div_N.const_mul centeredHorizontalAsymConst)
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  filter_upwards [centeredHorizontal_negative_bound_div_NL_eventually] with N hN
  exact hN
lemma centeredPerronHeight_ge_Nlog (N : ℕ) (hN : 2 ≤ N) (heps : 0 ≤ perronEps N) :
    (N : ℝ) * logN N ≤ (N : ℝ) ^ (4 + perronEps N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : logN N ≤ (N : ℝ) := by
    unfold logN
    linarith [Real.log_le_sub_one_of_pos hNpos]
  calc
    (N : ℝ) * logN N ≤ (N : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlog hNpos.le
    _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (N : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    _ ≤ (N : ℝ) ^ (4 + perronEps N) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

lemma centeredHorizontal_truncation_positive_bound_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 2‖
        ≤ centeredHorizontalAsymConst * paramP N * logN N := by
  filter_upwards [horizontal_height_eventually, horizontal_coeff_bound_eventually,
    eventually_ge_atTop 3, eventually_two_mul_paramP_sq_lt,
    eventually_perronEps_pos] with N hheight hcoeff hN hP heps
  rcases hheight with ⟨hL1, hhN, hzero⟩
  rcases hcoeff with ⟨hc1, hc2, hc4, hg⟩
  have hT := centeredPerronHeight_ge_Nlog N (by omega) heps.le
  have hNT : (N : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) := by nlinarith
  have hTpos : 0 < (N : ℝ) ^ (4 + perronEps N) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  apply centeredHorizontal_bound_of_height N hN (by linarith) hTpos hT (by linarith) hzero _ hc1 hc2 hc4 hP.le
  intro ρ hρ
  have hi := (hzero ρ hρ).1
  have hri : ρ.im ≤ |ρ.im| := le_abs_self _
  linarith

lemma centeredHorizontal_truncation_negative_bound_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 2‖
        ≤ centeredHorizontalAsymConst * paramP N * logN N := by
  filter_upwards [horizontal_height_eventually, horizontal_coeff_bound_eventually,
    eventually_ge_atTop 3, eventually_two_mul_paramP_sq_lt,
    eventually_perronEps_pos] with N hheight hcoeff hN hP heps
  rcases hheight with ⟨hL1, hhN, hzero⟩
  rcases hcoeff with ⟨hc1, hc2, hc4, hg⟩
  have hT := centeredPerronHeight_ge_Nlog N (by omega) heps.le
  have hNT : (N : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) := by nlinarith
  have hTpos : 0 < (N : ℝ) ^ (4 + perronEps N) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  apply centeredHorizontal_bound_of_negative_height N hN (by linarith) (by linarith)
    (by linarith) (by linarith) hzero _ hc1 hc2 hc4 hP.le
  intro ρ hρ
  have hi := (hzero ρ hρ).1
  have hri : ρ.im ≤ |ρ.im| := le_abs_self _
  have hrneg : -|ρ.im| ≤ ρ.im := neg_abs_le _
  intro heq
  linarith
lemma centeredHorizontal_general_positive_bound_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖
        ≤ 12288 * centeredHorizontalAsymConst * paramP N *
          (N : ℝ) ^ (1 + perronEps N / 2) * logN N ^ 2 /
          (N : ℝ) ^ (4 + perronEps N) := by
  filter_upwards [horizontal_height_eventually, horizontal_coeff_bound_eventually,
    eventually_ge_atTop 3, eventually_two_mul_paramP_sq_lt,
    eventually_perronEps_pos, eventually_perronEps_lt_one]
    with N hheight hcoeff hN hP heps hepslt
  rcases hheight with ⟨hL1, hhN, hzero⟩
  rcases hcoeff with ⟨hc1, hc2, hc4, hg⟩
  have hT := centeredPerronHeight_ge_Nlog N (by omega) heps.le
  have hNT : (N : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) := by nlinarith
  have hNTstrict : (N : ℝ) < (N : ℝ) ^ (4 + perronEps N) := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    nlinarith
  have hTpos : 0 < (N : ℝ) ^ (4 + perronEps N) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hh := centeredHorizontal_bound_of_height_general N (h := (N : ℝ) ^ (4 + perronEps N))
    (b := 2 + perronEps N / 2) hN (by linarith) hTpos.ne'
    (by simpa only [abs_of_pos hTpos] using hT)
    (by simpa only [abs_of_pos hTpos] using (show 2 * (N : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) by linarith))
    (by linarith) (by linarith) hzero (fun ρ hρ => by
      have hi := (hzero ρ hρ).1
      have hri : ρ.im ≤ |ρ.im| := le_abs_self _
      have hneg : -|ρ.im| ≤ ρ.im := neg_abs_le _
      have hρle : ρ.im ≤ (N : ℝ) := hri.trans hi
      exact ne_of_lt ((lt_of_le_of_lt hρle hNTstrict))) hc1 hc2 hc4 hP.le
  simpa only [abs_of_pos hTpos, show 2 + perronEps N / 2 - 1 = 1 + perronEps N / 2 by ring] using hh

lemma centeredHorizontal_general_negative_bound_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖
        ≤ 12288 * centeredHorizontalAsymConst * paramP N *
          (N : ℝ) ^ (1 + perronEps N / 2) * logN N ^ 2 /
          (N : ℝ) ^ (4 + perronEps N) := by
  filter_upwards [horizontal_height_eventually, horizontal_coeff_bound_eventually,
    eventually_ge_atTop 3, eventually_two_mul_paramP_sq_lt,
    eventually_perronEps_pos, eventually_perronEps_lt_one]
    with N hheight hcoeff hN hP heps hepslt
  rcases hheight with ⟨hL1, hhN, hzero⟩
  rcases hcoeff with ⟨hc1, hc2, hc4, hg⟩
  have hT := centeredPerronHeight_ge_Nlog N (by omega) heps.le
  have hNT : (N : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) := by nlinarith
  have hNTstrict : (N : ℝ) < (N : ℝ) ^ (4 + perronEps N) := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    nlinarith
  have hTpos : 0 < (N : ℝ) ^ (4 + perronEps N) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hh := centeredHorizontal_bound_of_height_general N (h := -((N : ℝ) ^ (4 + perronEps N)))
    (b := 2 + perronEps N / 2) hN (by linarith)
    (neg_ne_zero.mpr hTpos.ne')
    (by simpa only [abs_of_neg (by linarith : -(N : ℝ) ^ (4 + perronEps N) < 0), neg_neg] using hT)
    (by simpa only [abs_of_neg (by linarith : -(N : ℝ) ^ (4 + perronEps N) < 0), neg_neg] using
      (show 2 * (N : ℝ) ≤ (N : ℝ) ^ (4 + perronEps N) by linarith))
    (by linarith) (by linarith) hzero (fun ρ hρ => by
      have hi := (hzero ρ hρ).1
      have hri : ρ.im ≤ |ρ.im| := le_abs_self _
      have hneg : -|ρ.im| ≤ ρ.im := neg_abs_le _
      have hNρ : -(N : ℝ) ≤ ρ.im := (neg_le_neg hi).trans (neg_abs_le _)
      exact ne_of_gt ((neg_lt_neg hNTstrict).trans_le hNρ)) hc1 hc2 hc4 hP.le
  simpa only [abs_of_neg (by linarith : -(N : ℝ) ^ (4 + perronEps N) < 0), neg_neg,
    show 2 + perronEps N / 2 - 1 = 1 + perronEps N / 2 by ring] using hh

lemma centeredHorizontal_general_positive_bound_div_NL_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N)
        ≤ (12288 * centeredHorizontalAsymConst) * paramP N *
          (N : ℝ) ^ (-perronEps N / 2) * logN N ^ 3 := by
  filter_upwards [centeredHorizontal_general_positive_bound_eventually,
    eventually_ge_atTop 3, eventually_perronEps_pos]
    with N hp hN heps
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by
    unfold logN
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
  have hTpos : 0 < (N : ℝ) ^ (4 + perronEps N) := Real.rpow_pos_of_pos hNpos _
  have hAnn := centeredHorizontalAsymConst_nonneg
  have hP0 := (paramP_pos N).le
  have hL0 : 0 ≤ logN N := hLpos.le
  have hpow : (N : ℝ) ^ (1 + perronEps N / 2) / (N : ℝ) =
      (N : ℝ) ^ (1 + perronEps N / 2 - 1) := by
    rw [Real.rpow_sub hNpos, Real.rpow_one]
  calc
    _ ≤ (12288 * centeredHorizontalAsymConst * paramP N *
        (N : ℝ) ^ (1 + perronEps N / 2) * logN N ^ 2 /
        (N : ℝ) ^ (4 + perronEps N)) / ((N : ℝ) / logN N) :=
      div_le_div_of_nonneg_right hp hden.le
    _ = (12288 * centeredHorizontalAsymConst) * paramP N *
        ((N : ℝ) ^ (1 + perronEps N / 2) / (N : ℝ)) * logN N ^ 3 /
        (N : ℝ) ^ (4 + perronEps N) := by
      field_simp [hNpos.ne', hLpos.ne', hTpos.ne']
    _ = (12288 * centeredHorizontalAsymConst) * paramP N *
        (N : ℝ) ^ (1 + perronEps N / 2 - 1) * logN N ^ 3 /
        (N : ℝ) ^ (4 + perronEps N) := by rw [hpow]
    _ = (12288 * centeredHorizontalAsymConst) * paramP N *
        ((N : ℝ) ^ (1 + perronEps N / 2 - 1) /
          (N : ℝ) ^ (4 + perronEps N)) * logN N ^ 3 := by ring
    _ = (12288 * centeredHorizontalAsymConst) * paramP N *
        (N : ℝ) ^ (1 + perronEps N / 2 - 1 - (4 + perronEps N)) * logN N ^ 3 := by
      rw [← Real.rpow_sub hNpos]
    _ ≤ _ := by
      gcongr <;> linarith

lemma centeredHorizontal_general_negative_bound_div_NL_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N)
        ≤ (12288 * centeredHorizontalAsymConst) * paramP N *
          (N : ℝ) ^ (-perronEps N / 2) * logN N ^ 3 := by
  filter_upwards [centeredHorizontal_general_negative_bound_eventually,
    eventually_ge_atTop 3, eventually_perronEps_pos]
    with N hp hN heps
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by
    unfold logN
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
  have hTpos : 0 < (N : ℝ) ^ (4 + perronEps N) := Real.rpow_pos_of_pos hNpos _
  have hAnn := centeredHorizontalAsymConst_nonneg
  have hP0 := (paramP_pos N).le
  have hL0 : 0 ≤ logN N := hLpos.le
  have hpow : (N : ℝ) ^ (1 + perronEps N / 2) / (N : ℝ) =
      (N : ℝ) ^ (1 + perronEps N / 2 - 1) := by
    rw [Real.rpow_sub hNpos, Real.rpow_one]
  calc
    _ ≤ (12288 * centeredHorizontalAsymConst * paramP N *
        (N : ℝ) ^ (1 + perronEps N / 2) * logN N ^ 2 /
        (N : ℝ) ^ (4 + perronEps N)) / ((N : ℝ) / logN N) :=
      div_le_div_of_nonneg_right hp hden.le
    _ = (12288 * centeredHorizontalAsymConst) * paramP N *
        ((N : ℝ) ^ (1 + perronEps N / 2) / (N : ℝ)) * logN N ^ 3 /
        (N : ℝ) ^ (4 + perronEps N) := by
      field_simp [hNpos.ne', hLpos.ne', hTpos.ne']
    _ = (12288 * centeredHorizontalAsymConst) * paramP N *
        (N : ℝ) ^ (1 + perronEps N / 2 - 1) * logN N ^ 3 /
        (N : ℝ) ^ (4 + perronEps N) := by rw [hpow]
    _ = (12288 * centeredHorizontalAsymConst) * paramP N *
        ((N : ℝ) ^ (1 + perronEps N / 2 - 1) /
          (N : ℝ) ^ (4 + perronEps N)) * logN N ^ 3 := by ring
    _ = (12288 * centeredHorizontalAsymConst) * paramP N *
        (N : ℝ) ^ (1 + perronEps N / 2 - 1 - (4 + perronEps N)) * logN N ^ 3 := by
      rw [← Real.rpow_sub hNpos]
    _ ≤ _ := by
      gcongr <;> linarith

lemma centeredHorizontal_general_positive_normalized_bound_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N)
        ≤ (122880 * centeredHorizontalAsymConst) * Real.exp (-(1 / 4 : ℝ) *
          ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ)))) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [centeredHorizontal_general_positive_bound_div_NL_eventually,
    eventually_perron_factor_bound, hLinf.eventually (eventually_ge_atTop (1 : ℝ))]
    with N hp hfactor hL1
  have hLpos : 0 < logN N := by unfold logN; linarith
  have hL3 : logN N ^ 3 ≤ logN N ^ (7 : ℝ) := by
    calc
      logN N ^ 3 = logN N ^ (3 : ℝ) := by norm_num
      _ ≤ logN N ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hL3
    (mul_nonneg (paramP_pos N).le
      (Real.rpow_nonneg (Nat.cast_nonneg N) (-perronEps N / 2)))
  have hmul' : paramP N * (N : ℝ) ^ (-perronEps N / 2) * logN N ^ 3 ≤
      paramP N * (N : ℝ) ^ (-perronEps N / 2) * logN N ^ (7 : ℝ) := by
    simpa only [mul_assoc] using hmul
  have hsmall : paramP N * (N : ℝ) ^ (-perronEps N / 2) * logN N ^ 3 ≤
      Real.exp (-(1 / 4 : ℝ) * ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) *
        Real.log (Real.log (N : ℝ)))) := hmul'.trans hfactor
  have hAnn := centeredHorizontalAsymConst_nonneg
  exact hp.trans (by
    have hsmall10 : paramP N * (N : ℝ) ^ (-perronEps N / 2) * logN N ^ 3 ≤
        10 * Real.exp (-(1 / 4 : ℝ) * ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) *
          Real.log (Real.log (N : ℝ)))) := by
      linarith [Real.exp_nonneg (-(1 / 4 : ℝ) * ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) *
        Real.log (Real.log (N : ℝ))))]
    have hm := mul_le_mul_of_nonneg_left hsmall10
      (by positivity : (0 : ℝ) ≤ 12288 * centeredHorizontalAsymConst)
    convert hm using 1 <;> ring)

lemma centeredHorizontal_general_negative_normalized_bound_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N)
        ≤ (122880 * centeredHorizontalAsymConst) * Real.exp (-(1 / 4 : ℝ) *
          ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ)))) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [centeredHorizontal_general_negative_bound_div_NL_eventually,
    eventually_perron_factor_bound, hLinf.eventually (eventually_ge_atTop (1 : ℝ))]
    with N hp hfactor hL1
  have hLpos : 0 < logN N := by unfold logN; linarith
  have hL3 : logN N ^ 3 ≤ logN N ^ (7 : ℝ) := by
    calc
      logN N ^ 3 = logN N ^ (3 : ℝ) := by norm_num
      _ ≤ logN N ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hL3
    (mul_nonneg (paramP_pos N).le
      (Real.rpow_nonneg (Nat.cast_nonneg N) (-perronEps N / 2)))
  have hmul' : paramP N * (N : ℝ) ^ (-perronEps N / 2) * logN N ^ 3 ≤
      paramP N * (N : ℝ) ^ (-perronEps N / 2) * logN N ^ (7 : ℝ) := by
    simpa only [mul_assoc] using hmul
  have hsmall : paramP N * (N : ℝ) ^ (-perronEps N / 2) * logN N ^ 3 ≤
      Real.exp (-(1 / 4 : ℝ) * ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) *
        Real.log (Real.log (N : ℝ)))) := hmul'.trans hfactor
  have hAnn := centeredHorizontalAsymConst_nonneg
  exact hp.trans (by
    have hsmall10 : paramP N * (N : ℝ) ^ (-perronEps N / 2) * logN N ^ 3 ≤
        10 * Real.exp (-(1 / 4 : ℝ) * ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) *
          Real.log (Real.log (N : ℝ)))) := by
      linarith [Real.exp_nonneg (-(1 / 4 : ℝ) * ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) *
        Real.log (Real.log (N : ℝ))))]
    have hm := mul_le_mul_of_nonneg_left hsmall10
      (by positivity : (0 : ℝ) ≤ 12288 * centeredHorizontalAsymConst)
    convert hm using 1 <;> ring)

lemma centeredHorizontal_general_positive_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hg : Tendsto (fun N : ℕ => (122880 * centeredHorizontalAsymConst) *
      Real.exp (-(1 / 4 : ℝ) * ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) *
        Real.log (Real.log (N : ℝ))))) atTop (nhds 0) := by
    convert tendsto_perron_normalized_factor.const_mul (12288 * centeredHorizontalAsymConst)
      using 1 <;> ring
  apply squeeze_zero' ?_ _ hg
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  exact centeredHorizontal_general_positive_normalized_bound_eventually

lemma centeredHorizontal_general_negative_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 (2 + perronEps N / 2)‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have hg : Tendsto (fun N : ℕ => (122880 * centeredHorizontalAsymConst) *
      Real.exp (-(1 / 4 : ℝ) * ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) *
        Real.log (Real.log (N : ℝ))))) atTop (nhds 0) := by
    convert tendsto_perron_normalized_factor.const_mul (12288 * centeredHorizontalAsymConst)
      using 1 <;> ring
  apply squeeze_zero' ?_ _ hg
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  exact centeredHorizontal_general_negative_normalized_bound_eventually

lemma centeredHorizontal_truncation_positive_bound_div_NL_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 2‖ / ((N : ℝ) / logN N)
        ≤ centeredHorizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
  filter_upwards [centeredHorizontal_truncation_positive_bound_eventually,
    eventually_ge_atTop 3] with N hp hN
  have hL1 : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by linarith
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
  calc
    _ ≤ (centeredHorizontalAsymConst * paramP N * logN N)
        / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hp hden.le
    _ = centeredHorizontalAsymConst * (paramP N * logN N ^ 2 / (N : ℝ)) := by
      field_simp [hNpos.ne', hLpos.ne']
    _ ≤ centeredHorizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ centeredHorizontalAsymConst_nonneg
      apply (div_le_div_iff₀ hNpos hNpos).2
      have hL4 : logN N ^ 2 ≤ logN N ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left hL1 (sq_nonneg (logN N))
        have h2 := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ logN N ^ 3)
        nlinarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL4 (paramP_pos N).le) hNpos.le

lemma centeredHorizontal_truncation_negative_bound_div_NL_eventually :
    ∀ᶠ N : ℕ in atTop,
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 2‖ / ((N : ℝ) / logN N)
        ≤ centeredHorizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
  filter_upwards [centeredHorizontal_truncation_negative_bound_eventually,
    eventually_ge_atTop 3] with N hp hN
  have hL1 : (1 : ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by linarith
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
  calc
    _ ≤ (centeredHorizontalAsymConst * paramP N * logN N)
        / ((N : ℝ) / logN N) := div_le_div_of_nonneg_right hp hden.le
    _ = centeredHorizontalAsymConst * (paramP N * logN N ^ 2 / (N : ℝ)) := by
      field_simp [hNpos.ne', hLpos.ne']
    _ ≤ centeredHorizontalAsymConst * (paramP N * logN N ^ 4 / (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ centeredHorizontalAsymConst_nonneg
      apply (div_le_div_iff₀ hNpos hNpos).2
      have hL4 : logN N ^ 2 ≤ logN N ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_left hL1 (sq_nonneg (logN N))
        have h2 := mul_le_mul_of_nonneg_left hL1 (by positivity : 0 ≤ logN N ^ 3)
        nlinarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL4 (paramP_pos N).le) hNpos.le

lemma centeredHorizontal_truncation_positive_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        ((N : ℝ) ^ (4 + perronEps N)) 0 2‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  apply squeeze_zero' ?_ _
    (by simpa using tendsto_paramP_log4_div_N.const_mul centeredHorizontalAsymConst)
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  filter_upwards [centeredHorizontal_truncation_positive_bound_div_NL_eventually] with N hN
  exact hN

lemma centeredHorizontal_truncation_negative_tendsto_div_NL :
    Tendsto (fun N : ℕ =>
      ‖horizSeg (fun s => tildeD31 N s * centeredResiduePhiExt N s)
        (-((N : ℝ) ^ (4 + perronEps N))) 0 2‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  apply squeeze_zero' ?_ _
    (by simpa using tendsto_paramP_log4_div_N.const_mul centeredHorizontalAsymConst)
  · filter_upwards [eventually_ge_atTop 3] with N hN
    apply div_nonneg (norm_nonneg _)
    apply div_nonneg (Nat.cast_nonneg N)
    unfold logN
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  filter_upwards [centeredHorizontal_truncation_negative_bound_div_NL_eventually] with N hN
  exact hN

lemma centeredVertSeg_phi_double_pole_sqrt_left_norm_le (N : ℕ) (c w : ℂ)
    {T : ℝ} (hT : 1 ≤ T) (hN : 2 ≤ N) (hw : 0 ≤ w.re) :
    ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2) (-Real.sqrt T) T‖
      ≤ 8 * ‖c‖ *
        (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|) *
        T * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) := by
  let K : ℝ := ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|
  have hTpos : 0 < T := by linarith
  have hs1 : 1 ≤ Real.sqrt T := by
    have := Real.sqrt_le_sqrt hT
    simpa using this
  have hpoint : ∀ t ∈ uIoc (-T) T,
      ‖c * centeredResiduePhiExt N ((-Real.sqrt T : ℂ) + t * I) /
        (((-Real.sqrt T : ℂ) + t * I) - w) ^ 2‖
        ≤ 4 * ‖c‖ * K * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) := by
    intro t ht
    have hre : ((-Real.sqrt T : ℂ) + t * I).re = -Real.sqrt T := by simp
    have hphi := centeredResiduePhiExt_norm_le_left N hN ((-Real.sqrt T : ℂ) + t * I)
      (by rw [hre]; linarith)
    have hphi' : ‖centeredResiduePhiExt N ((-Real.sqrt T : ℂ) + t * I)‖
        ≤ 4 * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * K := by
      simpa only [hre, K] using hphi
    have hden : 1 ≤ ‖((-Real.sqrt T : ℂ) + t * I) - w‖ := by
      have h := Complex.abs_re_le_norm (((-Real.sqrt T : ℂ) + t * I) - w)
      have h' : |(-Real.sqrt T) - w.re| ≤ ‖((-Real.sqrt T : ℂ) + t * I) - w‖ := by
        simpa using h
      have hnonpos : -Real.sqrt T - w.re ≤ 0 := by linarith
      rw [abs_of_nonpos hnonpos] at h'
      linarith
    rw [norm_div, norm_mul, norm_pow]
    calc
      _ ≤ (‖c‖ * (4 * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * K)) /
          ‖((-Real.sqrt T : ℂ) + t * I) - w‖ ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hphi' (norm_nonneg c))
          (sq_nonneg _)
      _ ≤ ‖c‖ * (4 * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * K) := by
        have hA : 0 ≤ ‖c‖ * (4 * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * K) := by positivity
        have hsq : 1 ≤ ‖((-Real.sqrt T : ℂ) + t * I) - w‖ ^ 2 := by nlinarith
        calc
          _ ≤ (‖c‖ * (4 * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) * K)) / 1 :=
            div_le_div_of_nonneg_left hA zero_lt_one hsq
          _ = _ := div_one _
      _ = _ := by ring
  have hcont : Continuous (fun t : ℝ =>
      c * centeredResiduePhiExt N ((-Real.sqrt T : ℂ) + t * I) /
        (((-Real.sqrt T : ℂ) + t * I) - w) ^ 2) := by
    apply Continuous.div
    · exact continuous_const.mul
        ((continuous_centeredResiduePhiExt N).comp (by fun_prop))
    · fun_prop
    · intro t
      exact pow_ne_zero 2 (sub_ne_zero.mpr (by
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
          mul_zero, mul_one, sub_zero, Complex.zero_re] at hre
        norm_num at hre
        linarith))
  simp only [vertSeg, smul_eq_mul]
  norm_num only [Complex.ofReal_neg]
  calc
    ‖Complex.I * ∫ t : ℝ in (-T)..T,
        c * centeredResiduePhiExt N ((-Real.sqrt T : ℂ) + t * I) /
          (((-Real.sqrt T : ℂ) + t * I) - w) ^ 2‖
        = ‖∫ t : ℝ in (-T)..T,
          c * centeredResiduePhiExt N ((-Real.sqrt T : ℂ) + t * I) /
            (((-Real.sqrt T : ℂ) + t * I) - w) ^ 2‖ := by
              rw [norm_mul]; norm_num
    _ ≤ (2 * T) * (4 * ‖c‖ * K * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
      have hlen : |T - (-T)| = 2 * T := by
        rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)]
        ring
      rw [hlen] at h
      nlinarith
    _ = _ := by dsimp [K]; ring_nf

lemma centeredVertSeg_phi_double_pole_sqrt_left_norm_tendsto_zero
    (N : ℕ) (c w : ℂ) (hN : 2 ≤ N) (hw : 0 ≤ w.re) :
    Tendsto (fun T : ℝ =>
      ‖vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2) (-Real.sqrt T) T‖)
      atTop (nhds 0) := by
  let K : ℝ := ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hbase : Tendsto (fun x : ℝ => x ^ (2 : ℝ) * Real.exp (-Real.log (3 / 2 : ℝ) * x))
      atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (Real.log (3 / 2 : ℝ)) hlog
  have hlim : Tendsto (fun T : ℝ =>
      (8 * ‖c‖ * K) * (Real.sqrt T ^ (2 : ℝ) *
        Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T))) atTop (nhds 0) := by
    simpa only [Function.comp_apply, Real.rpow_two, mul_zero] using
      (hbase.comp Real.tendsto_sqrt_atTop).const_mul (8 * ‖c‖ * K)
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hTpos : 0 < T := by linarith
  have hbound := centeredVertSeg_phi_double_pole_sqrt_left_norm_le N c w hT hN hw
  apply hbound.trans
  calc
    8 * ‖c‖ * K * T * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1)
        = (8 * ‖c‖ * K) * Real.sqrt T ^ 2 * (3 / 2 : ℝ) ^ (-Real.sqrt T - 1) := by
          have hTsq : T = Real.sqrt T ^ 2 := (Real.sq_sqrt hTpos.le).symm
          dsimp [K]
          rw [← hTsq]
    _ ≤ (8 * ‖c‖ * K) * Real.sqrt T ^ 2 * (3 / 2 : ℝ) ^ (-Real.sqrt T) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3 / 2)
        (by linarith)
    _ = (8 * ‖c‖ * K) * (Real.sqrt T ^ (2 : ℝ) *
        Real.exp (-Real.log (3 / 2 : ℝ) * Real.sqrt T)) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          simp only [Real.rpow_two]
          ring_nf

lemma centeredVertSeg_phi_double_pole_sqrt_left_tendsto_zero
    (N : ℕ) (c w : ℂ) (hN : 2 ≤ N) (hw : 0 ≤ w.re) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2) (-Real.sqrt T) T)
      atTop (nhds 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_zero_right] using
    centeredVertSeg_phi_double_pole_sqrt_left_norm_tendsto_zero N c w hN hw

lemma centeredHorizSeg_phi_double_pole_sqrt_left_top_norm_tendsto_zero
    (N : ℕ) (c w : ℂ) (b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N) :
    Tendsto (fun T : ℝ =>
      ‖horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2)
        T (-Real.sqrt T) b‖) atTop (nhds 0) := by
  let C : ℝ := ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1)) *
    (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlim : Tendsto (fun T : ℝ => C * (b + Real.sqrt T) / T) atTop (nhds 0) :=
    sqrt_left_horiz_error_tendsto_zero C b
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (max 4 (2 * |w.im|))] with T hT
  have hT1 : 1 ≤ T := by linarith [le_max_left (4 : ℝ) (2 * |w.im|)]
  have hT4 : 4 ≤ T := (le_max_left _ _).trans hT
  have hTim : 2 * |w.im| ≤ T := (le_max_right _ _).trans hT
  have hne : w.im ≠ T := by
    intro heq
    rw [heq] at hTim
    have hle : T ≤ |T| := le_abs_self T
    linarith
  have hab : -Real.sqrt T ≤ b := by linarith [Real.sqrt_nonneg T]
  have hden : T / 2 ≤ |T - w.im| := by
    have h1 : T - |w.im| ≤ T - w.im := by linarith [le_abs_self w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hbound := centeredHorizSeg_phi_double_pole_norm_le N c w T (-Real.sqrt T) b hb hN hne hab
  apply hbound.trans
  change C * (b - -Real.sqrt T) / |T - w.im| ^ 2 ≤ C * (b + Real.sqrt T) / T
  calc
    _ ≤ C * (b + Real.sqrt T) / (T / 2) ^ 2 := by
      simpa only [sub_neg_eq_add] using
        (div_le_div_of_nonneg_left (a := C * (b - -Real.sqrt T))
          (b := |T - w.im| ^ 2) (c := (T / 2) ^ 2)
          (mul_nonneg hC (by linarith [Real.sqrt_nonneg T]))
          (by positivity) (pow_le_pow_left₀ (by positivity) hden 2))
    _ = 4 * C * (b + Real.sqrt T) / T ^ 2 := by ring
    _ ≤ C * (b + Real.sqrt T) / T := by
      have hTpos : 0 < T := by linarith
      have hnum : 0 ≤ C * (b + Real.sqrt T) :=
        mul_nonneg hC (by linarith [Real.sqrt_nonneg T])
      have hcoef : 4 / T ^ 2 ≤ 1 / T := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hTpos) hTpos).2
        nlinarith
      calc
        _ = C * (b + Real.sqrt T) * (4 / T ^ 2) := by ring
        _ ≤ C * (b + Real.sqrt T) * (1 / T) :=
          mul_le_mul_of_nonneg_left hcoef hnum
        _ = _ := by ring

lemma centeredHorizSeg_phi_double_pole_sqrt_left_bottom_norm_tendsto_zero
    (N : ℕ) (c w : ℂ) (b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N) :
    Tendsto (fun T : ℝ =>
      ‖horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2)
        (-T) (-Real.sqrt T) b‖) atTop (nhds 0) := by
  let C : ℝ := ‖c‖ * (4 * (4 * (N : ℝ)) ^ (b - 1)) *
    (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlim : Tendsto (fun T : ℝ => C * (b + Real.sqrt T) / T) atTop (nhds 0) :=
    sqrt_left_horiz_error_tendsto_zero C b
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (max 4 (2 * |w.im|))] with T hT
  have hT1 : 1 ≤ T := by linarith [le_max_left (4 : ℝ) (2 * |w.im|)]
  have hT4 : 4 ≤ T := (le_max_left _ _).trans hT
  have hTim : 2 * |w.im| ≤ T := (le_max_right _ _).trans hT
  have hne : w.im ≠ -T := by
    intro heq
    rw [heq, abs_neg] at hTim
    have hle : T ≤ |T| := le_abs_self T
    linarith
  have hab : -Real.sqrt T ≤ b := by linarith [Real.sqrt_nonneg T]
  have hden : T / 2 ≤ |-T - w.im| := by
    have habs : |-T - w.im| = |T + w.im| := by
      rw [show -T - w.im = -(T + w.im) by ring, abs_neg]
    rw [habs]
    have h1 : T - |w.im| ≤ T + w.im := by linarith [neg_abs_le w.im]
    exact (by linarith : T / 2 ≤ T - |w.im|).trans (h1.trans (le_abs_self _))
  have hbound := centeredHorizSeg_phi_double_pole_norm_le N c w (-T) (-Real.sqrt T) b hb hN hne hab
  apply hbound.trans
  change C * (b - -Real.sqrt T) / |-T - w.im| ^ 2 ≤ C * (b + Real.sqrt T) / T
  calc
    _ ≤ C * (b + Real.sqrt T) / (T / 2) ^ 2 := by
      simpa only [sub_neg_eq_add] using
        (div_le_div_of_nonneg_left (a := C * (b - -Real.sqrt T))
          (b := |-T - w.im| ^ 2) (c := (T / 2) ^ 2)
          (mul_nonneg hC (by linarith [Real.sqrt_nonneg T]))
          (by positivity) (pow_le_pow_left₀ (by positivity) hden 2))
    _ = 4 * C * (b + Real.sqrt T) / T ^ 2 := by ring
    _ ≤ C * (b + Real.sqrt T) / T := by
      have hTpos : 0 < T := by linarith
      have hnum : 0 ≤ C * (b + Real.sqrt T) :=
        mul_nonneg hC (by linarith [Real.sqrt_nonneg T])
      have hcoef : 4 / T ^ 2 ≤ 1 / T := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hTpos) hTpos).2
        nlinarith
      calc
        _ = C * (b + Real.sqrt T) * (4 / T ^ 2) := by ring
        _ ≤ C * (b + Real.sqrt T) * (1 / T) :=
          mul_le_mul_of_nonneg_left hcoef hnum
        _ = _ := by ring

lemma centeredHorizSeg_phi_double_pole_sqrt_left_top_tendsto_zero
    (N : ℕ) (c w : ℂ) (b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N) :
    Tendsto (fun T : ℝ =>
      horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2)
        T (-Real.sqrt T) b) atTop (nhds 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_zero_right] using
    centeredHorizSeg_phi_double_pole_sqrt_left_top_norm_tendsto_zero N c w b hb hN

lemma centeredHorizSeg_phi_double_pole_sqrt_left_bottom_tendsto_zero
    (N : ℕ) (c w : ℂ) (b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N) :
    Tendsto (fun T : ℝ =>
      horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2)
        (-T) (-Real.sqrt T) b) atTop (nhds 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_zero_right] using
    centeredHorizSeg_phi_double_pole_sqrt_left_bottom_norm_tendsto_zero N c w b hb hN

theorem centeredPerronPhi_double_pole_full_vertical (N : ℕ) (c w : ℂ)
    (b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N) (hw : w ≠ 0) (hwr : 0 ≤ w.re) (hwb : w.re < b) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2) b T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * (c * centeredResiduePhiDeriv N w))) := by
  have hleft := centeredVertSeg_phi_double_pole_sqrt_left_tendsto_zero N c w hN hwr
  have htop := centeredHorizSeg_phi_double_pole_sqrt_left_top_tendsto_zero N c w b hb hN
  have hbottom := centeredHorizSeg_phi_double_pole_sqrt_left_bottom_tendsto_zero N c w b hb hN
  have hsum : Tendsto (fun T : ℝ =>
      (2 * Real.pi * Complex.I : ℂ) * (c * centeredResiduePhiDeriv N w) -
        horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2) (-T) (-Real.sqrt T) b +
        horizSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2) T (-Real.sqrt T) b +
        vertSeg (fun s => c * centeredResiduePhiExt N s / (s - w) ^ 2) (-Real.sqrt T) T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * (c * centeredResiduePhiDeriv N w))) := by
    simpa only [add_zero, sub_zero] using
      (((tendsto_const_nhds.sub hbottom).add htop).add hleft)
  refine Tendsto.congr' ?_ hsum
  filter_upwards [eventually_ge_atTop (max 1 (max |w.im| (-w.re)) + 1)] with T hT
  have hT1 : 1 ≤ T := by linarith [le_max_left (1 : ℝ) (max |w.im| (-w.re))]
  have hTim : |w.im| < T := by
    linarith [le_max_left |w.im| (-w.re), le_max_right (1 : ℝ) (max |w.im| (-w.re))]
  have hTre : -w.re < T := by
    linarith [le_max_right |w.im| (-w.re), le_max_right (1 : ℝ) (max |w.im| (-w.re))]
  have ha : -Real.sqrt T < w.re := by
    have hs := Real.sqrt_le_sqrt hT1
    have hs1 : 1 ≤ Real.sqrt T := by simpa using hs
    nlinarith
  have hT1' : -T < w.im := by linarith [neg_abs_le w.im]
  have hT2' : w.im < T := by linarith [le_abs_self w.im]
  have h := centeredDoublePole_summand_residue N c w hw ha hwb hT1' hT2'
  simp only [rectBoundary] at h
  dsimp only [vertSeg, horizSeg] at h ⊢
  norm_num only [Complex.ofReal_neg] at h ⊢
  let B : ℂ := ∫ x : ℝ in -Real.sqrt T..b,
    c * centeredResiduePhiExt N ((x : ℂ) + -(T : ℂ) * Complex.I) /
      ((x : ℂ) + -(T : ℂ) * Complex.I - w) ^ 2
  let C : ℂ := ∫ x : ℝ in -Real.sqrt T..b,
    c * centeredResiduePhiExt N ((x : ℂ) + (T : ℂ) * Complex.I) /
      ((x : ℂ) + (T : ℂ) * Complex.I - w) ^ 2
  let D : ℂ := Complex.I • ∫ t : ℝ in -T..T,
    c * centeredResiduePhiExt N ((b : ℂ) + (t : ℂ) * Complex.I) /
      ((b : ℂ) + (t : ℂ) * Complex.I - w) ^ 2
  let E : ℂ := Complex.I • ∫ t : ℝ in -T..T,
    c * centeredResiduePhiExt N (-(Real.sqrt T : ℂ) + (t : ℂ) * Complex.I) /
      (-(Real.sqrt T : ℂ) + (t : ℂ) * Complex.I - w) ^ 2
  change ((B - C) + D - E) = _ at h
  change (_ - B + C + E) = D
  rw [← h]
  ring

end
