import Goldbach.PerronCoefficientWeightedResidue
import Goldbach.Chapter12o_KernelIntegrals

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

set_option maxHeartbeats 800000

noncomputable def centeredPerronPhiReal (x y : ℝ) (s : ℂ) : ℂ :=
  dslope (fun z : ℂ => perronNum x z - perronNum y z) 0 s

noncomputable def centeredPerronVertZeroReal (x y : ℝ) (T : ℝ) : ℂ :=
  I • ∫ t : ℝ in (-T)..T, centeredPerronPhiReal x y (t * I)

lemma differentiable_centeredPerronPhiReal (x y : ℝ) :
    Differentiable ℂ (centeredPerronPhiReal x y) := by
  unfold centeredPerronPhiReal
  rw [← differentiableOn_univ, Complex.differentiableOn_dslope (s := Set.univ) univ_mem,
    differentiableOn_univ]
  exact (differentiable_perronNum x).sub (differentiable_perronNum y)

lemma continuous_centeredPerronPhiReal (x y : ℝ) :
    Continuous (centeredPerronPhiReal x y) :=
  (differentiable_centeredPerronPhiReal x y).continuous

lemma centeredPerronPhiReal_eq_div (x y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    centeredPerronPhiReal x y s =
      (perronNum x s - perronNum y s) / s := by
  unfold centeredPerronPhiReal
  rw [dslope_of_ne _ hs]
  simp only [slope, perronNum_zero, smul_eq_mul, vsub_eq_sub, sub_zero, sub_self,
    div_eq_mul_inv, mul_comm]

lemma D31_mul_centeredPerronPhiReal (N : ℕ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    {s : ℂ} (hs : s ≠ 0) :
    D31 N s * centeredPerronPhiReal x y s =
      ∑ p ∈ D31Idx N, D31Coeff N p *
        centeredPerronPhiReal (x / (p.1 + p.2 : ℕ)) (y / (p.1 + p.2 : ℕ)) s := by
  have hx' := D31_mul_perronNum N x hx s
  have hy' := D31_mul_perronNum N y hy s
  rw [centeredPerronPhiReal_eq_div x y hs]
  calc
    D31 N s * ((perronNum x s - perronNum y s) / s) =
        (D31 N s * perronNum x s - D31 N s * perronNum y s) / s := by ring
    _ = (∑ p ∈ D31Idx N, D31Coeff N p * perronNum (x / (p.1 + p.2 : ℕ)) s -
          ∑ p ∈ D31Idx N, D31Coeff N p * perronNum (y / (p.1 + p.2 : ℕ)) s) / s := by
      rw [hx', hy']
    _ = ∑ p ∈ D31Idx N, D31Coeff N p *
        ((perronNum (x / (p.1 + p.2 : ℕ)) s -
          perronNum (y / (p.1 + p.2 : ℕ)) s) / s) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [centeredPerronPhiReal_eq_div _ _ hs]

lemma D31_mul_centeredCoeffWeightedPhi_eq_sum (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    D31 N s * centeredCoeffWeightedPhi N s =
      ∑ k ∈ centeredCoeffK N, ∑ p ∈ D31Idx N,
        (kappaComplex N ((k : ℤ) - (N : ℤ)) * D31Coeff N p) *
          centeredPerronPhiReal
            (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ))
            (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) s := by
  unfold centeredCoeffWeightedPhi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  change D31 N s *
      (kappaComplex N ((k : ℤ) - (N : ℤ)) *
        centeredPerronPhiReal ((k : ℝ) + 1 / 2) ((k : ℝ) - 1 / 2) s) = _
  calc
    D31 N s *
        (kappaComplex N ((k : ℤ) - (N : ℤ)) *
          centeredPerronPhiReal ((k : ℝ) + 1 / 2) ((k : ℝ) - 1 / 2) s) =
      kappaComplex N ((k : ℤ) - (N : ℤ)) *
        (D31 N s *
          centeredPerronPhiReal ((k : ℝ) + 1 / 2) ((k : ℝ) - 1 / 2) s) := by ring
    _ = _ := by
      rw [D31_mul_centeredPerronPhiReal N _ _ (by linarith) (by linarith) hs]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring

lemma ae_ne_zero_real : ∀ᵐ t : ℝ, t ≠ 0 := by
  rw [ae_iff]
  have hset : {a : ℝ | ¬a ≠ 0} = {0} := by
    ext a
    simp
  rw [hset]
  exact measure_singleton 0

lemma centeredCoeffWeighted_left_finite_sum (N : ℕ) (T : ℝ) :
    vertSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) 0 T =
      ∑ k ∈ centeredCoeffK N, ∑ p ∈ D31Idx N,
        (kappaComplex N ((k : ℤ) - (N : ℤ)) * D31Coeff N p) *
          centeredPerronVertZeroReal
            (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ))
            (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) T := by
  let F : ℕ → (ℕ × ℕ) → ℝ → ℂ := fun k p t =>
    (kappaComplex N ((k : ℤ) - (N : ℤ)) * D31Coeff N p) *
      centeredPerronPhiReal
        (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ))
        (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) (t * I)
  have hcont : ∀ k ∈ centeredCoeffK N, ∀ p ∈ D31Idx N, Continuous (F k p) := by
    intro k hk p hp
    exact continuous_const.mul
      ((continuous_centeredPerronPhiReal _ _).comp (by fun_prop))
  have hsumcont : ∀ k ∈ centeredCoeffK N,
      Continuous (fun t => ∑ p ∈ D31Idx N, F k p t) := by
    intro k hk
    exact continuous_finsetSum _ (fun p hp => hcont k hk p hp)
  have hpoint : ∀ᵐ t : ℝ ∂volume,
      D31 N (t * I) * centeredCoeffWeightedPhi N (t * I) =
        ∑ k ∈ centeredCoeffK N, ∑ p ∈ D31Idx N, F k p t := by
    filter_upwards [ae_ne_zero_real] with t ht
    have hs : (t : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast ht) I_ne_zero
    exact D31_mul_centeredCoeffWeightedPhi_eq_sum N hs
  have hpoint' : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc (-T) T →
      D31 N (t * I) * centeredCoeffWeightedPhi N (t * I) =
        ∑ k ∈ centeredCoeffK N, ∑ p ∈ D31Idx N, F k p t :=
    hpoint.mono (fun t ht _ => ht)
  unfold vertSeg centeredPerronVertZeroReal
  simp only [smul_eq_mul, Complex.ofReal_zero, zero_add]
  rw [intervalIntegral.integral_congr_ae hpoint']
  rw [intervalIntegral.integral_finsetSum
    (fun k hk => (hsumcont k hk).intervalIntegrable _ _)]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_finsetSum
    (fun p hp => (hcont k hk p hp).intervalIntegrable _ _)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [F, intervalIntegral.integral_const_mul]
  ring

lemma centeredPerronVertZeroReal_symm (x y : ℝ) (T : ℝ) :
    centeredPerronVertZeroReal x y T =
      2 * I * ((∫ t : ℝ in (0 : ℝ)..T,
        (Real.sin (Real.log x * t) - Real.sin (Real.log y * t)) / t : ℝ) : ℂ) := by
  let F : ℝ → ℂ := fun t => centeredPerronPhiReal x y (t * I)
  have hFcont : Continuous F := by
    exact (continuous_centeredPerronPhiReal x y).comp (by fun_prop)
  have hInt : IntervalIntegrable F volume (-T) 0 := hFcont.intervalIntegrable _ _
  have hInt' : IntervalIntegrable F volume 0 T := hFcont.intervalIntegrable _ _
  have hneg : (∫ t : ℝ in (-T)..0, F t) = ∫ t : ℝ in (0 : ℝ)..T, F (-t) := by
    have h := intervalIntegral.integral_comp_neg (f := F) (a := (0 : ℝ)) (b := T)
    simpa only [F, neg_zero] using h.symm
  have hsum : (∫ t : ℝ in (-T)..T, F t) =
      ∫ t : ℝ in (0 : ℝ)..T, (F t + F (-t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hInt hInt', hneg, add_comm,
      intervalIntegral.integral_add (f := fun t => F t) (g := fun t => F (-t)) hInt'
        ((hFcont.comp continuous_neg).intervalIntegrable _ _)]
  have hpoint : ∀ t : ℝ, t ≠ 0 →
      F t + F (-t) =
        2 * ((Real.sin (Real.log x * t) - Real.sin (Real.log y * t)) / t) := by
    intro t ht
    have hs : (t : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast ht) I_ne_zero
    have hs' : (-t : ℝ) * I ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast (neg_ne_zero.mpr ht)) I_ne_zero
    simp only [F, centeredPerronPhiReal_eq_div x y hs,
      centeredPerronPhiReal_eq_div x y hs']
    have hxexp : perronNum x ((t : ℂ) * I) =
        (Real.cos (Real.log x * t) : ℂ) + (Real.sin (Real.log x * t) : ℂ) * I := by
      unfold perronNum
      rw [show (t : ℂ) * I * (Real.log x : ℂ) =
        ((Real.log x * t : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.exp_ofReal_mul_I _
    have hyexp : perronNum y ((t : ℂ) * I) =
        (Real.cos (Real.log y * t) : ℂ) + (Real.sin (Real.log y * t) : ℂ) * I := by
      unfold perronNum
      rw [show (t : ℂ) * I * (Real.log y : ℂ) =
        ((Real.log y * t : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.exp_ofReal_mul_I _
    have hxexp' : perronNum x (((-t : ℝ) : ℂ) * I) =
        (Real.cos (Real.log x * t) : ℂ) - (Real.sin (Real.log x * t) : ℂ) * I := by
      unfold perronNum
      rw [show ((-t : ℝ) : ℂ) * I * (Real.log x : ℂ) =
        ((-(Real.log x * t) : ℝ) : ℂ) * I by push_cast; ring]
      rw [Complex.exp_ofReal_mul_I]
      simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
    have hyexp' : perronNum y (((-t : ℝ) : ℂ) * I) =
        (Real.cos (Real.log y * t) : ℂ) - (Real.sin (Real.log y * t) : ℂ) * I := by
      unfold perronNum
      rw [show ((-t : ℝ) : ℂ) * I * (Real.log y : ℂ) =
        ((-(Real.log y * t) : ℝ) : ℂ) * I by push_cast; ring]
      rw [Complex.exp_ofReal_mul_I]
      simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
    rw [hxexp, hyexp, hxexp', hyexp']
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    field_simp [htC]
    apply Complex.ext <;> simp [Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;> ring
  have hcongr : (∫ t : ℝ in (0 : ℝ)..T, (F t + F (-t))) =
      ∫ t : ℝ in (0 : ℝ)..T,
        ((2 * ((Real.sin (Real.log x * t) - Real.sin (Real.log y * t)) / t) : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_ne_zero_real] with t ht _
    simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_ofNat] using hpoint t ht
  unfold centeredPerronVertZeroReal
  simp only [smul_eq_mul]
  change I * (∫ t : ℝ in (-T)..T, F t) = _
  calc
    I * (∫ t : ℝ in (-T)..T, F t) =
        I * (∫ t : ℝ in (0 : ℝ)..T, (F t + F (-t))) := by rw [hsum]
    _ = I * (∫ t : ℝ in (0 : ℝ)..T,
        ((2 * ((Real.sin (Real.log x * t) - Real.sin (Real.log y * t)) / t) : ℝ) : ℂ)) := by
      rw [hcongr]
    _ = _ := by
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      ring

lemma intervalIntegrable_sin_mul_div (a T : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.sin (a * t) / t) volume 0 T := by
  have h := (intervalIntegrable_sinc a 0 T).const_mul Real.pi
  convert h using 1
  ext t
  by_cases ht : t = 0
  · simp [ht]
  · have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp

lemma tendsto_integral_sin_mul_div (a : ℝ) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, Real.sin (a * t) / t)
      atTop (𝓝 ((Real.pi / 2) * Real.sign a)) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hb : 0 < -a := by linarith
    have h := (tendsto_sin_mul_div (-a) hb).const_mul (-1)
    have h' : Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, Real.sin (a * t) / t)
        atTop (𝓝 (-1 * (Real.pi / 2))) := by
      refine h.congr' ?_
      filter_upwards [] with T
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      change -1 * (Real.sin (-a * t) / t) = Real.sin (a * t) / t
      rw [show a * t = -((-a) * t) by ring, Real.sin_neg]
      ring
    simpa only [neg_one_mul, Real.sign_of_neg ha, mul_neg_one] using h'
  · subst a
    simp
  · have h := tendsto_sin_mul_div a ha
    simpa [Real.sign_of_pos ha] using h

lemma perronEndpointWeight_eq_sign (x : ℝ) (hx : 0 < x) :
    perronEndpointWeight x = (Real.sign (Real.log x) + 1) / 2 := by
  unfold perronEndpointWeight
  rcases lt_trichotomy x 1 with h | h | h
  · have hlog : Real.log x < 0 := Real.log_neg hx h
    have hnot : ¬ (1 : ℝ) < x := by linarith
    have hne : x ≠ 1 := ne_of_lt h
    simp [hnot, hne, Real.sign_of_neg hlog]
  · subst x
    simp
  · have hlog : 0 < Real.log x := Real.log_pos h
    simp [h, Real.sign_of_pos hlog]

lemma tendsto_centeredPerronVertZeroReal (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun T : ℝ => centeredPerronVertZeroReal x y T) atTop
      (𝓝 ((2 * Real.pi * Complex.I : ℂ) *
        (perronEndpointWeight x - perronEndpointWeight y))) := by
  have hxlim := tendsto_integral_sin_mul_div (Real.log x)
  have hylim := tendsto_integral_sin_mul_div (Real.log y)
  have hdiff := hxlim.sub hylim
  have heq : (fun T : ℝ => centeredPerronVertZeroReal x y T) =
      fun T : ℝ => 2 * I *
        (((∫ t : ℝ in (0 : ℝ)..T, Real.sin (Real.log x * t) / t) -
          (∫ t : ℝ in (0 : ℝ)..T, Real.sin (Real.log y * t) / t) : ℝ) : ℂ) := by
    funext T
    rw [centeredPerronVertZeroReal_symm x y T]
    congr 2
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_sin_mul_div (Real.log x) T)
      (intervalIntegrable_sin_mul_div (Real.log y) T)]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [heq]
  have hdiffC : Tendsto (fun T : ℝ =>
      (((∫ t : ℝ in (0 : ℝ)..T, Real.sin (Real.log x * t) / t) -
        (∫ t : ℝ in (0 : ℝ)..T, Real.sin (Real.log y * t) / t) : ℝ) : ℂ))
      atTop (𝓝 ((((Real.pi / 2) * Real.sign (Real.log x) -
        (Real.pi / 2) * Real.sign (Real.log y) : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.tendsto _).comp hdiff
  have hlim := hdiffC.const_mul (2 * I : ℂ)
  have hval : (2 * Real.pi * Complex.I : ℂ) *
        (perronEndpointWeight x - perronEndpointWeight y) =
      2 * I * ((((Real.pi / 2) * Real.sign (Real.log x) -
        (Real.pi / 2) * Real.sign (Real.log y) : ℝ) : ℂ)) := by
    rw [perronEndpointWeight_eq_sign x hx, perronEndpointWeight_eq_sign y hy]
    push_cast
    ring
  rw [hval]
  exact hlim

lemma centeredCoeffWeighted_left_div_tendsto (N : ℕ) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) 0 T /
        (2 * Real.pi * Complex.I : ℂ)) atTop (𝓝 (V31 N)) := by
  let q : ℂ := 2 * Real.pi * Complex.I
  let S : ℂ := ∑ k ∈ centeredCoeffK N,
    kappaComplex N ((k : ℤ) - (N : ℤ)) * ∑ p ∈ D31Idx N, D31Coeff N p *
      (perronEndpointWeight (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) -
        perronEndpointWeight (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)))
  have hq : q ≠ 0 := by
    simp [q, Real.pi_ne_zero]
  have hzero : Tendsto (fun T : ℝ => ∑ k ∈ centeredCoeffK N,
      kappaComplex N ((k : ℤ) - (N : ℤ)) * ∑ p ∈ D31Idx N, D31Coeff N p *
        (centeredPerronVertZeroReal
          (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ))
          (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) T / q)) atTop (𝓝 S) := by
    apply tendsto_finsetSum
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro p hp
    have hp' := Finset.mem_product.mp hp
    have hd : 0 < (p.1 + p.2 : ℕ) := by
      have h1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp'.1).1
      have h2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp'.2).1
      omega
    have hdR : (0 : ℝ) < (p.1 + p.2 : ℕ) := by exact_mod_cast hd
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hx : 0 < ((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ) :=
      div_pos (by linarith) hdR
    have hy : 0 < ((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ) :=
      div_pos (by linarith) hdR
    have h := (tendsto_centeredPerronVertZeroReal _ _ hx hy).div_const q
    have h' := h.const_mul (D31Coeff N p)
    simpa [q, hq] using h'
  have heq : (fun T : ℝ =>
      vertSeg (fun s => D31 N s * centeredCoeffWeightedPhi N s) 0 T / q) =
      (fun T : ℝ => ∑ k ∈ centeredCoeffK N,
        kappaComplex N ((k : ℤ) - (N : ℤ)) * ∑ p ∈ D31Idx N, D31Coeff N p *
          (centeredPerronVertZeroReal
            (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ))
            (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) T / q)) := by
    funext T
    rw [centeredCoeffWeighted_left_finite_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    calc
      (∑ p ∈ D31Idx N,
          kappaComplex N ((k : ℤ) - (N : ℤ)) * D31Coeff N p *
            centeredPerronVertZeroReal
              (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ))
              (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) T) / q =
          ∑ p ∈ D31Idx N,
            (kappaComplex N ((k : ℤ) - (N : ℤ)) * D31Coeff N p *
              centeredPerronVertZeroReal
                (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ))
                (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) T) / q := by
        rw [Finset.sum_div]
      _ = kappaComplex N ((k : ℤ) - (N : ℤ)) * ∑ p ∈ D31Idx N, D31Coeff N p *
          (centeredPerronVertZeroReal
            (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ))
            (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) T / q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
  have hposSum : Tendsto (fun T : ℝ => ∑ k ∈ centeredCoeffK N,
      kappaComplex N ((k : ℤ) - (N : ℤ)) * ∑ p ∈ D31Idx N, D31Coeff N p *
        ((perronVert (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) 3 T -
          perronVert (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) 3 T) / q))
      atTop (𝓝 S) := by
    apply tendsto_finsetSum
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro p hp
    have hp' := Finset.mem_product.mp hp
    have hd : 1 ≤ (p.1 + p.2 : ℕ) := by
      have h1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp'.1).1
      have h2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp'.2).1
      omega
    have h := (perronVert_centered_sub_tendsto k (p.1 + p.2) (by omega) hd
      (by norm_num : (0 : ℝ) < 3)).div_const q
    have h' := h.const_mul (D31Coeff N p)
    have hval : (((2 * Real.pi * Complex.I : ℂ) *
        (if p.1 + p.2 = k then 1 else 0)) / q) =
        perronEndpointWeight (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) -
          perronEndpointWeight (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) := by
      rw [perronEndpointWeight_centered_sub k (p.1 + p.2) (by omega) hd]
      by_cases h : p.1 + p.2 = k
      · simp only [h, if_true, mul_one]
        exact div_self hq
      · simp [h]
    simpa only [hval] using h'
  have hfun : (fun T : ℝ => centeredPerronPhi N 3 T) =
      (fun T : ℝ => ∑ k ∈ centeredCoeffK N,
        kappaComplex N ((k : ℤ) - (N : ℤ)) * ∑ p ∈ D31Idx N, D31Coeff N p *
          ((perronVert (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) 3 T -
            perronVert (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) 3 T) / q)) := by
    funext T
    unfold centeredPerronPhi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    rw [centeredPerronVert_eq_sum N k (by omega) (by norm_num : (3 : ℝ) ≠ 0) T]
    calc
      (1 / (2 * Real.pi * Complex.I : ℂ)) *
          (kappaComplex N ((k : ℤ) - (N : ℤ)) * ∑ p ∈ D31Idx N, D31Coeff N p *
            (perronVert (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) 3 T -
              perronVert (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) 3 T)) =
          (1 / (2 * Real.pi * Complex.I : ℂ)) * ∑ p ∈ D31Idx N,
            kappaComplex N ((k : ℤ) - (N : ℤ)) *
              (D31Coeff N p *
                (perronVert (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) 3 T -
                  perronVert (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) 3 T)) := by
        rw [Finset.mul_sum]
      _ = ∑ p ∈ D31Idx N, (1 / (2 * Real.pi * Complex.I : ℂ)) *
            (kappaComplex N ((k : ℤ) - (N : ℤ)) *
              (D31Coeff N p *
                (perronVert (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) 3 T -
                  perronVert (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) 3 T))) := by
        rw [Finset.mul_sum]
      _ = kappaComplex N ((k : ℤ) - (N : ℤ)) * ∑ p ∈ D31Idx N, D31Coeff N p *
          ((perronVert (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) 3 T -
            perronVert (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) 3 T) /
              (2 * Real.pi * Complex.I : ℂ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
  have hpos := V31_tendsto_centeredPerronPhi N (by norm_num : (0 : ℝ) < 3)
  rw [hfun] at hpos
  have hS : S = V31 N := tendsto_nhds_unique hposSum hpos
  rw [heq, ← hS]
  exact hzero

end
