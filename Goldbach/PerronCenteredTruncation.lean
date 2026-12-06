import Goldbach.PerronCenteredR1

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

set_option maxHeartbeats 800000

theorem centeredPerronVert_truncation_endpoint (N M : ℕ) (hM : 1 ≤ M)
    {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖centeredPerronVert N M c T - (2 * Real.pi * Complex.I : ℂ) *
        ∑ p ∈ D31Idx N, D31Coeff N p *
          (perronEndpointWeight (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) -
            perronEndpointWeight (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)))‖
      ≤ ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
        (perronEndpointError c T (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
          perronEndpointError c T (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMp : (0 : ℝ) < (M : ℝ) + 1 / 2 := by linarith
  have hMm : (0 : ℝ) < (M : ℝ) - 1 / 2 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  rw [centeredPerronVert_eq_sum N M hM hc.ne' T]
  have hmain : (∑ p ∈ D31Idx N, D31Coeff N p *
        ((2 * Real.pi * Complex.I : ℂ) *
          (perronEndpointWeight (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) -
            perronEndpointWeight (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))))) =
      (2 * Real.pi * Complex.I : ℂ) * ∑ p ∈ D31Idx N, D31Coeff N p *
        (perronEndpointWeight (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) -
          perronEndpointWeight (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hdecomp : (∑ p ∈ D31Idx N, D31Coeff N p *
        (perronVert (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) c T -
          perronVert (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) c T)) -
        (2 * Real.pi * Complex.I : ℂ) * ∑ p ∈ D31Idx N, D31Coeff N p *
          (perronEndpointWeight (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) -
            perronEndpointWeight (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) =
      ∑ p ∈ D31Idx N, D31Coeff N p *
        ((perronVert (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) c T -
            (2 * Real.pi * Complex.I : ℂ) *
              perronEndpointWeight (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ))) -
          (perronVert (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) c T -
            (2 * Real.pi * Complex.I : ℂ) *
              perronEndpointWeight (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)))) := by
    rw [← hmain]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdecomp]
  calc
    _ ≤ ∑ p ∈ D31Idx N, ‖D31Coeff N p *
        ((perronVert (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) c T -
            (2 * Real.pi * Complex.I : ℂ) *
              perronEndpointWeight (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ))) -
          (perronVert (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) c T -
            (2 * Real.pi * Complex.I : ℂ) *
              perronEndpointWeight (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
        (perronEndpointError c T (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
          perronEndpointError c T (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) := by
      apply Finset.sum_le_sum
      intro p hp
      have hd : 0 < ((p.1 + p.2 : ℕ) : ℝ) := D31_index_pos N p hp
      have hp' := perronVert_truncation_endpoint
        (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) (div_pos hMp hd) hc hT
      have hm' := perronVert_truncation_endpoint
        (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) (div_pos hMm hd) hc hT
      rw [norm_mul]
      calc
        _ ≤ ‖D31Coeff N p‖ * (perronEndpointError c T
              (((M : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
            perronEndpointError c T (((M : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact (norm_sub_le _ _).trans (add_le_add hp' hm')

lemma centeredPerronEndpointError_uniform {N M d c T : ℝ}
    (hN : 1 ≤ N) (hM : 0 < M) (hd : 0 < d) (hd1 : 1 ≤ d)
    (hM2 : M ≤ 2 * N + 1) (hd2 : d ≤ 2 * N)
    (hc : 2 ≤ c) (hc3 : c ≤ 3) (hT : 0 < T)
    (hMint : ∃ j : ℤ, M = (j : ℝ) + 1 / 2)
    (hdint : ∃ l : ℤ, d = (l : ℝ)) :
    perronEndpointError c T (M / d) ≤
      64 * (N + 1) * (4 * N) ^ c / (d ^ 2 * T) := by
  obtain ⟨j, rfl⟩ := hMint
  obtain ⟨l, rfl⟩ := hdint
  have hNpos : (0 : ℝ) < N := by linarith
  have hN' : (1 : ℝ) ≤ 2 * N + 1 := by linarith
  have hM' : (0 : ℝ) < 2 * ((j : ℝ) + 1 / 2) := by
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 / 2 := by
      have hM0 : (0 : ℝ) < (j : ℝ) + 1 / 2 := by assumption
      linarith
    linarith
  have hd' : (0 : ℝ) < 2 * (l : ℝ) := by
    have hl : (0 : ℝ) < (l : ℝ) := by assumption
    linarith
  have hd'1 : (1 : ℝ) ≤ 2 * (l : ℝ) := by
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by assumption
    linarith
  have hM'2 : 2 * ((j : ℝ) + 1 / 2) ≤ 2 * (2 * N + 1) := by
    have hM2' : (j : ℝ) + 1 / 2 ≤ 2 * N + 1 := by assumption
    linarith
  have hd'2 : 2 * (l : ℝ) ≤ 2 * (2 * N + 1) := by
    have hd2' : (l : ℝ) ≤ 2 * N := by assumption
    linarith
  have hspacing : 2 * ((j : ℝ) + 1 / 2) ≠ 2 * (l : ℝ) →
      1 ≤ |2 * ((j : ℝ) + 1 / 2) - 2 * (l : ℝ)| := by
    intro hne
    have habs := Int.one_le_abs (show 2 * j + 1 - 2 * l ≠ 0 by omega)
    have heq : (2 * ((j : ℝ) + 1 / 2) - 2 * (l : ℝ)) =
        ((2 * j + 1 - 2 * l : ℤ) : ℝ) := by
      push_cast
      ring
    rw [heq]
    exact_mod_cast habs
  have hscalar := perronEndpointError_uniform_rpow
    (show (0 : ℝ) < 2 * N + 1 by linarith) hN' hM' hd' hd'1
    hM'2 hd'2 hc hc3 hT hspacing
  have hy : 2 * ((j : ℝ) + 1 / 2) / (2 * (l : ℝ)) =
      ((j : ℝ) + 1 / 2) / (l : ℝ) := by field_simp
  rw [hy] at hscalar
  have h2c : (2 : ℝ) ^ c ≤ 8 := by
    calc
      (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc3
      _ = 8 := by norm_num
  have hMc : ((j : ℝ) + 1 / 2) ^ c ≤ (4 * N) ^ c :=
    Real.rpow_le_rpow hM.le (by linarith) (by linarith)
  have hfactor : 2 * (2 * N + 1) * 8 ≤ 64 * (N + 1) := by linarith
  calc
    perronEndpointError c T (((j : ℝ) + 1 / 2) / (l : ℝ))
        ≤ 8 * (2 * N + 1) * (2 * ((j : ℝ) + 1 / 2)) ^ c /
          ((2 * (l : ℝ)) ^ 2 * T) := hscalar
    _ = (2 * (2 * N + 1) * (2 : ℝ) ^ c) * ((j : ℝ) + 1 / 2) ^ c /
          (((l : ℝ) ^ 2) * T) := by
      rw [Real.mul_rpow (by norm_num) hM.le]
      field_simp
      ring
    _ ≤ (2 * (2 * N + 1) * 8) * (4 * N) ^ c / (((l : ℝ) ^ 2) * T) := by
      gcongr
    _ ≤ 64 * (N + 1) * (4 * N) ^ c / (((l : ℝ) ^ 2) * T) := by
      gcongr
    _ = _ := by ring

lemma centeredPerronPhi_endpoint_main (N : ℕ) :
    (1 / (2 * Real.pi * Complex.I : ℂ)) *
        ∑ k ∈ (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k),
          kappaComplex N ((k : ℤ) - (N : ℤ)) *
            ((2 * Real.pi * Complex.I : ℂ) *
              ∑ p ∈ D31Idx N, D31Coeff N p *
                (perronEndpointWeight (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) -
                  perronEndpointWeight (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)))) =
      V31 N := by
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hweight : ∀ k ∈ (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k),
      (∑ p ∈ D31Idx N, D31Coeff N p *
        (perronEndpointWeight (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) -
          perronEndpointWeight (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)))) =
      ∑ p ∈ D31Idx N, if p.1 + p.2 = k then D31Coeff N p else 0 := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    apply Finset.sum_congr rfl
    intro p hp
    have hd : 1 ≤ p.1 + p.2 := by
      have hp' := Finset.mem_product.mp hp
      have h1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp'.1).1
      have h2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp'.2).1
      omega
    rw [perronEndpointWeight_centered_sub k (p.1 + p.2) (by omega) hd]
    by_cases h : p.1 + p.2 = k <;> simp [h]
  calc
    _ = ∑ k ∈ (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k),
        kappaComplex N ((k : ℤ) - (N : ℤ)) *
          ∑ p ∈ D31Idx N, if p.1 + p.2 = k then D31Coeff N p else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hweight k hk]
      field_simp
    _ = V31 N := by
      calc
        _ = ∑ k ∈ (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k),
            kappaComplex N ((k : ℤ) - (N : ℤ)) * rConv N ((k : ℤ) - (N : ℤ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [← Finset.sum_filter, D31_diagonal_eq_rConv]
        _ = ∑ k ∈ Finset.range (2 * N + 1),
            kappaComplex N ((k : ℤ) - (N : ℤ)) * rConv N ((k : ℤ) - (N : ℤ)) := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro k hk hnot
          have hknot : ¬ 2 ≤ k := fun h => hnot (Finset.mem_filter.mpr ⟨hk, h⟩)
          have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with hk0 | hk1
          · subst k
            simp [rConv_neg_N]
          · subst k
            simp [rConv_one_N]
        _ = V31 N := (spectral_representation_complex N).symm

theorem centeredPerronPhi_truncation_endpoint (N : ℕ) {c : ℝ} (hc : 0 < c)
    {T : ℝ} (hT : 0 < T) :
    ‖centeredPerronPhi N c T - V31 N‖ ≤
      ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
        ∑ k ∈ (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k),
          ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
            ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
              (perronEndpointError c T (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
                perronEndpointError c T (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) := by
  let K := (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k)
  let q : ℂ := 2 * Real.pi * Complex.I
  let S : ℕ → ℂ := fun k => ∑ p ∈ D31Idx N, D31Coeff N p *
    (perronEndpointWeight (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) -
      perronEndpointWeight (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)))
  have hmain : (1 / q) * ∑ k ∈ K, kappaComplex N ((k : ℤ) - (N : ℤ)) * (q * S k) =
      V31 N := by
    simpa only [K, q, S] using centeredPerronPhi_endpoint_main N
  have hdecomp : centeredPerronPhi N c T - V31 N =
      (1 / q) * ∑ k ∈ K, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        (centeredPerronVert N k c T - q * S k) := by
    rw [← hmain]
    unfold centeredPerronPhi
    change (1 / q) * ∑ k ∈ K, kappaComplex N ((k : ℤ) - (N : ℤ)) *
        centeredPerronVert N k c T - (1 / q) * ∑ k ∈ K,
          kappaComplex N ((k : ℤ) - (N : ℤ)) * (q * S k) = _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hdecomp, norm_mul]
  calc
    _ ≤ ‖(1 / q)‖ * ∑ k ∈ K, ‖kappaComplex N ((k : ℤ) - (N : ℤ)) *
        (centeredPerronVert N k c T - q * S k)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖(1 / q)‖ * ∑ k ∈ K, ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
        ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
          (perronEndpointError c T (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
            perronEndpointError c T (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.sum_le_sum
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      have h := centeredPerronVert_truncation_endpoint N k (by omega) hc hT
      change ‖centeredPerronVert N k c T - q * S k‖ ≤ _ at h
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem centeredPerronPhi_truncation_endpoint_uniform (N : ℕ) (hN : 2 < N)
    {c : ℝ} (hc : 2 ≤ c) (hc3 : c ≤ 3) {T : ℝ} (hT : 0 < T)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredPerronPhi N c T - V31 N‖ ≤
      16384 * ((N : ℝ) + 1) * (4 * (N : ℝ)) ^ c / T *
        (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
        (Real.log (N : ℝ)) ^ 4 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hcpos : 0 < c := by linarith
  let K := (Finset.range (2 * N + 1)).filter (fun k => 2 ≤ k)
  let A := 128 * ((N : ℝ) + 1) * (4 * (N : ℝ)) ^ c / T
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hq : ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ ≤ 1 := by
    have hden : (0 : ℝ) < ‖(2 * Real.pi * Complex.I : ℂ)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      simpa using mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
        (by norm_num : (0 : ℝ) < 1)
    rw [norm_div, norm_one, div_le_one hden]
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    simpa [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos] using hpi
  have herr : ∀ y : ℝ, 0 ≤ perronEndpointError c T y := by
    intro y
    unfold perronEndpointError
    split_ifs
    · exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (div_nonneg (by linarith) hT.le))
    · positivity
  have hs : 0 ≤ ∑ k ∈ K, ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
      ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
        (perronEndpointError c T (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
          perronEndpointError c T (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) := by
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun p hp =>
      mul_nonneg (norm_nonneg _) (add_nonneg (herr _) (herr _)))
  have hK : (∑ k ∈ K, |kappa N ((k : ℤ) - (N : ℤ))|) ≤
      2 * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
    have hsub : K ⊆ Finset.range (2 * N + 1) := Finset.filter_subset _ _
    have hsum : (∑ k ∈ K, |kappa N ((k : ℤ) - (N : ℤ))|) ≤
        ∑ k ∈ Finset.range (2 * N + 1), |kappa N ((k : ℤ) - (N : ℤ))| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    have hbase := sum_kappa_le N hP
    have hpi : (2 : ℝ) / Real.pi ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have hP0 : 0 ≤ paramP N := (paramP_pos N).le
    have hL0 : 0 ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by positivity
    calc
      _ ≤ 1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
        hsum.trans hbase
      _ ≤ 1 + paramP N * 1 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
        gcongr
      _ ≤ _ := by
        nlinarith [mul_nonneg hP0 (sq_nonneg (1 + Real.log ((N + 1 : ℕ) : ℝ)))]
  have hD : (∑ p ∈ D31Idx N,
      ‖D31Coeff N p‖ * (1 / (((p.1 + p.2 : ℕ) : ℝ) ^ 2))) ≤
      64 * (Real.log (N : ℝ)) ^ 4 := by
    have h := D31_coeff_norm_sum_inv_sq_le N hN
    convert h using 1
    apply Finset.sum_congr rfl
    intro p hp
    have hpos : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := D31_index_pos N p hp
    rw [Real.rpow_neg hpos.le, Real.rpow_two]
    simp only [one_div]
  calc
    _ ≤ ‖(1 / (2 * Real.pi * Complex.I : ℂ))‖ *
        ∑ k ∈ K, ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
          ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
            (perronEndpointError c T (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
              perronEndpointError c T (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) :=
      centeredPerronPhi_truncation_endpoint N hcpos hT
    _ ≤ 1 * ∑ k ∈ K, |kappa N ((k : ℤ) - (N : ℤ))| *
          ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
            (perronEndpointError c T (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
              perronEndpointError c T (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ))) := by
      calc
        _ ≤ 1 * (∑ k ∈ K, ‖kappaComplex N ((k : ℤ) - (N : ℤ))‖ *
            ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
              (perronEndpointError c T (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
                perronEndpointError c T (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)))) :=
          mul_le_mul_of_nonneg_right hq hs
        _ = _ := by
          simp only [one_mul]
          apply Finset.sum_congr rfl
          intro k hk
          rw [kappaComplex_eq_kappa, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ k ∈ K, ∑ p ∈ D31Idx N,
        A * |kappa N ((k : ℤ) - (N : ℤ))| *
          (‖D31Coeff N p‖ * (1 / (((p.1 + p.2 : ℕ) : ℝ) ^ 2))) := by
      simp only [one_mul]
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
      have hk2' : k ≤ 2 * N := by
        have := (Finset.mem_filter.mp hk).1
        rw [Finset.mem_range] at this
        omega
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk2R' : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hk2'
      have hd : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := D31_index_pos N p hp
      have hd1 : (1 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) := by
        have hdnat : 0 < p.1 + p.2 := Nat.cast_pos.mp hd
        exact_mod_cast Nat.succ_le_of_lt hdnat
      have hd2 : ((p.1 + p.2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        obtain ⟨hm, hn⟩ := Finset.mem_product.mp hp
        have hm' := Finset.mem_Icc.mp hm
        have hn' := Finset.mem_Icc.mp hn
        exact_mod_cast (show p.1 + p.2 ≤ 2 * N by omega)
      have hp' := centeredPerronEndpointError_uniform hN1
        (show (0 : ℝ) < (k : ℝ) + 1 / 2 by positivity) hd hd1
        (show (k : ℝ) + 1 / 2 ≤ 2 * (N : ℝ) + 1 by linarith)
        hd2 hc hc3 hT ⟨(k : ℤ), by push_cast; ring⟩
        ⟨(p.1 + p.2 : ℕ), by push_cast; rfl⟩
      have hm' := centeredPerronEndpointError_uniform hN1
        (show (0 : ℝ) < (k : ℝ) - 1 / 2 by linarith)
        hd hd1
        (show (k : ℝ) - 1 / 2 ≤ 2 * (N : ℝ) + 1 by linarith)
        hd2 hc hc3 hT ⟨(k : ℤ) - 1, by push_cast; ring⟩
        ⟨(p.1 + p.2 : ℕ), by push_cast; rfl⟩
      have herrsum : perronEndpointError c T (((k : ℝ) + 1 / 2) / (p.1 + p.2 : ℕ)) +
          perronEndpointError c T (((k : ℝ) - 1 / 2) / (p.1 + p.2 : ℕ)) ≤
          128 * ((N : ℝ) + 1) * (4 * (N : ℝ)) ^ c /
            ((((p.1 + p.2 : ℕ) : ℝ) ^ 2) * T) := by
        calc
          _ ≤ 64 * ((N : ℝ) + 1) * (4 * (N : ℝ)) ^ c /
                  ((((p.1 + p.2 : ℕ) : ℝ) ^ 2) * T) +
                64 * ((N : ℝ) + 1) * (4 * (N : ℝ)) ^ c /
                  ((((p.1 + p.2 : ℕ) : ℝ) ^ 2) * T) := add_le_add hp' hm'
          _ = _ := by ring
      calc
        _ ≤ |kappa N ((k : ℤ) - (N : ℤ))| *
            (‖D31Coeff N p‖ * (128 * ((N : ℝ) + 1) * (4 * (N : ℝ)) ^ c /
              ((((p.1 + p.2 : ℕ) : ℝ) ^ 2) * T))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left herrsum (norm_nonneg _)) (abs_nonneg _)
        _ = _ := by dsimp [A]; ring
    _ = A * (∑ k ∈ K, |kappa N ((k : ℤ) - (N : ℤ))|) *
        (∑ p ∈ D31Idx N,
          ‖D31Coeff N p‖ * (1 / (((p.1 + p.2 : ℕ) : ℝ) ^ 2))) := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ p ∈ D31Idx N, (A * (∑ k ∈ K, |kappa N ((k : ℤ) - (N : ℤ))|)) *
            (‖D31Coeff N p‖ * (1 / (((p.1 + p.2 : ℕ) : ℝ) ^ 2))) := by
          apply Finset.sum_congr rfl
          intro p hp
          calc
            _ = (∑ k ∈ K, A * |kappa N ((k : ℤ) - (N : ℤ))|) *
                (‖D31Coeff N p‖ * (1 / (((p.1 + p.2 : ℕ) : ℝ) ^ 2))) :=
              (Finset.sum_mul _ _ _).symm
            _ = _ := by rw [Finset.mul_sum]
        _ = _ := by simp only [Finset.mul_sum]
    _ ≤ A * (2 * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) *
        (64 * (Real.log (N : ℝ)) ^ 4) := by
      have hAK : A * (∑ k ∈ K, |kappa N ((k : ℤ) - (N : ℤ))|) ≤
          A * (2 * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hK hA
      have hsumD : 0 ≤ ∑ p ∈ D31Idx N,
          ‖D31Coeff N p‖ * (1 / (((p.1 + p.2 : ℕ) : ℝ) ^ 2)) := by
        apply Finset.sum_nonneg
        intro p hp
        exact mul_nonneg (norm_nonneg _) (by positivity)
      calc
        _ ≤ (A * (2 * (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))) *
            (∑ p ∈ D31Idx N,
              ‖D31Coeff N p‖ * (1 / (((p.1 + p.2 : ℕ) : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right hAK hsumD
        _ ≤ _ := by
          have hP0 : 0 ≤ paramP N := (paramP_pos N).le
          apply mul_le_mul_of_nonneg_left hD
          positivity
    _ = _ := by dsimp [A]; ring

theorem centeredPerronPhi_truncation_endpoint_paper_tendsto :
    Tendsto (fun N : ℕ =>
      ‖centeredPerronPhi N (2 + perronEps N / 2)
        ((N : ℝ) ^ (4 + perronEps N)) - V31 N‖ /
        ((N : ℝ) / Real.log (N : ℝ))) atTop (nhds 0) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [hLinf.eventually (eventually_gt_atTop (0 : ℝ)),
      eventually_gt_atTop (1 : ℕ)] with N hL hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hden : (0 : ℝ) < (N : ℝ) / Real.log (N : ℝ) := div_pos hNpos hL
    exact ha.trans_le (div_nonneg (norm_nonneg _) hden.le)
  · intro b hb
    have hb' : (0 : ℝ) < b / 2097152 := by positivity
    filter_upwards [eventually_perron_normalized_factor_bound,
      eventually_perronEps_pos, eventually_perronEps_lt_one,
      eventually_two_mul_paramP_sq_lt,
      tendsto_perron_normalized_factor.eventually (Iio_mem_nhds hb'),
      hLinf.eventually (eventually_gt_atTop (0 : ℝ)),
      eventually_gt_atTop (2 : ℕ)] with N hfactor hepspos hepslt hP hbN hLpos hN2
    have hN1 : 1 < N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hc : (2 : ℝ) ≤ 2 + perronEps N / 2 := by linarith
    have hc3 : (2 : ℝ) + perronEps N / 2 ≤ 3 := by linarith
    have hT : (0 : ℝ) < (N : ℝ) ^ (4 + perronEps N) :=
      Real.rpow_pos_of_pos hNpos _
    have herr : ‖centeredPerronPhi N (2 + perronEps N / 2)
        ((N : ℝ) ^ (4 + perronEps N)) - V31 N‖ ≤
        16384 * ((N : ℝ) + 1) * (4 * (N : ℝ)) ^ (2 + perronEps N / 2) /
          ((N : ℝ) ^ (4 + perronEps N)) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4 :=
      centeredPerronPhi_truncation_endpoint_uniform N hN2 hc hc3 hT hP.le
    have hden : (0 : ℝ) < (N : ℝ) / Real.log (N : ℝ) := div_pos hNpos hLpos
    have hratio : (N : ℝ) ^ (2 + perronEps N / 2) /
        ((N : ℝ) ^ (4 + perronEps N)) =
        (N : ℝ) ^ (-2 - perronEps N / 2) := by
      calc
        _ = (N : ℝ) ^ ((2 + perronEps N / 2) - (4 + perronEps N)) :=
          (Real.rpow_sub hNpos _ _).symm
        _ = _ := by congr 1; ring
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have h4c : (4 : ℝ) ^ (2 + perronEps N / 2) ≤ 64 := by
      calc
        (4 : ℝ) ^ (2 + perronEps N / 2) ≤ (4 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hc3
        _ = 64 := by norm_num
    have hB : 16384 * ((N : ℝ) + 1) * (4 * (N : ℝ)) ^ (2 + perronEps N / 2) /
          ((N : ℝ) ^ (4 + perronEps N)) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4 ≤
        16384 * (2 * (N : ℝ)) * (64 * (N : ℝ) ^ (2 + perronEps N / 2)) /
          ((N : ℝ) ^ (4 + perronEps N)) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4 := by
      rw [Real.mul_rpow (by norm_num) hNpos.le]
      have hK0 : 0 ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
        have hP0 : 0 ≤ paramP N := (paramP_pos N).le
        positivity
      have hL0 : 0 ≤ (Real.log (N : ℝ)) ^ 4 := by positivity
      have hT0 : 0 ≤ (N : ℝ) ^ (4 + perronEps N) := hT.le
      have hNc0 : 0 ≤ (N : ℝ) ^ (2 + perronEps N / 2) :=
        Real.rpow_nonneg hNpos.le _
      gcongr
      linarith
    have hratio0 : 0 ≤ (N : ℝ) ^ (-2 - perronEps N / 2) :=
      Real.rpow_nonneg hNpos.le _
    have hpow : (N : ℝ) ^ (-2 - perronEps N / 2) ≤
        (N : ℝ) ^ (-perronEps N / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN1R (by linarith)
    have hK0 : 0 ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
      have hP0 : 0 ≤ paramP N := (paramP_pos N).le
      positivity
    have hL50 : 0 ≤ (Real.log (N : ℝ)) ^ (5 : ℝ) := by positivity
    calc
      _ ≤ (16384 * ((N : ℝ) + 1) * (4 * (N : ℝ)) ^ (2 + perronEps N / 2) /
          ((N : ℝ) ^ (4 + perronEps N)) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4) / ((N : ℝ) / Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_right herr hden.le
      _ ≤ (16384 * (2 * (N : ℝ)) * (64 * (N : ℝ) ^ (2 + perronEps N / 2)) /
          ((N : ℝ) ^ (4 + perronEps N)) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4) / ((N : ℝ) / Real.log (N : ℝ)) :=
        div_le_div_of_nonneg_right hB hden.le
      _ = 16384 * (2 * 64 * ((N : ℝ) ^ (2 + perronEps N / 2) /
            ((N : ℝ) ^ (4 + perronEps N)))) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ (5 : ℝ) := by
        have hL5 : (Real.log (N : ℝ)) ^ (5 : ℝ) =
            (Real.log (N : ℝ)) ^ 4 * Real.log (N : ℝ) := by
          rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.rpow_add hLpos,
            Real.rpow_one]
          exact congrArg (fun x : ℝ => x * Real.log (N : ℝ))
            (Real.rpow_natCast (Real.log (N : ℝ)) 4)
        rw [div_eq_mul_inv, inv_div, hL5]
        field_simp [hNpos.ne']
      _ ≤ 2097152 * ((1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℝ)) := by
        rw [hratio]
        have hle := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow hL50) hK0)
          (show (0 : ℝ) ≤ 2097152 by norm_num)
        calc
          _ = 2097152 * ((1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
              ((N : ℝ) ^ (-2 - perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℝ))) := by
            ring
          _ ≤ _ := by simpa only [mul_assoc] using hle
      _ ≤ 2097152 * (10 * Real.exp (-(1 / 4 : ℝ) *
          ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ))))) :=
        mul_le_mul_of_nonneg_left hfactor (by norm_num)
      _ < b := by nlinarith

theorem centeredPerronPhi_truncation_endpoint_tendsto :
    Tendsto (fun N : ℕ =>
      ‖centeredPerronPhi N (2 + perronEps N / 2)
        ((N : ℝ) ^ (4 + perronEps N)) - V31 N‖) atTop (nhds 0) := by
  have hLinf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun N => ha.trans_le (norm_nonneg _)
  · intro b hb
    have hb' : 0 < b / 2097152 := by positivity
    filter_upwards [eventually_perron_normalized_factor_bound,
      eventually_perronEps_pos, eventually_perronEps_lt_one,
      eventually_two_mul_paramP_sq_lt,
      tendsto_perron_normalized_factor.eventually (Iio_mem_nhds hb'),
      hLinf.eventually (eventually_gt_atTop (0 : ℝ)),
      hLinf.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_gt_atTop (2 : ℕ)] with N hfactor hepspos hepslt hP hbN hLpos hL1 hN2
    have hN1 : 1 < N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hc : (2 : ℝ) ≤ 2 + perronEps N / 2 := by linarith
    have hc3 : (2 : ℝ) + perronEps N / 2 ≤ 3 := by linarith
    have hT : (0 : ℝ) < (N : ℝ) ^ (4 + perronEps N) :=
      Real.rpow_pos_of_pos hNpos _
    have herr := centeredPerronPhi_truncation_endpoint_uniform N hN2 hc hc3 hT hP.le
    have h4c : (4 : ℝ) ^ (2 + perronEps N / 2) ≤ 64 := by
      calc
        (4 : ℝ) ^ (2 + perronEps N / 2) ≤ (4 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hc3
        _ = 64 := by norm_num
    have hK0 : 0 ≤ 1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
      have hP0 : 0 ≤ paramP N := (paramP_pos N).le
      positivity
    have hL40 : 0 ≤ (Real.log (N : ℝ)) ^ 4 := by positivity
    have hB : 16384 * ((N : ℝ) + 1) * (4 * (N : ℝ)) ^ (2 + perronEps N / 2) /
          ((N : ℝ) ^ (4 + perronEps N)) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4 ≤
        16384 * (2 * (N : ℝ)) * (64 * (N : ℝ) ^ (2 + perronEps N / 2)) /
          ((N : ℝ) ^ (4 + perronEps N)) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4 := by
      rw [Real.mul_rpow (by norm_num) hNpos.le]
      gcongr
      linarith
    have hratio : (N : ℝ) ^ (2 + perronEps N / 2) /
        ((N : ℝ) ^ (4 + perronEps N)) =
        (N : ℝ) ^ (-2 - perronEps N / 2) := by
      calc
        _ = (N : ℝ) ^ ((2 + perronEps N / 2) - (4 + perronEps N)) :=
          (Real.rpow_sub hNpos _ _).symm
        _ = _ := by congr 1; ring
    have hNpow : (N : ℝ) * (N : ℝ) ^ (-2 - perronEps N / 2) =
        (N : ℝ) ^ (-1 - perronEps N / 2) := by
      calc
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-2 - perronEps N / 2) := by
          rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + (-2 - perronEps N / 2)) :=
          (Real.rpow_add hNpos _ _).symm
        _ = _ := by congr 1; ring
    have hpow : (N : ℝ) ^ (-1 - perronEps N / 2) ≤ (N : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1R (by linarith)
    have hfactor0 : 0 ≤ (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
        (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℝ) := by
      positivity
    have hcompare : (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
        (N : ℝ) ^ (-1 : ℝ) * (Real.log (N : ℝ)) ^ 4 ≤
        (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℝ) := by
      have hNpow' : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-perronEps N / 2) :=
        Real.rpow_le_rpow_of_exponent_le hN1R (by linarith)
      have hLpow : (Real.log (N : ℝ)) ^ 4 ≤ (Real.log (N : ℝ)) ^ (5 : ℝ) := by
        rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
        simpa [mul_comm] using mul_le_mul_of_nonneg_right hL1 (pow_nonneg hLpos.le 4)
      calc
        _ ≤ (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
            (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ 4 := by
          gcongr
        _ ≤ _ := by
          gcongr
    calc
      _ ≤ 16384 * ((N : ℝ) + 1) * (4 * (N : ℝ)) ^ (2 + perronEps N / 2) /
          ((N : ℝ) ^ (4 + perronEps N)) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4 := herr
      _ ≤ 16384 * (2 * (N : ℝ)) * (64 * (N : ℝ) ^ (2 + perronEps N / 2)) /
          ((N : ℝ) ^ (4 + perronEps N)) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4 := hB
      _ = 2097152 * ((N : ℝ) * ((N : ℝ) ^ (2 + perronEps N / 2) /
          ((N : ℝ) ^ (4 + perronEps N)))) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4 := by ring
      _ = 2097152 * ((N : ℝ) * (N : ℝ) ^ (-2 - perronEps N / 2)) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4 := by rw [hratio]
      _ = 2097152 * (N : ℝ) ^ (-1 - perronEps N / 2) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4 := by rw [hNpow]
      _ ≤ 2097152 * (N : ℝ) ^ (-1 : ℝ) *
          (1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (Real.log (N : ℝ)) ^ 4 := by gcongr
      _ ≤ 2097152 * ((1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          (N : ℝ) ^ (-perronEps N / 2) * (Real.log (N : ℝ)) ^ (5 : ℝ)) := by
        have hle := mul_le_mul_of_nonneg_left hcompare
          (show (0 : ℝ) ≤ 2097152 by norm_num)
        calc
          _ = 2097152 * ((1 + paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
              ((N : ℝ) ^ (-1 : ℝ) * (Real.log (N : ℝ)) ^ 4)) := by ring
          _ ≤ _ := by simpa only [mul_assoc] using hle
      _ ≤ 2097152 * (10 * Real.exp (-(1 / 4 : ℝ) *
          ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ))))) :=
        mul_le_mul_of_nonneg_left hfactor (by norm_num)
      _ < b := by nlinarith

end
