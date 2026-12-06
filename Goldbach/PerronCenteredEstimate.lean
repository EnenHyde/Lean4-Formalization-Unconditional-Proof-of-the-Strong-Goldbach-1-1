import Goldbach.PerronCenteredKernel

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

lemma centeredPerronNum_div_eq_integral (M : ℝ) (hM : 1 / 2 < M)
    {s : ℂ} (hs : s ≠ 0) :
    (((M + 1 / 2 : ℝ) : ℂ) ^ s - ((M - 1 / 2 : ℝ) : ℂ) ^ s) / s =
      ∫ u : ℝ in (-1 / 2)..(1 / 2), ((M + u : ℝ) : ℂ) ^ (s - 1) := by
  let F : ℝ → ℂ := fun u => ((M + u : ℝ) : ℂ) ^ s / s
  have hderiv : ∀ u ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt F (((M + u : ℝ) : ℂ) ^ (s - 1)) u := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      norm_num [Set.uIcc] at hu
      exact Set.mem_Icc.mpr (by simpa [neg_div] using hu)
    have hpos : 0 < M + u := by linarith [hu'.1]
    have hbase : HasDerivAt (fun v : ℝ => M + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add M
    have h := (hasDerivAt_ofReal_cpow_const' (x := M + u) (ne_of_gt hpos)
      (r := s - 1) (by simpa using hs)).scomp u hbase
    simpa [F, sub_add_cancel, Function.comp_def] using h
  have hcont : ContinuousOn (fun u : ℝ => (((M + u : ℝ) : ℂ) ^ (s - 1)))
      (Set.uIcc (-1 / 2) (1 / 2)) := by
    apply ContinuousOn.cpow_const (by fun_prop)
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      norm_num [Set.uIcc] at hu
      exact Set.mem_Icc.mpr (by simpa [neg_div] using hu)
    have hpos : 0 < M + u := by linarith [hu'.1]
    simpa [Complex.slitPlane] using hpos
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hcont.intervalIntegrable
  have hleft : F (1 / 2) = ((M + 1 / 2 : ℝ) : ℂ) ^ s / s := by
    simp [F]
  have hright : F (-1 / 2) = ((M - 1 / 2 : ℝ) : ℂ) ^ s / s := by
    dsimp [F]
    congr 2
    ring
  rw [hleft, hright] at hFTC
  rw [hFTC]
  ring

noncomputable def centeredResiduePhi (N : ℕ) (s : ℂ) : ℂ :=
  centeredPerronNum N s / s

lemma centeredResiduePhi_eq_integral (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    centeredResiduePhi N s =
      ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N k : ℂ) *
          ∫ u : ℝ in (-1 / 2)..(1 / 2),
            (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1) := by
  unfold centeredResiduePhi
  rw [centeredPerronNum_eq_Icc, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hM := phi_base_pos N k hk
  have hp : (0 : ℝ) < ((N : ℝ) + (k : ℝ)) + 1 / 2 := by linarith
  have hm : (0 : ℝ) < ((N : ℝ) + (k : ℝ)) - 1 / 2 := by
    have hM2 : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by
      have hk' := Finset.mem_Icc.mp hk
      have h : (2 : ℤ) ≤ (N : ℤ) + k := by omega
      exact_mod_cast h
    linarith
  rw [perronNum_eq_cpow _ hp, perronNum_eq_cpow _ hm]
  rw [mul_div_assoc, centeredPerronNum_div_eq_integral _ (by linarith : 1 / 2 < (N : ℝ) + (k : ℝ)) hs]

end

lemma centered_cpow_integral_sub_norm_le_of_one_le_re (M : ℝ) (hM : 2 ≤ M)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖(∫ u : ℝ in (-1 / 2)..(1 / 2), ((M + u : ℝ) : ℂ) ^ (s - 1))
        - ((M : ℂ) ^ (s - 1))‖ ≤ 2 * (2 * M) ^ (s.re - 1) := by
  let f : ℝ → ℂ := fun u => ((M + u : ℝ) : ℂ) ^ (s - 1)
  let c : ℂ := (M : ℂ) ^ (s - 1)
  have hMpos : 0 < M := by linarith
  have hcont : ContinuousOn f (Set.uIcc (-1 / 2) (1 / 2)) := by
    apply ContinuousOn.cpow_const (by fun_prop)
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      norm_num [Set.uIcc] at hu
      exact Set.mem_Icc.mpr (by simpa [neg_div] using hu)
    have hpos : 0 < M + u := by linarith [hu'.1]
    simpa [Complex.slitPlane] using hpos
  have hInt : (∫ u : ℝ in (-1 / 2)..(1 / 2), f u) - c =
      ∫ u : ℝ in (-1 / 2)..(1 / 2), (f u - c) := by
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable
      continuousOn_const.intervalIntegrable]
    simp
    norm_num
  change ‖(∫ u : ℝ in (-1 / 2)..(1 / 2), f u) - c‖ ≤ _
  rw [hInt]
  have hre : 0 ≤ s.re - 1 := by linarith
  have hpoint : ∀ u ∈ Set.uIoc (-1 / 2) (1 / 2), ‖f u - c‖ ≤ 2 * (2 * M) ^ (s.re - 1) := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      have := Set.uIoc_subset_uIcc hu
      norm_num [Set.uIcc] at this
      exact Set.mem_Icc.mpr (by simpa [neg_div] using this)
    have hpos : 0 < M + u := by linarith [hu'.1]
    have hf : ‖f u‖ ≤ (2 * M) ^ (s.re - 1) := by
      dsimp [f]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      apply Real.rpow_le_rpow (by positivity) _ hre
      linarith [hu'.2]
    have hc : ‖c‖ ≤ (2 * M) ^ (s.re - 1) := by
      dsimp [c]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
      exact Real.rpow_le_rpow hMpos.le (by linarith) hre
    exact (norm_sub_le _ _).trans (by linarith)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  norm_num at h
  simpa [neg_div] using h

lemma centered_cpow_integral_sub_norm_le_of_re_le_one (M : ℝ) (hM : 2 ≤ M)
    {s : ℂ} (hs : s.re ≤ 1) :
    ‖(∫ u : ℝ in (-1 / 2)..(1 / 2), ((M + u : ℝ) : ℂ) ^ (s - 1))
        - ((M : ℂ) ^ (s - 1))‖ ≤ 2 * (M / 2) ^ (s.re - 1) := by
  let f : ℝ → ℂ := fun u => ((M + u : ℝ) : ℂ) ^ (s - 1)
  let c : ℂ := (M : ℂ) ^ (s - 1)
  have hMpos : 0 < M := by linarith
  have hcont : ContinuousOn f (Set.uIcc (-1 / 2) (1 / 2)) := by
    apply ContinuousOn.cpow_const (by fun_prop)
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      norm_num [Set.uIcc] at hu
      exact Set.mem_Icc.mpr (by simpa [neg_div] using hu)
    have hpos : 0 < M + u := by linarith [hu'.1]
    simpa [Complex.slitPlane] using hpos
  have hInt : (∫ u : ℝ in (-1 / 2)..(1 / 2), f u) - c =
      ∫ u : ℝ in (-1 / 2)..(1 / 2), (f u - c) := by
    rw [intervalIntegral.integral_sub hcont.intervalIntegrable
      continuousOn_const.intervalIntegrable]
    simp
    norm_num
  change ‖(∫ u : ℝ in (-1 / 2)..(1 / 2), f u) - c‖ ≤ _
  rw [hInt]
  have hre : s.re - 1 ≤ 0 := by linarith
  have hpoint : ∀ u ∈ Set.uIoc (-1 / 2) (1 / 2), ‖f u - c‖ ≤ 2 * (M / 2) ^ (s.re - 1) := by
    intro u hu
    have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
      have := Set.uIoc_subset_uIcc hu
      norm_num [Set.uIcc] at this
      exact Set.mem_Icc.mpr (by simpa [neg_div] using this)
    have hpos : 0 < M + u := by linarith [hu'.1]
    have hf : ‖f u‖ ≤ (M / 2) ^ (s.re - 1) := by
      dsimp [f]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hre
      linarith [hu'.1]
    have hc : ‖c‖ ≤ (M / 2) ^ (s.re - 1) := by
      dsimp [c]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hMpos]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hre
    exact (norm_sub_le _ _).trans (by linarith)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  norm_num at h
  simpa [neg_div] using h

noncomputable section

lemma centeredResiduePhi_sub_eq_sum (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    centeredResiduePhi N s - residuePhi N s =
      ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (kappa N k : ℂ) *
          ((∫ u : ℝ in (-1 / 2)..(1 / 2),
              (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1))
            - (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1)) := by
  rw [centeredResiduePhi_eq_integral N hs]
  unfold residuePhi
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hcast : (N : ℂ) + (k : ℂ) = (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast]
  ring

lemma centeredResiduePhi_sub_norm_le_of_one_le_re (N : ℕ) (s : ℂ)
    (hs : 1 ≤ s.re) :
    ‖centeredResiduePhi N s - residuePhi N s‖
      ≤ 2 * (4 * (N : ℝ)) ^ (s.re - 1)
          * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  rw [centeredResiduePhi_sub_eq_sum N hs0]
  refine (norm_sum_le _ _).trans ?_
  have hre : 0 ≤ s.re - 1 := by linarith
  have hterm : ∀ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      ‖(kappa N k : ℂ) *
          ((∫ u : ℝ in (-1 / 2)..(1 / 2),
              (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1))
            - (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1))‖
        ≤ (2 * (4 * (N : ℝ)) ^ (s.re - 1)) * |kappa N k| := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
    have hk2 : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk'.2
    have hM : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by linarith
    have hMle : (N : ℝ) + (k : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have hscalar := centered_cpow_integral_sub_norm_le_of_one_le_re
      ((N : ℝ) + (k : ℝ)) hM hs
    have hpow : (2 * ((N : ℝ) + (k : ℝ))) ^ (s.re - 1)
        ≤ (2 * (2 * (N : ℝ))) ^ (s.re - 1) := by
      apply Real.rpow_le_rpow (by positivity) _ hre
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |kappa N k| * ‖(∫ u : ℝ in (-1 / 2)..(1 / 2),
          (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1))
            - (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1)‖
          ≤ |kappa N k| * (2 * (2 * (2 * (N : ℝ))) ^ (s.re - 1)) :=
        mul_le_mul_of_nonneg_left (hscalar.trans (by linarith)) (abs_nonneg _)
      _ = (2 * (4 * (N : ℝ)) ^ (s.re - 1)) * |kappa N k| := by ring
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hterm

lemma centeredResiduePhi_norm_le (N : ℕ) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖centeredResiduePhi N s‖
      ≤ 3 * (4 * (N : ℝ)) ^ (s.re - 1)
          * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
  have hdiff := centeredResiduePhi_sub_norm_le_of_one_le_re N s hs
  have hphi := residuePhi_norm_le N s hs
  calc
    ‖centeredResiduePhi N s‖
        = ‖(centeredResiduePhi N s - residuePhi N s) + residuePhi N s‖ := by
      congr 1
      abel
    _ ≤ ‖centeredResiduePhi N s - residuePhi N s‖ + ‖residuePhi N s‖ :=
      norm_add_le _ _
    _ ≤ 3 * (4 * (N : ℝ)) ^ (s.re - 1)
          * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
      have hp : 0 ≤ (4 * (N : ℝ)) ^ (s.re - 1) := Real.rpow_nonneg (by positivity) _
      have hp2 : (2 * (N : ℝ)) ^ (s.re - 1) ≤ (4 * (N : ℝ)) ^ (s.re - 1) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have hS : 0 ≤ ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      calc
        ‖centeredResiduePhi N s - residuePhi N s‖ + ‖residuePhi N s‖
            ≤ 2 * (4 * (N : ℝ)) ^ (s.re - 1) *
                (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
              + (2 * (N : ℝ)) ^ (s.re - 1) *
                (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) :=
          add_le_add hdiff hphi
        _ ≤ 2 * (4 * (N : ℝ)) ^ (s.re - 1) *
                (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
              + (4 * (N : ℝ)) ^ (s.re - 1) *
                (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hp2 hS)
        _ = 3 * (4 * (N : ℝ)) ^ (s.re - 1)
                * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by ring

lemma centeredResiduePhi_one (N : ℕ) :
    centeredResiduePhi N 1 = residuePhi N 1 := by
  rw [centeredResiduePhi_eq_integral N one_ne_zero]
  unfold residuePhi
  apply Finset.sum_congr rfl
  intro k hk
  simp [intervalIntegral.integral_const]
  norm_num

lemma centeredResiduePhi_one_norm_le (N : ℕ) (hN : 1 ≤ N)
    (hP4 : paramP N ^ 4 ≤ (N : ℝ)) (hN4 : 4 < N) :
    ‖centeredResiduePhi N 1‖ ≤ 13 / paramP N := by
  have hPpos : 0 < paramP N := paramP_pos N
  have hS := symPartialSum_kappa_abs_le_five_div_paramP N hP4 hN4
  have hstrict := two_mul_paramP_sq_lt_of_pow4_le N hP4 hN4
  have hk1 : (-(N : ℤ)) ≠ 0 := by
    exact neg_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 0))
  have hk2 : (1 - (N : ℤ)) ≠ 0 := by
    have hNne1 : (N : ℤ) ≠ 1 := by exact_mod_cast (by omega : N ≠ 1)
    intro h
    apply hNne1
    linarith
  have hb1 := abs_kappa_le_measureReal_majorArcs N (-(N : ℤ)) hk1 hstrict
  have hb2 := abs_kappa_le_measureReal_majorArcs N (1 - (N : ℤ)) hk2 hstrict
  have hb1' : |kappa N (-(N : ℤ))| ≤ 4 / paramP N :=
    hb1.trans (two_mul_paramP_add_one_div_paramQ_le_four_div_paramP N hP4)
  have hb2' : |kappa N (1 - (N : ℤ))| ≤ 4 / paramP N :=
    hb2.trans (two_mul_paramP_add_one_div_paramQ_le_four_div_paramP N hP4)
  rw [centeredResiduePhi_one, residuePhi_one_eq_symPartialSum_sub N hN]
  calc
    ‖(symPartialSum N (fun k => kappa N k) : ℂ)
        - (kappa N (-(N : ℤ)) : ℂ) - (kappa N (1 - (N : ℤ)) : ℂ)‖
        ≤ ‖(symPartialSum N (fun k => kappa N k) : ℂ)
            - (kappa N (-(N : ℤ)) : ℂ)‖
          + ‖(kappa N (1 - (N : ℤ)) : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖(symPartialSum N (fun k => kappa N k) : ℂ)‖
          + ‖(kappa N (-(N : ℤ)) : ℂ)‖
          + ‖(kappa N (1 - (N : ℤ)) : ℂ)‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ = |symPartialSum N (fun k => kappa N k)|
          + |kappa N (-(N : ℤ))| + |kappa N (1 - (N : ℤ))| := by
      simp only [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 5 / paramP N + 4 / paramP N + 4 / paramP N := by linarith
    _ = 13 / paramP N := by ring

lemma centeredResiduePhi_two (N : ℕ) :
    centeredResiduePhi N 2 = residuePhi N 2 := by
  unfold centeredResiduePhi
  rw [centeredPerronNum_two]
  ring

lemma centeredResiduePhi_two_norm_le (N : ℕ) (hN : 1 ≤ N)
    (hP4 : paramP N ^ 4 ≤ (N : ℝ)) (hN4 : 4 < N) :
    ‖centeredResiduePhi N 2‖ ≤ 9 * (N : ℝ) / paramP N := by
  rw [centeredResiduePhi_two]
  exact residuePhi_two_norm_le N hN hP4 hN4

lemma centeredResiduePhi_norm_le_P (N : ℕ) (hN : 2 ≤ N) (s : ℂ)
    (hs : 1 ≤ s.re) (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredResiduePhi N s‖
      ≤ 96 * (4 * (N : ℝ)) ^ (s.re - 1) * paramP N * (Real.log (N : ℝ)) ^ 2 := by
  have hsum : (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
      ≤ 32 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
    simpa only [logN] using kappa_Icc_sum_le_two_P_log_sq N hN hP
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  calc
    ‖centeredResiduePhi N s‖
        ≤ 3 * (4 * (N : ℝ)) ^ (s.re - 1)
            * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
      centeredResiduePhi_norm_le N s hs
    _ ≤ 3 * (4 * (N : ℝ)) ^ (s.re - 1)
          * (32 * paramP N * (Real.log (N : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 96 * (4 * (N : ℝ)) ^ (s.re - 1) * paramP N * (Real.log (N : ℝ)) ^ 2 := by
      ring

lemma centeredResiduePhi_norm_le_one_add_rho (N : ℕ) (hN : 2 ≤ N)
    (ρ : ℂ) (hρ : ρ ∈ zetaZeros)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredResiduePhi N (1 + ρ)‖
      ≤ 96 * (4 * (N : ℝ)) ^ (ρ.re) * paramP N * (Real.log (N : ℝ)) ^ 2 := by
  have hs : 1 ≤ (1 + ρ).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith [(zeta_zeros_critical_strip ρ hρ).1]
  simpa only [Complex.add_re, Complex.one_re, add_sub_cancel_left] using
    centeredResiduePhi_norm_le_P N hN (1 + ρ) hs hP

lemma centeredResiduePhi_zero (N : ℕ) : centeredResiduePhi N 0 = 0 := by
  have hnum : centeredPerronNum N 0 = 0 := by
    rw [centeredPerronNum_eq_Icc]
    simp [perronNum_zero]
  simp [centeredResiduePhi, hnum]

lemma centeredResiduePhi_sub_norm_le_of_re_le_one (N : ℕ) (hN : 2 ≤ N)
    (s : ℂ) (hs : s.re ≤ 1) :
    ‖centeredResiduePhi N s - residuePhi N s‖
      ≤ 2 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
  by_cases hs0 : s = 0
  · subst s
    rw [centeredResiduePhi_zero, zero_sub, norm_neg]
    have h := residuePhi_norm_le_of_lt_one N 0 (by norm_num) hN
    have hS : 0 ≤ ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    norm_num at h
    calc
      ‖residuePhi N 0‖ ≤ (1 / 2 : ℝ) *
          ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := h
      _ ≤ 2 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
        nlinarith
  rw [centeredResiduePhi_sub_eq_sum N hs0]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      ‖(kappa N k : ℂ) *
          ((∫ u : ℝ in (-1 / 2)..(1 / 2),
              (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1))
            - (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1))‖
        ≤ 2 * |kappa N k| := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
    have hk2 : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk'.2
    have hM : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by linarith
    have hscalar := centered_cpow_integral_sub_norm_le_of_re_le_one
      ((N : ℝ) + (k : ℝ)) hM hs
    have hre : s.re - 1 ≤ 0 := by linarith
    have hpow : (((N : ℝ) + (k : ℝ)) / 2) ^ (s.re - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hre
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |kappa N k| * ‖(∫ u : ℝ in (-1 / 2)..(1 / 2),
          (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1))
            - (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) ^ (s - 1)‖
          ≤ |kappa N k| * (2 * (((N : ℝ) + (k : ℝ)) / 2) ^ (s.re - 1)) :=
        mul_le_mul_of_nonneg_left hscalar (abs_nonneg _)
      _ ≤ |kappa N k| * (2 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num)) (abs_nonneg _)
      _ = 2 * |kappa N k| := by ring
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hterm

lemma centeredResiduePhi_norm_le_of_re_le_one (N : ℕ) (hN : 2 ≤ N)
    (s : ℂ) (hs : s.re ≤ 1) :
    ‖centeredResiduePhi N s‖
      ≤ 4 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
  have hdiff := centeredResiduePhi_sub_norm_le_of_re_le_one N hN s hs
  have hphi : ‖residuePhi N s‖
      ≤ 2 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
    by_cases hs1 : s.re < 1
    · have h := residuePhi_norm_le_of_lt_one N s hs1 hN
      have hpow : (2 : ℝ) ^ (s.re - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have hS : 0 ≤ ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      have hle := mul_le_mul_of_nonneg_right hpow hS
      simpa only [mul_one] using h.trans (hle.trans (by nlinarith))
    · have hre : 1 ≤ s.re := le_of_not_gt hs1
      have h := residuePhi_norm_le N s hre
      have hpow : (2 * (N : ℝ)) ^ (s.re - 1) = 1 := by
        rw [show s.re - 1 = 0 by linarith, Real.rpow_zero]
      calc
        ‖residuePhi N s‖ ≤ 1 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
          simpa only [hpow] using h
        _ ≤ 2 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
          simp only [one_mul]
          linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ)) =>
            abs_nonneg (kappa N k))]
  calc
    ‖centeredResiduePhi N s‖
        = ‖(centeredResiduePhi N s - residuePhi N s) + residuePhi N s‖ := by
      congr 1
      abel
    _ ≤ ‖centeredResiduePhi N s - residuePhi N s‖ + ‖residuePhi N s‖ :=
      norm_add_le _ _
    _ ≤ 4 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
      linarith

lemma centeredResiduePhi_norm_le_rho (N : ℕ) (hN : 2 ≤ N)
    (ρ : ℂ) (hρ : ρ ∈ zetaZeros)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖centeredResiduePhi N ρ‖ ≤ 128 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
  have hs := (zeta_zeros_critical_strip ρ hρ).2.le
  have hsum : (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
      ≤ 32 * paramP N * (Real.log (N : ℝ)) ^ 2 := by
    simpa only [logN] using kappa_Icc_sum_le_two_P_log_sq N hN hP
  calc
    ‖centeredResiduePhi N ρ‖
        ≤ 4 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
      centeredResiduePhi_norm_le_of_re_le_one N hN ρ hs
    _ ≤ 4 * (32 * paramP N * (Real.log (N : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 128 * paramP N * (Real.log (N : ℝ)) ^ 2 := by ring

noncomputable def centeredResiduePhiExt (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
    (kappa N k : ℂ) *
      dslope (fun z : ℂ =>
        perronNum (((N : ℝ) + (k : ℝ)) + 1 / 2) z
          - perronNum (((N : ℝ) + (k : ℝ)) - 1 / 2) z) 0 s

lemma centeredResiduePhiExt_eq (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    centeredResiduePhiExt N s = centeredResiduePhi N s := by
  unfold centeredResiduePhiExt centeredResiduePhi
  rw [centeredPerronNum_eq_Icc, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [dslope_of_ne _ hs]
  simp [slope, perronNum_zero, smul_eq_mul, vsub_eq_sub, div_eq_mul_inv, mul_comm]
  ring

lemma continuous_centeredResiduePhiExt (N : ℕ) : Continuous (centeredResiduePhiExt N) := by
  unfold centeredResiduePhiExt
  apply continuous_finset_sum
  intro k hk
  apply Continuous.const_mul
  have hf : DifferentiableAt ℂ (fun z : ℂ =>
      perronNum (((N : ℝ) + (k : ℝ)) + 1 / 2) z
        - perronNum (((N : ℝ) + (k : ℝ)) - 1 / 2) z) 0 :=
    (differentiableAt_perronNum _ _).sub (differentiableAt_perronNum _ _)
  have hc : ContinuousOn (dslope (fun z : ℂ =>
      perronNum (((N : ℝ) + (k : ℝ)) + 1 / 2) z
        - perronNum (((N : ℝ) + (k : ℝ)) - 1 / 2) z) 0) Set.univ := by
    rw [continuousOn_dslope (s := Set.univ) (a := (0 : ℂ)) (by simp)]
    exact ⟨((continuous_perronNum _).sub (continuous_perronNum _)).continuousOn, hf⟩
  simpa using hc

lemma centeredResiduePhiExt_norm_le_of_re_le_one (N : ℕ) (hN : 2 ≤ N)
    (s : ℂ) (hs : s.re ≤ 1) :
    ‖centeredResiduePhiExt N s‖
      ≤ 4 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
  by_cases hs0 : s = 0
  · subst s
    have hreal : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n : ℕ => (((1 : ℝ) / (n + 1) : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp hreal).mul_const Complex.I
    have hne : ∀ n : ℕ, ((((1 : ℝ) / (n + 1) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro n h
      have him := congrArg Complex.im h
      have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have him' : 1 / ((n : ℝ) + 1) = 0 := by
        simpa only [Complex.mul_im, Complex.I_im, mul_one, Complex.ofReal_re,
          Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] using him
      exact (ne_of_gt hpos) him'
    have hb : ∀ n : ℕ, ‖centeredResiduePhiExt N
        ((((1 : ℝ) / (n + 1) : ℝ) : ℂ) * Complex.I)‖
        ≤ 4 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
      intro n
      rw [centeredResiduePhiExt_eq N (hne n)]
      exact centeredResiduePhi_norm_le_of_re_le_one N hN _ (by simp)
    exact le_of_tendsto_of_tendsto
      (((continuous_centeredResiduePhiExt N).norm.tendsto 0).comp hlim)
      tendsto_const_nhds (Filter.Eventually.of_forall hb)
  rw [centeredResiduePhiExt_eq N hs0]
  exact centeredResiduePhi_norm_le_of_re_le_one N hN s hs

lemma centeredResiduePhiExt_norm_le_left (N : ℕ) (hN : 2 ≤ N)
    (s : ℂ) (hs : s.re < 0) :
    ‖centeredResiduePhiExt N s‖
      ≤ 4 * (3 / 2 : ℝ) ^ (s.re - 1)
        * (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|) := by
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    simp at hs
  rw [centeredResiduePhiExt_eq N hs0, centeredResiduePhi_eq_integral N hs0]
  have hS : 0 ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hterm : ∀ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      ‖(kappa N k : ℂ) *
          (∫ u : ℝ in (-1 / 2)..(1 / 2),
              (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1))‖
        ≤ (3 / 2 : ℝ) ^ (s.re - 1) * |kappa N k| := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hk1 : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
    have hk2 : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk'.2
    have hM : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hMpos : 0 < (N : ℝ) + (k : ℝ) := by linarith
    have hbase : ∀ u ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        0 < (N : ℝ) + (k : ℝ) + u := by
      intro u hu
      norm_num [Set.uIcc] at hu
      linarith [hu.1]
    have hpoint : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
        ‖(((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1)‖
          ≤ (3 / 2 : ℝ) ^ (s.re - 1) := by
      intro u hu
      have hu' : u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have := Set.uIoc_subset_uIcc hu
        norm_num [Set.uIcc] at this
        exact Set.mem_Icc.mpr (by simpa [neg_div] using this)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hbase u (Set.uIoc_subset_uIcc hu))]
      simp only [Complex.sub_re, Complex.one_re]
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [hu'.1]
    have hint : ‖∫ u : ℝ in (-1 / 2)..(1 / 2),
        (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1)‖
        ≤ (3 / 2 : ℝ) ^ (s.re - 1) := by
      calc
        _ ≤ (3 / 2 : ℝ) ^ (s.re - 1) * ‖(1 / 2 : ℝ) - (-1 / 2)‖ :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpoint
        _ = _ := by norm_num
    calc
      _ = |kappa N k| * ‖∫ u : ℝ in (-1 / 2)..(1 / 2),
          (((N : ℝ) + (k : ℝ) + u : ℝ) : ℂ) ^ (s - 1)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |kappa N k| * ((3 / 2 : ℝ) ^ (s.re - 1)) :=
        mul_le_mul_of_nonneg_left hint (abs_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
        (3 / 2 : ℝ) ^ (s.re - 1) * |kappa N k| :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = (3 / 2 : ℝ) ^ (s.re - 1) *
        (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      have hp : 0 ≤ (3 / 2 : ℝ) ^ (s.re - 1) := Real.rpow_nonneg (by positivity) _
      nlinarith

lemma centeredResiduePhiExt_norm_le_strip (N : ℕ) (hN : 2 ≤ N)
    (s : ℂ) (b : ℝ) (hb : 1 ≤ b) (hs : s.re ≤ b) :
    ‖centeredResiduePhiExt N s‖
      ≤ 4 * (4 * (N : ℝ)) ^ (b - 1)
          * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
  have h4N : (1 : ℝ) ≤ 4 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hS : 0 ≤ ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  by_cases hs1 : s.re ≤ 1
  · have hbase : 4 ≤ 4 * (4 * (N : ℝ)) ^ (b - 1) := by
      have hp : (1 : ℝ) ≤ (4 * (N : ℝ)) ^ (b - 1) :=
        Real.one_le_rpow h4N (by linarith)
      nlinarith
    exact (centeredResiduePhiExt_norm_le_of_re_le_one N hN s hs1).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hbase hS])
  · have hs0 : s ≠ 0 := by
      intro h
      subst s
      simp at hs1
    rw [centeredResiduePhiExt_eq N hs0]
    refine (centeredResiduePhi_norm_le N s (by linarith)).trans ?_
    have hp : (4 * (N : ℝ)) ^ (s.re - 1) ≤ (4 * (N : ℝ)) ^ (b - 1) :=
      Real.rpow_le_rpow_of_exponent_le h4N (by linarith)
    have hp3 : 3 * (4 * (N : ℝ)) ^ (s.re - 1) ≤ 3 * (4 * (N : ℝ)) ^ (b - 1) :=
      mul_le_mul_of_nonneg_left hp (by norm_num)
    calc
      3 * (4 * (N : ℝ)) ^ (s.re - 1)
          * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|
          ≤ (3 * (4 * (N : ℝ)) ^ (b - 1))
            * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
        mul_le_mul_of_nonneg_right hp3 hS
      _ ≤ (4 * (4 * (N : ℝ)) ^ (b - 1))
          * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
        apply mul_le_mul_of_nonneg_right _ hS
        nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * (N : ℝ)) (b - 1)]

lemma differentiableAt_centeredResiduePhiExt (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (centeredResiduePhiExt N) s := by
  unfold centeredResiduePhiExt
  apply DifferentiableAt.fun_sum
  intro k hk
  apply DifferentiableAt.const_mul
  rw [differentiableAt_dslope_of_ne hs]
  exact (differentiableAt_perronNum _ _).sub (differentiableAt_perronNum _ _)

lemma centeredResiduePhiExt_one (N : ℕ) :
    centeredResiduePhiExt N 1 = residuePhi N 1 := by
  rw [centeredResiduePhiExt_eq N one_ne_zero, centeredResiduePhi_one]

lemma centeredResiduePhiExt_two (N : ℕ) :
    centeredResiduePhiExt N 2 = residuePhi N 2 := by
  rw [centeredResiduePhiExt_eq N (by norm_num), centeredResiduePhi_two]

end
