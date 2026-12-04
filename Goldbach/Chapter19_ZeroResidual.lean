import Goldbach.Definitions
import Goldbach.Chapter17_Ramanujan
import Goldbach.Chapter18_PoleCancellation
import Goldbach.Chapter12i_CrossTerm

/-!
# Chapter 19: Joint Estimation of the Zero Residues (§19.1–19.5)

§19.1 Pointwise bound for Φ (Lemma 19.1)
§19.2 Bounds for the residues R₁, R₂ (Theorems 19.3, 19.4)
§19.3 Contour truncation error (Theorem 19.5)
§19.4 Complementary bound for Type II (Theorem 19.6)
§19.5 Bound for C^{(3,3)} (Theorem 19.8)
-/

open scoped BigOperators
open Complex Classical Filter

noncomputable section

/-- `R₁ = Σ_{ρ∈zetaZeros} (m_ρ/(Lρ))·Φ(1+ρ)`: the residue sum of original (19.6).
`Φ` is Ch18's `residuePhi`, and `m_ρ` is `zetaZeroMult`. -/
noncomputable def R1 (N : ℕ) : ℂ :=
  ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N (1 + ρ)

/-! ## §19.1 Pointwise bound for `Φ` (Lemma 19.1, manuscript L2592–L2604)

`|Φ(s)| ≤ (2N)^{Re s - 1} Σ_k |κ(k)| ≪ N^{Re s - 1} P L²` for `Re s ≥ 1`, and
`|Φ(s)| ≤ 2^{Re s - 1} Σ_k |κ(k)|` for `Re s < 1`. -/

/-- **Lemma 19.1** (region `Re s ≥ 1`): `‖Φ(s)‖ ≤ (2N)^{Re s - 1} Σ_k |κ(k)|`. -/
theorem residuePhi_norm_le (N : ℕ) (s : ℂ) (hs : 1 ≤ s.re) :
    ‖residuePhi N s‖
      ≤ (2 * (N : ℝ)) ^ (s.re - 1)
          * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
  unfold residuePhi
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
      ‖(kappa N k : ℂ) * ((N : ℂ) + (k : ℂ)) ^ (s - 1)‖
        ≤ (2 * (N : ℝ)) ^ (s.re - 1) * |kappa N k| := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk1' : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk2' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk2
    have hMpos : (0 : ℝ) < (N : ℝ) + (k : ℝ) := by linarith
    have hMle : (N : ℝ) + (k : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have hcast : (N : ℂ) + (k : ℂ) = (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hMpos,
      Complex.norm_real, Real.norm_eq_abs]
    have hre : (s - 1).re = s.re - 1 := by simp
    rw [hre]
    have hz : (0 : ℝ) ≤ s.re - 1 := by linarith
    have hle : ((N : ℝ) + (k : ℝ)) ^ (s.re - 1) ≤ (2 * (N : ℝ)) ^ (s.re - 1) :=
      Real.rpow_le_rpow hMpos.le hMle hz
    calc |kappa N k| * ((N : ℝ) + (k : ℝ)) ^ (s.re - 1)
        ≤ |kappa N k| * (2 * (N : ℝ)) ^ (s.re - 1) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = (2 * (N : ℝ)) ^ (s.re - 1) * |kappa N k| := by ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.mul_sum]

/-- **Lemma 19.1**, `P·L²` form: `‖Φ(s)‖ ≤ (2N)^{Re s - 1}(1 + P(2/π)(1+log(N+1))²)`. -/
theorem residuePhi_norm_le_P (N : ℕ) (s : ℂ) (hs : 1 ≤ s.re)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖residuePhi N s‖ ≤ (2 * (N : ℝ)) ^ (s.re - 1)
      * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  refine (residuePhi_norm_le N s hs).trans ?_
  have hsum := sum_kappa_le N hP
  have hinj : Function.Injective (fun k : ℕ => (k : ℤ) - (N : ℤ)) := by
    intro a b hab
    have h : (a : ℤ) = (b : ℤ) := by
      have h' := congrArg (fun z : ℤ => z + (N : ℤ)) hab
      simpa [sub_add_cancel] using h'
    exact Nat.cast_injective h
  have hsubset : Finset.Icc (2 - (N : ℤ)) (N : ℤ) ⊆
      (Finset.range (2 * N + 1)).map ⟨fun k : ℕ => (k : ℤ) - (N : ℤ), hinj⟩ := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have h0 : (0 : ℤ) ≤ k + (N : ℤ) := by omega
    have htoNat : ((k + (N : ℤ)).toNat : ℤ) = k + (N : ℤ) := Int.toNat_of_nonneg h0
    refine Finset.mem_map.mpr ⟨(k + (N : ℤ)).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hlt : ((k + (N : ℤ)).toNat : ℤ) < 2 * (N : ℤ) + 1 := by rw [htoNat]; omega
      exact_mod_cast hlt
    · change ((k + (N : ℤ)).toNat : ℤ) - (N : ℤ) = k
      rw [htoNat]
      ring
  have hsumle0 : (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
      ≤ ∑ k ∈ (Finset.range (2 * N + 1)).map ⟨fun k : ℕ => (k : ℤ) - (N : ℤ), hinj⟩,
          |kappa N k| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun x _ _ => abs_nonneg _)
  have hmap : (∑ k ∈ (Finset.range (2 * N + 1)).map ⟨fun k : ℕ => (k : ℤ) - (N : ℤ), hinj⟩,
        |kappa N k|)
      = ∑ k ∈ Finset.range (2 * N + 1), |kappa N ((k : ℤ) - (N : ℤ))| := by
    rw [Finset.sum_map]
    rfl
  have hsumle : (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
      ≤ ∑ k ∈ Finset.range (2 * N + 1), |kappa N ((k : ℤ) - (N : ℤ))| := by
    rw [← hmap]
    exact hsumle0
  have hnonneg : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (s.re - 1) :=
    Real.rpow_nonneg (by positivity) _
  exact (mul_le_mul_of_nonneg_left hsumle hnonneg).trans
    (mul_le_mul_of_nonneg_left hsum hnonneg)

/-- **Lemma 19.1** (region `Re s < 1`): `‖Φ(s)‖ ≤ 2^{Re s - 1} Σ_k |κ(k)|`. -/
theorem residuePhi_norm_le_of_lt_one (N : ℕ) (s : ℂ) (hs1 : s.re < 1) (hN : 2 ≤ N) :
    ‖residuePhi N s‖
      ≤ 2 ^ (s.re - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
  unfold residuePhi
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
      ‖(kappa N k : ℂ) * ((N : ℂ) + (k : ℂ)) ^ (s - 1)‖
        ≤ 2 ^ (s.re - 1) * |kappa N k| := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk1' : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hMpos : (0 : ℝ) < (N : ℝ) + (k : ℝ) := by linarith
    have hMge : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hcast : (N : ℂ) + (k : ℂ) = (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hMpos,
      Complex.norm_real, Real.norm_eq_abs]
    have hre : (s - 1).re = s.re - 1 := by simp
    rw [hre]
    have hz : s.re - 1 ≤ 0 := by linarith
    have hle : ((N : ℝ) + (k : ℝ)) ^ (s.re - 1) ≤ 2 ^ (s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hMge hz
    calc |kappa N k| * ((N : ℝ) + (k : ℝ)) ^ (s.re - 1)
        ≤ |kappa N k| * 2 ^ (s.re - 1) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = 2 ^ (s.re - 1) * |kappa N k| := by ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.mul_sum]

/-- `paramP N * (1 + log(N+1))^2 * N^(-δ) → 0` for any fixed `δ > 0`. -/
lemma tendsto_paramP_mul_log_sq_mul_rpow_neg (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
        * (N : ℝ) ^ (-δ)) atTop (nhds 0) := by
  have hbase0 : Tendsto (fun N : ℕ => paramP N ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ)
      * Real.exp (-δ * Real.sqrt (Real.log (N : ℝ)))) atTop (nhds 0) :=
    Goldbach.CrossTerm.tendsto_P_pow_mul_poly_exp_neg_sqrt 1 2 δ hδ (by norm_num) (by norm_num)
  have hbase : Tendsto (fun N : ℕ => paramP N * (Real.log (N : ℝ)) ^ 2
      * Real.exp (-δ * Real.sqrt (Real.log (N : ℝ)))) atTop (nhds 0) := by
    simpa [Real.rpow_one, Real.rpow_two] using hbase0
  have hg : Tendsto (fun N : ℕ => 9 * (paramP N * (Real.log (N : ℝ)) ^ 2
      * Real.exp (-δ * Real.sqrt (Real.log (N : ℝ))))) atTop (nhds 0) := by
    simpa using hbase.const_mul 9
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [eventually_gt_atTop (2 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2 : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast (by omega : 3 ≤ N))
    linarith [Real.log_three_gt_d9]
  have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hpos h1
    have h3 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hNpos)
    have h4 : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast (by omega : 2 ≤ N))
    linarith
  have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    have h2 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
      have : (0:ℝ) ≤ Real.log ((N+1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
      linarith
    have h3 : (0 : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    calc (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * Real.log (N : ℝ)) ^ 2 := by
          apply sq_le_sq.mpr
          rw [abs_of_nonneg h2, abs_of_nonneg h3]
          exact h1
      _ = 9 * (Real.log (N : ℝ)) ^ 2 := by ring
  have hrpow : (N : ℝ) ^ (-δ) = Real.exp (-δ * Real.log (N : ℝ)) := by
    rw [Real.rpow_def_of_pos hNpos]
    congr 1
    ring
  have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith [hL1, hLpos]
    have h2 : Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt ((Real.log (N : ℝ)) ^ 2) :=
      Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hLpos.le] at h2
  have hexp_le : Real.exp (-δ * Real.log (N : ℝ))
      ≤ Real.exp (-δ * Real.sqrt (Real.log (N : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have h : δ * Real.sqrt (Real.log (N : ℝ)) ≤ δ * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le hδ.le
    linarith
  have hnonneg : (0 : ℝ) ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-δ) :=
    mul_nonneg (mul_nonneg (paramP_pos N).le (sq_nonneg _))
      (Real.rpow_pos_of_pos hNpos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-δ)
      ≤ paramP N * (9 * Real.log (N : ℝ) ^ 2) * Real.exp (-δ * Real.log (N : ℝ)) := by
        rw [hrpow]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hsq (paramP_pos N).le
    _ = 9 * (paramP N * (Real.log (N : ℝ)) ^ 2 * Real.exp (-δ * Real.log (N : ℝ))) := by ring
    _ ≤ 9 * (paramP N * (Real.log (N : ℝ)) ^ 2 * Real.exp (-δ * Real.sqrt (Real.log (N : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (paramP_pos N).le (sq_nonneg _))

/-- `(1 + P(2/π)(1+log(N+1))²) ≤ 2·P·(1+log(N+1))²`. -/
lemma one_add_PhiConst_le (N : ℕ) (hN : 2 ≤ N) :
    1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
      ≤ 2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
  have hPge1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0 : ℝ) < paramP N := paramP_pos N
  have hlog0 : (0 : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
  have hsq1 : (1 : ℝ) ≤ (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith
  have hpi : (2 : ℝ) / Real.pi ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  have h1 : 1 ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul hPge1 hsq1 (by norm_num) hPpos.le
  have h2 : paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
      ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    have hsq0 : (0 : ℝ) ≤ (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := sq_nonneg _
    have : (2 : ℝ) / Real.pi * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
        ≤ 1 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
      apply mul_le_mul_of_nonneg_right hpi hsq0
    calc paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
        = paramP N * ((2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by ring
      _ ≤ paramP N * (1 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left this hPpos.le
      _ = paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by ring
  linarith

/-- Per-zero term bound for `R1`: the `ρ`-term of `R1`, after division by `N/L`. -/
lemma R1_term_le (N : ℕ) (hN : 2 < N) (hP : 2 * paramP N * paramP N ≤ (N : ℝ))
    (ρ : ℂ) (_hρ : ρ ∈ zetaZeros) (hρre : 0 < ρ.re) (hρlt : ρ.re < 1) :
    ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) * residuePhi N (1 + ρ)‖ * (logN N) / (N : ℝ)
      ≤ (4 * ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
          * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 - ρ.re))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by
    unfold logN
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hρne : ρ ≠ 0 := by
    intro h
    rw [h] at hρre
    simp at hρre
  have hnormρ : 0 < ‖ρ‖ := norm_pos_iff.mpr hρne
  have hLne : (logN N : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  have hs : (1 : ℝ) ≤ (1 + ρ).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hΦ := residuePhi_norm_le_P N (1 + ρ) hs hP
  have hre : (1 + ρ).re - 1 = ρ.re := by
    simp only [Complex.add_re, Complex.one_re]
    ring
  rw [hre] at hΦ
  have hK2 := one_add_PhiConst_le N (by omega : 2 ≤ N)
  have hnorm_ratio : ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖
      = ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
  rw [norm_mul, hnorm_ratio]
  have hcoef : (0 : ℝ) ≤ ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) :=
    div_nonneg (norm_nonneg _) (mul_pos hLpos hnormρ).le
  have hstep : ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖) * ‖residuePhi N (1 + ρ)‖ * logN N / (N : ℝ)
      ≤ ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)
          * ((2 * (N : ℝ)) ^ (ρ.re)
              * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) * logN N / (N : ℝ) := by
    apply div_le_div_of_nonneg_right _ hNpos.le
    apply mul_le_mul_of_nonneg_right _ hLpos.le
    exact mul_le_mul_of_nonneg_left (hΦ.trans (mul_le_mul_of_nonneg_left hK2
      (Real.rpow_nonneg (by positivity) _))) hcoef
  refine hstep.trans ?_
  have h2pow : (2 * (N : ℝ)) ^ (ρ.re) = 2 ^ (ρ.re) * (N : ℝ) ^ (ρ.re) :=
    Real.mul_rpow (by norm_num) hNpos.le
  have h2le : (2 : ℝ) ^ (ρ.re) ≤ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (le_of_lt hρlt)
    simpa using h
  have hNpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (ρ.re) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) hρre.le
  have hneg : (N : ℝ) ^ (-(1 - ρ.re)) = (N : ℝ) ^ (ρ.re - 1) := by
    congr 1
    ring
  rw [hneg]
  have hNrpow2 : (N : ℝ) ^ (ρ.re - 1) = (N : ℝ) ^ (ρ.re) / (N : ℝ) := by
    rw [Real.rpow_sub hNpos, Real.rpow_one]
  rw [hNrpow2, h2pow]
  have hLHS_eq : ‖(zetaZeroMult ρ : ℂ)‖ / (logN N * ‖ρ‖)
      * (2 ^ (ρ.re) * (N : ℝ) ^ (ρ.re)
          * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)) * logN N / (N : ℝ)
      = (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
        * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * ((2:ℝ) * (2:ℝ) ^ (ρ.re)) * ((N : ℝ) ^ (ρ.re) / (N : ℝ)) := by
    field_simp [hLpos.ne', hNpos.ne']
    try ring
  rw [hLHS_eq]
  rw [show (4 * ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
      = 4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) from by rw [mul_div_assoc]]
  have hA0 : (0 : ℝ) ≤ ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖ := div_nonneg (norm_nonneg _) hnormρ.le
  have hP0 : (0 : ℝ) ≤ paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
    mul_nonneg (paramP_pos N).le (sq_nonneg _)
  have hXN0 : (0 : ℝ) ≤ (N : ℝ) ^ (ρ.re) / (N : ℝ) :=
    div_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) hNpow_ge1) hNpos.le
  have hcoord : (2:ℝ) * (2:ℝ) ^ (ρ.re) ≤ 4 := by nlinarith [h2le]
  calc (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
        * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * ((2:ℝ) * (2:ℝ) ^ (ρ.re)) * ((N : ℝ) ^ (ρ.re) / (N : ℝ))
      ≤ (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
        * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        * 4 * ((N : ℝ) ^ (ρ.re) / (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hXN0
        exact mul_le_mul_of_nonneg_left hcoord (mul_nonneg hA0 hP0)
      _ = 4 * (‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
        * (paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * ((N : ℝ) ^ (ρ.re) / (N : ℝ))) := by
        ring

/- Perron representation of original Theorem 19.5 / (19.6) (paper input):
   `V^(3,1) = R₁ + o(N/L)`, i.e. `‖V^(3,1) − R₁‖ / (N/L) → 0`.

   The paper obtains this from the truncated Perron formula (Theorem 18.5) plus the residue theorem
   (§18.2–§19.2). In this package the axiom `perron_representation_axiom` only gives an `O(N·P)` error
   (too weak for this sharp form), so the bridge is carried as an **explicit hypothesis** `hperron`
   of `Vmin_31_target` below rather than as an unproved placeholder. -/

/-- Original Theorem 19.3: `R₁ = o(N/L)`.

In this package `zetaZeros` is a fixed finite opaque set (rather than the paper's truncation
`|γ| ≤ T(N)`), so the classical critical-strip input `0 < Re ρ < 1` for the nontrivial zeros
suffices: the finitely many terms decay like `N^{-(1-Re ρ)}`, while the `P L²` factor from
Lemma 19.1 is subexponential.  (The paper's proof uses the Vinogradov–Korobov zero-free region
plus zero counting; both are replaced here by the critical-strip input and finiteness.) -/
theorem R1_target (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1) :
    Tendsto (fun N : ℕ => ‖R1 N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  by_cases hne : zetaZeros.Nonempty
  · have hdec : ∀ ρ ∈ zetaZeros, Tendsto (fun N : ℕ =>
        (4 * ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (paramP N *
          (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 - ρ.re)))) atTop (nhds 0) := by
      intro ρ hρ
      have hδ : 0 < 1 - ρ.re := by linarith [(hZ ρ hρ).2]
      simpa using (tendsto_paramP_mul_log_sq_mul_rpow_neg (1 - ρ.re) hδ).const_mul
        (4 * ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖)
    have hsum : Tendsto (fun N : ℕ => ∑ ρ ∈ zetaZeros,
        (4 * ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (paramP N *
          (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 - ρ.re)))) atTop (nhds 0) := by
      simpa using tendsto_finsetSum zetaZeros hdec
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [eventually_gt_atTop (2 : ℕ), paramP_sq_le_eventually] with N hN hP
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := by
      unfold logN
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hR1le : ‖R1 N‖ ≤ ∑ ρ ∈ zetaZeros,
        ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) * residuePhi N (1 + ρ)‖ := by
      unfold R1
      exact norm_sum_le _ _
    have hmp : ‖R1 N‖ / ((N : ℝ) / logN N) = ‖R1 N‖ * logN N / (N : ℝ) := by
      field_simp
    have hnonneg : (0 : ℝ) ≤ ‖R1 N‖ / ((N : ℝ) / logN N) :=
      div_nonneg (norm_nonneg _) (div_nonneg hNpos.le hLpos.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hmp]
    calc ‖R1 N‖ * logN N / (N : ℝ)
        ≤ (∑ ρ ∈ zetaZeros,
            ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) * residuePhi N (1 + ρ)‖)
            * logN N / (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ hNpos.le
          exact mul_le_mul_of_nonneg_right hR1le hLpos.le
      _ = ∑ ρ ∈ zetaZeros,
            ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ) * residuePhi N (1 + ρ)‖
              * logN N / (N : ℝ) := by
          rw [Finset.sum_mul, Finset.sum_div]
      _ ≤ ∑ ρ ∈ zetaZeros,
            (4 * ‖(zetaZeroMult ρ : ℂ)‖ / ‖ρ‖) * (paramP N *
              (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 - ρ.re))) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          exact R1_term_le N hN hP ρ hρ (hZ ρ hρ).1 (hZ ρ hρ).2
  · have hempty : zetaZeros = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hzero : ∀ N : ℕ, R1 N = 0 := by
      intro N
      unfold R1
      rw [hempty]
      simp
    have : (fun N : ℕ => ‖R1 N‖ / ((N : ℝ) / logN N)) = fun _ => 0 := by
      funext N
      rw [hzero N, norm_zero, zero_div]
    rw [this]
    exact tendsto_const_nhds

/-- **s=1 residue cancellation** (paper eq (18.5), second line): the simple-pole residue of
`D̃₃₁·Φ` at `s=1` is `g₀·Φ(1)`, and `‖g₀·Φ(1)‖/(N/L²) → 0`, i.e. `o(N/L²)`.

This is the `s=1` companion of Ch18's `residue_cancellation` (the `s=2` case).  At `s=1` the
Lemma 19.1 factor `(2N)^{Re s-1}` collapses to `1`, so `residuePhi_norm_le_P` gives
`‖Φ(1)‖ ≤ 1+P(2/π)(1+log(N+1))² ≤ 2P(1+log(N+1))²` (`one_add_PhiConst_le`); multiplying by the
fixed `|g₀|` and `L²/N` and using `(1+log(N+1))² ≤ 9L²`, `N⁻¹ = e^{-log N} ≤ e^{-√log N}` reduces
the bound to `18|g₀|·P·(log N)⁴·e^{-√log N} → 0`.  A verified sub-piece of the Perron/residue
chain; the full `Vmin_31_perron_axiom` (truncated Perron + contour residue theorem) is retained. -/
theorem residue_cancellation_at_one :
    Tendsto (fun N : ℕ => ‖(g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / (logN N) ^ 2))
      atTop (nhds 0) := by
  have hbase0 : Tendsto (fun N : ℕ => paramP N ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ (4 : ℝ)
      * Real.exp (-1 * Real.sqrt (Real.log (N : ℝ)))) atTop (nhds 0) :=
    Goldbach.CrossTerm.tendsto_P_pow_mul_poly_exp_neg_sqrt 1 4 1
      (by norm_num) (by norm_num) (by norm_num)
  have hbase : Tendsto (fun N : ℕ => paramP N * (Real.log (N : ℝ)) ^ 4
      * Real.exp (-Real.sqrt (Real.log (N : ℝ)))) atTop (nhds 0) := by
    simpa [Real.rpow_one, Real.rpow_natCast, neg_one_mul] using hbase0
  have hg : Tendsto (fun N : ℕ => (18 * |g0|) * (paramP N * (Real.log (N : ℝ)) ^ 4
      * Real.exp (-Real.sqrt (Real.log (N : ℝ))))) atTop (nhds 0) := by
    simpa using hbase.const_mul (18 * |g0|)
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [eventually_gt_atTop (2 : ℕ), paramP_sq_le_eventually] with N hN hP
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2 : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast (by omega : 3 ≤ N))
    linarith [Real.log_three_gt_d9]
  have hs1 : (1 : ℂ).re = 1 := by simp
  have hPhi : ‖residuePhi N 1‖
      ≤ 2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    have h1 := residuePhi_norm_le_P N 1 (by simp) hP
    have h2 : (2 * (N : ℝ)) ^ ((1 : ℂ).re - 1) = 1 := by
      rw [hs1, show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero]
    rw [h2, one_mul] at h1
    exact h1.trans (one_add_PhiConst_le N (by omega))
  have hnorm : ‖(g0 : ℂ) * residuePhi N 1‖ = |g0| * ‖residuePhi N 1‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hgle : ‖(g0 : ℂ) * residuePhi N 1‖
      ≤ |g0| * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
    rw [hnorm]; exact mul_le_mul_of_nonneg_left hPhi (abs_nonneg _)
  have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hpos h1
    have h3 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hNpos)
    have h4 : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast (by omega : 2 ≤ N))
    linarith
  have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    have h2 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
      have : (0:ℝ) ≤ Real.log ((N+1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
      linarith
    have h3 : (0 : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    calc (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * Real.log (N : ℝ)) ^ 2 := by
          apply sq_le_sq.mpr
          rw [abs_of_nonneg h2, abs_of_nonneg h3]
          exact h1
      _ = 9 * (Real.log (N : ℝ)) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith [hL1, hLpos]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hLpos.le] at h2
  have hexp_le : Real.exp (-Real.log (N : ℝ))
      ≤ Real.exp (-Real.sqrt (Real.log (N : ℝ))) := by
    apply Real.exp_le_exp.mpr; linarith
  have hinv : (N : ℝ)⁻¹ = Real.exp (-Real.log (N : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log hNpos]
  have hmp : ‖(g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / (logN N) ^ 2)
      = ‖(g0 : ℂ) * residuePhi N 1‖ * (Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ := by
    unfold logN
    rw [div_div_eq_mul_div, div_eq_mul_inv]
  have hnonneg : (0 : ℝ) ≤ ‖(g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / (logN N) ^ 2) :=
    div_nonneg (norm_nonneg _) (div_nonneg hNpos.le (sq_nonneg _))
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hmp]
  calc ‖(g0 : ℂ) * residuePhi N 1‖ * (Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹
      ≤ (|g0| * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
          * (Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hNpos.le)
        exact mul_le_mul_of_nonneg_right hgle (sq_nonneg _)
    _ = (2 * |g0|) * (paramP N * ((1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
          * (Real.log (N : ℝ)) ^ 2)) * Real.exp (-Real.log (N : ℝ)) := by
        rw [hinv]; ring
    _ ≤ (2 * |g0|) * (paramP N * ((9 * (Real.log (N : ℝ)) ^ 2)
          * (Real.log (N : ℝ)) ^ 2)) * Real.exp (-Real.sqrt (Real.log (N : ℝ))) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (paramP_pos N).le)
            (by positivity))
          hexp_le (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
            (mul_nonneg (paramP_pos N).le
              (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))))
    _ = (18 * |g0|) * (paramP N * (Real.log (N : ℝ)) ^ 4
          * Real.exp (-Real.sqrt (Real.log (N : ℝ)))) := by ring

/-- **Mean-value pole-data cancellation, consolidated** (paper §18.3, eq (18.5)): the sum of
Ch18's regularized `s=2` value `tildeD31 N 2` and the genuine `s=1` simple-pole residue
`g₀·Φ(1)` is `o(N/L²)`.  Both summands are already proved `o(N/L²)` (`residue_cancellation`,
`residue_cancellation_at_one`); this combines them by the triangle inequality.

Scope note (honest): `tildeD31 N 2` is the *regularized value* of the meromorphic approximation at
`s=2` (its pole terms evaluate to `x/0 = 0`), the proxy used in Ch18 — **not** the literal simple-pole
residue `-(M₁(U)+c₀/L)·Φ(2)`.  The latter needs the sharp finite-truncation bound `Φ(2) ≪ N/P`
(Lemma 18.7a / Abel-regularized zeros), whereas this package only supplies the crude `Φ(2) ≪ N·P·L²`
(`residuePhi_norm_le_P`) and `Σκ ≪ log Q` (`kappa_symPartialSum_le_log_general`); with those the
`s=2` simple-pole residue is `O(N·P·L)`, not `o(N/L²)`.  That sharp bound is now proved in Ch18
(`residuePhi_two_norm_le`, `residue_cancellation_at_two`); see
`residue_cancellation_mean_value_genuine` below for the genuine-residue version of (18.5). -/
theorem residue_cancellation_mean_value :
    Tendsto (fun N : ℕ =>
        ‖tildeD31 N 2 + (g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / (logN N) ^ 2))
      atTop (nhds 0) := by
  have h2 := residue_cancellation 0
  have h1 := residue_cancellation_at_one
  have hadd : Tendsto (fun N : ℕ =>
      ‖tildeD31 N 2‖ / ((N : ℝ) / (logN N) ^ 2)
        + ‖(g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / (logN N) ^ 2)) atTop (nhds 0) := by
    simpa using h2.add h1
  refine squeeze_zero_norm' ?_ hadd
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
  have hL : 0 < logN N := logN_pos N (by omega)
  have hden : 0 < (N : ℝ) / (logN N) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden.le)]
  calc ‖tildeD31 N 2 + (g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / (logN N) ^ 2)
      ≤ (‖tildeD31 N 2‖ + ‖(g0 : ℂ) * residuePhi N 1‖) / ((N : ℝ) / (logN N) ^ 2) :=
        div_le_div_of_nonneg_right (norm_add_le _ _) hden.le
    _ = ‖tildeD31 N 2‖ / ((N : ℝ) / (logN N) ^ 2)
        + ‖(g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / (logN N) ^ 2) := by
        rw [add_div]

/-- **Genuine mean-value residue cancellation (paper eq (18.5)).**  The sum of the *literal*
`s = 2` simple-pole residue `-(M₁(U)+c₀/L)·Φ(2)` (Ch18 `residue_cancellation_at_two`) and the
`s = 1` simple-pole residue `g₀·Φ(1)` (`residue_cancellation_at_one`) is `o(N/L²)`.

Unlike `residue_cancellation_mean_value` (which uses the regularized proxy `tildeD31 N 2`), this
combines the two genuine simple-pole residues: the sharp transient `Φ(2) ≪ N/P`
(Ch18 `residuePhi_two_norm_le`, Lemma 18.7a weighted form) is now available, so the `s = 2` residue
`|M₁(U)+c₀/L|·|Φ(2)| ≪ N/P = o(N/L²)` is proved rather than proxied. -/
theorem residue_cancellation_mean_value_genuine :
    Tendsto (fun N : ℕ =>
        ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
          + (g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / (logN N) ^ 2))
      atTop (nhds 0) := by
  have h2 := residue_cancellation_at_two
  have h1 := residue_cancellation_at_one
  have hadd : Tendsto (fun N : ℕ =>
      ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2‖
        / ((N : ℝ) / (logN N) ^ 2)
      + ‖(g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / (logN N) ^ 2)) atTop (nhds 0) := by
    simpa using h2.add h1
  refine squeeze_zero_norm' ?_ hadd
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
  have hL : 0 < logN N := logN_pos N (by omega)
  have hden : 0 < (N : ℝ) / (logN N) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden.le)]
  calc ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
        + (g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / (logN N) ^ 2)
      ≤ (‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2‖
          + ‖(g0 : ℂ) * residuePhi N 1‖) / ((N : ℝ) / (logN N) ^ 2) :=
        div_le_div_of_nonneg_right (norm_add_le _ _) hden.le
    _ = ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2‖
        / ((N : ℝ) / (logN N) ^ 2)
        + ‖(g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / (logN N) ^ 2) := by
        rw [add_div]

/-! ## Interface axioms for the remaining unfinished analysis

The following are **documented interface axioms**.  They package paper results / classical inputs
whose formalizations are not yet available in this archive, following the same convention as
`perron_representation_axiom`.  They are *not* proved here; listing them explicitly keeps the
final theorem's dependence inspectable via `#print axioms`.  See `NOTE_zero_sorry_interface.md`. -/

/-- Classical critical-strip fact for the (concrete finite model of the) nontrivial `ζ`-zeros.
**Proved** (formerly an axiom): every zero of `ζ` in the truncation box lies in the open critical
strip, by the zero classification of `Goldbach.ZetaZeros`. -/
theorem zeta_zeros_critical_strip : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1 := by
  intro ρ hρ
  exact Goldbach.zetaZerosUpTo_subset_strip zetaTruncRadius ρ hρ

/-- **Total residue sum is `o(N/L)`** (the residue-theorem output side of the Perron chain).
The sum of the genuine `s = 2` simple-pole residue `-(M₁(U)+c₀/L)·Φ(2)`, the `s = 1` simple-pole
residue `g₀·Φ(1)`, and the zero-residue sum `R₁` is `o(N/L)`:
`‖(M₁(U)+c₀/L)·Φ(2) + g₀·Φ(1) + R₁‖/(N/L) → 0`.

This consolidates every *proved* residue bound: the `s = 2, 1` residues are `o(N/L²)`
(`residue_cancellation_mean_value_genuine`), hence `o(N/L)` since `L ≥ 1`, and `R₁ = o(N/L)`
(`R1_target`).  It is exactly the quantity the residue theorem produces when the truncated Perron
integral (Theorem 18.5) is evaluated as the sum of residues.  The remaining gap to
`Vmin_31_perron_axiom` is the contour machinery itself (truncated Perron formula + residue theorem +
contour-truncation error), which is retained as the documented interface axiom. -/
theorem total_residue_o_of_NL :
    Tendsto (fun N : ℕ =>
        ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
          + (g0 : ℂ) * residuePhi N 1 + R1 N‖ / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
  have h21L : Tendsto (fun N : ℕ =>
      ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
        + (g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ residue_cancellation_mean_value_genuine
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hL1 : 1 ≤ logN N := by
      unfold logN
      have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
      have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
      linarith [Real.log_three_gt_d9]
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hden1 : 0 < (N:ℝ) / logN N := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden1.le)]
    have hw1 : ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
        + (g0 : ℂ) * residuePhi N 1‖ / ((N:ℝ) / logN N)
        = ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
          + (g0 : ℂ) * residuePhi N 1‖ * logN N / (N:ℝ) := by rw [div_div_eq_mul_div]
    have hw2 : ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
        + (g0 : ℂ) * residuePhi N 1‖ / ((N:ℝ) / (logN N)^2)
        = ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
          + (g0 : ℂ) * residuePhi N 1‖ * (logN N)^2 / (N:ℝ) := by rw [div_div_eq_mul_div]
    rw [hw1, hw2]
    apply div_le_div_of_nonneg_right _ hNpos.le
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    nlinarith [hL1]
  have hR1 := R1_target zeta_zeros_critical_strip
  have hsum : Tendsto (fun N : ℕ =>
      (‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2
        + (g0 : ℂ) * residuePhi N 1‖ + ‖R1 N‖) / ((N:ℝ) / logN N)) atTop (nhds 0) := by
    simpa [add_div] using h21L.add hR1
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hden1 : 0 < (N:ℝ) / logN N := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden1.le)]
  apply div_le_div_of_nonneg_right _ hden1.le
  exact norm_add_le _ _

/-- Paper input (§18.2–§19.2): truncated Perron formula plus the residue theorem give
`V^(3,1) = R₁ + o(N/L)`. -/
axiom Vmin_31_perron_axiom :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N:ℝ)/logN N)) atTop (nhds 0)

/-- Paper Theorem 19.7: `C^(3,3) = o(N)` (§19.5 nine-component analysis). -/
axiom C33_o_of_N :
    Filter.Tendsto (fun N : ℕ => (‖CminComp (majorArcs N) N 3 3‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)

/-- Paper Theorem 19.8: `C_𝔪 = o(N)` (§19.5 nine-component analysis). -/
axiom Cmin_o_of_N :
    Filter.Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)

/-- Theorem 19.6 (Type II attains the target upper bound): `V_m^{3,1} = o(N/L)`.

Combining the Perron representation `V^{3,1} = R₁ + o(N/L)` (paper input `hperron`) with
`R₁ = o(N/L)` (Theorem 19.3, proved above under the critical-strip input). -/
theorem Vmin_31_target (hZ : ∀ ρ ∈ zetaZeros, 0 < ρ.re ∧ ρ.re < 1)
    (hperron : Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N:ℝ)/logN N))
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hR1 := R1_target hZ
  have hNpos : ∀ᶠ N : ℕ in atTop, (0:ℝ) < (N:ℝ)/logN N := by
    filter_upwards [Filter.eventually_gt_atTop 2] with N hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : 0 < logN N := logN_pos N (by omega)
    positivity
  -- upper-bound function: (‖V−R₁‖ + ‖R₁‖)/(N/L) → 0
  have hsum : Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1 - R1 N‖ + ‖R1 N‖) / ((N:ℝ)/logN N)) atTop (nhds 0) := by
    have h := hperron.add hR1
    have h0 : (0:ℝ) + 0 = 0 := by ring
    rw [h0] at h
    convert h using 1
    ext N
    ring
  refine squeeze_zero_norm' (f := fun N : ℕ => ‖VminComp (majorArcs N) N 3 1‖ / ((N:ℝ)/logN N)) ?_ hsum
  filter_upwards [hNpos] with N hNpos
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri : ‖VminComp (majorArcs N) N 3 1‖
      ≤ ‖VminComp (majorArcs N) N 3 1 - R1 N‖ + ‖R1 N‖ := by
    calc ‖VminComp (majorArcs N) N 3 1‖
        = ‖(VminComp (majorArcs N) N 3 1 - R1 N) + R1 N‖ := by ring_nf
      _ ≤ ‖VminComp (majorArcs N) N 3 1 - R1 N‖ + ‖R1 N‖ := norm_add_le _ _
  exact div_le_div_of_nonneg_right htri (le_of_lt hNpos)

/-- Original Theorem 19.7: `C^(3,3) = o(N)` (bound for `C^(3,3)`, §19.5).
(From the documented interface axiom `C33_o_of_N`.) -/
theorem C33_bound :
    Filter.Tendsto (fun N : ℕ => (‖CminComp (majorArcs N) N 3 3‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
  C33_o_of_N

/-- Theorem 19.8 (C_m attains the target upper bound): C_m = o(N).
(From the documented interface axiom `Cmin_o_of_N`.) -/
theorem Cmin_target :
    Filter.Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
  Cmin_o_of_N


/-- **Theorem 19.3, unconditional form**: the critical-strip input is supplied by the documented
interface axiom `zeta_zeros_critical_strip`. -/
theorem R1_target_unconditional :
    Filter.Tendsto (fun N : ℕ => ‖R1 N‖ / ((N : ℝ) / logN N)) Filter.atTop (nhds 0) :=
  R1_target zeta_zeros_critical_strip

/-- **Theorem 19.6, unconditional form**: `V^(3,1) = o(N/L)`; the truncated-Perron input is supplied
by the documented interface axiom `Vmin_31_perron_axiom`. -/
theorem Vmin_31_target_unconditional :
    Filter.Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N)) Filter.atTop (nhds 0) :=
  Vmin_31_target zeta_zeros_critical_strip Vmin_31_perron_axiom

end
