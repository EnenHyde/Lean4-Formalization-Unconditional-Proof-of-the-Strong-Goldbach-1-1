import Goldbach.Definitions
import Goldbach.Chapter17_Ramanujan
import Goldbach.Chapter18_PoleCancellation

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

/-- Perron representation of original Theorem 19.5 / (19.6) (Lean bridge):
`V^(3,1) = R₁ + o(N/L)`, i.e. `‖V^(3,1) − R₁‖ / (N/L) → 0`.
(Links Ch14's integral `VminComp` with Ch18's `tildeD31`/`residuePhi`.) -/
theorem Vmin_31_perron_representation :
    Tendsto (fun N : ℕ => ‖VminComp (majorArcs N) N 3 1 - R1 N‖ / ((N:ℝ)/logN N)) atTop (nhds 0) := by
  sorry

/-- Original Theorem 19.3: `R₁ = o(N/L)` (Vinogradov–Korobov zero-free region + bounded zero sum). -/
theorem R1_target :
    Tendsto (fun N : ℕ => ‖R1 N‖ / ((N:ℝ)/logN N)) atTop (nhds 0) := by
  sorry

/-- Theorem 19.6 (Type II attains the target upper bound): V_m^{(3,1)} = o(N/L).

Combining `V^(3,1) = R₁ + o(N/L)` (Perron representation) with `R₁ = o(N/L)` (Thm 19.3). -/
theorem Vmin_31_target :
    Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N 3 1‖ : ℝ) / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hperron := Vmin_31_perron_representation
  have hR1 := R1_target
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

/-- Original Theorem 19.7: `C^(3,3) = o(N)` (bound for `C^(3,3)`, §19.5). -/
theorem C33_bound :
    Filter.Tendsto (fun N : ℕ => (‖CminComp (majorArcs N) N 3 3‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  sorry

/-- Theorem 19.8 (C_m attains the target upper bound): C_m = o(N). -/
theorem Cmin_target :
    Filter.Tendsto (fun N : ℕ => (‖Cmin (majorArcs N) N‖ : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  sorry

end
