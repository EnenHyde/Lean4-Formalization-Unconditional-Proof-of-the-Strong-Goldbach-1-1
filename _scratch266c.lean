import Goldbach.Chapter19c_V31Difference
import Goldbach.AxerM1U

open Complex MeasureTheory Filter Set
open scoped Real Topology BigOperators
open Goldbach

noncomputable section

namespace Goldbach

/-- The constant zero-coefficient mass `C_z = Σ_ρ ‖m_ρ/ρ‖`. -/
noncomputable def zeroCoeffMass : ℝ :=
  ∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / ρ‖

lemma zeroCoeffMass_nonneg : (0:ℝ) ≤ zeroCoeffMass :=
  Finset.sum_nonneg (fun ρ _ => norm_nonneg _)

/-- Eventually `‖Φ(ρ)‖ ≤ 100·P·L²` for every zero `ρ` in the fixed zero set. -/
lemma eventually_residuePhi_zero_norm_le :
    ∀ᶠ N : ℕ in atTop, ∀ ρ ∈ zetaZeros,
      ‖residuePhi N ρ‖ ≤ 100 * paramP N * (logN N) ^ 2 := by
  filter_upwards [paramP_sq_le_eventually, Filter.eventually_gt_atTop 4] with N hP2 hN4
  intro ρ hρ
  have hN2 : 2 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hL1 : (1:ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
    have hle := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hstrip := zeta_zeros_critical_strip ρ hρ
  have hre : ρ.re < 1 := hstrip.2
  have hnorm := residuePhi_norm_le_of_lt_one N ρ hre hN2
  have hpow : 2 ^ (ρ.re - 1) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    linarith
  have hsum := sum_abs_kappa_Icc_le N hP2
  have hsq : (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2 ≤ 25 * (logN N) ^ 2 := by
    have hlogN1nn : (0:ℝ) ≤ Real.log ((N+1:ℕ):ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N+1))
    have h1' : (1 + Real.log ((N+1:ℕ):ℝ)) ≤ 5 * logN N := by
      have hle : Real.log ((N+1:ℕ):ℝ) ≤ logN N * 4 := by
        have h := log_two_mul_le_mem N hN2
        have hle2 : Real.log ((N+1:ℕ):ℝ) ≤ Real.log (2 * (N:ℝ)) := by
          apply Real.log_le_log (by positivity)
          have : ((N+1:ℕ):ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast (by omega : N+1 ≤ 2*N)
          linarith
        linarith
      linarith
    have h2' : (0:ℝ) ≤ 1 + Real.log ((N+1:ℕ):ℝ) := by linarith
    nlinarith [h1', h2', hL1]
  have hsum' : (∑ k ∈ Finset.Icc (2 - (N:ℤ)) (N:ℤ), |kappa N k|) ≤ 100 * paramP N * (logN N) ^ 2 := by
    set x : ℝ := paramP N * (2 / Real.pi) * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2 with hx
    have hsum_le : (∑ k ∈ Finset.Icc (2 - (N:ℤ)) (N:ℤ), |kappa N k|) ≤ 1 + x := by
      refine hsum.trans (le_of_eq ?_)
      rw [hx]
    have hx_le : x ≤ 25 * (paramP N * (logN N) ^ 2) := by
      rw [hx]
      have h2pi : (2 / Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Real.pi_gt_three]
      have hP_coef : paramP N * (2 / Real.pi) ≤ paramP N :=
        mul_le_of_le_one_right hPpos.le h2pi
      have hstep : paramP N * (2 / Real.pi) * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2
          ≤ paramP N * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hP_coef (by positivity)
      refine hstep.trans ?_
      calc paramP N * (1 + Real.log ((N+1:ℕ):ℝ)) ^ 2
          ≤ paramP N * (25 * (logN N) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hPpos.le
        _ = 25 * (paramP N * (logN N) ^ 2) := by ring
    have hone : (1:ℝ) ≤ paramP N * (logN N) ^ 2 := by
      have hsq1 : (1:ℝ) ≤ (logN N) ^ 2 := by nlinarith [hL1]
      nlinarith [paramP_ge_one N, hsq1, hPpos]
    have hq0 : (0:ℝ) ≤ paramP N * (logN N) ^ 2 := by positivity
    linarith [hsum_le, hx_le, hone, hq0]
  calc ‖residuePhi N ρ‖ ≤ 2 ^ (ρ.re - 1) * ∑ k ∈ Finset.Icc (2 - (N:ℤ)) (N:ℤ), |kappa N k| := hnorm
    _ ≤ 1 * (100 * paramP N * (logN N) ^ 2) := by
        apply mul_le_mul hpow hsum' (by positivity) (by positivity)
    _ = 100 * paramP N * (logN N) ^ 2 := by ring

/-- Helper: `log(2N) ≤ 4 log N` (restated for import-order convenience). -/
lemma log_two_mul_le_mem (N : ℕ) (hN : 2 ≤ N) : Real.log (2 * (N:ℝ)) ≤ 4 * logN N := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1 : (1:ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hsplit : Real.log (2 * (N:ℝ)) = Real.log 2 + logN N := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hNpos)]
    rfl
  have h2 : Real.log 2 ≤ logN N := by
    unfold logN
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
  linarith

/-- Eventually `‖Σ_ρ (m_ρ/(Lρ))·Φ(ρ)‖ ≤ 1000·C_z·P·L`. -/
lemma eventually_zeroPhi_sum_le :
    ∀ᶠ N : ℕ in atTop,
      ‖∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N ρ‖
        ≤ 1000 * zeroCoeffMass * paramP N * logN N := by
  filter_upwards [eventually_residuePhi_zero_norm_le, Filter.eventually_gt_atTop 4]
    with N hΦ hN4
  have hN2 : 2 ≤ N := by omega
  have hLpos : 0 < logN N := by
    unfold logN
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL1 : (1:ℝ) ≤ logN N := by
    unfold logN
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    have hle := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ρ ∈ zetaZeros,
      ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N ρ‖
        ≤ ‖(zetaZeroMult ρ : ℂ) / ρ‖ * (1 / logN N) * (100 * paramP N * (logN N) ^ 2) := by
    intro ρ hρ
    have hstrip := zeta_zeros_critical_strip ρ hρ
    have hρne : ρ ≠ 0 := by
      intro h0
      have := hstrip.1
      rw [h0] at this
      simp at this
    have hLne : (logN N : ℂ) ≠ 0 := by
      simpa using ne_of_gt hLpos
    have hρne' : (ρ : ℂ) ≠ 0 := hρne
    rw [norm_mul]
    have hcalc : ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖
        = ‖(zetaZeroMult ρ : ℂ) / ρ‖ * (1 / logN N) := by
      rw [show ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))
          = ((zetaZeroMult ρ : ℂ) / ρ) * ((logN N : ℂ))⁻¹ from by field_simp]
      rw [norm_mul]
      have hLnorm : ‖((logN N : ℂ))⁻¹‖ = 1 / logN N := by
        rw [norm_inv]
        have : ‖(logN N : ℂ)‖ = logN N := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
        rw [this]
      rw [hLnorm]
    rw [hcalc]
    refine mul_le_mul_of_nonneg_left (hΦ ρ hρ) ?_
    positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsum_eq : (∑ ρ ∈ zetaZeros,
        ‖(zetaZeroMult ρ : ℂ) / ρ‖ * (1 / logN N) * (100 * paramP N * (logN N) ^ 2))
      = (1 / logN N) * (100 * paramP N * (logN N) ^ 2) * zeroCoeffMass := by
    unfold zeroCoeffMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ hρ
    ring
  rw [hsum_eq]
  have hkey : (1 / logN N) * (100 * paramP N * (logN N) ^ 2)
      = 100 * paramP N * logN N := by
    field_simp
  rw [hkey]
  have hC : (0:ℝ) ≤ zeroCoeffMass := zeroCoeffMass_nonneg
  have hPL : (0:ℝ) ≤ paramP N * logN N := by positivity
  nlinarith [hC, hPL]

end Goldbach
