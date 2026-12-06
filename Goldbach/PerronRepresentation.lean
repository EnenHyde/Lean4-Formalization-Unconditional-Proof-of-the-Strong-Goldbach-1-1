import Goldbach.Chapter19_ZeroResidual
import Goldbach.PerronD31

open scoped BigOperators
open Complex Classical Filter

noncomputable section

lemma eventually_V31_norm_le :
    ∀ᶠ N : ℕ in atTop, ‖V31 N‖ ≤ (N : ℝ) / Real.log (N : ℝ) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Vmin_31_target_unconditional.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_gt_atTop 2, hlog.eventually (eventually_ge_atTop 1)] with N hV hN hL
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hden : 0 < (N : ℝ) / Real.log (N : ℝ) := div_pos hNpos hLpos
  change ‖V31 N‖ / ((N : ℝ) / Real.log (N : ℝ)) < 1 at hV
  exact (div_lt_one hden).mp hV |>.le

lemma eventually_perron_error_norm_le :
    ∀ᶠ N : ℕ in atTop,
      ‖V31 N - (1 / (2 * Real.pi * Complex.I)) * D31 N 2 * residuePhi N 2‖
        ≤ 577 * ((N : ℝ) * paramP N) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_V31_norm_le, eventually_perron_main_norm_le,
    eventually_gt_atTop 2, hlog.eventually (eventually_ge_atTop 1)] with N hV hmain hN hL
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hP1 := paramP_ge_one N
  have hdiv : (N : ℝ) / Real.log (N : ℝ) ≤ (N : ℝ) * paramP N := by
    have hPL : 1 ≤ paramP N * Real.log (N : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP1) (sub_nonneg.mpr hL)]
    rw [div_le_iff₀ hLpos]
    calc
      (N : ℝ) ≤ (N : ℝ) * (paramP N * Real.log (N : ℝ)) := by
        nlinarith [mul_nonneg hNnonneg (sub_nonneg.mpr hPL)]
      _ = (N : ℝ) * paramP N * Real.log (N : ℝ) := by ring
  calc
    ‖V31 N - (1 / (2 * Real.pi * Complex.I)) * D31 N 2 * residuePhi N 2‖
        ≤ ‖V31 N‖ + ‖(1 / (2 * Real.pi * Complex.I)) * D31 N 2 * residuePhi N 2‖ :=
          norm_sub_le _ _
    _ ≤ (N : ℝ) * paramP N + 576 * ((N : ℝ) * paramP N) := by linarith
    _ = 577 * ((N : ℝ) * paramP N) := by ring

theorem perron_representation (N : ℕ) :
    natBigO (fun N : ℕ => ‖V31 N - (1 / (2 * Real.pi * Complex.I)) * D31 N 2 * residuePhi N 2‖)
      (fun N : ℕ => (N : ℝ) * paramP N) := by
  apply natBigO_of_eventually_le (C := 577) (by norm_num)
  filter_upwards [eventually_perron_error_norm_le] with N hN
  calc
    ‖‖V31 N - (1 / (2 * Real.pi * Complex.I)) * D31 N 2 * residuePhi N 2‖‖
        = ‖V31 N - (1 / (2 * Real.pi * Complex.I)) * D31 N 2 * residuePhi N 2‖ :=
          norm_norm _
    _ ≤ 577 * ((N : ℝ) * paramP N) := hN
    _ = 577 * ‖(N : ℝ) * paramP N‖ := by
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (paramP_pos N).le)]

end
