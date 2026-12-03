import Goldbach.Chapter5_WeightedSubstitution
import Goldbach.Chapter9_PNTSmoothApproximation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Module
import Mathlib.NumberTheory.ZetaValues

/-!
# Mertens theorems (I → II → III)
-/

open scoped BigOperators
open Filter

noncomputable section

/-- Abel identity: `∑_{p≤N} log p/p = θ(N)/N − ∑_{n<N} (1/(n+1)−1/n)θ(n)` (Mertens 1874). -/
lemma sum_log_div_p_abel (N : ℕ) :
    (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) / (p : ℝ))
      = chebyshevTheta N / (N : ℝ) - ∑ n ∈ Finset.range N, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n : ℕ) : ℝ)) * chebyshevTheta n := by
  have h := theta_abel_general N (fun n => 1 / ((n : ℕ) : ℝ))
  simpa [chebyshevTheta, Finset.sum_filter, div_eq_mul_inv] using h

/-- Uniform bound `|H_n − log n| ≤ C` for `n ≥ 2` (from `tendsto_harmonic_sub_log`). -/
lemma harmonic_sub_log_bounded : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → |(harmonic n : ℝ) - Real.log (n : ℝ)| ≤ C := by
  rcases Metric.tendsto_atTop.mp Real.tendsto_harmonic_sub_log 1 (by norm_num) with ⟨n₀, hn₀⟩
  let C : ℝ := |Real.eulerMascheroniConstant| + 1 + (2 * (n₀ : ℝ) + 2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n hn2
  by_cases hn0 : n₀ ≤ n
  · have h' : |(harmonic n : ℝ) - (Real.eulerMascheroniConstant + Real.log (n : ℝ))| < 1 := by
      simpa [Real.dist_eq] using hn₀ n hn0
    have habs : |(harmonic n : ℝ) - Real.log (n : ℝ)| ≤ |Real.eulerMascheroniConstant| + 1 := by
      calc
        |(harmonic n : ℝ) - Real.log (n : ℝ)|
            = |((harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant) + Real.eulerMascheroniConstant| := by ring_nf
        _ ≤ |(harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant| + |Real.eulerMascheroniConstant| := abs_add_le _ _
        _ = |(harmonic n : ℝ) - (Real.eulerMascheroniConstant + Real.log (n : ℝ))| + |Real.eulerMascheroniConstant| := by ring_nf
        _ ≤ 1 + |Real.eulerMascheroniConstant| := by nlinarith [h']
        _ = |Real.eulerMascheroniConstant| + 1 := by ring
    exact habs.trans (by dsimp [C]; linarith)
  · have hlt : n < n₀ := Nat.lt_of_not_ge hn0
    have hhar_nonneg : 0 ≤ (harmonic n : ℝ) := by
      have h : 0 ≤ harmonic n := by
        rw [harmonic]
        exact Finset.sum_nonneg (by intro i _; positivity)
      exact_mod_cast h
    have hhar : (harmonic n : ℝ) ≤ (n : ℝ) := by
      have h : harmonic n ≤ (n : ℚ) := by
        rw [harmonic]
        calc
          (∑ i ∈ Finset.range n, (↑(i + 1) : ℚ)⁻¹) ≤ ∑ i ∈ Finset.range n, (1 : ℚ) := by
            apply Finset.sum_le_sum
            intro i _
            exact inv_le_one_of_one_le₀ (by norm_num : (1:ℚ) ≤ (↑(i+1):ℚ))
          _ = (n : ℚ) := by simp
      exact_mod_cast h
    have hlog : |Real.log (n : ℝ)| ≤ (n : ℝ) := by
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
        have hn2r : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
        linarith)
      have hle : Real.log (n : ℝ) ≤ (n : ℝ) := by
        have hnpos : 0 < (n : ℝ) := by positivity
        have := Real.log_le_self hnpos.le
        nlinarith
      rwa [abs_of_nonneg hlog_nonneg]
    have hb : |(harmonic n : ℝ) - Real.log (n : ℝ)| ≤ (harmonic n : ℝ) + |Real.log (n : ℝ)| := by
      exact abs_sub_le_iff.mpr ⟨by nlinarith [neg_le_abs (Real.log (n:ℝ))], by nlinarith [le_abs_self (Real.log (n:ℝ)), hhar_nonneg]⟩
    calc
      |(harmonic n : ℝ) - Real.log (n : ℝ)| ≤ (harmonic n : ℝ) + |Real.log (n : ℝ)| := hb
      _ ≤ (n : ℝ) + (n : ℝ) := by nlinarith [hhar, hlog]
      _ ≤ 2 * (n₀ : ℝ) + 2 := by nlinarith [show (n : ℝ) < (n₀ : ℝ) by exact_mod_cast hlt]
      _ ≤ C := by dsimp [C]; linarith [abs_nonneg Real.eulerMascheroniConstant]

/-- `∑_{n} (log n)⁻⁴ / n < ∞` (Cauchy condensation → `∑ 1/k⁴`). -/
lemma summable_log_pow_neg_four_div_nat :
    Summable (fun n : ℕ => (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
  have hcond := summable_condensed_iff_of_nonneg
      (f := fun n : ℕ => (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((n + 2 : ℕ) : ℝ))
      (by intro n; exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))) _) (by positivity))
      (by intro m n hm hmn
          have hlog : Real.log ((m + 2 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (Nat.add_le_add_right hmn 2))
          have hm2 : 0 < Real.log ((m + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m + 2))
          have hn2 : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
          have hpow : (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) ≤ (Real.log ((m + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) := by
            rw [Real.rpow_neg hn2.le, Real.rpow_neg hm2.le]
            exact (inv_le_inv₀ (Real.rpow_pos_of_pos hn2 4) (Real.rpow_pos_of_pos hm2 4)).mpr
              (Real.rpow_le_rpow hm2.le hlog (by norm_num))
          have hinv : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ ((m + 2 : ℕ) : ℝ)⁻¹ :=
            (inv_le_inv₀ (by positivity : 0 < ((n + 2 : ℕ) : ℝ)) (by positivity : 0 < ((m + 2 : ℕ) : ℝ))).mpr
              (by exact_mod_cast (Nat.add_le_add_right hmn 2))
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul hpow hinv (by positivity) (by positivity))
  apply hcond.mp
  refine Summable.of_norm_bounded (g := fun k : ℕ => (16 : ℝ) * (Real.log 2 : ℝ) ^ (-4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) ?_ ?_
  · have hk : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) := by
      have hs := (Real.summable_nat_rpow.mpr (by norm_num : (-4 : ℝ) < -1))
      exact (summable_nat_add_iff 1).mpr hs
    exact hk.mul_left ((16 : ℝ) * (Real.log 2 : ℝ) ^ (-4 : ℝ))
  · intro k
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hk0 : k = 0
    · subst k
      norm_num
      have hlog3 : Real.log (3 : ℝ) ≤ Real.log (4 : ℝ) :=
        Real.log_le_log (by norm_num) (by norm_num)
      have hle : (Real.log (3 : ℝ)) ^ (-4 : ℝ) / (3 : ℝ) ≤ (16 : ℝ) * (Real.log 2 : ℝ) ^ (-4 : ℝ) := by
        have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num : (1:ℝ) < 2)
        have hlog3pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num : (1:ℝ) < 3)
        have hpow : (Real.log (3 : ℝ)) ^ (-4 : ℝ) ≤ (Real.log 2 : ℝ) ^ (-4 : ℝ) := by
          rw [Real.rpow_neg hlog3pos.le, Real.rpow_neg hlog2pos.le]
          exact (inv_le_inv₀ (Real.rpow_pos_of_pos hlog3pos 4) (Real.rpow_pos_of_pos hlog2pos 4)).mpr
            (Real.rpow_le_rpow hlog2pos.le (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 3)) (by norm_num))
        have hlog2pow : 0 < (Real.log 2 : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos hlog2pos (-4)
        linarith [hpow, hlog2pow]
      simpa using hle
    · have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
      have hlog : Real.log ((2 ^ k + 2 : ℕ) : ℝ) ≥ (k : ℝ) * Real.log 2 := by
        have h2k : (2 : ℕ) ^ k ≤ (2 ^ k + 2 : ℕ) := by omega
        have hle : (k : ℝ) * Real.log 2 = Real.log ((2 ^ k : ℕ) : ℝ) := by
          rw [show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k by norm_num]
          rw [Real.log_pow (2 : ℝ) k]
        rw [hle]
        exact Real.log_le_log (by positivity) (by exact_mod_cast h2k)
      have hklog : 0 ≤ (k : ℝ) * Real.log 2 :=
        mul_nonneg (by exact_mod_cast (Nat.zero_le k)) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ (2:ℝ)))
      have hpow : (Real.log ((2 ^ k + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) ≤ ((k : ℝ) * Real.log 2) ^ (-4 : ℝ) := by
        rw [Real.rpow_neg (Real.log_nonneg (by exact_mod_cast (by have h : 0 < 2 ^ k := Nat.pow_pos (by norm_num : 0 < 2); omega : 1 ≤ 2 ^ k + 2))), Real.rpow_neg hklog]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by have h : 0 < 2 ^ k := Nat.pow_pos (by norm_num : 0 < 2); omega : 1 < 2 ^ k + 2))) 4) (Real.rpow_pos_of_pos (by
          have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith [hklog, Real.log_pos (by norm_num : (1:ℝ)<2), hk1r] : 0 < (k:ℝ)*Real.log 2) 4)).mpr
          (Real.rpow_le_rpow hklog hlog (by norm_num))
      have hk2 : (k : ℝ) ^ (-4 : ℝ) ≤ (16 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) := by
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by norm_num; nlinarith [hk1r]
        have hpow4 : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ (2 * (k : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity : 0 ≤ ((k+1:ℕ):ℝ)) h1 4
        have hinv : (2 * (k : ℝ)) ^ (-4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) := by
          rw [Real.rpow_neg (by positivity : 0 ≤ 2*(k:ℝ)), Real.rpow_neg (by positivity : 0 ≤ ((k+1:ℕ):ℝ))]
          simpa [Real.rpow_natCast] using (inv_le_inv₀ (by positivity : 0 < (2*(k:ℝ))^4) (by positivity : 0 < ((k+1:ℕ):ℝ)^4)).mpr hpow4
        calc
          (k : ℝ) ^ (-4 : ℝ) = (16 : ℝ) * ((2 * (k : ℝ)) ^ (-4 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by exact_mod_cast (Nat.zero_le k))]
            ring
          _ ≤ (16 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 16)
      calc
        (2 : ℝ) ^ k * ((Real.log ((2 ^ k + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((2 ^ k + 2 : ℕ) : ℝ))
            = ((2 : ℝ) ^ k / ((2 ^ k + 2 : ℕ) : ℝ)) * (Real.log ((2 ^ k + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) := by ring
        _ ≤ (1 : ℝ) * ((k : ℝ) * Real.log 2) ^ (-4 : ℝ) := by
          apply mul_le_mul
          · rw [div_le_iff₀ (by positivity)]
            simpa [one_mul] using (by exact_mod_cast (Nat.le_add_right (2 ^ k) 2) : (2 ^ k : ℝ) ≤ ((2 ^ k + 2 : ℕ) : ℝ))
          · exact hpow
          · exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by have h : 0 < 2 ^ k := Nat.pow_pos (by norm_num : 0 < 2); omega : 1 ≤ 2 ^ k + 2))) _
          · positivity
        _ = (Real.log 2 : ℝ) ^ (-4 : ℝ) * ((k : ℝ) ^ (-4 : ℝ)) := by
          rw [one_mul]
          rw [Real.mul_rpow (by exact_mod_cast (Nat.zero_le k)) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ (2:ℝ)))]
          ring
        _ ≤ (Real.log 2 : ℝ) ^ (-4 : ℝ) * ((16 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hk2 (Real.rpow_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ (2:ℝ))) _)
        _ = (16 : ℝ) * (Real.log 2 : ℝ) ^ (-4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) := by ring

/-- Pointwise domination: `(log n)⁻⁴/(n+1) ≤ 32 (log(n+2))⁻⁴/(n+2)` for `n ≥ 2`. -/
lemma log_pow_neg4_div_le (n : ℕ) (hn : 2 ≤ n) :
    (Real.log (n : ℝ)) ^ (-4 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (32 : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((n + 2 : ℕ) : ℝ) := by
  have hnpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn2pos : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
  have hlog2 : Real.log ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hle : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      norm_num
      nlinarith [hn2r]
    have hlog2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
    calc
      Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Real.log (n : ℝ) := hlog2n
      _ ≤ 2 * Real.log (n : ℝ) := by
        have hlog2le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
        nlinarith [hlog2le]
  have hpow_le : (Real.log (n : ℝ)) ^ (-4 : ℝ) ≤ (16 : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) := by
    have h4 : (Real.log ((n + 2 : ℕ) : ℝ)) ^ 4 ≤ (16 : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
      have h1 : (Real.log ((n + 2 : ℕ) : ℝ)) ^ 4 ≤ (2 * Real.log (n : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n+2))) hlog2 4
      simpa [show (2 * Real.log (n : ℝ)) ^ 4 = 16 * (Real.log (n : ℝ)) ^ 4 by ring] using h1
    rw [Real.rpow_neg hnpos.le, Real.rpow_neg hn2pos.le]
    field_simp [show (Real.log (n:ℝ))^4 ≠ 0 by positivity, show (Real.log ((n+2:ℕ):ℝ))^4 ≠ 0 by positivity]
    simpa [mul_comm] using h4
  have hdiv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (2 : ℝ) * ((n + 2 : ℕ) : ℝ)⁻¹ := by
    field_simp [show ((n+1:ℕ):ℝ) ≠ 0 by exact_mod_cast (by omega : (n+1:ℕ) ≠ 0), show ((n+2:ℕ):ℝ) ≠ 0 by exact_mod_cast (by omega : (n+2:ℕ) ≠ 0)]
    have hn : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ 2 * (n + 1))
    linarith
  calc
    (Real.log (n : ℝ)) ^ (-4 : ℝ) / ((n + 1 : ℕ) : ℝ)
        = (Real.log (n : ℝ)) ^ (-4 : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (16 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ)) * (2 * ((n + 2 : ℕ) : ℝ)⁻¹) := mul_le_mul hpow_le hdiv (by positivity) (by positivity)
    _ = (32 : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((n + 2 : ℕ) : ℝ) := by ring

/-- Boundedness of the weighted θ-error sum `Σ (θ(n)−n)/(n(n+1))`. -/
lemma sum_theta_error_div_bound (C x₀ : ℝ) (hC : 0 < C)
    (hθ : ∀ x : ℝ, x₀ ≤ x → |chebyshevTheta x - x| ≤ C * x * (Real.log x) ^ (-4 : ℝ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| ≤ D := by
  let M : ℕ := max (Nat.ceil x₀) 2
  let T : ℝ := ∑' n : ℕ, (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((n + 2 : ℕ) : ℝ)
  let D : ℝ := 32 * C * T + ∑ n ∈ Finset.range (M + 1), |(chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| + 1
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro N hN2
  have htail : |∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
      ≤ 32 * C * T := by
    calc
      |∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
          ≤ ∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), |(chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), C * (Real.log (x : ℝ)) ^ (-4 : ℝ) / ((x + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        have hM : M ≤ x := (Finset.mem_filter.mp hx).2
        have hx0 : x₀ ≤ (x : ℝ) := by
          have hceil : x₀ ≤ (M : ℝ) := by
            exact (Nat.le_ceil x₀).trans (by exact_mod_cast (le_max_left (Nat.ceil x₀) 2))
          exact hceil.trans (by exact_mod_cast hM)
        have hb := hθ (x : ℝ) hx0
        calc
          |(chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
              = |chebyshevTheta x - (x : ℝ)| / ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) := by
                rw [abs_div, abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ (x:ℝ)) (by positivity : 0 ≤ ((x+1:ℕ):ℝ)))]
          _ ≤ (C * (x : ℝ) * (Real.log (x : ℝ)) ^ (-4 : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) := by
            exact div_le_div_of_nonneg_right hb (mul_nonneg (by positivity) (by positivity))
          _ = C * (Real.log (x : ℝ)) ^ (-4 : ℝ) / ((x + 1 : ℕ) : ℝ) := by
            field_simp [show (x:ℝ) ≠ 0 by exact_mod_cast (by omega : x ≠ 0), show ((x+1:ℕ):ℝ) ≠ 0 by exact_mod_cast (by omega : (x+1:ℕ) ≠ 0)]
      _ ≤ ∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), C * ((32 : ℝ) * (Real.log ((x + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((x + 2 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hM2 : 2 ≤ M := by dsimp [M]; exact le_max_right (Nat.ceil x₀) 2
        have hx2 : 2 ≤ x := le_trans hM2 (Finset.mem_filter.mp hx).2
        calc
          C * (Real.log (x : ℝ)) ^ (-4 : ℝ) / ((x + 1 : ℕ) : ℝ) = C * ((Real.log (x : ℝ)) ^ (-4 : ℝ) / ((x + 1 : ℕ) : ℝ)) := by ring
          _ ≤ C * ((32 : ℝ) * (Real.log ((x + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((x + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (log_pow_neg4_div_le x hx2) (by positivity : 0 ≤ C)
      _ = 32 * C * (∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), (Real.log ((x + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((x + 2 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        ring_nf
      _ ≤ 32 * C * T := by
        dsimp [T]
        exact mul_le_mul_of_nonneg_left (Summable.sum_le_tsum ((Finset.range N).filter (fun n => M ≤ n))
          (by intro x hx; positivity)
          summable_log_pow_neg_four_div_nat) (by positivity : 0 ≤ 32 * C)
  have hhead : |∑ x ∈ (Finset.range N).filter (fun n => ¬ M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
      ≤ ∑ n ∈ Finset.range (M + 1), |(chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| := by
    calc
      |∑ x ∈ (Finset.range N).filter (fun n => ¬ M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
          ≤ ∑ x ∈ (Finset.range N).filter (fun n => ¬ M ≤ n), |(chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range (M + 1), |(chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intro n _ _; exact abs_nonneg _)
        intro x hx
        have hlt : x < M := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
        exact Finset.mem_range.mpr (by omega)
  calc
    |∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))|
        = |(∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ)))
            + ∑ x ∈ (Finset.range N).filter (fun n => ¬ M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))| := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range N) (p := fun n => M ≤ n)]
    _ ≤ |∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
        + |∑ x ∈ (Finset.range N).filter (fun n => ¬ M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))| := abs_add_le _ _
    _ ≤ 32 * C * T + ∑ n ∈ Finset.range (M + 1), |(chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| := add_le_add htail hhead
    _ ≤ D := by dsimp [D]; linarith

/-- Mertens' first theorem (ℕ form): `∑_{p≤N} log p/p = log N + O(1)` (Mertens 1874). -/
lemma mertens_first_nat :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ)| ≤ C₀ := by
  rcases chebyshevTheta_error_isBigO with ⟨c, hc, hθ⟩
  rcases hθ with ⟨C, x₀, hCpos, hθ⟩
  let x₀' : ℝ := max x₀ 3
  have hθ' : ∀ x : ℝ, x₀' ≤ x → |chebyshevTheta x - x| ≤ C * x * (Real.log x) ^ (-4 : ℝ) := by
    intro x hx
    have hx0 : x₀ ≤ x := le_trans (le_max_left x₀ 3) hx
    have hx3 : 3 ≤ x := le_trans (le_max_right x₀ 3) hx
    have h := hθ x hx0
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith : (1:ℝ) < x)
    have hx_nonneg : 0 ≤ x * (Real.log x) ^ (-4 : ℝ) := by
      rw [Real.rpow_neg hlogpos.le]
      positivity
    simpa [abs_of_pos hxpos, abs_of_pos (Real.rpow_pos_of_pos hlogpos (-4)), Real.rpow_neg hlogpos.le, abs_mul, abs_of_pos hlogpos, mul_assoc] using h
  rcases harmonic_sub_log_bounded with ⟨C₁, hC₁pos, hh⟩
  rcases sum_theta_error_div_bound C x₀' hCpos hθ' with ⟨D, hDpos, hD⟩
  refine ⟨C * (Real.log (3 : ℝ)) ^ (-4 : ℝ) + C₁ + D + 1, by positivity, max (Nat.ceil x₀' + 1) 3, ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNx0 : x₀' ≤ (N : ℝ) := by
    have hceil : Nat.ceil x₀' ≤ N := by
      have : Nat.ceil x₀' + 1 ≤ N := le_of_max_le_left hN
      omega
    exact (Nat.le_ceil x₀').trans (by exact_mod_cast hceil)
  have habel := sum_log_div_p_abel N
  -- S = θ(N)/N − T, with −T = harmonic N + Σ(θ(n)−n)/(n(n+1))
  have hnegT : -(∑ n ∈ Finset.range N, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n : ℕ) : ℝ)) * chebyshevTheta n)
      = harmonic N - 1 + ∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    calc
      -(∑ n ∈ Finset.range N, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n : ℕ) : ℝ)) * chebyshevTheta n)
          = ∑ n ∈ Finset.range N, chebyshevTheta n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro n hn
            by_cases hn0 : n = 0
            · subst n
              simp [chebyshevTheta, Finset.sum_filter]
            · have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
              have hn1pos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (n+1:ℕ) ≠ 0)
              field_simp [hnpos, hn1pos]
              norm_num
      _ = harmonic N - 1 + ∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        rw [show (∑ n ∈ Finset.range N, chebyshevTheta n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) = (∑ n ∈ Finset.range N, (n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) + (∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro n hn
          by_cases hn0 : n = 0
          · subst n
            simp [chebyshevTheta, Finset.sum_filter]
          · have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
            have hn1pos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (n+1:ℕ) ≠ 0)
            field_simp [hnpos, hn1pos]
            ring_nf]
        rw [show (∑ n ∈ Finset.range N, (n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) = (harmonic N : ℝ) - 1 by
          have h1 : (∑ n ∈ Finset.range N, (n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) = ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) - (if n = 0 then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro n hn
            by_cases hn0 : n = 0
            · subst n
              norm_num
            · have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
              field_simp [hnpos]
              simp [hn0]
          rw [h1]
          rw [Finset.sum_sub_distrib]
          have h3 : (∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) = (harmonic N : ℝ) := by
            simp [harmonic, one_div]
          have h4 : (∑ n ∈ Finset.range N, (if n = 0 then (1:ℝ) else 0)) = 1 := by
            rw [Finset.sum_ite]
            simp
            rw [if_pos (by omega : 0 < N)]
            norm_num
          rw [h3, h4]]
  have hthetaN : |chebyshevTheta N / (N : ℝ) - 1| ≤ C * (Real.log (N : ℝ)) ^ (-4 : ℝ) := by
    have hb := hθ' (N : ℝ) hNx0
    have hNpos : 0 < (N : ℝ) := by positivity
    rw [div_eq_mul_inv, sub_eq_add_neg, show (chebyshevTheta N * (N : ℝ)⁻¹) + (-1) = (chebyshevTheta N - (N : ℝ)) / (N : ℝ) by field_simp [hNpos.ne']; ring]
    rw [abs_div, abs_of_nonneg hNpos.le]
    calc
      |chebyshevTheta N - (N : ℝ)| / (N : ℝ) ≤ (C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-4 : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hb (by positivity)
      _ = C * (Real.log (N : ℝ)) ^ (-4 : ℝ) := by field_simp [hNpos.ne']
  have hthetaNle : |chebyshevTheta N / (N : ℝ) - 1| ≤ C * (Real.log (3 : ℝ)) ^ (-4 : ℝ) := by
    have hlogN : (Real.log (N : ℝ)) ^ (-4 : ℝ) ≤ (Real.log (3 : ℝ)) ^ (-4 : ℝ) := by
      have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hlog3pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num : (1:ℝ) < 3)
      have hle : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
      rw [Real.rpow_neg hlogNpos.le, Real.rpow_neg hlog3pos.le]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hlogNpos 4) (Real.rpow_pos_of_pos hlog3pos 4)).mpr
        (Real.rpow_le_rpow hlog3pos.le hle (by norm_num))
    exact hthetaN.trans (mul_le_mul_of_nonneg_left hlogN (le_of_lt hCpos))
  calc
    |(∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ)|
        = |chebyshevTheta N / (N : ℝ) - 1 + (harmonic N - Real.log (N : ℝ)) + (∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))| := by
          rw [habel]
          rw [show chebyshevTheta N / (N : ℝ) - (∑ n ∈ Finset.range N, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n : ℕ) : ℝ)) * chebyshevTheta n) - Real.log (N : ℝ)
              = chebyshevTheta N / (N : ℝ) - 1 + (harmonic N - Real.log (N : ℝ)) + (∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) by
            rw [show chebyshevTheta N / (N : ℝ) - 1 = chebyshevTheta N / (N : ℝ) - 1 by rfl]
            nlinarith [hnegT]]
    _ ≤ |chebyshevTheta N / (N : ℝ) - 1| + |harmonic N - Real.log (N : ℝ)| + |∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| := by
          linarith [abs_add_le (chebyshevTheta N / (N : ℝ) - 1 + (harmonic N - Real.log (N : ℝ))) (∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))), abs_add_le (chebyshevTheta N / (N : ℝ) - 1) (harmonic N - Real.log (N : ℝ))]
    _ ≤ C * (Real.log (3 : ℝ)) ^ (-4 : ℝ) + C₁ + D := by
          exact add_le_add (add_le_add hthetaNle (hh N hN2)) (hD N hN2)
    _ ≤ C * (Real.log (3 : ℝ)) ^ (-4 : ℝ) + C₁ + D + 1 := by linarith

/-! ## Mertens II from I (discrete Abel) -/

/-- Partial sum `A(n) = ∑_{p≤n} (log p)/p`. -/
noncomputable def sumLogDivP (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

lemma sumLogDivP_eq_ite (n : ℕ) :
    sumLogDivP n =
      ∑ k ∈ Finset.range (n + 1), (if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0) := by
  simp [sumLogDivP, Finset.sum_filter]

/-- Abel transformation for `∑ (log p)/p · f(p)`. -/
lemma sumLogDivP_abel_general (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.range (N + 1),
        (if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0) * f n) =
      sumLogDivP N * f N -
        ∑ n ∈ Finset.range N, (f (n + 1) - f n) * sumLogDivP n := by
  rw [show
      (∑ n ∈ Finset.range (N + 1),
          (if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0) * f n) =
        ∑ n ∈ Finset.range (N + 1),
          f n * (if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0) by
    refine Finset.sum_congr rfl ?_; intro n _; exact mul_comm _ _]
  have h :=
    Finset.sum_range_by_parts f
      (fun i => if i.Prime then Real.log (i : ℝ) / (i : ℝ) else 0) (N + 1)
  simpa [smul_eq_mul, sumLogDivP_eq_ite, mul_comm, mul_left_comm, mul_assoc] using h

/-- Discrete Abel for prime reciprocals. -/
lemma sum_inv_p_abel (N : ℕ) (_hN : 2 ≤ N) :
    (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      sumLogDivP N * (1 / Real.log (N : ℝ)) -
        ∑ n ∈ Finset.range N,
          (1 / Real.log ((n + 1 : ℕ) : ℝ) - 1 / Real.log (n : ℝ)) * sumLogDivP n := by
  have habel := sumLogDivP_abel_general N (fun n => 1 / Real.log (n : ℝ))
  have hleft :
      (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        ∑ n ∈ Finset.range (N + 1),
          (if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0) *
            (1 / Real.log (n : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro n _
    by_cases hp : n.Prime
    · have hn2 : 2 ≤ n := Nat.Prime.two_le hp
      have hlog : 0 < Real.log (n : ℝ) :=
        Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn2))
      have hne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog
      have heq : (1 : ℝ) / n =
          (Real.log (n : ℝ) / n) * (1 / Real.log (n : ℝ)) := by
        field_simp [hne]
      simpa [hp] using heq
    · simp [hp]
  rw [hleft]
  simpa using habel

private def invLogDiff (k : ℕ) : ℝ :=
  1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)

private lemma invLogDiff_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ invLogDiff k := by
  dsimp [invLogDiff]
  have hk1 : (1 : ℝ) < (k : ℝ) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hk)
  have hk2 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (Nat.le_succ_of_le hk))
  have h0 := Real.log_pos hk1
  have h1 := Real.log_pos hk2
  have hle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
  have hinv : (1 : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) := by
    simpa [one_div] using (inv_le_inv₀ h1 h0).mpr hle
  exact sub_nonneg.mpr hinv

private lemma sum_Ico_succ_diff (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  revert b
  apply Nat.le_induction
  · simp
  · intro b hb ih
    rw [Finset.sum_Ico_succ_top hb, ih]
    ring

private lemma sum_invLogDiff_telescope {a b : ℕ} (_ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, invLogDiff k =
      1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ) := by
  have h := sum_Ico_succ_diff (fun k => 1 / Real.log (k : ℝ)) hab
  -- ∑ (1/log(k+1) - 1/log k) = 1/log b - 1/log a
  -- so ∑ invLogDiff = ∑ (1/log k - 1/log(k+1)) = 1/log a - 1/log b
  dsimp [invLogDiff]
  have hneg :
      ∑ k ∈ Finset.Ico a b,
          - (1 / Real.log ((k + 1 : ℕ) : ℝ) - 1 / Real.log (k : ℝ)) =
        - (1 / Real.log (b : ℝ) - 1 / Real.log (a : ℝ)) := by
    rw [Finset.sum_neg_distrib, h]
  convert hneg using 1
  · refine Finset.sum_congr rfl ?_; intro k _; ring
  · ring

private lemma sum_invLogDiff_le_inv_log2 {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, invLogDiff k ≤ 1 / Real.log (2 : ℝ) := by
  have hb2 : 2 ≤ b := le_trans ha hab
  have htele := sum_invLogDiff_telescope ha hab
  have hapos : 0 < Real.log (a : ℝ) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast ha))
  have hbpos : 0 < Real.log (b : ℝ) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hb2))
  have h2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hale : Real.log (2 : ℝ) ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast ha)
  have hinv : 1 / Real.log (a : ℝ) ≤ 1 / Real.log (2 : ℝ) := by
    simpa [one_div] using (inv_le_inv₀ hapos h2pos).mpr hale
  have hsub : 1 / Real.log (a : ℝ) - 1 / Real.log (b : ℝ) ≤ 1 / Real.log (a : ℝ) := by
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hbpos.le]
  linarith

private lemma log_ratio_le_loglog_diff {k : ℕ} (hk : 2 ≤ k) :
    (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
  set u := Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)
  have hk1 : (1 : ℝ) < (k : ℝ) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hk)
  have hk2 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (Nat.le_succ_of_le hk))
  have hlogk := Real.log_pos hk1
  have hlogk1 := Real.log_pos hk2
  have hu0 : 0 < u := div_pos hlogk hlogk1
  have hone : 1 - u ≤ -Real.log u := by
    have := Real.log_le_sub_one_of_pos hu0
    linarith
  have hL :
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) = 1 - u := by
    dsimp [u]; field_simp [hlogk1.ne']
  have hR :
      Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) = -Real.log u := by
    dsimp [u]
    have hdiv := Real.log_div hlogk.ne' hlogk1.ne'
    have : Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k + 1 : ℕ) : ℝ)) =
        Real.log u := by
      simpa [u] using hdiv.symm
    linarith
  rw [hL, hR]; exact hone

private lemma invLogDiff_mul_log {k : ℕ} (hk : 2 ≤ k) :
    invLogDiff k * Real.log (k : ℝ) =
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
  dsimp [invLogDiff]
  have hk1 : (1 : ℝ) < (k : ℝ) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hk)
  have hk2 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast (Nat.le_succ_of_le hk))
  have h0 := (Real.log_pos hk1).ne'
  have h1 := (Real.log_pos hk2).ne'
  field_simp [h0, h1]

private lemma sum_log_ratio_Ico_le {N₀ n : ℕ} (hN₀ : 2 ≤ N₀) (hn : N₀ ≤ n) :
    ∑ k ∈ Finset.Ico N₀ n,
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log (N₀ : ℝ)) := by
  calc
    _ ≤ ∑ k ∈ Finset.Ico N₀ n,
          (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) := by
        refine Finset.sum_le_sum ?_
        intro k hk
        exact log_ratio_le_loglog_diff (le_trans hN₀ (Finset.mem_Ico.mp hk).1)
    _ = Real.log (Real.log (n : ℝ)) - Real.log (Real.log (N₀ : ℝ)) :=
        sum_Ico_succ_diff (fun k => Real.log (Real.log (k : ℝ))) hn

/-- Rewrite Abel into positive-increment form. -/
lemma sum_inv_p_abel' (N : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      sumLogDivP N / Real.log (N : ℝ) +
        ∑ n ∈ Finset.range N, invLogDiff n * sumLogDivP n := by
  have h := sum_inv_p_abel N hN
  rw [h, sub_eq_add_neg]
  congr 1
  · exact mul_one_div (sumLogDivP N) (Real.log (N : ℝ))
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [invLogDiff]
    ring

/-- Mertens' second theorem (ℕ upper bound): `∑_{p≤n} 1/p ≤ C + log log n`. -/
lemma mertens_second_nat :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        C + Real.log (Real.log (n : ℝ)) := by
  rcases mertens_first_nat with ⟨C₀, hC₀pos, N₀₀, hC₀⟩
  let Nsplit : ℕ := max N₀₀ 3
  have hNsplit3 : 3 ≤ Nsplit := le_max_right _ _
  have hNsplit0 : N₀₀ ≤ Nsplit := le_max_left _ _
  let Head : ℝ := ∑ k ∈ Finset.range Nsplit, |invLogDiff k * sumLogDivP k|
  let Cbound : ℝ :=
    C₀ / Real.log (3 : ℝ) + 1 + Head + C₀ / Real.log (2 : ℝ) +
      |Real.log (Real.log (Nsplit : ℝ))| + 1
  refine ⟨Cbound + 1, by positivity, Nsplit, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := le_trans hNsplit3 hn
  have hn2 : 2 ≤ n := by omega
  have hlogn : 0 < Real.log (n : ℝ) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn2))
  have hAbel := sum_inv_p_abel' n hn2
  have hA_le : sumLogDivP n ≤ Real.log (n : ℝ) + C₀ := by
    have h := (abs_le.mp (hC₀ n (le_trans hNsplit0 hn))).2
    have h' : sumLogDivP n - Real.log (n : ℝ) ≤ C₀ := by
      simpa [sumLogDivP] using h
    linarith [h']
  have hhead : sumLogDivP n / Real.log (n : ℝ) ≤ C₀ / Real.log (3 : ℝ) + 1 := by
    have hden : Real.log (3 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn3)
    have h3pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    calc
      sumLogDivP n / Real.log (n : ℝ)
          ≤ (Real.log (n : ℝ) + C₀) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hA_le hlogn.le
      _ = 1 + C₀ / Real.log (n : ℝ) := by field_simp [hlogn.ne']
      _ ≤ 1 + C₀ / Real.log (3 : ℝ) :=
            add_le_add_right
              (div_le_div_of_nonneg_left (le_of_lt hC₀pos) h3pos hden) 1
      _ = C₀ / Real.log (3 : ℝ) + 1 := by ring
  have hsplit :
      ∑ k ∈ Finset.range n, invLogDiff k * sumLogDivP k =
        (∑ k ∈ Finset.range Nsplit, invLogDiff k * sumLogDivP k) +
          ∑ k ∈ Finset.Ico Nsplit n, invLogDiff k * sumLogDivP k := by
    have hdisj : Disjoint (Finset.range Nsplit) (Finset.Ico Nsplit n) := by
      refine Finset.disjoint_left.mpr ?_
      intro k hk1 hk2
      exact absurd (Finset.mem_Ico.mp hk2).1 (not_le.mpr (Finset.mem_range.mp hk1))
    have hunion :
        Finset.range Nsplit ∪ Finset.Ico Nsplit n = Finset.range n := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro (h | ⟨_, h2⟩) <;> omega
      · intro hk
        by_cases hks : k < Nsplit
        · exact Or.inl hks
        · exact Or.inr ⟨Nat.le_of_not_lt hks, hk⟩
    rw [← hunion, Finset.sum_union hdisj]
  have hhead_abs :
      ∑ k ∈ Finset.range Nsplit, invLogDiff k * sumLogDivP k ≤ Head := by
    dsimp [Head]
    exact Finset.sum_le_sum fun _ _ => le_abs_self _
  have htail :
      ∑ k ∈ Finset.Ico Nsplit n, invLogDiff k * sumLogDivP k ≤
        Real.log (Real.log (n : ℝ)) - Real.log (Real.log (Nsplit : ℝ)) +
          C₀ / Real.log (2 : ℝ) := by
    by_cases hlt : Nsplit < n
    · have hAk : ∀ k ∈ Finset.Ico Nsplit n,
          sumLogDivP k ≤ Real.log (k : ℝ) + C₀ := by
        intro k hk
        have hkN : N₀₀ ≤ k := le_trans hNsplit0 (Finset.mem_Ico.mp hk).1
        have habs : |sumLogDivP k - Real.log (k : ℝ)| ≤ C₀ := by
          simpa [sumLogDivP] using hC₀ k hkN
        linarith [(abs_le.mp habs).2]
      have hk2 : ∀ k ∈ Finset.Ico Nsplit n, 2 ≤ k := fun k hk =>
        le_trans (by omega : 2 ≤ Nsplit) (Finset.mem_Ico.mp hk).1
      calc
        ∑ k ∈ Finset.Ico Nsplit n, invLogDiff k * sumLogDivP k
            ≤ ∑ k ∈ Finset.Ico Nsplit n, invLogDiff k * (Real.log (k : ℝ) + C₀) := by
              refine Finset.sum_le_sum ?_
              intro k hk
              exact mul_le_mul_of_nonneg_left (hAk k hk) (invLogDiff_nonneg (hk2 k hk))
        _ = (∑ k ∈ Finset.Ico Nsplit n, invLogDiff k * Real.log (k : ℝ)) +
              C₀ * ∑ k ∈ Finset.Ico Nsplit n, invLogDiff k := by
            have hterm :
                ∀ k ∈ Finset.Ico Nsplit n,
                  invLogDiff k * (Real.log (k : ℝ) + C₀) =
                    invLogDiff k * Real.log (k : ℝ) + invLogDiff k * C₀ := by
              intro k _; ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
            congr 1
            simp_rw [mul_comm (invLogDiff _) C₀, ← Finset.mul_sum]
        _ ≤ (∑ k ∈ Finset.Ico Nsplit n,
                (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
                  Real.log ((k + 1 : ℕ) : ℝ)) +
              C₀ / Real.log (2 : ℝ) := by
            refine add_le_add ?_ ?_
            · refine Finset.sum_le_sum ?_
              intro k hk
              exact le_of_eq (invLogDiff_mul_log (hk2 k hk))
            · have hsum := sum_invLogDiff_le_inv_log2 (by omega : 2 ≤ Nsplit) (Nat.le_of_lt hlt)
              have := mul_le_mul_of_nonneg_left hsum hC₀pos.le
              simpa [div_eq_mul_inv, one_div] using this
        _ ≤ Real.log (Real.log (n : ℝ)) - Real.log (Real.log (Nsplit : ℝ)) +
              C₀ / Real.log (2 : ℝ) := by
            linarith [sum_log_ratio_Ico_le (by omega : 2 ≤ Nsplit) (Nat.le_of_lt hlt)]
    · have heq : Nsplit = n := le_antisymm hn (le_of_not_gt hlt)
      subst heq
      simp only [Finset.Ico_self, Finset.sum_empty, sub_self, zero_add]
      exact div_nonneg hC₀pos.le (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hlogNsplit : Real.log (Real.log (Nsplit : ℝ)) ≤ |Real.log (Real.log (Nsplit : ℝ))| :=
    le_abs_self _
  calc
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        = sumLogDivP n / Real.log (n : ℝ) +
            ∑ k ∈ Finset.range n, invLogDiff k * sumLogDivP k := hAbel
    _ = sumLogDivP n / Real.log (n : ℝ) +
          ((∑ k ∈ Finset.range Nsplit, invLogDiff k * sumLogDivP k) +
            ∑ k ∈ Finset.Ico Nsplit n, invLogDiff k * sumLogDivP k) := by
        rw [hsplit]
    _ ≤ (C₀ / Real.log (3 : ℝ) + 1) + Head +
          (Real.log (Real.log (n : ℝ)) - Real.log (Real.log (Nsplit : ℝ)) +
            C₀ / Real.log (2 : ℝ)) := by
        nlinarith [hhead, hhead_abs, htail]
    _ ≤ Cbound + Real.log (Real.log (n : ℝ)) := by
        dsimp [Cbound]
        linarith [neg_le_abs (Real.log (Real.log (Nsplit : ℝ)))]
    _ ≤ (Cbound + 1) + Real.log (Real.log (n : ℝ)) := by linarith

/-! ## Mertens III from II -/

private lemma neg_log_one_sub_le' {p : ℕ} (hp : p.Prime) :
    -Real.log (1 - 1 / (p : ℝ)) ≤ (1 : ℝ) / p + 2 / (p : ℝ) ^ 2 := by
  set x : ℝ := (1 : ℝ) / (p : ℝ)
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 / 2 := by
    dsimp [x]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    rw [div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hxlt : x < 1 := lt_of_le_of_lt hx1 (by norm_num)
  have hsubpos : 0 < 1 - x := sub_pos.mpr hxlt
  have hinvpos : 0 < (1 - x)⁻¹ := inv_pos.mpr hsubpos
  have hlog : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos hinvpos
  have hmain : -Real.log (1 - x) ≤ x / (1 - x) := by
    have h1 : Real.log ((1 - x)⁻¹) = -Real.log (1 - x) := by rw [Real.log_inv]
    have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp [ne_of_gt hsubpos]
      ring
    rwa [h1, h2] at hlog
  have hdiv : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    have hne : 1 - x ≠ 0 := ne_of_gt hsubpos
    have hdecomp : x / (1 - x) = x + x ^ 2 / (1 - x) := by
      field_simp [hne]; ring
    rw [hdecomp]
    have : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ hsubpos]
      nlinarith [sq_nonneg x, hx1]
    linarith
  calc
    -Real.log (1 - 1 / (p : ℝ)) = -Real.log (1 - x) := by simp [x]
    _ ≤ x / (1 - x) := hmain
    _ ≤ x + 2 * x ^ 2 := hdiv
    _ = (1 : ℝ) / p + 2 / (p : ℝ) ^ 2 := by
        dsimp [x]; ring



lemma sum_prime_sq_inv_le (n : ℕ) :
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  have hs := hasSum_zeta_two.summable
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpr, hpP⟩
      exact Finset.mem_Icc.mpr ⟨hpP.one_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)⟩
    _ ≤ ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2 :=
        hs.sum_le_tsum _ (fun _ _ => by positivity)
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

/-- Mertens' third theorem: `∏_{p≤n}(1−1/p)⁻¹ ≤ C log n` for `n ≥ 2`. -/
theorem mertens_third_theorem :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹) ≤
        C * Real.log (n : ℝ) := by
  rcases mertens_second_nat with ⟨C₂, hC₂pos, N₂, h₂⟩
  let N₁ : ℕ := max N₂ 3
  have hN₁3 : 3 ≤ N₁ := le_max_right _ _
  have hN₂le : N₂ ≤ N₁ := le_max_left _ _
  have hIcc : (Finset.Icc 2 N₁).Nonempty := ⟨2, by simp; omega⟩
  let f : ℕ → ℝ := fun m =>
    (∏ p ∈ (Finset.range (m + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹) / Real.log (m : ℝ)
  let Cfin : ℝ := Finset.sup' (Finset.Icc 2 N₁) hIcc f
  let Cbig : ℝ := Real.exp (C₂ + 2 * (Real.pi ^ 2 / 6)) + 1
  refine ⟨max Cbig (Cfin + 1), lt_max_iff.2 (Or.inl (by dsimp [Cbig]; positivity)), ?_⟩
  intro n hn2
  have hnlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn2))
  set S := (Finset.range (n + 1)).filter Nat.Prime
  have hprodpos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := by
    refine Finset.prod_pos ?_
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hpos : 0 < 1 - 1 / (p : ℝ) := by
      have : (1 : ℝ) / p < 1 := by
        rw [div_lt_one (by exact_mod_cast hp'.pos)]
        exact_mod_cast hp'.one_lt
      exact sub_pos.mpr this
    exact inv_pos.mpr hpos
  by_cases hnN : N₁ ≤ n
  · have h₂n := h₂ n (le_trans hN₂le hnN)
    have hsum :
        ∑ p ∈ S, -Real.log (1 - 1 / (p : ℝ)) ≤
          ∑ p ∈ S, (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) :=
      Finset.sum_le_sum fun p hp => neg_log_one_sub_le' (Finset.mem_filter.mp hp).2
    have hsum' :
        ∑ p ∈ S, -Real.log (1 - 1 / (p : ℝ)) ≤
          (∑ p ∈ S, (1 : ℝ) / p) + 2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ p ∈ S, (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) := hsum
        _ = (∑ p ∈ S, (1 : ℝ) / p) + 2 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 := by
            have hterm : ∀ p ∈ S, (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) =
                (1 : ℝ) / p + (2 : ℝ) * (1 / (p : ℝ) ^ 2) := by
              intro p _; ring
            rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlog_eq :
        ∑ p ∈ S, -Real.log (1 - 1 / (p : ℝ)) =
          Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) := by
      have hne : ∀ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≠ 0 := fun p hp => ne_of_gt (by
        have hp' := (Finset.mem_filter.mp hp).2
        have hpos : 0 < 1 - 1 / (p : ℝ) := by
          have : (1 : ℝ) / p < 1 := by
            rw [div_lt_one (by exact_mod_cast hp'.pos)]; exact_mod_cast hp'.one_lt
          exact sub_pos.mpr this
        exact inv_pos.mpr hpos)
      rw [Real.log_prod hne]
      refine Finset.sum_congr rfl ?_
      intro p _; rw [Real.log_inv]
    have hlogbound :
        Real.log (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) ≤
          C₂ + Real.log (Real.log (n : ℝ)) + 2 * (Real.pi ^ 2 / 6) := by
      rw [← hlog_eq]
      have h1 := hsum'
      have h2 : ∑ p ∈ S, (1 : ℝ) / p ≤ C₂ + Real.log (Real.log (n : ℝ)) := by
        simpa [S] using h₂n
      have h3 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 := by
        simpa [S] using sum_prime_sq_inv_le n
      linarith
    have hexp :
        (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) ≤
          Real.exp (C₂ + Real.log (Real.log (n : ℝ)) + 2 * (Real.pi ^ 2 / 6)) :=
      (Real.log_le_iff_le_exp hprodpos).mp hlogbound
    have hexp' :
        Real.exp (C₂ + Real.log (Real.log (n : ℝ)) + 2 * (Real.pi ^ 2 / 6)) =
          Real.exp (C₂ + 2 * (Real.pi ^ 2 / 6)) * Real.log (n : ℝ) := by
      have hll : 0 < Real.log (n : ℝ) := hnlog
      calc
        Real.exp (C₂ + Real.log (Real.log (n : ℝ)) + 2 * (Real.pi ^ 2 / 6))
            = Real.exp (C₂ + 2 * (Real.pi ^ 2 / 6) + Real.log (Real.log (n : ℝ))) := by ac_rfl
        _ = Real.exp (C₂ + 2 * (Real.pi ^ 2 / 6)) * Real.exp (Real.log (Real.log (n : ℝ))) :=
            Real.exp_add _ _
        _ = Real.exp (C₂ + 2 * (Real.pi ^ 2 / 6)) * Real.log (n : ℝ) := by
            rw [Real.exp_log hll]
    have hle1 :
        (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) ≤
          Real.exp (C₂ + 2 * (Real.pi ^ 2 / 6)) * Real.log (n : ℝ) := by
      rw [← hexp']; exact hexp
    have hCbig : Real.exp (C₂ + 2 * (Real.pi ^ 2 / 6)) ≤ max Cbig (Cfin + 1) := by
      have : Real.exp (C₂ + 2 * (Real.pi ^ 2 / 6)) ≤ Cbig := by
        dsimp [Cbig]; linarith
      exact this.trans (le_max_left _ _)
    calc
      (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹)
          = ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := rfl
      _ ≤ Real.exp (C₂ + 2 * (Real.pi ^ 2 / 6)) * Real.log (n : ℝ) := hle1
      _ ≤ max Cbig (Cfin + 1) * Real.log (n : ℝ) := by
          exact mul_le_mul_of_nonneg_right hCbig hnlog.le
  · have hnle : n ≤ N₁ := le_of_not_ge hnN
    have hnmem : n ∈ Finset.Icc 2 N₁ := Finset.mem_Icc.mpr ⟨hn2, hnle⟩
    have hsup : f n ≤ Cfin := Finset.le_sup' (f := f) hnmem
    have hdiv : (∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹) ≤ Cfin * Real.log (n : ℝ) := by
      dsimp [f] at hsup
      have : (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹) /
          Real.log (n : ℝ) ≤ Cfin := by simpa [S] using hsup
      exact (div_le_iff₀ hnlog).mp this
    have hCfin : Cfin ≤ max Cbig (Cfin + 1) := by
      have : Cfin ≤ Cfin + 1 := by linarith
      exact this.trans (le_max_right _ _)
    calc
      (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹)
          = ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ := rfl
      _ ≤ Cfin * Real.log (n : ℝ) := hdiv
      _ ≤ max Cbig (Cfin + 1) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hCfin hnlog.le

end