import Goldbach.Chapter9c_CharBound

/-!
# Chapter 9d: Non-principal character bound for `T_χ(β)` (completion of the original (3.6b)(3.6c))
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.CharBound

/-- `Real.exp 2 < 100` (`e < 3`). -/
lemma exp_two_lt_hundred : Real.exp 2 < 100 := by
  have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2:ℝ) = 1 + 1 from by norm_num, Real.exp_add]
  rw [h]
  have h1 := Real.exp_one_lt_three
  have h2 := Real.exp_pos 1
  nlinarith

/-- Two-range decay estimate (**derivative-free** version, replacing the original's monotonicity argument):
for `3 ≤ n ≤ N`, `n·e^{−c·g(n)} ≤ N·e^{−c·g_-(N)} + √N`, where
`g(n) = (log n)^{1/3}/(log log n)^{1/3}`,`g_-(N) = ((log N)/2)^{1/3}/(log log N)^{1/3}`. -/
lemma two_range_decay (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ, 3 ≤ n → n ≤ N →
      (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)))
        ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
          + Real.sqrt (N : ℝ) + 1 := by
  refine ⟨100, ?_⟩
  intro N hN n hn3 hn
  have hN100 : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL2 : 2 < Real.log (N : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < (N:ℝ))]
    exact lt_of_lt_of_le exp_two_lt_hundred hN100
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hlogL : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith : (1:ℝ) < Real.log (N : ℝ))
  have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn1 : (1 : ℝ) < Real.log (n : ℝ) := by
    have h1 : Real.log 3 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn3R
    have h2 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)]
      calc Real.exp 1 < 3 := Real.exp_one_lt_three
      _ = (3:ℝ) := rfl
    linarith
  have hloglogn : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn1
  by_cases hlow : (n : ℝ) ≤ Real.sqrt (N : ℝ)
  · -- n ≤ √N:e^{−cg} ≤ 1
    have hg : 0 ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3) := by
      apply div_nonneg
      · exact Real.rpow_nonneg (le_of_lt (by linarith : (0:ℝ) < Real.log (n:ℝ))) _
      · exact Real.rpow_nonneg (le_of_lt hloglogn) _
    have hexp : Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    calc (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
          / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)))
        ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg n)
      _ = (n : ℝ) := mul_one _
      _ ≤ Real.sqrt (N : ℝ) := hlow
      _ ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) + Real.sqrt (N : ℝ) + 1 := by
          have h1 : 0 ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by positivity
          linarith
  · -- √N < n:g(n) ≥ g_-(N)
    push_neg at hlow
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
    have hsqrtpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hlogn_ge : Real.log (N : ℝ) / 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hsqrtpos hlow.le
      rwa [Real.log_sqrt (le_of_lt (by linarith : (0:ℝ) < (N:ℝ)))] at h1
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hnN
    -- monotonicity of numerator and denominator
    have hnum_ge : ((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3) ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by linarith) hlogn_ge (by norm_num)
    have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_le_log (by linarith) hlogn_le
    have hden_le : (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)
        ≤ (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (le_of_lt hloglogn) hloglog_le (by norm_num)
    have hden_pos : 0 < (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos hloglogn _
    have hdenN_pos : 0 < (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3) :=
      Real.rpow_pos_of_pos hlogL _
    have hnum_nn : 0 ≤ ((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3) :=
      Real.rpow_nonneg (by linarith) _
    have hnum_n_nn : 0 ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_nonneg (by linarith) _
    -- g_-(N) ≤ g(n): first enlarge the numerator (same denominator), then shrink the denominator (same numerator)
    have hg_ge : ((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
          / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)
        ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
          / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3) := by
      have step1 : ((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)
          ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3) :=
        div_le_div_of_nonneg_right hnum_ge hdenN_pos.le
      have step2 : (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)
          ≤ (Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3) :=
        div_le_div_of_nonneg_left hnum_n_nn hden_pos hden_le
      exact le_trans step1 step2
    have hexp_le : Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
          / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)))
        ≤ Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hg_ge (le_of_lt hc)
      linarith
    calc (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
          / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)))
        ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) :=
          mul_le_mul hnN hexp_le (Real.exp_pos _).le (Nat.cast_nonneg N)
      _ ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) + Real.sqrt (N : ℝ) + 1 := by
          have h1 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
          linarith

end Goldbach.CharBound
