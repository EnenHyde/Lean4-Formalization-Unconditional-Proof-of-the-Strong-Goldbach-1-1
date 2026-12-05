import Goldbach.AxerM1U
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.Bounds

set_option maxHeartbeats 10000000

open scoped BigOperators
noncomputable section

open Finset

/-- `Σ_{n≤U} Σ_{d|n} μ(d) log d = -ψ(U)`. -/
lemma moebius_log_divisor_sum_eq_neg_psi (U : ℕ) :
    (∑ n ∈ Finset.range (U + 1), ∑ d ∈ n.divisors, moebius d * Real.log (d : ℝ)) =
      -chebyshevPsi (U : ℝ) := by
  have hsum (n : ℕ) : (∑ d ∈ n.divisors, moebius d * Real.log (d : ℝ)) = -vonMangoldt n := by
    have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := n)
    simpa [moebius, ← vonMangoldt_eq_arithmetic n] using h
  simp_rw [hsum]
  rw [Finset.sum_neg_distrib]
  simpa [chebyshevPsi, Nat.floor_natCast U]

/-- `Σ_{d≤U} μ(d) log d · ⌊U/d⌋ = -ψ(U)` (swap the divisor sum). -/
lemma moebius_log_floor_sum_eq_neg_psi (U : ℕ) :
    (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * (Nat.floor ((U : ℝ) / (d : ℝ)) : ℝ)) =
      -chebyshevPsi (U : ℝ) := by
  rw [← moebius_log_divisor_sum_eq_neg_psi U]
  rw [sum_divisors_swap U (fun d m => moebius d * Real.log (d : ℝ))]
  rw [show (Finset.range (U + 1)).filter (fun d => 0 < d) = Finset.Icc 1 U by
    ext d; simp [Nat.lt_succ_iff, Nat.pos_iff_ne_zero, Nat.succ_le_iff, and_comm]]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hcard : (Finset.range (U / d + 1)).filter (fun m => 0 < m) = Finset.Icc 1 (U / d) := by
    ext m; simp [Nat.lt_succ_iff, Nat.pos_iff_ne_zero, Nat.succ_le_iff, and_comm]
  rw [hcard]
  have hsum : (∑ m ∈ Finset.Icc 1 (U / d), moebius d * Real.log (d : ℝ)) =
      (U / d : ℕ) * (moebius d * Real.log (d : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    simp [mul_comm, mul_left_comm, mul_assoc]
  rw [hsum]
  have hfl : (Nat.floor ((U : ℝ) / (d : ℝ)) : ℝ) = (U / d : ℕ) := by
    simpa using (Nat.floor_div_eq_div U d)
  rw [hfl]
  ring

/-- `Σ_{d≤U} μ(d) log d / d = (-ψ(U) + Σ μ(d) log d · {U/d}) / U`. -/
lemma moebius_log_div_sum_eq (U : ℕ) (hU : 0 < U) :
    (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) / (d : ℝ)) =
      (-chebyshevPsi (U : ℝ) + (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) *
        ((U : ℝ) / (d : ℝ) - (Nat.floor ((U : ℝ) / (d : ℝ)) : ℝ)))) / (U : ℝ) := by
  have h := moebius_log_floor_sum_eq_neg_psi U
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hUre : (U : ℝ) ≠ 0 := ne_of_gt hUpos
  have hsplit : (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * (Nat.floor ((U : ℝ) / (d : ℝ)) : ℝ)) =
      (U : ℝ) * (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) / (d : ℝ)) -
        (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * ((U : ℝ) / (d : ℝ) - (Nat.floor ((U : ℝ) / (d : ℝ)) : ℝ))) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hd).1)
    field_simp [ne_of_gt hdpos]
    ring
  rw [hsplit] at h
  rw [eq_comm] at h
  have hmain : (U : ℝ) * (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) / (d : ℝ)) =
      -chebyshevPsi (U : ℝ) +
        (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * ((U : ℝ) / (d : ℝ) - (Nat.floor ((U : ℝ) / (d : ℝ)) : ℝ))) := by
    exact (eq_sub_iff_add_eq.mp h).symm
  have hresult : (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) / (d : ℝ)) =
      (-chebyshevPsi (U : ℝ) + (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * ((U : ℝ) / (d : ℝ) - (Nat.floor ((U : ℝ) / (d : ℝ)) : ℝ)))) / (U : ℝ) := by
    rw [eq_div_iff hUre]
    simpa [mul_comm] using hmain
  exact hresult

/-- Weighted Axer bound: `|Σ μ(d) log d · {U/d}| ≤ √U·(1+log U) + C·U·e^{-c√log√U}·(1+log U)·(3+2log U)`. -/
lemma moebius_log_frac_sum_bound (c C : ℝ) (hc : 0 < c) (hC : 0 < C) (x₀ : ℝ)
    (hM : ∀ x : ℝ, x₀ ≤ x → |mertensM x| ≤ C * |x * Real.exp (-c * Real.sqrt (Real.log x))|) :
    ∀ᶠ U : ℕ in Filter.atTop,
      |∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * axerFrac U d| ≤
        (Nat.sqrt U : ℝ) * (1 + Real.log (U : ℝ)) +
          C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) *
            (1 + Real.log (U : ℝ)) * (5 + 2 * Real.log (U : ℝ)) := by
  let N₀ : ℕ := max 5 ((Nat.ceil (max x₀ 1)) ^ 2 + 1)
  filter_upwards [Filter.eventually_ge_atTop N₀] with U hU
  let y : ℕ := Nat.sqrt U
  have hU5 : 5 ≤ U := le_trans (le_max_left 5 ((Nat.ceil (max x₀ 1)) ^ 2 + 1)) hU
  have hUpos : 0 < U := by omega
  have hypos : 0 < y := Nat.sqrt_pos.mpr hUpos
  have hy1 : 1 ≤ y := Nat.succ_le_iff.mpr hypos
  have hyD : y ≤ U := Nat.sqrt_le_self U
  have hyDlt : y < U := Nat.sqrt_lt_self (by omega : 1 < U)
  have hx0 : x₀ ≤ (y : ℝ) := by
    have hceil : Nat.ceil (max x₀ 1) ≤ y := by
      rw [Nat.le_sqrt']
      have hsq : (Nat.ceil (max x₀ 1)) ^ 2 + 1 ≤ U := le_trans (le_max_right 5 ((Nat.ceil (max x₀ 1)) ^ 2 + 1)) hU
      exact Nat.le_of_succ_le hsq
    have h1 : max x₀ 1 ≤ (Nat.ceil (max x₀ 1) : ℝ) := Nat.le_ceil (max x₀ 1)
    have h2 : (Nat.ceil (max x₀ 1) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hceil
    have h3 : x₀ ≤ max x₀ 1 := le_max_left x₀ 1
    exact le_trans h3 (le_trans h1 h2)
  -- split into low (d ≤ y) and high (d > y)
  have hsplit : (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * axerFrac U d) =
      (∑ d ∈ Finset.Icc 1 y, moebius d * Real.log (d : ℝ) * axerFrac U d) +
        (∑ d ∈ Finset.Ioc y U, moebius d * Real.log (d : ℝ) * axerFrac U d) := by
    rw [← axer_filter_pos_eq_Icc U]
    rw [axer_filter_pos_eq_Icc U]
    -- Icc 1 U = Icc 1 y ∪ Icc (y+1) U
    rw [axer_Icc_split 1 y U (by omega : 1 ≤ y) hyD]
    rw [← axer_Ioc_eq_Icc_succ y U]
    rw [Finset.sum_union]
    · rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_Icc] at hn1
      rw [Finset.mem_Ioc] at hn2
      omega
  -- low part: Σ_{d≤y} |μ(d)| log d · |frac| ≤ y·log y ≤ y·(1+log U)
  have hlow : |∑ d ∈ Finset.Icc 1 y, moebius d * Real.log (d : ℝ) * axerFrac U d| ≤
      (y : ℝ) * (1 + Real.log (U : ℝ)) := by
    calc
      |∑ d ∈ Finset.Icc 1 y, moebius d * Real.log (d : ℝ) * axerFrac U d|
          ≤ ∑ d ∈ Finset.Icc 1 y, |moebius d * Real.log (d : ℝ) * axerFrac U d| :=
            Finset.abs_sum_le_sum_abs (fun d => moebius d * Real.log (d : ℝ) * axerFrac U d) (Finset.Icc 1 y)
      _ = ∑ d ∈ Finset.Icc 1 y, |moebius d| * |Real.log (d : ℝ)| * |axerFrac U d| := by
            refine Finset.sum_congr rfl (fun d hd => ?_)
            rw [abs_mul, abs_mul]
      _ ≤ ∑ d ∈ Finset.Icc 1 y, Real.log (U : ℝ) := by
            refine Finset.sum_le_sum (fun d hd => ?_)
            have hdI : d ∈ Finset.Icc 1 y := hd
            have hdpos : 0 < d := (Finset.mem_Icc.mp hdI).1
            have hdU : (d : ℝ) ≤ (U : ℝ) := by exact_mod_cast (le_trans (Finset.mem_Icc.mp hdI).2 hyD)
            have hlog : |Real.log (d : ℝ)| ≤ Real.log (U : ℝ) := by
              rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hdpos : (1 : ℝ) ≤ (d : ℝ)))]
              exact Real.log_le_log (by exact_mod_cast hdpos) hdU
            have hmu : |moebius d| ≤ 1 := by simpa [moebius] using moebius_abs_le_one d
            have hfrac : |axerFrac U d| ≤ 1 := axer_abs_frac_le_one U d hdpos
            have h1 : |moebius d| * |Real.log (d : ℝ)| * |axerFrac U d| ≤ 1 * Real.log (U : ℝ) * 1 := by
              gcongr
            simpa [mul_one] using h1
      _ = (y : ℝ) * Real.log (U : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.Icc 1 y).card = y := by
              rw [← axer_filter_pos_eq_Icc y]
              exact card_range_filter_pos y
            exact congrArg (fun z : ℕ => (z : ℝ) * Real.log (U : ℝ)) hcard
      _ ≤ (y : ℝ) * (1 + Real.log (U : ℝ)) := by
            have hy_nonneg : 0 ≤ (y : ℝ) := by exact_mod_cast (Nat.zero_le y)
            nlinarith [hy_nonneg]
  -- high part: Abel + mertensM = O(d e^{-c√log d})
  have htail : |∑ d ∈ Finset.Ioc y U, moebius d * Real.log (d : ℝ) * axerFrac U d| ≤
      C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (U : ℝ)) * (5 + 2 * Real.log (U : ℝ)) := by
    let f : ℕ → ℝ := fun d => Real.log (d : ℝ) * axerFrac U d
    have habel := axer_tail_abel_Ioc y U hyDlt f
    have hfU : f U = 0 := by
      dsimp [f]
      rw [axerFrac_self_eq_zero U hUpos]
      simp
    have htail1 : |mertensM (y : ℝ) * f (y + 1)| ≤
        C * (y : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * Real.log (U : ℝ) := by
      have hMy : |mertensM (y : ℝ)| ≤ C * (y : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) := by
        have h := hM (y : ℝ) hx0
        simpa [abs_mul, abs_of_pos (by exact_mod_cast hypos : (0 : ℝ) < (y : ℝ)), abs_of_pos (Real.exp_pos _), mul_assoc] using h
      have hf_y : |f (y + 1)| ≤ Real.log (U : ℝ) := by
        dsimp [f]
        have hy1p : 0 < y + 1 := Nat.succ_pos y
        have hfrac : |axerFrac U (y + 1)| ≤ 1 := axer_abs_frac_le_one U (y + 1) hy1p
        have hlog : |Real.log ((y + 1 : ℕ) : ℝ)| ≤ Real.log (U : ℝ) := by
          rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hy1p : (1 : ℝ) ≤ ((y + 1 : ℕ) : ℝ)))]
          exact Real.log_le_log (by exact_mod_cast hy1p) (by exact_mod_cast (Nat.succ_le_of_lt hyDlt) : ((y + 1 : ℕ) : ℝ) ≤ (U : ℝ))
        calc
          |Real.log ((y + 1 : ℕ) : ℝ) * axerFrac U (y + 1)| = |Real.log ((y + 1 : ℕ) : ℝ)| * |axerFrac U (y + 1)| := abs_mul _ _
          _ ≤ Real.log (U : ℝ) * 1 := mul_le_mul hlog hfrac (abs_nonneg _) (by positivity)
          _ = Real.log (U : ℝ) := by ring
      calc
        |mertensM (y : ℝ) * f (y + 1)| = |mertensM (y : ℝ)| * |f (y + 1)| := abs_mul _ _
        _ ≤ (C * (y : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ)))) * Real.log (U : ℝ) :=
            mul_le_mul hMy hf_y (abs_nonneg _) (by positivity)
        _ = C * (y : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * Real.log (U : ℝ) := by ring
    have htail2 : |∑ d ∈ Finset.Ioc y (U - 1), mertensM (d : ℝ) * (f (d + 1) - f d)| ≤
        C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (U : ℝ)) * (4 + 2 * Real.log (U : ℝ)) := by
      have hlogU : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hUpos : (1 : ℝ) ≤ (U : ℝ))
      calc
        |∑ d ∈ Finset.Ioc y (U - 1), mertensM (d : ℝ) * (f (d + 1) - f d)|
            ≤ ∑ d ∈ Finset.Ioc y (U - 1), |mertensM (d : ℝ) * (f (d + 1) - f d)| :=
              Finset.abs_sum_le_sum_abs (fun d : ℕ => mertensM (d : ℝ) * (f (d + 1) - f d)) (Finset.Ioc y (U - 1))
        _ = ∑ d ∈ Finset.Ioc y (U - 1), |mertensM (d : ℝ)| * |f (d + 1) - f d| := by
              refine Finset.sum_congr rfl (fun d hd => ?_)
              rw [abs_mul]
        _ ≤ ∑ d ∈ Finset.Ioc y (U - 1), (C * (d : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ)))) *
            ((1 + Real.log (U : ℝ)) * ((U : ℝ) / (d : ℝ) / ((d + 1 : ℕ) : ℝ) + (((U / d : ℕ) : ℝ) - ((U / (d + 1) : ℕ) : ℝ))) + 1 / (d : ℝ)) := by
              refine Finset.sum_le_sum (fun d hd => ?_)
              have hd_Ioc : y < d := (Finset.mem_Ioc.mp hd).1
              have hdpos : 0 < d := by omega
              have hdU : d ≤ U := by
                have h : d ≤ U - 1 := (Finset.mem_Ioc.mp hd).2
                omega
              have hx0d : x₀ ≤ (d : ℝ) := by
                have hyd : (y : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_of_lt hd_Ioc)
                linarith [hx0, hyd]
              have hMd : |mertensM (d : ℝ)| ≤ C * (d : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) := by
                have h := hM (d : ℝ) hx0d
                have h1 : Real.exp (-c * Real.sqrt (Real.log (d : ℝ))) ≤ Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) :=
                  axer_exp_neg_sqrt_log_antitone c hc (y : ℝ) (d : ℝ) (by exact_mod_cast hy1) (by exact_mod_cast (le_of_lt hd_Ioc))
                calc
                  |mertensM (d : ℝ)| ≤ C * (d : ℝ) * Real.exp (-c * Real.sqrt (Real.log (d : ℝ))) := by
                    simpa [abs_mul, abs_of_pos (by exact_mod_cast hdpos : (0 : ℝ) < (d : ℝ)), abs_of_pos (Real.exp_pos _), mul_assoc] using h
                  _ ≤ C * (d : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
              have hfd : |f (d + 1) - f d| ≤ (1 + Real.log (U : ℝ)) * ((U : ℝ) / (d : ℝ) / ((d + 1 : ℕ) : ℝ) + (((U / d : ℕ) : ℝ) - ((U / (d + 1) : ℕ) : ℝ))) + 1 / (d : ℝ) := by
                dsimp [f]
                have hfrac := axerFrac_diff_bound U d hdpos
                have hfrac' : |axerFrac U (d + 1) - axerFrac U d| ≤ (U : ℝ) / (d : ℝ) / ((d + 1 : ℕ) : ℝ) + (((U / d : ℕ) : ℝ) - ((U / (d + 1) : ℕ) : ℝ)) := by
                  rwa [abs_sub_comm] at hfrac
                have hlogd : Real.log (d : ℝ) ≤ 1 + Real.log (U : ℝ) := by
                  have hdU' : (d : ℝ) ≤ (U : ℝ) := by exact_mod_cast hdU
                  have hlogdU : Real.log (d : ℝ) ≤ Real.log (U : ℝ) := Real.log_le_log (by exact_mod_cast hdpos) hdU'
                  nlinarith [hlogdU, hlogU]
                have hlogd_nonneg : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hdpos : (1 : ℝ) ≤ (d : ℝ))
                have hfrac1 : |axerFrac U (d + 1)| ≤ 1 := axer_abs_frac_le_one U (d + 1) (Nat.succ_pos d)
                have hlogdiff : |Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)| ≤ 1 / (d : ℝ) := by
                  have hdpos' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
                  have hratio : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by
                    rw [div_pos_iff]
                    left
                    exact ⟨by exact_mod_cast (Nat.succ_pos d), hdpos'⟩
                  calc
                    |Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)| = |Real.log (((d + 1 : ℕ) : ℝ) / (d : ℝ))| := by
                        rw [← Real.log_div (by exact_mod_cast (Nat.succ_ne_zero d) : ((d + 1 : ℕ) : ℝ) ≠ 0) (ne_of_gt hdpos')]
                    _ = Real.log (((d + 1 : ℕ) : ℝ) / (d : ℝ)) := by
                        rw [abs_of_nonneg (Real.log_nonneg (by
                          simpa [one_le_div hdpos'] using (by exact_mod_cast (Nat.succ_le_succ (Nat.le_refl d)) : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ))))]
                    _ ≤ 1 / (d : ℝ) := by
                        have hle : ((d + 1 : ℕ) : ℝ) / (d : ℝ) ≤ 1 + 1 / (d : ℝ) := by
                          rw [Nat.cast_add, Nat.cast_one]
                          field_simp [ne_of_gt hdpos']
                          nlinarith
                        have hle2 : Real.log (((d + 1 : ℕ) : ℝ) / (d : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) / (d : ℝ) - 1 := Real.log_le_sub_one_of_pos hratio
                        nlinarith [hle2, hle]
                have hA : Real.log (d : ℝ) * |axerFrac U (d + 1) - axerFrac U d| ≤
                    (1 + Real.log (U : ℝ)) * ((U : ℝ) / (d : ℝ) / ((d + 1 : ℕ) : ℝ) + (((U / d : ℕ) : ℝ) - ((U / (d + 1) : ℕ) : ℝ))) := by
                  have hfracnonneg : 0 ≤ (U : ℝ) / (d : ℝ) / ((d + 1 : ℕ) : ℝ) + (((U / d : ℕ) : ℝ) - ((U / (d + 1) : ℕ) : ℝ)) := by
                    -- ⌊U/d⌋ - ⌊U/(d+1)⌋ ≥ 0 and U/d/(d+1) ≥ 0
                    have hfloor : (0 : ℝ) ≤ (((U / d : ℕ) : ℝ) - ((U / (d + 1) : ℕ) : ℝ)) := by
                      have hdiv : (U / (d + 1)) ≤ (U / d) := by
                        gcongr
                        exact Nat.le_succ d
                      have hfloor' : (0 : ℕ) ≤ U / d - U / (d + 1) := by omega
                      exact_mod_cast hfloor'
                    positivity
                  exact mul_le_mul hlogd hfrac' (abs_nonneg _) (by nlinarith [hlogU])
                have hB : |Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)| * |axerFrac U (d + 1)| ≤ 1 / (d : ℝ) := by
                  calc
                    |Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)| * |axerFrac U (d + 1)| ≤ (1 / (d : ℝ)) * 1 :=
                      mul_le_mul hlogdiff hfrac1 (abs_nonneg _) (by positivity)
                    _ = 1 / (d : ℝ) := by ring
                calc
                  |f (d + 1) - f d| = |Real.log ((d + 1 : ℕ) : ℝ) * axerFrac U (d + 1) - Real.log (d : ℝ) * axerFrac U d| := by rfl
                  _ = |Real.log (d : ℝ) * (axerFrac U (d + 1) - axerFrac U d) + (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) * axerFrac U (d + 1)| := by
                      ring_nf
                  _ ≤ |Real.log (d : ℝ) * (axerFrac U (d + 1) - axerFrac U d)| + |(Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) * axerFrac U (d + 1)| := abs_add_le _ _
                  _ = Real.log (d : ℝ) * |axerFrac U (d + 1) - axerFrac U d| + |Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)| * |axerFrac U (d + 1)| := by
                      rw [abs_mul, abs_of_nonneg hlogd_nonneg, abs_mul]
                  _ ≤ (1 + Real.log (U : ℝ)) * ((U : ℝ) / (d : ℝ) / ((d + 1 : ℕ) : ℝ) + (((U / d : ℕ) : ℝ) - ((U / (d + 1) : ℕ) : ℝ))) + 1 / (d : ℝ) := add_le_add hA hB
              exact mul_le_mul hMd hfd (abs_nonneg _) (by positivity)
        _ ≤ C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (U : ℝ)) * (4 + 2 * Real.log (U : ℝ)) := by
              have hyD2 : y + 2 ≤ U := by
                have hU4R : (4 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (le_trans (by norm_num : (4 : ℕ) ≤ 5) hU5)
                have hsqrt : (y : ℝ) ≤ Real.sqrt (U : ℝ) := Nat_sqrt_le_real_sqrt U
                have hsqrtU : Real.sqrt (U : ℝ) ≤ (U : ℝ) - 2 := by
                  rw [Real.sqrt_le_left (by nlinarith : 0 ≤ (U : ℝ) - 2)]
                  nlinarith
                have h : (y : ℝ) + 2 ≤ (U : ℝ) := by nlinarith
                exact_mod_cast h
              have hsum1 : (∑ n ∈ Finset.Ioc y (U - 1), (n : ℝ) * ((U : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ))) ≤ (U : ℝ) * (1 + Real.log (U : ℝ)) := by
                calc
                  (∑ n ∈ Finset.Ioc y (U - 1), (n : ℝ) * ((U : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ)))
                      = ∑ n ∈ Finset.Ioc y (U - 1), (U : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                          refine Finset.sum_congr rfl (fun n hn => ?_)
                          have hnpos : (0 : ℝ) < (n : ℝ) := by
                            have hyn : y < n := (Finset.mem_Ioc.mp hn).1
                            exact_mod_cast (by omega : 0 < n)
                          field_simp [ne_of_gt hnpos]
                  _ = ∑ m ∈ Finset.Icc (y + 2) U, (U : ℝ) / (m : ℝ) := by
                          rw [axer_Ioc_eq_Icc_succ y (U - 1)]
                          refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
                          · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
                          · intro n hn m hm h; omega
                          · intro m hm; refine ⟨m - 1, ?_, ?_⟩
                            · rw [Finset.mem_Icc] at hm ⊢; omega
                            · rw [Finset.mem_Icc] at hm; omega
                          · intro n hn; rfl
                  _ = (U : ℝ) * ∑ m ∈ Finset.Icc (y + 2) U, (1 : ℝ) / (m : ℝ) := by
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl (fun m _ => ?_)
                          ring
                  _ ≤ (U : ℝ) * (1 + Real.log (U : ℝ)) := by
                          exact mul_le_mul_of_nonneg_left (axer_sum_inv_Icc_le_log (y + 2) U (by omega) hyD2) (by exact_mod_cast (Nat.zero_le U))
              have hsum2 : (∑ n ∈ Finset.Ioc y (U - 1), (n : ℝ) * (((U / n : ℕ) : ℝ) - ((U / (n + 1) : ℕ) : ℝ))) ≤ (U : ℝ) * (2 + Real.log (U : ℝ)) := by
                have hyDsub : y + 1 ≤ U - 1 := by
                  exact Nat.le_sub_of_add_le hyD2
                have hteq := axer_sum_mul_sub_succ_eq (y + 1) (U - 1) hyDsub (fun n => ((U / n : ℕ) : ℝ))
                rw [axer_Ioc_eq_Icc_succ y (U - 1)]
                rw [hteq]
                rw [show U - 1 + 1 = U by omega]
                have hUdivU : ((U / U : ℕ) : ℝ) = 1 := by
                  rw [Nat.div_self hUpos]
                  norm_num
                rw [hUdivU]
                simp only [mul_one]
                calc
                  ((y + 1 : ℕ) : ℝ) * ((U / (y + 1) : ℕ) : ℝ) + (∑ n ∈ Finset.Icc (y + 2) (U - 1), ((U / n : ℕ) : ℝ)) - ((U - 1 : ℕ) : ℝ)
                      ≤ (U : ℝ) + (∑ n ∈ Finset.Icc (y + 2) (U - 1), ((U / n : ℕ) : ℝ)) := by
                          have h1 : ((y + 1 : ℕ) : ℝ) * ((U / (y + 1) : ℕ) : ℝ) ≤ (U : ℝ) := by
                            have h : ((U / (y + 1) : ℕ) : ℝ) * ((y + 1 : ℕ) : ℝ) ≤ (U : ℝ) := by
                              exact_mod_cast (Nat.div_mul_le_self U (y + 1))
                            nlinarith
                          nlinarith
                  _ ≤ (U : ℝ) + (U : ℝ) * (1 + Real.log (U : ℝ)) := by
                          have hsum : (∑ n ∈ Finset.Icc (y + 2) (U - 1), ((U / n : ℕ) : ℝ)) ≤ (U : ℝ) * (1 + Real.log (U : ℝ)) := by
                            calc
                              (∑ n ∈ Finset.Icc (y + 2) (U - 1), ((U / n : ℕ) : ℝ))
                                  ≤ ∑ n ∈ Finset.Icc (y + 2) (U - 1), (U : ℝ) / (n : ℝ) := by
                                      refine Finset.sum_le_sum (fun n hn => ?_)
                                      exact Nat.cast_div_le
                              _ = (U : ℝ) * ∑ n ∈ Finset.Icc (y + 2) (U - 1), (1 : ℝ) / (n : ℝ) := by
                                      rw [Finset.mul_sum]
                                      refine Finset.sum_congr rfl (fun n hn => ?_)
                                      field_simp
                              _ ≤ (U : ℝ) * (1 + Real.log (U : ℝ)) := by
                                      have hsum_inv : (∑ n ∈ Finset.Icc (y + 2) (U - 1), (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (U : ℝ) := by
                                        have hlog : Real.log (U - 1 : ℕ) ≤ Real.log (U : ℝ) := by
                                          exact Real.log_le_log (by exact_mod_cast (Nat.sub_pos_of_lt (by omega : 1 < U)) : (0 : ℝ) < ((U - 1 : ℕ) : ℝ)) (by exact_mod_cast (Nat.sub_le U 1) : ((U - 1 : ℕ) : ℝ) ≤ (U : ℝ))
                                        calc
                                          (∑ n ∈ Finset.Icc (y + 2) (U - 1), (1 : ℝ) / (n : ℝ)) ≤ (harmonic (U - 1) : ℝ) := axer_sum_inv_Icc_le_harmonic (y + 2) (U - 1) (by omega)
                                          _ ≤ 1 + Real.log (U - 1 : ℕ) := harmonic_le_one_add_log (U - 1)
                                          _ ≤ 1 + Real.log (U : ℝ) := by linarith
                                      exact mul_le_mul_of_nonneg_left hsum_inv (by exact_mod_cast (Nat.zero_le U))
                          nlinarith
                  _ ≤ (U : ℝ) * (2 + Real.log (U : ℝ)) := by
                          nlinarith [Real.log_nonneg (by exact_mod_cast hUpos : (1 : ℝ) ≤ (U : ℝ))]
              have hsum3 : (∑ n ∈ Finset.Ioc y (U - 1), (n : ℝ) * ((U : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) + (((U / n : ℕ) : ℝ) - ((U / (n + 1) : ℕ) : ℝ)))) ≤ (U : ℝ) * (3 + 2 * Real.log (U : ℝ)) := by
                calc
                  (∑ n ∈ Finset.Ioc y (U - 1), (n : ℝ) * ((U : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) + (((U / n : ℕ) : ℝ) - ((U / (n + 1) : ℕ) : ℝ))))
                      = (∑ n ∈ Finset.Ioc y (U - 1), (n : ℝ) * ((U : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ))) +
                          (∑ n ∈ Finset.Ioc y (U - 1), (n : ℝ) * (((U / n : ℕ) : ℝ) - ((U / (n + 1) : ℕ) : ℝ))) := by
                          rw [← Finset.sum_add_distrib]
                          refine Finset.sum_congr rfl (fun n hn => ?_)
                          ring
                  _ ≤ (U : ℝ) * (1 + Real.log (U : ℝ)) + (U : ℝ) * (2 + Real.log (U : ℝ)) := add_le_add hsum1 hsum2
                  _ = (U : ℝ) * (3 + 2 * Real.log (U : ℝ)) := by ring
              have hcard : (∑ d ∈ Finset.Ioc y (U - 1), (1 : ℝ)) ≤ (U : ℝ) := by
                have hcard' : (Finset.Ioc y (U - 1)).card ≤ U := by
                  simpa using (Finset.card_le_card (s := Finset.Ioc y (U - 1)) (t := Finset.range U) (fun d hd => by
                    rw [Finset.mem_Ioc] at hd
                    rw [Finset.mem_range]
                    exact Nat.lt_of_le_of_lt hd.2 (Nat.sub_lt hUpos (by norm_num : 0 < 1))))
                have hsum_card : (∑ d ∈ Finset.Ioc y (U - 1), (1 : ℝ)) = (Finset.Ioc y (U - 1)).card := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                rw [hsum_card]
                exact_mod_cast hcard'
              -- expand the sum: Σ (C·d·e·((1+log U)·A_d + 1/d)) ≤ C·U·e·(1+log U)·(4+2log U)
              calc
                (∑ d ∈ Finset.Ioc y (U - 1), (C * (d : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ)))) *
                    ((1 + Real.log (U : ℝ)) * ((U : ℝ) / (d : ℝ) / ((d + 1 : ℕ) : ℝ) + (((U / d : ℕ) : ℝ) - ((U / (d + 1) : ℕ) : ℝ))) + 1 / (d : ℝ)))
                    = C * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (U : ℝ)) *
                        (∑ d ∈ Finset.Ioc y (U - 1), (d : ℝ) * ((U : ℝ) / (d : ℝ) / ((d + 1 : ℕ) : ℝ) + (((U / d : ℕ) : ℝ) - ((U / (d + 1) : ℕ) : ℝ)))) +
                        C * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) *
                          (∑ d ∈ Finset.Ioc y (U - 1), (1 : ℝ)) := by
                    rw [Finset.mul_sum]
                    rw [Finset.mul_sum]
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl (fun d hd => ?_)
                    have hdpos : (0 : ℝ) < (d : ℝ) := by
                      have hyn : y < d := (Finset.mem_Ioc.mp hd).1
                      exact_mod_cast (show (0 : ℕ) < d from by omega)
                    field_simp [ne_of_gt hdpos]
                _ ≤ C * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (U : ℝ)) * ((U : ℝ) * (3 + 2 * Real.log (U : ℝ))) +
                    C * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (U : ℝ) := by
                    have hpos : 0 ≤ C * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) := by positivity
                    have hpos' : 0 ≤ C * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (U : ℝ)) := by positivity
                    have hA := mul_le_mul_of_nonneg_left hsum3 hpos'
                    have hB := mul_le_mul_of_nonneg_left hcard hpos
                    nlinarith [hA, hB]
                _ = C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * ((1 + Real.log (U : ℝ)) * (3 + 2 * Real.log (U : ℝ)) + 1) := by ring
                _ ≤ C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (U : ℝ)) * (4 + 2 * Real.log (U : ℝ)) := by
                    have hlogU : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hUpos : (1 : ℝ) ≤ (U : ℝ))
                    have hpos : 0 ≤ C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) := by positivity
                    nlinarith [hlogU, hpos]
    calc
      |∑ d ∈ Finset.Ioc y U, moebius d * Real.log (d : ℝ) * axerFrac U d|
          = |∑ d ∈ Finset.Ioc y U, moebius d * f d| := by
              simp [f, mul_assoc]
      _ = |-(mertensM (y : ℝ) * f (y + 1)) - ∑ d ∈ Finset.Ioc y (U - 1), mertensM (d : ℝ) * (f (d + 1) - f d)| := by
              rw [habel]
              rw [hfU]
              simp only [mul_zero, sub_zero]
              ring_nf
      _ ≤ |mertensM (y : ℝ) * f (y + 1)| + |∑ d ∈ Finset.Ioc y (U - 1), mertensM (d : ℝ) * (f (d + 1) - f d)| := by
              rw [show -(mertensM (y : ℝ) * f (y + 1)) - (∑ d ∈ Finset.Ioc y (U - 1), mertensM (d : ℝ) * (f (d + 1) - f d)) = -((mertensM (y : ℝ) * f (y + 1)) + (∑ d ∈ Finset.Ioc y (U - 1), mertensM (d : ℝ) * (f (d + 1) - f d))) by ring]
              rw [abs_neg]
              exact abs_add_le _ _
      _ ≤ C * (y : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * Real.log (U : ℝ) +
          C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (U : ℝ)) * (4 + 2 * Real.log (U : ℝ)) := add_le_add htail1 htail2
      _ ≤ C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (U : ℝ)) * (5 + 2 * Real.log (U : ℝ)) := by
          have hyU : (y : ℝ) ≤ (U : ℝ) := by exact_mod_cast hyD
          have hlogU : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hUpos : (1 : ℝ) ≤ (U : ℝ))
          have h1 : (y : ℝ) * Real.log (U : ℝ) ≤ (U : ℝ) * (1 + Real.log (U : ℝ)) := by
            nlinarith [hyU, hlogU]
          have hpos : 0 ≤ C * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) := by positivity
          have hA := mul_le_mul_of_nonneg_left h1 hpos
          nlinarith [hA, hlogU]
  -- combine
  calc
    |∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * axerFrac U d|
        = |(∑ d ∈ Finset.Icc 1 y, moebius d * Real.log (d : ℝ) * axerFrac U d) +
            (∑ d ∈ Finset.Ioc y U, moebius d * Real.log (d : ℝ) * axerFrac U d)| := by rw [hsplit]
    _ ≤ |∑ d ∈ Finset.Icc 1 y, moebius d * Real.log (d : ℝ) * axerFrac U d| +
        |∑ d ∈ Finset.Ioc y U, moebius d * Real.log (d : ℝ) * axerFrac U d| := abs_add_le _ _
    _ ≤ (y : ℝ) * (1 + Real.log (U : ℝ)) +
        C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (U : ℝ)) * (5 + 2 * Real.log (U : ℝ)) := add_le_add hlow htail
    _ ≤ (Nat.sqrt U : ℝ) * (1 + Real.log (U : ℝ)) +
        C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ)) * (5 + 2 * Real.log (U : ℝ)) := by
            rfl


/-- Weighted Axer: `Σ μ(d) log d · {U/d} = o(U)`. -/
lemma moebius_log_frac_sum_o :
    Filter.Tendsto (fun U : ℕ => (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * axerFrac U d) / (U : ℝ)) Filter.atTop (nhds 0) := by
  rcases pnt_effective with ⟨c, hc, hψ, hθ, hM⟩
  rcases hM with ⟨C, x₀, hC, hM⟩
  have hbound := moebius_log_frac_sum_bound c C hc hC x₀ hM
  have hbase1 : Filter.Tendsto (fun U : ℕ => (1 + Real.log ((U + 1 : ℕ) : ℝ)) / Real.sqrt (U : ℝ)) Filter.atTop (nhds 0) := by
    have h := tendsto_one_add_log_pow_div 1 (1 / 2) (by norm_num) (by norm_num)
    simpa [Real.sqrt_eq_rpow, Real.rpow_one] using h
  have h1 : Filter.Tendsto (fun U : ℕ => (Nat.sqrt U : ℝ) * (1 + Real.log (U : ℝ)) / (U : ℝ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hbase1
    · filter_upwards with U
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with U hU
      have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hU)
      have hsqrt : (Nat.sqrt U : ℝ) ≤ Real.sqrt (U : ℝ) := Nat_sqrt_le_real_sqrt U
      have hsqrtpos : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.2 hUpos
      have hlogle : 1 + Real.log (U : ℝ) ≤ 1 + Real.log ((U + 1 : ℕ) : ℝ) := by
        have hlog : Real.log (U : ℝ) ≤ Real.log ((U + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (Nat.succ_le_iff.mp hU) : (0 : ℝ) < (U : ℝ)) (by exact_mod_cast (Nat.le_succ U) : (U : ℝ) ≤ ((U + 1 : ℕ) : ℝ))
        nlinarith
      have h1log : 0 ≤ 1 + Real.log (U : ℝ) := by positivity
      have hdiv : Real.sqrt (U : ℝ) / (U : ℝ) = 1 / Real.sqrt (U : ℝ) := by
        field_simp [ne_of_gt hUpos, ne_of_gt hsqrtpos]
        exact Real.sq_sqrt (le_of_lt hUpos)
      calc
        (Nat.sqrt U : ℝ) * (1 + Real.log (U : ℝ)) / (U : ℝ) ≤ Real.sqrt (U : ℝ) * (1 + Real.log (U : ℝ)) / (U : ℝ) := by
            gcongr
        _ = (1 + Real.log (U : ℝ)) / Real.sqrt (U : ℝ) := by
            calc
              Real.sqrt (U : ℝ) * (1 + Real.log (U : ℝ)) / (U : ℝ) = Real.sqrt (U : ℝ) / (U : ℝ) * (1 + Real.log (U : ℝ)) := by ring
              _ = (1 / Real.sqrt (U : ℝ)) * (1 + Real.log (U : ℝ)) := by rw [hdiv]
              _ = (1 + Real.log (U : ℝ)) / Real.sqrt (U : ℝ) := by ring
        _ ≤ (1 + Real.log ((U + 1 : ℕ) : ℝ)) / Real.sqrt (U : ℝ) := by
            gcongr
  have hc2 : 0 < c / 2 := half_pos hc
  have hbase2 := axer_tendsto_exp_neg_c_sqrt_log_sqrt_mul (c / 2) hc2
  have hsq : Filter.Tendsto (fun U : ℕ => (Real.exp (-(c / 2) * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ))) ^ 2) Filter.atTop (nhds 0) := by
    simpa [mul_zero, pow_two] using (hbase2.mul hbase2)
  have h2 : Filter.Tendsto (fun U : ℕ => C * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ)) * (5 + 2 * Real.log (U : ℝ))) Filter.atTop (nhds 0) := by
    have hle : ∀ᶠ U : ℕ in Filter.atTop,
        C * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ)) * (5 + 2 * Real.log (U : ℝ)) ≤
          (6 * C) * (Real.exp (-(c / 2) * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ))) ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with U hU
      have hlogU : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hU : (1 : ℝ) ≤ (U : ℝ))
      have hexp : Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) = (Real.exp (-(c / 2) * Real.sqrt (Real.log (Nat.sqrt U : ℝ)))) ^ 2 := by
        rw [pow_two]
        rw [← Real.exp_add]
        ring_nf
      rw [hexp, pow_two]
      ring_nf
      gcongr <;> nlinarith [hlogU]
    exact squeeze_zero' (Filter.Eventually.of_forall (fun U => by positivity)) hle (by simpa [mul_zero] using (hsq.const_mul (6 * C)))
  have hbig : Filter.Tendsto (fun U : ℕ => (Nat.sqrt U : ℝ) * (1 + Real.log (U : ℝ)) / (U : ℝ) + C * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ)) * (5 + 2 * Real.log (U : ℝ))) Filter.atTop (nhds 0) := by
    simpa [add_zero] using (h1.add h2)
  have habs : Filter.Tendsto (fun U : ℕ => |∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * axerFrac U d| / (U : ℝ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hbig
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with U hU
      exact div_nonneg (abs_nonneg _) (by positivity)
    · filter_upwards [hbound, Filter.eventually_gt_atTop (0 : ℕ)] with U hU hUpos
      calc
        |∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * axerFrac U d| / (U : ℝ)
            ≤ ((Nat.sqrt U : ℝ) * (1 + Real.log (U : ℝ)) + C * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ)) * (5 + 2 * Real.log (U : ℝ))) / (U : ℝ) := by
                exact div_le_div_of_nonneg_right hU (show 0 ≤ (U : ℝ) by positivity)
        _ = (Nat.sqrt U : ℝ) * (1 + Real.log (U : ℝ)) / (U : ℝ) + C * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ)) * (5 + 2 * Real.log (U : ℝ)) := by
                rw [add_div]
                field_simp [ne_of_gt (by exact_mod_cast hUpos : (0 : ℝ) < (U : ℝ))]
  have habs' : Filter.Tendsto (fun U : ℕ => |(∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * axerFrac U d) / (U : ℝ)|) Filter.atTop (nhds 0) := by
    refine habs.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with U hU
    rw [abs_div]
    rw [abs_of_pos (by exact_mod_cast hU : (0 : ℝ) < (U : ℝ))]
  exact (tendsto_zero_iff_abs_tendsto_zero (fun U : ℕ => (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * axerFrac U d) / (U : ℝ))).mpr habs'

/-- `Σ_{d≤U} μ(d) log d / d → -1` (PNT equivalent). -/
lemma moebius_log_div_sum_tendsto :
    Filter.Tendsto (fun U : ℕ => ∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) / (d : ℝ)) Filter.atTop (nhds (-1)) := by
  rcases pnt_effective with ⟨c, hc, hψ, hθ, hM⟩
  have hpsi : Filter.Tendsto (fun U : ℕ => chebyshevPsi (U : ℝ) / (U : ℝ)) Filter.atTop (nhds 1) := by
    rcases hψ with ⟨Cψ, xψ, hCψ, hψ'⟩
    have hsub_abs : Filter.Tendsto (fun U : ℕ => |(chebyshevPsi (U : ℝ) - (U : ℝ)) / (U : ℝ)|) Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun U : ℕ => Cψ * Real.exp (-c * Real.sqrt (Real.log (U : ℝ)))) Filter.atTop (nhds 0) := by
        have hbase : Filter.Tendsto (fun U : ℕ => Real.exp (-c * Real.sqrt (Real.log (U : ℝ)))) Filter.atTop (nhds 0) := by
          have h := axer_tendsto_exp_neg_c_sqrt_log_mul c hc
          refine squeeze_zero' (Filter.Eventually.of_forall (fun U => by positivity)) ?_ h
          filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with U hU
          have hlogU : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast hU : (1 : ℝ) ≤ (U : ℝ))
          have h1log : 1 ≤ 1 + Real.log (U : ℝ) := by nlinarith [hlogU]
          have hexp_nonneg : 0 ≤ Real.exp (-c * Real.sqrt (Real.log (U : ℝ))) := le_of_lt (Real.exp_pos _)
          nlinarith
        simpa [mul_zero] using (hbase.const_mul Cψ)
      refine squeeze_zero' ?_ ?_ hexp
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with U hU
        exact abs_nonneg ((chebyshevPsi (U : ℝ) - (U : ℝ)) / (U : ℝ))
      · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max xψ 1))] with U hU
        have hUpos : (0 : ℝ) < (U : ℝ) := by
          have hceil_ge1 : 1 ≤ Nat.ceil (max xψ 1) := by
            exact_mod_cast (le_trans (le_max_right xψ 1) (Nat.le_ceil (max xψ 1)))
          have h1 : 1 ≤ U := le_trans hceil_ge1 hU
          exact_mod_cast (Nat.succ_le_iff.mp h1)
        have hxψ : xψ ≤ (U : ℝ) := by
          have hceil : (Nat.ceil (max xψ 1) : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
          exact le_trans (le_max_left xψ 1) (le_trans (Nat.le_ceil (max xψ 1)) hceil)
        have h := hψ' (U : ℝ) hxψ
        calc
          |(chebyshevPsi (U : ℝ) - (U : ℝ)) / (U : ℝ)| = |chebyshevPsi (U : ℝ) - (U : ℝ)| / |(U : ℝ)| := abs_div _ _
          _ = |chebyshevPsi (U : ℝ) - (U : ℝ)| / (U : ℝ) := by rw [abs_of_pos hUpos]
          _ ≤ Cψ * |(U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (U : ℝ)))| / (U : ℝ) := div_le_div_of_nonneg_right h (le_of_lt hUpos)
          _ = Cψ * Real.exp (-c * Real.sqrt (Real.log (U : ℝ))) := by
              rw [abs_mul, abs_of_pos hUpos, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
              field_simp [ne_of_gt hUpos]
    have hsub : Filter.Tendsto (fun U : ℕ => (chebyshevPsi (U : ℝ) - (U : ℝ)) / (U : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_zero_iff_abs_tendsto_zero (fun U : ℕ => (chebyshevPsi (U : ℝ) - (U : ℝ)) / (U : ℝ))).mpr hsub_abs
    have hone : Filter.Tendsto (fun U : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    have hpsi' : Filter.Tendsto (fun U : ℕ => (chebyshevPsi (U : ℝ) - (U : ℝ)) / (U : ℝ) + 1) Filter.atTop (nhds 1) := by
      simpa [zero_add] using (hsub.add hone)
    simpa using (hpsi'.congr' (by filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with U hU; field_simp [ne_of_gt (by exact_mod_cast hU : (0 : ℝ) < (U : ℝ))]; ring))
  have hfrac := moebius_log_frac_sum_o
  have hmain : Filter.Tendsto (fun U : ℕ => -chebyshevPsi (U : ℝ) / (U : ℝ) + (∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) * axerFrac U d) / (U : ℝ)) Filter.atTop (nhds (-1)) := by
    have hneg : Filter.Tendsto (fun U : ℕ => -chebyshevPsi (U : ℝ) / (U : ℝ)) Filter.atTop (nhds (-1)) := by
      have h := hpsi.const_mul (-1)
      simpa [div_eq_mul_inv, mul_neg, mul_assoc, mul_comm, mul_left_comm] using h
    simpa [add_zero] using (hneg.add hfrac)
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with U hU
  rw [moebius_log_div_sum_eq U hU]
  rw [add_div]
  simp [axerFrac]

/-- `Σ_{m≤n} log m = n log n - n + O(log n)` (Stirling, elementary form). -/
lemma sum_log_factorial_estimate :
    ∀ᶠ n : ℕ in Filter.atTop, |(∑ m ∈ Finset.range (n + 1), Real.log (m : ℝ)) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))| ≤ 3 * (1 + Real.log (n : ℝ)) := by
  let g : ℕ → ℝ := fun k => Real.sqrt (2 * (k : ℝ) * Real.pi) * ((k : ℝ) / Real.exp 1) ^ k
  have hstirling := Stirling.factorial_isEquivalent_stirling
  rcases (Asymptotics.IsEquivalent.exists_eq_mul hstirling) with ⟨φ, hφ, hφeq⟩
  have hφlt2 : ∀ᶠ k : ℕ in Filter.atTop, φ k < 2 := by
    exact (tendsto_order.mp hφ).2 2 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hφlt2, hφeq, Filter.eventually_ge_atTop (3 : ℕ)] with n hnlt hnφeq hn
  have hnpos : 0 < n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hnpos)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hsum_eq : (∑ m ∈ Finset.range (n + 1), Real.log (m : ℝ)) = Real.log (Nat.factorial n : ℝ) := by
    rw [Finset.sum_range_succ']
    simp [Real.log_zero]
    rw [← Real.log_prod]
    · apply congrArg Real.log
      simp_rw [show ∀ i : ℕ, ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by intro i; norm_num]
      rw [← Nat.cast_prod]
      rw [Finset.prod_range_add_one_eq_factorial]
    · intro i hi
      exact_mod_cast (Nat.succ_ne_zero i)
  -- lower bound: n log n - n + log n / 2 + log(2π)/2 ≤ log(n!)
  have hlower : ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) / 2 + Real.log (2 * Real.pi) / 2) ≤ (∑ m ∈ Finset.range (n + 1), Real.log (m : ℝ)) := by
    rw [hsum_eq]
    exact Stirling.le_log_factorial_stirling (by omega : n ≠ 0)
  -- upper bound: log(n!) ≤ n log n - n + 2(1 + log n)
  have hupper : (∑ m ∈ Finset.range (n + 1), Real.log (m : ℝ)) ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 2 * (1 + Real.log (n : ℝ)) := by
    rw [hsum_eq]
    have hgpos : 0 < g n := by
      dsimp [g]
      have hnpos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 3) hn)
      positivity
    have hn' : (Nat.factorial n : ℝ) = φ n * g n := by
      dsimp [g]
      simpa using hnφeq
    have hfact : (Nat.factorial n : ℝ) < 2 * g n := by
      rw [hn']
      exact mul_lt_mul_of_pos_right hnlt hgpos
    have hfactpos : 0 < (Nat.factorial n : ℝ) := by exact_mod_cast (Nat.factorial_pos n)
    have hlogle : Real.log (Nat.factorial n : ℝ) ≤ Real.log (2 * g n) := by
      exact Real.log_le_log hfactpos (le_of_lt hfact)
    have hlogg : Real.log (2 * g n) = Real.log 2 + (1 / 2) * Real.log (2 * (n : ℝ) * Real.pi) + (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) := by
      dsimp [g]
      have hgpos' : 0 < Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
      have h2npi : 0 < 2 * (n : ℝ) * Real.pi := by positivity
      have hne : 0 < (n : ℝ) / Real.exp 1 := by positivity
      rw [Real.log_mul (by norm_num) (ne_of_gt hgpos')]
      rw [Real.log_mul (ne_of_gt (Real.sqrt_pos.2 h2npi)) (ne_of_gt (pow_pos hne n))]
      rw [Real.log_sqrt (le_of_lt h2npi)]
      rw [Real.log_pow]
      rw [Real.log_div (ne_of_gt (by exact_mod_cast (Nat.succ_le_iff.mp hnpos) : (0 : ℝ) < (n : ℝ))) (ne_of_gt (Real.exp_pos 1))]
      rw [Real.log_exp]
      ring
    have hlogbound : Real.log 2 + (1 / 2) * Real.log (2 * (n : ℝ) * Real.pi) ≤ 2 * (1 + Real.log (n : ℝ)) := by
      have hlog2pi : Real.log (2 * (n : ℝ) * Real.pi) ≤ 3 * Real.log (n : ℝ) := by
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hle : 2 * (n : ℝ) * Real.pi ≤ (n : ℝ) ^ 3 := by
          nlinarith [hn3, Real.pi_le_four, (sq_nonneg (n : ℝ))]
        have h2npi : 0 < 2 * (n : ℝ) * Real.pi := by positivity
        simpa [Real.log_pow] using (Real.log_le_log h2npi hle)
      have hlog2le : Real.log 2 ≤ 1 := by nlinarith [Real.log_two_lt_d9]
      nlinarith [hlog2pi, hlog2le, hlog]
    nlinarith [hlogle, hlogg, hlogbound]
  -- combine: |Σ log m - (n log n - n)| ≤ 3(1+log n)
  have hlower' : -3 * (1 + Real.log (n : ℝ)) ≤ (∑ m ∈ Finset.range (n + 1), Real.log (m : ℝ)) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) := by
    have hC : 0 ≤ Real.log (2 * Real.pi) / 2 := by
      exact div_nonneg (le_of_lt (Real.log_pos (by nlinarith [Real.pi_gt_three] : 1 < 2 * Real.pi))) (by norm_num)
    nlinarith [hlower, hlog, hC]
  have hupper' : (∑ m ∈ Finset.range (n + 1), Real.log (m : ℝ)) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) ≤ 3 * (1 + Real.log (n : ℝ)) := by
    nlinarith [hupper]
  rw [abs_le]
  constructor
  · simpa [neg_mul] using hlower'
  · exact hupper'

/-- Swap: `Σ_{n≤N} Λ₁(n) = Σ_{d≤U} μ(d) Σ_{m≤N/d} log m` (Lemma 15.7a Step 1). -/
lemma sum_vaughanLambda1_swap (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), vaughanLambda1 N n) =
      ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N),
        moebius d * (∑ m ∈ (Finset.range (N / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ)) := by
  have hvam (N n : ℕ) :
      vaughanLambda1 N n = ∑ d ∈ n.divisors, (if (d : ℝ) ≤ vaughanU N then moebius d * Real.log ((n / d : ℕ) : ℝ) else 0) := by
    unfold vaughanLambda1
    by_cases hn0 : n = 0
    · subst hn0; simp [Nat.mem_divisors]
    · rw [show (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ (d : ℝ) ≤ vaughanU N) = ((Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N) by
        ext d; simp [and_comm, and_assoc, and_left_comm]]
      rw [Nat.filter_dvd_eq_divisors hn0]
      rw [Finset.sum_filter]
  simp_rw [hvam]
  rw [sum_divisors_swap N (fun d m => if (d : ℝ) ≤ vaughanU N then moebius d * Real.log (m : ℝ) else 0)]
  simp_rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  by_cases hdpos : 0 < d
  · by_cases hdU : (d : ℝ) ≤ vaughanU N
    · rw [if_pos hdpos, if_pos (by constructor <;> assumption)]
      simp [hdU, Finset.mul_sum]
    · rw [if_pos hdpos, if_neg (by intro h; exact hdU h.2)]
      simp [hdU]
  · rw [if_neg hdpos, if_neg (by intro h; exact hdpos h.1)]

/-- Main term: `Σ_{d≤U} μ(d) (N/d) log(N/d) = N log N · M₁ - N · Σ μ(d) log d/d`. -/
lemma sum_moebius_ndiv_log_ndiv (N : ℕ) :
    (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)))) =
      (N : ℝ) * Real.log (N : ℝ) * (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) -
      (N : ℝ) * (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ)) := by
  by_cases hN0 : N = 0
  · subst N; simp
  · rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdpos : 0 < d := (Finset.mem_filter.mp hd).2.1
    have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN0)
    have hlog : Real.log ((N : ℝ) / (d : ℝ)) = Real.log (N : ℝ) - Real.log (d : ℝ) :=
      Real.log_div (ne_of_gt hNposR) (ne_of_gt hdposR)
    rw [hlog]
    field_simp [ne_of_gt hdposR]

/-- `vaughanU N = sqrt(arcCutoff N) → ∞`. -/
lemma vaughanU_tendsto :
    Filter.Tendsto (fun N : ℕ => vaughanU N) Filter.atTop Filter.atTop := by
  unfold vaughanU
  exact Real.tendsto_sqrt_atTop.comp arcCutoff_tendsto_atTop

/-- ℝ-version of Axer's lemma: `M1U x → 0` as `x → ∞`. -/
lemma M1U_tendsto_zero_real :
    Filter.Tendsto (fun U : ℝ => M1U U) Filter.atTop (nhds 0) := by
  have hceil : Filter.Tendsto (fun U : ℝ => (⌈U⌉₊ : ℕ)) Filter.atTop Filter.atTop := tendsto_nat_ceil_atTop
  refine (M1U_tendsto_zero.comp hceil).congr' ?_
  filter_upwards with U
  simp [M1U, Nat.ceil_natCast]

/-- Main-term identity (u version): `Σ_d μ(d)[(u/d)log(u/d) − u/d] = u(log u·M_u − B_u − M_u)` -/
lemma sum_moebius_partial_main (N u : ℕ) :
    (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N),
        moebius d * ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ)))
      = (u : ℝ) * (Real.log (u : ℝ) * (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))
          - (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ))
          - (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))) := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  · rw [mul_sub, mul_sub]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hdpos : 0 < d := (Finset.mem_filter.mp hd).2.1
    have hdposR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hu0)
    have hlog : Real.log ((u : ℝ) / (d : ℝ)) = Real.log (u : ℝ) - Real.log (d : ℝ) :=
      Real.log_div (ne_of_gt huR) (ne_of_gt hdposR)
    rw [hlog]
    field_simp


/-- `Σ_{d≤U} μ(d)·(N/d) = N·Σ_{d≤U} μ(d)/d`. -/
lemma sum_moebius_ndiv (N : ℕ) :
    (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * ((N : ℝ) / (d : ℝ))) =
      (N : ℝ) * (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  ring

/-- Real-valued Stirling error bound: `|Σ_{m≤x} log m - (x log x - x)| ≤ 6(1+log x)` (for large x). -/
lemma sum_log_factorial_estimate_real :
    ∀ᶠ x : ℝ in Filter.atTop,
      |(∑ m ∈ Finset.range (⌊x⌋₊ + 1), Real.log (m : ℝ)) - (x * Real.log x - x)| ≤ 6 * (1 + Real.log x) := by
  rcases Filter.eventually_atTop.mp sum_log_factorial_estimate with ⟨N₀, hN₀⟩
  filter_upwards [Filter.eventually_ge_atTop (max 1 ((N₀ : ℝ) + 1))] with x hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hxN : (N₀ : ℝ) + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  set n : ℕ := ⌊x⌋₊ with hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    rw [hn]
    have h : (1 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff (n := 1) (by linarith : (0 : ℝ) ≤ x)).mpr (by simpa using hx1)
    exact_mod_cast h
  have hnpos : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  have hnN : N₀ ≤ n := by
    rw [hn]
    exact (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ x)).mpr (by linarith)
  have hstirl := hN₀ n hnN
  have hnx_le : (n : ℝ) ≤ x := by
    rw [hn]; exact Nat.floor_le (by linarith)
  have hnx_lt : x < (n : ℝ) + 1 := by
    rw [hn]; exact Nat.lt_floor_add_one x
  have hnm : |x - (n : ℝ)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  -- e₂ bound
  have he2 : |(n : ℝ) * Real.log (n : ℝ) - (n : ℝ) - (x * Real.log x - x)| ≤ 3 * (1 + Real.log x) := by
    have heq : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) - (x * Real.log x - x)
        = ((n : ℝ) - x) * (Real.log x - 1) + (n : ℝ) * (Real.log (n : ℝ) - Real.log x) := by ring
    rw [heq]
    have hlogx1 : |Real.log x - 1| ≤ Real.log x + 1 := by
      rw [abs_le]; constructor <;> linarith
    have h1 : |((n : ℝ) - x) * (Real.log x - 1)| ≤ Real.log x + 1 := by
      rw [abs_mul]
      calc |(n : ℝ) - x| * |Real.log x - 1| ≤ 1 * (Real.log x + 1) := by
            have hA : |(n : ℝ) - x| ≤ 1 := by rw [abs_sub_comm]; exact hnm.le
            have hB : 0 ≤ |Real.log x - 1| := abs_nonneg _
            nlinarith [hA, hB, hlogx1]
        _ = Real.log x + 1 := one_mul _
    have h3 : |(n : ℝ) * (Real.log (n : ℝ) - Real.log x)| ≤ x - (n : ℝ) := by
      have h4 : Real.log (n : ℝ) - Real.log x = - Real.log (x / (n : ℝ)) := by
        rw [Real.log_div (ne_of_gt hxpos) (by positivity : ((n : ℝ)) ≠ 0)]
        ring
      have h5' : Real.log (x / (n : ℝ)) ≤ x / (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hxpos (by positivity))
      have h6' : 0 ≤ Real.log (x / (n : ℝ)) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
        linarith
      have h7 : |(n : ℝ) * (Real.log (n : ℝ) - Real.log x)| = (n : ℝ) * Real.log (x / (n : ℝ)) := by
        rw [h4, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ)), abs_of_nonneg h6']
      rw [h7]
      calc (n : ℝ) * Real.log (x / (n : ℝ)) ≤ (n : ℝ) * (x / (n : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left h5' (by positivity)
        _ = x - (n : ℝ) := by field_simp
    calc |((n : ℝ) - x) * (Real.log x - 1) + (n : ℝ) * (Real.log (n : ℝ) - Real.log x)|
        ≤ |((n : ℝ) - x) * (Real.log x - 1)| + |(n : ℝ) * (Real.log (n : ℝ) - Real.log x)| := abs_add_le _ _
      _ ≤ (Real.log x + 1) + (x - (n : ℝ)) := by linarith [h1, h3]
      _ ≤ 3 * (1 + Real.log x) := by linarith [hnx_le]
  calc |(∑ m ∈ Finset.range (n + 1), Real.log (m : ℝ)) - (x * Real.log x - x)|
      ≤ |(∑ m ∈ Finset.range (n + 1), Real.log (m : ℝ)) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))| +
        |((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) - (x * Real.log x - x)| := abs_sub_le _ _ _
    _ ≤ 3 * (1 + Real.log (n : ℝ)) + 3 * (1 + Real.log x) := by linarith [hstirl, he2]
    _ ≤ 6 * (1 + Real.log x) := by
        have h1 : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hnx_le
        linarith

/-- Stirling discrepancy between integer division and real division: `n = N/d`, `x = N/d` (real),
`|n log n - n - (x log x - x)| ≤ 3(1+log x)`. -/
lemma stirling_nat_real_deviation (N d : ℕ) (hd : 0 < d) (hNd : d ≤ N) :
    |((N / d : ℕ) : ℝ) * Real.log ((N / d : ℕ) : ℝ) - ((N / d : ℕ) : ℝ) -
        ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ))| ≤
      3 * (1 + Real.log ((N : ℝ) / (d : ℝ))) := by
  set n : ℕ := N / d with hn
  set x : ℝ := (N : ℝ) / (d : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by
    rw [hx]
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    simpa using hNd
  have hxpos : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hnpos : 0 < n := by
    rw [hn]; exact Nat.div_pos hNd hd
  have hnx_le : (n : ℝ) ≤ x := by
    rw [hn, hx]; exact Nat.cast_div_le
  have hnx_lt : x < (n : ℝ) + 1 := by
    rw [hn, hx]
    rw [div_lt_iff₀ (by exact_mod_cast hd)]
    have hk : N / d < N / d + 1 := Nat.lt_succ_self _
    have h : N < (N / d + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp hk
    calc (N : ℝ) < (((N / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast h
      _ = ((N / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by push_cast; ring
      _ = (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by ring
  have hnm : |x - (n : ℝ)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have heq : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) - (x * Real.log x - x)
      = ((n : ℝ) - x) * (Real.log x - 1) + (n : ℝ) * (Real.log (n : ℝ) - Real.log x) := by ring
  rw [heq]
  have hlogx1 : |Real.log x - 1| ≤ Real.log x + 1 := by
    rw [abs_le]; constructor <;> linarith
  have h1 : |((n : ℝ) - x) * (Real.log x - 1)| ≤ Real.log x + 1 := by
    rw [abs_mul]
    calc |(n : ℝ) - x| * |Real.log x - 1| ≤ 1 * (Real.log x + 1) := by
          have hA : |(n : ℝ) - x| ≤ 1 := by rw [abs_sub_comm]; exact hnm.le
          have hB : 0 ≤ |Real.log x - 1| := abs_nonneg _
          nlinarith [hA, hB, hlogx1]
      _ = Real.log x + 1 := one_mul _
  have h3 : |(n : ℝ) * (Real.log (n : ℝ) - Real.log x)| ≤ x - (n : ℝ) := by
    have h4 : Real.log (n : ℝ) - Real.log x = - Real.log (x / (n : ℝ)) := by
      rw [Real.log_div (ne_of_gt hxpos) (by positivity : ((n : ℝ)) ≠ 0)]
      ring
    have h5' : Real.log (x / (n : ℝ)) ≤ x / (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hxpos (by positivity))
    have h6' : 0 ≤ Real.log (x / (n : ℝ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
      linarith
    have h7 : |(n : ℝ) * (Real.log (n : ℝ) - Real.log x)| = (n : ℝ) * Real.log (x / (n : ℝ)) := by
      rw [h4, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ)), abs_of_nonneg h6']
    rw [h7]
    calc (n : ℝ) * Real.log (x / (n : ℝ)) ≤ (n : ℝ) * (x / (n : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left h5' (by positivity)
      _ = x - (n : ℝ) := by field_simp
  calc |((n : ℝ) - x) * (Real.log x - 1) + (n : ℝ) * (Real.log (n : ℝ) - Real.log x)|
      ≤ |((n : ℝ) - x) * (Real.log x - 1)| + |(n : ℝ) * (Real.log (n : ℝ) - Real.log x)| := abs_add_le _ _
    _ ≤ (Real.log x + 1) + (x - (n : ℝ)) := by linarith [h1, h3]
    _ ≤ 3 * (1 + Real.log x) := by linarith [hnx_le]

/-- `N/d` (ℕ division) equals `⌊N/d⌋` (real floor). -/
lemma nat_div_eq_floor_div (N d : ℕ) (hd : 0 < d) :
    N / d = ⌊(N : ℝ) / (d : ℝ)⌋₊ := by
  have hx0 : (0 : ℝ) ≤ (N : ℝ) / (d : ℝ) := by positivity
  have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
  have h2 : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hd)]
    have hk : N / d < N / d + 1 := Nat.lt_succ_self _
    have h : N < (N / d + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp hk
    calc (N : ℝ) < (((N / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast h
      _ = ((N / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by push_cast; ring
      _ = (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by ring
  exact ((Nat.floor_eq_iff hx0).mpr ⟨h1, h2⟩).symm

/-- `U(1+log N)/N → 0`. -/
lemma vaughanU_mul_one_add_log_div :
    Filter.Tendsto (fun N : ℕ => vaughanU N * (1 + Real.log (N : ℝ)) / (N : ℝ)) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL1 : Filter.Tendsto (fun L : ℝ => Real.exp (-L / 2)) Filter.atTop (nhds 0) := by
    have hLhalf : Filter.Tendsto (fun L : ℝ => L / 2) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [Filter.eventually_ge_atTop (2 * b)] with L hL
      linarith
    have h : Filter.Tendsto (fun L : ℝ => Real.exp (L / 2)) Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp hLhalf
    have hthis : Filter.Tendsto (fun L : ℝ => (Real.exp (L / 2))⁻¹) Filter.atTop (nhds 0) := by
      have hcomp := tendsto_inv_atTop_zero.comp h
      simpa only [Function.comp_def] using hcomp
    refine hthis.congr' ?_
    filter_upwards with L
    rw [← Real.exp_neg]
    congr 1
    ring
  have hL2 : Filter.Tendsto (fun L : ℝ => L * Real.exp (-L / 2)) Filter.atTop (nhds 0) := by
    have hs : (0 : ℝ) < 1 / 2 := by norm_num
    have hlittle : (fun L : ℝ => L ^ (1 : ℝ)) =o[Filter.atTop] (fun L : ℝ => Real.exp ((1 / 2) * L)) :=
      isLittleO_rpow_exp_pos_mul_atTop 1 hs
    have hdiv := hlittle.tendsto_div_nhds_zero
    refine hdiv.congr' ?_
    filter_upwards with L
    rw [Real.rpow_one, div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    ring
  have hcore : Filter.Tendsto (fun L : ℝ => (1 + L) * Real.exp (-L / 2)) Filter.atTop (nhds 0) := by
    have h := hL1.add hL2
    simpa [add_mul, one_mul] using h
  refine squeeze_zero' ?_ ?_ (hcore.comp hlog)
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    apply div_nonneg
    · exact mul_nonneg (Real.sqrt_nonneg _) (by positivity)
    · positivity
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hN0 : 0 < N := by omega
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN0
    have hLpos : 0 < Real.log (N : ℝ) := by
      have hN1 : (1 : ℕ) < N := by omega
      exact Real.log_pos (by exact_mod_cast hN1 : (1 : ℝ) < (N : ℝ))
    have hL1le : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have hlog3 : 1 < Real.log 3 := by nlinarith [Real.log_three_gt_d9]
      exact le_trans hlog3.le (Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hN : (3 : ℝ) ≤ (N : ℝ)))
    have hvc : vaughanU N = Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2) := by
      unfold vaughanU arcCutoff
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 1
      ring
    have hexpN : Real.exp (Real.log (N : ℝ)) = (N : ℝ) := Real.exp_log hNpos
    have hquarter_le : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2 ≤ Real.log (N : ℝ) / 2 := by
      have h2 : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1le (by norm_num : (1 : ℝ) / 4 ≤ 1)
      rw [Real.rpow_one] at h2
      linarith
    calc vaughanU N * (1 + Real.log (N : ℝ)) / (N : ℝ)
        = (1 + Real.log (N : ℝ)) * (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2) / Real.exp (Real.log (N : ℝ))) := by
            rw [hvc, hexpN]; ring
      _ = (1 + Real.log (N : ℝ)) * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2 - Real.log (N : ℝ)) := by
            rw [← Real.exp_sub]
      _ ≤ (1 + Real.log (N : ℝ)) * Real.exp (-Real.log (N : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            linarith

/-- `U/N → 0`. -/
lemma vaughanU_div_N_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => vaughanU N / (N : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ vaughanU_mul_one_add_log_div
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hU : 0 ≤ vaughanU N := Real.sqrt_nonneg _
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hU : 0 ≤ vaughanU N := Real.sqrt_nonneg _
    calc vaughanU N / (N : ℝ) ≤ vaughanU N * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
          nlinarith

/-- Eventually `U·X ≤ N` (X fixed, X ≥ 0). -/
lemma vaughanU_mul_eventually_le (X : ℝ) (hX : 0 ≤ X) :
    ∀ᶠ N : ℕ in Filter.atTop, vaughanU N * X ≤ (N : ℝ) := by
  have hc : Filter.Tendsto (fun N : ℕ => vaughanU N / (N : ℝ) * X) Filter.atTop (nhds 0) := by
    have h := vaughanU_div_N_tendsto_zero.const_mul X
    simpa [mul_comm] using h
  have hlt : ∀ᶠ N : ℕ in Filter.atTop, vaughanU N / (N : ℝ) * X < 1 :=
    (tendsto_order.mp hc).2 1 (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hlt, Filter.eventually_ge_atTop 1] with N hltN hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [div_mul_eq_mul_div, div_lt_one hNpos] at hltN
  linarith

/-- Single-term Stirling error bound (real `x = N/d ≥ X₀`). -/
lemma stirling_term_bound (X₀ : ℝ)
    (hX₀ : ∀ x : ℝ, X₀ ≤ x →
      |(∑ m ∈ Finset.range (⌊x⌋₊ + 1), Real.log (m : ℝ)) - (x * Real.log x - x)| ≤ 6 * (1 + Real.log x))
    (N d : ℕ) (hd : 0 < d) (hxge : X₀ ≤ (N : ℝ) / (d : ℝ)) :
    |(∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)) -
        ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ))| ≤
      6 * (1 + Real.log ((N : ℝ) / (d : ℝ))) := by
  have hreal := hX₀ _ hxge
  rwa [← nat_div_eq_floor_div N d hd] at hreal


open Filter in
/-- `M₁(U(N)) → 0` -/
lemma M1U_vaughan_tendsto : Filter.Tendsto (fun N : ℕ => M1U (vaughanU N)) Filter.atTop (nhds 0) :=
  M1U_tendsto_zero_real.comp vaughanU_tendsto
/-- `Σ_{d≤U(N)} μ(d) log d/d → −1` -/
lemma moebius_log_div_vaughan_tendsto :
    Filter.Tendsto (fun N : ℕ => ∑ d ∈ Finset.Icc 1 ⌈vaughanU N⌉₊, moebius d * Real.log (d : ℝ) / (d : ℝ)) Filter.atTop (nhds (-1)) := by
  have h1 : Filter.Tendsto (fun N : ℕ => (⌈vaughanU N⌉₊ : ℕ)) Filter.atTop Filter.atTop :=
    tendsto_nat_ceil_atTop.comp vaughanU_tendsto
  exact moebius_log_div_sum_tendsto.comp h1

lemma sum_vaughanLambda1_partial (N u : ℕ) :
    (∑ n ∈ Finset.range (u + 1), vaughanLambda1 N n) =
      ∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N),
        moebius d * (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ)) := by
  have hvam : ∀ n : ℕ,
      vaughanLambda1 N n = ∑ d ∈ n.divisors, (if (d : ℝ) ≤ vaughanU N then moebius d * Real.log ((n / d : ℕ) : ℝ) else 0) := by
    intro n
    unfold vaughanLambda1
    by_cases hn0 : n = 0
    · subst hn0; simp [Nat.mem_divisors]
    · rw [show (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ (d : ℝ) ≤ vaughanU N) = ((Finset.range (n + 1)).filter (fun d : ℕ => d ∣ n)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N) from by
        ext d; simp [and_comm, and_assoc, and_left_comm]]
      rw [Nat.filter_dvd_eq_divisors hn0]
      rw [Finset.sum_filter]
  simp_rw [hvam]
  rw [sum_divisors_swap u (fun d m => if (d : ℝ) ≤ vaughanU N then moebius d * Real.log (m : ℝ) else 0)]
  simp_rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  by_cases hdpos : 0 < d
  · by_cases hdU : (d : ℝ) ≤ vaughanU N
    · rw [if_pos hdpos, if_pos (by constructor <;> assumption)]
      simp [hdU, Finset.mul_sum]
    · rw [if_pos hdpos, if_neg (by intro h; exact hdU h.2)]
      simp [hdU]
  · rw [if_neg hdpos, if_neg (by intro h; exact hdpos h.1)]


/-- **Stirling decomposition of the Λ₁ partial sum** (error bound):
    `Σ_{n≤u}Λ₁ = Σ_d μ(d)[(u/d)log(u/d) − u/d] + E`,`|E| ≤ 6·U·(1+log(u+2))` -/
lemma sum_vaughanLambda1_partial_stirling (X₀ : ℝ) (hX₀1 : 1 ≤ X₀)
    (hX₀ : ∀ x : ℝ, X₀ ≤ x →
      |(∑ m ∈ Finset.range (⌊x⌋₊ + 1), Real.log (m : ℝ)) - (x * Real.log x - x)| ≤ 6 * (1 + Real.log x)) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ u : ℕ, ⌈X₀ * vaughanU N⌉₊ ≤ u → u ≤ N →
      |(∑ n ∈ Finset.range (u + 1), vaughanLambda1 N n)
        - (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N),
            moebius d * ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ)))| ≤
        12 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) := by
  have hX₀_nonneg : (0:ℝ) ≤ X₀ := by linarith
  filter_upwards [Filter.Eventually.of_forall vaughanU_nonneg] with N hU
  intro u hu hNu
  have hU1 : (1:ℝ) ≤ vaughanU N := by
    rw [vaughanU]
    exact Real.one_le_sqrt.mpr (paramP_ge_one N)
  have hupos : (0:ℝ) < (u:ℝ) := by
    have h2 : (1:ℝ) ≤ X₀ * vaughanU N := by nlinarith [hX₀1, hU1]
    have h4 : (1:ℕ) ≤ ⌈X₀ * vaughanU N⌉₊ := Nat.ceil_pos.mpr (by linarith)
    have h5 : (1:ℕ) ≤ u := le_trans h4 hu
    exact_mod_cast h5
  rw [sum_vaughanLambda1_partial N u]
  set S : Finset ℕ := (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N) with hS
  have hterm : ∀ d ∈ S,
      |(∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ))
        - ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ))| ≤
        6 * (1 + Real.log ((u : ℝ) + 2)) := by
    intro d hd
    obtain ⟨hdpos, hdU⟩ := (Finset.mem_filter.mp hd).2
    have hdposR : (0:ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hUpos : (0:ℝ) < vaughanU N := by
      have : (0:ℝ) < (d : ℝ) := hdposR
      linarith
    have hXuR : X₀ * vaughanU N ≤ (u : ℝ) := by
      have h3 : (⌈X₀ * vaughanU N⌉₊ : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      exact le_trans (Nat.le_ceil _) h3
    have hX₀le : X₀ ≤ (u : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdposR]
      calc X₀ * (d : ℝ) ≤ X₀ * vaughanU N := by
            apply mul_le_mul_of_nonneg_left hdU hX₀_nonneg
        _ ≤ (u : ℝ) := hXuR
    have hlogle : Real.log ((u : ℝ) / (d : ℝ)) ≤ Real.log ((u : ℝ) + 2) := by
      apply Real.log_le_log (by positivity : (0:ℝ) < (u:ℝ) / (d:ℝ))
      rw [div_le_iff₀ hdposR]
      nlinarith [hdposR, show (1:ℝ) ≤ (d:ℝ) from by exact_mod_cast hdpos]
    have hL0 : (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ))
        = ∑ m ∈ Finset.range (u / d + 1), Real.log (m : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      by_cases hm0 : 0 < m
      · simp [hm0]
      · simp only [hm0, if_false]
        rw [show m = 0 from by omega]
        simp
    rw [hL0]
    have h := hX₀ ((u : ℝ) / (d : ℝ)) hX₀le
    rw [← nat_div_eq_floor_div u d hdpos] at h
    calc _ ≤ 6 * (1 + Real.log ((u : ℝ) / (d : ℝ))) := h
      _ ≤ 6 * (1 + Real.log ((u : ℝ) + 2)) := by linarith
  have hmain : (∑ d ∈ S, moebius d * (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ)))
      = (∑ d ∈ S, moebius d * ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ)))
        + (∑ d ∈ S, moebius d * ((∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ))
            - ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ)))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd; ring
  rw [hmain]
  have hcancel : (∑ d ∈ S, moebius d * ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ)))
      + (∑ d ∈ S, moebius d * ((∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ))
          - ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ))))
      - (∑ d ∈ S, moebius d * ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ)))
      = (∑ d ∈ S, moebius d * ((∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ))
          - ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ)))) := by ring
  rw [hcancel]
  calc |∑ d ∈ S, moebius d * ((∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ))
          - ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ)))|
      ≤ ∑ d ∈ S, |moebius d * ((∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ))
          - ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ S, 6 * (1 + Real.log ((u : ℝ) + 2)) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [abs_mul]
        have hmu : |moebius d| ≤ 1 := by
          unfold moebius
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have h1 := hterm d hd
        calc |moebius d| * |((∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ))
              - ((u : ℝ) / (d : ℝ) * Real.log ((u : ℝ) / (d : ℝ)) - (u : ℝ) / (d : ℝ)))|
            ≤ 1 * (6 * (1 + Real.log ((u : ℝ) + 2))) := mul_le_mul hmu h1 (abs_nonneg _) (by norm_num)
          _ = 6 * (1 + Real.log ((u : ℝ) + 2)) := by ring
    _ = (S.card : ℝ) * (6 * (1 + Real.log ((u : ℝ) + 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * vaughanU N * (6 * (1 + Real.log ((u : ℝ) + 2))) := by
        have hcard : (S.card : ℝ) ≤ 2 * vaughanU N := by
          have h1 : S.card ≤ ⌊vaughanU N⌋₊ + 1 := by
            have h2 : S ⊆ Finset.range (⌊vaughanU N⌋₊ + 1) := by
              intro d hd
              obtain ⟨-, hdpos, hdU⟩ := Finset.mem_filter.mp hd
              rw [Finset.mem_range]
              have h3 : d ≤ ⌊vaughanU N⌋₊ := Nat.le_floor (by exact_mod_cast hdU)
              omega
            have h3 := Finset.card_le_card h2
            rwa [Finset.card_range] at h3
          have h2 : ((⌊vaughanU N⌋₊ : ℕ) : ℝ) + 1 ≤ 2 * vaughanU N := by
            have h3 : ((⌊vaughanU N⌋₊ : ℕ) : ℝ) ≤ vaughanU N := Nat.floor_le (by linarith : (0:ℝ) ≤ vaughanU N)
            have h4 : (1:ℝ) ≤ vaughanU N := hU1
            linarith
          calc (S.card : ℝ) ≤ ((⌊vaughanU N⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast h1
            _ ≤ 2 * vaughanU N := h2
        have hlog2 : (0:ℝ) ≤ 1 + Real.log ((u:ℝ)+2) := by
          have h0 : (0:ℝ) ≤ Real.log ((u:ℝ)+2) := Real.log_nonneg (by linarith)
          linarith
        nlinarith [hcard, hlog2]
    _ = 12 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) := by ring


/-- **Main-term form of the Λ₁ partial sum**: combine the Stirling decomposition with the main-term identity -/
lemma sum_vaughanLambda1_partial_main_form (X₀ : ℝ) (hX₀1 : 1 ≤ X₀)
    (hX₀ : ∀ x : ℝ, X₀ ≤ x →
      |(∑ m ∈ Finset.range (⌊x⌋₊ + 1), Real.log (m : ℝ)) - (x * Real.log x - x)| ≤ 6 * (1 + Real.log x)) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ u : ℕ, ⌈X₀ * vaughanU N⌉₊ ≤ u → u ≤ N →
      ∃ E : ℝ, |E| ≤ 12 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) ∧
        (∑ n ∈ Finset.range (u + 1), vaughanLambda1 N n)
          = (u : ℝ) * (Real.log (u : ℝ) *
              (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))
            - (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ))
            - (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))) + E := by
  filter_upwards [sum_vaughanLambda1_partial_stirling X₀ hX₀1 hX₀] with N hN
  intro u hu hNu
  have h := hN u hu hNu
  -- h: |ΣΛ₁ - Σ_d μ(d)main| ≤ 12*U*(1+log(u+2))
  rw [sum_moebius_partial_main N u] at h
  refine ⟨(∑ n ∈ Finset.range (u + 1), vaughanLambda1 N n)
      - (u : ℝ) * (Real.log (u : ℝ) *
          (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))
        - (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ))
        - (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))), ?_, ?_⟩
  · exact h
  · ring

lemma sum_vaughanLambda1_decomp :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ E : ℝ,
        (∑ n ∈ Finset.range (N + 1), vaughanLambda1 N n) =
          (N : ℝ) * (Real.log (N : ℝ) * (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))) + E ∧
        |E| ≤ (((Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)).card : ℝ) * (6 * (1 + Real.log (N : ℝ))) := by
  rcases Filter.eventually_atTop.mp sum_log_factorial_estimate_real with ⟨X₀, hX₀⟩
  set X₁ : ℝ := max X₀ 0 with hX₁
  have hX₁0 : 0 ≤ X₁ := le_max_right _ _
  have hX₀le : X₀ ≤ X₁ := by rw [hX₁]; exact le_max_left _ _
  have hX₀' : ∀ x : ℝ, X₁ ≤ x → |(∑ m ∈ Finset.range (⌊x⌋₊ + 1), Real.log (m : ℝ)) - (x * Real.log x - x)| ≤ 6 * (1 + Real.log x) :=
    fun x hx => hX₀ x (le_trans hX₀le hx)
  filter_upwards [vaughanU_mul_eventually_le X₁ hX₁0, Filter.eventually_ge_atTop 3] with N hUNN hN
  set S : Finset ℕ := (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N) with hS
  have hfilt : ∀ d : ℕ, (∑ m ∈ (Finset.range (N / d + 1)).filter (fun m => 0 < m), Real.log (m : ℝ)) = ∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ) := by
    intro d
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases hm : 0 < m
    · simp [hm]
    · have hm0 : m = 0 := by omega
      subst hm0
      simp
  have hterm : ∀ d ∈ S, |(∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)) - ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ))| ≤ 6 * (1 + Real.log (N : ℝ)) := by
    intro d hd
    rw [hS, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdmem, hdpos, hdU⟩ := hd
    have hdN : d ≤ N := by omega
    have hdpos' : 0 < d := hdpos
    have hxge : X₁ ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hdpos')]
      calc X₁ * (d : ℝ) ≤ X₁ * vaughanU N := mul_le_mul_of_nonneg_left hdU hX₁0
        _ = vaughanU N * X₁ := by ring
        _ ≤ (N : ℝ) := hUNN
    have htb := stirling_term_bound X₁ hX₀' N d hdpos' hxge
    have hlog_le : Real.log ((N : ℝ) / (d : ℝ)) ≤ Real.log (N : ℝ) := by
      apply Real.log_le_log
      · positivity
      · rw [div_le_iff₀ (by exact_mod_cast hdpos')]
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdpos'
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
        nlinarith
    calc |(∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)) - ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ))|
        ≤ 6 * (1 + Real.log ((N : ℝ) / (d : ℝ))) := htb
      _ ≤ 6 * (1 + Real.log (N : ℝ)) := by linarith
  set E : ℝ := ∑ d ∈ S, moebius d * ((∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)) - ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ))) with hE
  set M : ℝ := ∑ d ∈ S, moebius d / (d : ℝ) with hM
  set B : ℝ := ∑ d ∈ S, moebius d * Real.log (d : ℝ) / (d : ℝ) with hB
  have hmain : (∑ d ∈ S, moebius d * ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ))) = (N : ℝ) * (Real.log (N : ℝ) * M - B - M) := by
    have h1 : (∑ d ∈ S, moebius d * ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ)))
        = (∑ d ∈ S, moebius d * ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)))) - (∑ d ∈ S, moebius d * ((N : ℝ) / (d : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    rw [h1]
    have h2 : (∑ d ∈ S, moebius d * ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)))) = (N : ℝ) * Real.log (N : ℝ) * M - (N : ℝ) * B := by
      rw [hS, hM, hB]
      exact sum_moebius_ndiv_log_ndiv N
    have h3 : (∑ d ∈ S, moebius d * ((N : ℝ) / (d : ℝ))) = (N : ℝ) * M := by
      rw [hS, hM]
      exact sum_moebius_ndiv N
    rw [h2, h3]
    ring
  refine ⟨E, ?_, ?_⟩
  · rw [hE, sum_vaughanLambda1_swap N, hS]
    simp_rw [hfilt]
    rw [show (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * (∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)))
        = (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ)))
          + (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * ((∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)) - ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ)))) from by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      ring]
    rw [hmain]
  · rw [hE]
    calc |∑ d ∈ S, moebius d * ((∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)) - ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ)))|
        ≤ ∑ d ∈ S, |moebius d * ((∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)) - ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ S, |((∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)) - ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ)))| := by
          apply Finset.sum_le_sum
          intro d hd
          rw [abs_mul]
          calc |moebius d| * |((∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)) - ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ)))| ≤ 1 * |((∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)) - ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ)))| := by
                apply mul_le_mul_of_nonneg_right (moebius_abs_le_one d) (abs_nonneg _)
            _ = |((∑ m ∈ Finset.range (N / d + 1), Real.log (m : ℝ)) - ((N : ℝ) / (d : ℝ) * Real.log ((N : ℝ) / (d : ℝ)) - (N : ℝ) / (d : ℝ)))| := one_mul _
      _ ≤ ∑ d ∈ S, 6 * (1 + Real.log (N : ℝ)) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (6 * (1 + Real.log (N : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- `(1+log N)/N → 0` (squeezed from `U(1+log N)/N → 0` with `U ≥ 1`). -/
lemma log_plus_one_div_N_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => (1 + Real.log (N : ℝ)) / (N : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_ vaughanU_mul_one_add_log_div
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hU1 : (1 : ℝ) ≤ vaughanU N := by
      unfold vaughanU
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (arcCutoff_ge_one N (by omega))
    have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hN0 : 0 ≤ (N : ℝ) := by positivity
    apply div_le_div_of_nonneg_right _ hN0
    nlinarith

/-- Lemma 15.7a: `Σ_{n≤N} Λ₁(n) = N + o(N)`. -/
lemma sum_vaughanLambda1_eq :
    Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range (N + 1), vaughanLambda1 N n) / (N : ℝ)) Filter.atTop (nhds 1) := by
  have hU := vaughanU_tendsto
  have hM1 : Filter.Tendsto (fun N : ℕ => M1U (vaughanU N)) Filter.atTop (nhds 0) :=
    M1U_tendsto_zero_real.comp hU
  have hmu : Filter.Tendsto (fun N : ℕ => ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ)) Filter.atTop (nhds (-1)) := by
    have hfloor : Filter.Tendsto (fun N : ℕ => (⌊vaughanU N⌋₊ : ℕ)) Filter.atTop Filter.atTop :=
      tendsto_nat_floor_atTop.comp vaughanU_tendsto
    have h := moebius_log_div_sum_tendsto.comp hfloor
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hnonneg : 0 ≤ vaughanU N := by unfold vaughanU; exact Real.sqrt_nonneg (arcCutoff N)
    have harcN : arcCutoff N ≤ (N : ℝ) := arcCutoff_le_N N hN
    have hUN : vaughanU N ≤ (N : ℝ) := by
      unfold vaughanU
      have hsqrt : Real.sqrt (arcCutoff N) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt harcN
      have hsqrtN : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 3) hN)
        rw [Real.sqrt_le_left (by exact_mod_cast (Nat.zero_le N))]
        nlinarith [hN1]
      exact le_trans hsqrt hsqrtN
    have hfloorN : (⌊vaughanU N⌋₊ : ℕ) ≤ N := Nat.floor_le_of_le hUN
    change (∑ d ∈ Finset.Icc 1 (⌊vaughanU N⌋₊ : ℕ), moebius d * Real.log (d : ℝ) / (d : ℝ)) =
      (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ))
    rw [show (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N) = Finset.Icc 1 (⌊vaughanU N⌋₊) by
      ext d
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · intro h
        refine ⟨Nat.succ_le_iff.mpr h.2.1, Nat.le_floor (by exact_mod_cast h.2.2)⟩
      · intro h
        refine ⟨Nat.lt_succ_of_le (le_trans h.2 hfloorN), Nat.pos_of_ne_zero (by omega : d ≠ 0), (Nat.le_floor_iff hnonneg).mp h.2⟩]
  have hM1fast : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) * M1U (vaughanU N)) Filter.atTop (nhds 0) := by
    rcases pnt_effective with ⟨c, hc, hψ, hθ, hM⟩
    rcases hM with ⟨C, x₀, hC, hM⟩
    have hfrac := axer_FracSum_bound c C hc hC x₀ hM
    rcases Filter.eventually_atTop.mp hfrac with ⟨N₀, hN₀⟩
    have hgrowth : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) *
        ((1 : ℝ) / (⌈vaughanU N⌉₊ : ℝ) + (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) / (⌈vaughanU N⌉₊ : ℝ) +
          8 * (C + 1) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ))) * (1 + Real.log (⌈vaughanU N⌉₊ : ℝ)))) Filter.atTop (nhds 0) := by
      have hUdiv : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (⌈vaughanU N⌉₊ : ℝ)) Filter.atTop (nhds 0) := by
        have hcomp : Filter.Tendsto (fun N : ℕ => (Real.log (vaughanU N)) ^ 4 / vaughanU N) Filter.atTop (nhds 0) := by
          have hs : (0 : ℝ) < (1 : ℝ) := by norm_num
          exact ((isLittleO_log_rpow_rpow_atTop 4 hs).tendsto_div_nhds_zero.comp vaughanU_tendsto).congr' (by
            filter_upwards with N
            simp [Real.rpow_one])
        have hmain : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / vaughanU N) Filter.atTop (nhds 0) := by
          have hmain16 : Filter.Tendsto (fun N : ℕ => 16 * ((Real.log (vaughanU N)) ^ 4 / vaughanU N)) Filter.atTop (nhds 0) := by
            simpa [mul_zero] using (hcomp.const_mul 16)
          refine hmain16.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop 1] with N hN
          have hUpos : 0 < vaughanU N := by unfold vaughanU; exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
          have hlogU : Real.log (vaughanU N) = (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2 := by
            unfold vaughanU arcCutoff
            rw [Real.log_sqrt (by positivity), Real.log_exp]
          have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (le_of_lt hN))
          have hpow : ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2) ^ 4 = Real.log (N : ℝ) / 16 := by
            rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hlogN]
            norm_num
          rw [hlogU, hpow]
          ring
        refine squeeze_zero' ?_ ?_ hmain
        · filter_upwards [Filter.eventually_gt_atTop 1] with N hN
          have hceilpos : 0 < (⌈vaughanU N⌉₊ : ℝ) := by
            have hUpos : 0 < vaughanU N := by unfold vaughanU; exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
            exact lt_of_lt_of_le hUpos (Nat.le_ceil (vaughanU N))
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (le_of_lt hN))) (le_of_lt hceilpos)
        · filter_upwards [Filter.eventually_gt_atTop 1] with N hN
          have hUpos : 0 < vaughanU N := by unfold vaughanU; exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
          have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (le_of_lt hN))
          exact mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (lt_of_lt_of_le hUpos (Nat.le_ceil (vaughanU N))) hUpos).mpr (Nat.le_ceil (vaughanU N)))
            hlogN
      have h1 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) * ((1 : ℝ) / (⌈vaughanU N⌉₊ : ℝ))) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using hUdiv
      have h2 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) * ((Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) / (⌈vaughanU N⌉₊ : ℝ))) Filter.atTop (nhds 0) := by
        have hsqrtU : Filter.Tendsto (fun N : ℕ => Real.sqrt (vaughanU N)) Filter.atTop Filter.atTop :=
          Real.tendsto_sqrt_atTop.comp vaughanU_tendsto
        have hmain : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / Real.sqrt (vaughanU N)) Filter.atTop (nhds 0) := by
          have hs : (0 : ℝ) < (1 : ℝ) := by norm_num
          have hcomp : Filter.Tendsto (fun N : ℕ => (Real.log (Real.sqrt (vaughanU N))) ^ 4 / Real.sqrt (vaughanU N)) Filter.atTop (nhds 0) :=
            ((isLittleO_log_rpow_rpow_atTop 4 hs).tendsto_div_nhds_zero.comp hsqrtU).congr' (by
              filter_upwards with N
              simp [Real.rpow_one])
          have hmain256 : Filter.Tendsto (fun N : ℕ => 256 * ((Real.log (Real.sqrt (vaughanU N))) ^ 4 / Real.sqrt (vaughanU N))) Filter.atTop (nhds 0) := by
            simpa [mul_zero] using (hcomp.const_mul 256)
          refine hmain256.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop 1] with N hN
          have hlogsqrt : Real.log (Real.sqrt (vaughanU N)) = (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 4 := by
            unfold vaughanU arcCutoff
            rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_exp]
            ring
          have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (le_of_lt hN))
          have hpow : ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 4) ^ 4 = Real.log (N : ℝ) / 256 := by
            rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hlogN]
            norm_num
          rw [hlogsqrt, hpow]
          ring
        refine squeeze_zero' ?_ ?_ hmain
        · filter_upwards [Filter.eventually_gt_atTop 1] with N hN
          have hceilpos : 0 < (⌈vaughanU N⌉₊ : ℝ) := by
            have hUpos : 0 < vaughanU N := by unfold vaughanU; exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
            exact lt_of_lt_of_le hUpos (Nat.le_ceil (vaughanU N))
          have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (le_of_lt hN))
          exact mul_nonneg hlogN0 (div_nonneg (Nat.cast_nonneg (Nat.sqrt (⌈vaughanU N⌉₊))) (le_of_lt hceilpos))
        · filter_upwards [Filter.eventually_gt_atTop 1] with N hN
          have hUpos : 0 < vaughanU N := by unfold vaughanU; exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
          have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (le_of_lt hN))
          have hceilnonneg : 0 ≤ (⌈vaughanU N⌉₊ : ℝ) := by exact_mod_cast (Nat.zero_le (⌈vaughanU N⌉₊))
          have hsqrt_le : (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) ≤ Real.sqrt (⌈vaughanU N⌉₊ : ℝ) := Nat_sqrt_le_real_sqrt (⌈vaughanU N⌉₊)
          have hdiv_le : (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) / (⌈vaughanU N⌉₊ : ℝ) ≤ Real.sqrt (⌈vaughanU N⌉₊ : ℝ) / (⌈vaughanU N⌉₊ : ℝ) :=
            div_le_div_of_nonneg_right hsqrt_le hceilnonneg
          have hceilposR : 0 < (⌈vaughanU N⌉₊ : ℝ) := by
            exact lt_of_lt_of_le hUpos (Nat.le_ceil (vaughanU N))
          have hsqrt_eq : Real.sqrt (⌈vaughanU N⌉₊ : ℝ) / (⌈vaughanU N⌉₊ : ℝ) = 1 / Real.sqrt (⌈vaughanU N⌉₊ : ℝ) := by
            field_simp [ne_of_gt hceilposR, ne_of_gt (Real.sqrt_pos_of_pos hceilposR)]
            rw [Real.sq_sqrt hceilnonneg]
          have hsqrtmono : 1 / Real.sqrt (⌈vaughanU N⌉₊ : ℝ) ≤ 1 / Real.sqrt (vaughanU N) := by
            have hsqrtle : Real.sqrt (vaughanU N) ≤ Real.sqrt (⌈vaughanU N⌉₊ : ℝ) :=
              Real.sqrt_le_sqrt (Nat.le_ceil (vaughanU N))
            rw [one_div, one_div]
            exact (inv_le_inv₀ (Real.sqrt_pos_of_pos hceilposR) (Real.sqrt_pos_of_pos hUpos)).mpr hsqrtle
          calc
            Real.log (N : ℝ) * ((Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) / (⌈vaughanU N⌉₊ : ℝ))
                ≤ Real.log (N : ℝ) * (Real.sqrt (⌈vaughanU N⌉₊ : ℝ) / (⌈vaughanU N⌉₊ : ℝ)) := mul_le_mul_of_nonneg_left hdiv_le hlogN
            _ = Real.log (N : ℝ) * (1 / Real.sqrt (⌈vaughanU N⌉₊ : ℝ)) := by rw [hsqrt_eq]
            _ ≤ Real.log (N : ℝ) * (1 / Real.sqrt (vaughanU N)) := mul_le_mul_of_nonneg_left hsqrtmono hlogN
            _ = Real.log (N : ℝ) / Real.sqrt (vaughanU N) := by
              field_simp [ne_of_gt (Real.sqrt_pos_of_pos hUpos)]
      have h3 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) * (8 * (C + 1) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ))) * (1 + Real.log (⌈vaughanU N⌉₊ : ℝ)))) Filter.atTop (nhds 0) := by
        have hc4 : (0 : ℝ) < c / 4 := by linarith
        -- fast-decay core
        have hfast : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2 * Real.exp (-(c / 4) * (Real.log (N : ℝ)) ^ (1 / 8 : ℝ))) Filter.atTop (nhds 0) := by
          have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
            Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
          have hx : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (1 / 8 : ℝ)) Filter.atTop Filter.atTop :=
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hlog
          have hlittle : (fun N : ℕ => ((Real.log (N : ℝ)) ^ (1 / 8 : ℝ)) ^ (16 : ℝ)) =o[Filter.atTop] (fun N : ℕ => Real.exp ((c / 4) * ((Real.log (N : ℝ)) ^ (1 / 8 : ℝ)))) :=
            (isLittleO_rpow_exp_pos_mul_atTop 16 hc4).comp_tendsto hx
          have hdiv := hlittle.tendsto_div_nhds_zero
          refine hdiv.congr' ?_
          filter_upwards [Filter.eventually_gt_atTop 1] with N hN
          have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (le_of_lt hN))
          have hpow : ((Real.log (N : ℝ)) ^ (1 / 8 : ℝ)) ^ (16 : ℝ) = (Real.log (N : ℝ)) ^ 2 := by
            rw [← Real.rpow_mul hL]
            norm_num
          rw [hpow, div_eq_mul_inv, ← Real.exp_neg]
          congr 1
          ring
        have hbound : Filter.Tendsto (fun N : ℕ => 8 * (C + 1) * 3 * ((Real.log (N : ℝ)) ^ 2 * Real.exp (-(c / 4) * (Real.log (N : ℝ)) ^ (1 / 8 : ℝ)))) Filter.atTop (nhds 0) := by
          have h := hfast.const_mul (8 * (C + 1) * 3)
          simpa [mul_assoc] using h
        refine squeeze_zero' ?_ ?_ hbound
        · filter_upwards [Filter.eventually_gt_atTop 2] with N hN
          have hLnonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
          have hm1 : 1 ≤ (⌈vaughanU N⌉₊ : ℕ) := by
            rw [Nat.one_le_ceil_iff]
            unfold vaughanU
            exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
          have hlogm : 0 ≤ Real.log ((⌈vaughanU N⌉₊ : ℕ) : ℝ) := by
            apply Real.log_nonneg
            exact_mod_cast hm1
          have h8C : 0 ≤ 8 * (C + 1) := by positivity
          have hexpnn : 0 ≤ Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ))) := le_of_lt (Real.exp_pos _)
          have hone : 0 ≤ 1 + Real.log ((⌈vaughanU N⌉₊ : ℕ) : ℝ) := by linarith [hlogm]
          exact mul_nonneg hLnonneg (by simpa [mul_assoc] using mul_nonneg h8C (mul_nonneg hexpnn hone))
        · filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 4096) + 2)] with N hN
          have hceilpos : 0 < Nat.ceil (Real.exp 4096) := Nat.ceil_pos.mpr (Real.exp_pos 4096)
          have hN2 : 2 ≤ N := by omega
          have hN3 : 3 ≤ N := by omega
          have hNbig : (N : ℝ) ≥ Real.exp 4096 + 2 := by
            have h1 : (Nat.ceil (Real.exp 4096) : ℝ) ≥ Real.exp 4096 := Nat.le_ceil _
            have h2 : (N : ℝ) ≥ (Nat.ceil (Real.exp 4096) : ℝ) + 2 := by exact_mod_cast hN
            linarith
          have hNpos : 0 < (N : ℝ) := by positivity
          have hLbig : 4096 ≤ Real.log (N : ℝ) := by
            calc (4096 : ℝ) = Real.log (Real.exp 4096) := (Real.log_exp 4096).symm
              _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 4096) (by linarith)
          have hLpos : 0 < Real.log (N : ℝ) := by linarith
          have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith
          -- upper bound for vaughanU
          have hUpos : 0 < vaughanU N := by unfold vaughanU; exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
          have hUleN : vaughanU N ≤ (N : ℝ) := by
            unfold vaughanU
            calc Real.sqrt (arcCutoff N) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (arcCutoff_le_N N hN3)
              _ ≤ (N : ℝ) := by
                  rw [Real.sqrt_le_left (by positivity)]
                  nlinarith [hNpos, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
          have hmlt : ((⌈vaughanU N⌉₊ : ℕ) : ℝ) < vaughanU N + 1 := Nat.ceil_lt_add_one hUpos.le
          have hmle : ((⌈vaughanU N⌉₊ : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
            have h1 : ((⌈vaughanU N⌉₊ : ℕ) : ℝ) < (N : ℝ) + 1 := lt_of_lt_of_le hmlt (by linarith [hUleN])
            nlinarith [h1, show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN2]
          -- log m ≤ 2 log N
          have hmpos : 0 < ((⌈vaughanU N⌉₊ : ℕ) : ℝ) := by positivity
          have hlogm_le : Real.log ((⌈vaughanU N⌉₊ : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
            have h2N : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
            have h1 : Real.log ((⌈vaughanU N⌉₊ : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hmpos hmle
            have h2 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) (ne_of_gt hNpos)
            linarith
          -- exact form of vaughanU
          have hvc : vaughanU N = Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2) := by
            unfold vaughanU arcCutoff
            rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
            congr 1
            ring
          have hvs : Real.sqrt (vaughanU N) = Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 4) := by
            rw [hvc, Real.sqrt_eq_rpow, ← Real.exp_mul]
            congr 1
            ring
          -- 4096^(1/4) = 8
          have h4096 : ((4096 : ℝ) ^ (1 / 4 : ℝ)) = 8 := by
            rw [show (4096 : ℝ) = (8 : ℝ) ^ 4 by norm_num, ← Real.rpow_natCast (8 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
            norm_num
          have hLq : 8 ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
            have h : ((4096 : ℝ) ^ (1 / 4 : ℝ)) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) hLbig (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rwa [h4096] at h
          have ht1 : 1 ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8 := by linarith
          -- lower bound for Nat.sqrt m
          have hnat_lt : (⌈vaughanU N⌉₊ : ℕ) < (Nat.sqrt (⌈vaughanU N⌉₊) + 1) ^ 2 := by
            have h := Nat.lt_succ_sqrt (⌈vaughanU N⌉₊)
            simpa [pow_two] using h
          have hsqrtm_lt : Real.sqrt ((⌈vaughanU N⌉₊ : ℕ) : ℝ) < (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) + 1 := by
            rw [Real.sqrt_lt' (by positivity : (0 : ℝ) < (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) + 1)]
            have hcast : (((Nat.sqrt (⌈vaughanU N⌉₊) + 1) ^ 2 : ℕ) : ℝ) = ((Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) + 1) ^ 2 := by push_cast; ring
            rw [← hcast]
            exact_mod_cast hnat_lt
          have hsqrtm_ge : Real.sqrt (vaughanU N) ≤ Real.sqrt ((⌈vaughanU N⌉₊ : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (Nat.le_ceil (vaughanU N))
          -- exp(L^{1/4}/4) - 1 ≥ exp(L^{1/4}/8)
          have he : Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 4) - 1 := by
            have h2t : Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 4) = Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8) * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8) := by
              rw [← Real.exp_add]
              congr 1
              ring
            set y := Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8) with hy
            have hy2 : 2 ≤ y := by
              calc (2 : ℝ) ≤ Real.exp 1 := by
                    have h := Real.exp_one_gt_d9
                    linarith
                _ ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8) := Real.exp_le_exp.mpr ht1
            rw [h2t]
            nlinarith [hy2, sq_nonneg y]
          have hNatSqrt_ge : Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8) ≤ (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) := by
            have h2 : Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 4) ≤ Real.sqrt ((⌈vaughanU N⌉₊ : ℕ) : ℝ) := by
              rw [hvs] at hsqrtm_ge
              exact hsqrtm_ge
            linarith [he, h2, hsqrtm_lt]
          have hlogNatSqrt : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8 ≤ Real.log ((Nat.sqrt (⌈vaughanU N⌉₊) : ℕ) : ℝ) := by
            calc (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8 = Real.log (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8)) := (Real.log_exp _).symm
              _ ≤ Real.log ((Nat.sqrt (⌈vaughanU N⌉₊) : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos _) hNatSqrt_ge
          -- sqrt(log(Nat.sqrt m)) ≥ L^{1/8}/4
          have hsqrt_div : Real.sqrt ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8) = (Real.log (N : ℝ)) ^ (1 / 8 : ℝ) / Real.sqrt 8 := by
            rw [Real.sqrt_div (Real.rpow_nonneg hLpos.le _) 8]
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]
            norm_num
          have hsqrt8le : Real.sqrt 8 ≤ 4 := by
            rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 4)]
            norm_num
          have hL18nonneg : 0 ≤ (Real.log (N : ℝ)) ^ (1 / 8 : ℝ) := Real.rpow_nonneg hLpos.le _
          have hsqrtlog : (Real.log (N : ℝ)) ^ (1 / 8 : ℝ) / 4 ≤ Real.sqrt (Real.log ((Nat.sqrt (⌈vaughanU N⌉₊) : ℕ) : ℝ)) := by
            have h1 : Real.sqrt ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 8) ≤ Real.sqrt (Real.log ((Nat.sqrt (⌈vaughanU N⌉₊) : ℕ) : ℝ)) :=
              Real.sqrt_le_sqrt hlogNatSqrt
            rw [hsqrt_div] at h1
            have h2 : (Real.log (N : ℝ)) ^ (1 / 8 : ℝ) / 4 ≤ (Real.log (N : ℝ)) ^ (1 / 8 : ℝ) / Real.sqrt 8 := by
              have h3 : (1 : ℝ) / 4 ≤ 1 / Real.sqrt 8 :=
                one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 8)) hsqrt8le
              calc (Real.log (N : ℝ)) ^ (1 / 8 : ℝ) / 4 = (Real.log (N : ℝ)) ^ (1 / 8 : ℝ) * (1 / 4) := by ring
                _ ≤ (Real.log (N : ℝ)) ^ (1 / 8 : ℝ) * (1 / Real.sqrt 8) := mul_le_mul_of_nonneg_left h3 hL18nonneg
                _ = (Real.log (N : ℝ)) ^ (1 / 8 : ℝ) / Real.sqrt 8 := by ring
            linarith
          -- exponential bound
          have hexp_le : Real.exp (-c * Real.sqrt (Real.log ((Nat.sqrt (⌈vaughanU N⌉₊) : ℕ) : ℝ))) ≤ Real.exp (-(c / 4) * (Real.log (N : ℝ)) ^ (1 / 8 : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h1 : c * ((Real.log (N : ℝ)) ^ (1 / 8 : ℝ) / 4) ≤ c * Real.sqrt (Real.log ((Nat.sqrt (⌈vaughanU N⌉₊) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrtlog hc.le
            nlinarith
          -- combine
          have hlogL : 0 ≤ Real.log (N : ℝ) := le_of_lt hLpos
          have hexpnn : 0 ≤ Real.exp (-(c / 4) * (Real.log (N : ℝ)) ^ (1 / 8 : ℝ)) := le_of_lt (Real.exp_pos _)
          have hlogmnn : 0 ≤ Real.log ((⌈vaughanU N⌉₊ : ℕ) : ℝ) := by
            have hm1 : 1 ≤ (⌈vaughanU N⌉₊ : ℕ) := by
              rw [Nat.one_le_ceil_iff]
              unfold vaughanU
              exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
            exact Real.log_nonneg (by exact_mod_cast hm1)
          calc Real.log (N : ℝ) * (8 * (C + 1) * Real.exp (-c * Real.sqrt (Real.log ((Nat.sqrt (⌈vaughanU N⌉₊) : ℕ) : ℝ))) * (1 + Real.log ((⌈vaughanU N⌉₊ : ℕ) : ℝ)))
              ≤ Real.log (N : ℝ) * (8 * (C + 1) * Real.exp (-(c / 4) * (Real.log (N : ℝ)) ^ (1 / 8 : ℝ)) * (1 + 2 * Real.log (N : ℝ))) := by
                gcongr
            _ = 8 * (C + 1) * (Real.log (N : ℝ) * (1 + 2 * Real.log (N : ℝ))) * Real.exp (-(c / 4) * (Real.log (N : ℝ)) ^ (1 / 8 : ℝ)) := by ring
            _ ≤ 8 * (C + 1) * 3 * ((Real.log (N : ℝ)) ^ 2 * Real.exp (-(c / 4) * (Real.log (N : ℝ)) ^ (1 / 8 : ℝ))) := by
                have h1 : Real.log (N : ℝ) * (1 + 2 * Real.log (N : ℝ)) ≤ 3 * (Real.log (N : ℝ)) ^ 2 := by nlinarith [hL1]
                have hC : 0 ≤ 8 * (C + 1) := by positivity
                have h2 : 8 * (C + 1) * (Real.log (N : ℝ) * (1 + 2 * Real.log (N : ℝ))) ≤ 8 * (C + 1) * (3 * (Real.log (N : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_left h1 hC
                nlinarith [hC, h2, hexpnn, hlogL, sq_nonneg (Real.log (N : ℝ))]
      simpa [add_assoc, mul_add] using ((h1.add h2).add h3)
    have habs : Filter.Tendsto (fun N : ℕ => |Real.log (N : ℝ) * M1U (vaughanU N)|) Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall (fun N => abs_nonneg (Real.log (N : ℝ) * M1U (vaughanU N)))) ?_ hgrowth
      filter_upwards [(tendsto_nat_ceil_atTop.comp vaughanU_tendsto).eventually (Filter.eventually_ge_atTop N₀), Filter.eventually_ge_atTop 3] with N hNbig hN
      have hnonneg : 0 ≤ vaughanU N := by unfold vaughanU; exact Real.sqrt_nonneg (arcCutoff N)
      have hUpos : 0 < vaughanU N := by unfold vaughanU; exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
      have hceilpos : 0 < (⌈vaughanU N⌉₊ : ℝ) := lt_of_lt_of_le hUpos (Nat.le_ceil (vaughanU N))
      have hceilN : 1 ≤ (⌈vaughanU N⌉₊ : ℕ) := by
        have hU1 : (1 : ℝ) ≤ vaughanU N := by unfold vaughanU; simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (arcCutoff_ge_one N (le_trans (by norm_num : (1 : ℕ) ≤ 3) hN))
        exact Nat.succ_le_iff.mpr (Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hU1))
      have hM1eq : M1U (vaughanU N) = M1U ((⌈vaughanU N⌉₊ : ℕ) : ℝ) := by simp [M1U, Nat.ceil_natCast]
      have hM1le : |M1U (vaughanU N)| ≤ (1 : ℝ) / (⌈vaughanU N⌉₊ : ℝ) + (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) / (⌈vaughanU N⌉₊ : ℝ) +
          8 * (C + 1) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ))) * (1 + Real.log (⌈vaughanU N⌉₊ : ℝ)) := by
        have hfracU : |axerFracSum (⌈vaughanU N⌉₊)| ≤ (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) +
            8 * (C + 1) * (⌈vaughanU N⌉₊ : ℝ) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ))) * (1 + Real.log (⌈vaughanU N⌉₊ : ℝ)) := hN₀ (⌈vaughanU N⌉₊) hNbig
        calc
          |M1U (vaughanU N)| = |(1 + axerFracSum (⌈vaughanU N⌉₊)) / (⌈vaughanU N⌉₊ : ℝ)| := by
            rw [hM1eq, axer_M1U_natCast (⌈vaughanU N⌉₊), axer_invSum_eq_div (⌈vaughanU N⌉₊) hceilN]
          _ = |1 + axerFracSum (⌈vaughanU N⌉₊)| / (⌈vaughanU N⌉₊ : ℝ) := by rw [abs_div, abs_of_pos hceilpos]
          _ ≤ (1 + |axerFracSum (⌈vaughanU N⌉₊)|) / (⌈vaughanU N⌉₊ : ℝ) := by
            exact div_le_div_of_nonneg_right (by simpa using (abs_add_le (1 : ℝ) (axerFracSum (⌈vaughanU N⌉₊)))) (le_of_lt hceilpos)
          _ = (1 : ℝ) / (⌈vaughanU N⌉₊ : ℝ) + |axerFracSum (⌈vaughanU N⌉₊)| / (⌈vaughanU N⌉₊ : ℝ) := by ring
          _ ≤ (1 : ℝ) / (⌈vaughanU N⌉₊ : ℝ) + ((Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) + 8 * (C + 1) * (⌈vaughanU N⌉₊ : ℝ) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ))) * (1 + Real.log (⌈vaughanU N⌉₊ : ℝ))) / (⌈vaughanU N⌉₊ : ℝ) := by
            exact add_le_add_right (div_le_div_of_nonneg_right hfracU (le_of_lt hceilpos)) ((1 : ℝ) / (⌈vaughanU N⌉₊ : ℝ))
          _ = (1 : ℝ) / (⌈vaughanU N⌉₊ : ℝ) + (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) / (⌈vaughanU N⌉₊ : ℝ) + 8 * (C + 1) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ))) * (1 + Real.log (⌈vaughanU N⌉₊ : ℝ)) := by
            field_simp [ne_of_gt hceilpos]
            ring
      have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 3) hN))
      calc
        |Real.log (N : ℝ) * M1U (vaughanU N)| = Real.log (N : ℝ) * |M1U (vaughanU N)| := by rw [abs_mul, abs_of_nonneg hlogN]
        _ ≤ Real.log (N : ℝ) * ((1 : ℝ) / (⌈vaughanU N⌉₊ : ℝ) + (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ) / (⌈vaughanU N⌉₊ : ℝ) + 8 * (C + 1) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt (⌈vaughanU N⌉₊) : ℝ))) * (1 + Real.log (⌈vaughanU N⌉₊ : ℝ))) :=
          mul_le_mul_of_nonneg_left hM1le hlogN
    exact (tendsto_zero_iff_abs_tendsto_zero (fun N : ℕ => Real.log (N : ℝ) * M1U (vaughanU N))).mpr habs
  -- (A) error bound: U(1+log N)/N → 0
  have herr : Filter.Tendsto (fun N : ℕ => vaughanU N * (1 + Real.log (N : ℝ)) / (N : ℝ)) Filter.atTop (nhds 0) := by
    have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hL1 : Filter.Tendsto (fun L : ℝ => Real.exp (-L / 2)) Filter.atTop (nhds 0) := by
      have hLhalf : Filter.Tendsto (fun L : ℝ => L / 2) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop]
        intro b
        filter_upwards [Filter.eventually_ge_atTop (2 * b)] with L hL
        linarith
      have h : Filter.Tendsto (fun L : ℝ => Real.exp (L / 2)) Filter.atTop Filter.atTop :=
        Real.tendsto_exp_atTop.comp hLhalf
      have hthis : Filter.Tendsto (fun L : ℝ => (Real.exp (L / 2))⁻¹) Filter.atTop (nhds 0) := by
        have hcomp := tendsto_inv_atTop_zero.comp h
        simpa only [Function.comp_def] using hcomp
      refine hthis.congr' ?_
      filter_upwards with L
      rw [← Real.exp_neg]
      congr 1
      ring
    have hL2 : Filter.Tendsto (fun L : ℝ => L * Real.exp (-L / 2)) Filter.atTop (nhds 0) := by
      have hs : (0 : ℝ) < 1 / 2 := by norm_num
      have hlittle : (fun L : ℝ => L ^ (1 : ℝ)) =o[Filter.atTop] (fun L : ℝ => Real.exp ((1 / 2) * L)) :=
        isLittleO_rpow_exp_pos_mul_atTop 1 hs
      have hdiv := hlittle.tendsto_div_nhds_zero
      refine hdiv.congr' ?_
      filter_upwards with L
      rw [Real.rpow_one, div_eq_mul_inv, ← Real.exp_neg]
      congr 1
      ring
    have hcore : Filter.Tendsto (fun L : ℝ => (1 + L) * Real.exp (-L / 2)) Filter.atTop (nhds 0) := by
      have h := hL1.add hL2
      simpa [add_mul, one_mul] using h
    refine squeeze_zero' ?_ ?_ (hcore.comp hlog)
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      apply div_nonneg
      · exact mul_nonneg (Real.sqrt_nonneg _) (by positivity)
      · positivity
    · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
      have hN0 : 0 < N := by omega
      have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN0
      have hLpos : 0 < Real.log (N : ℝ) := by
        have hN1 : (1 : ℕ) < N := by omega
        exact Real.log_pos (by exact_mod_cast hN1 : (1 : ℝ) < (N : ℝ))
      have hL1le : (1 : ℝ) ≤ Real.log (N : ℝ) := by
        have hlog3 : 1 < Real.log 3 := by nlinarith [Real.log_three_gt_d9]
        exact le_trans hlog3.le (Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hN : (3 : ℝ) ≤ (N : ℝ)))
      have hvc : vaughanU N = Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2) := by
        unfold vaughanU arcCutoff
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
        congr 1
        ring
      have hexpN : Real.exp (Real.log (N : ℝ)) = (N : ℝ) := Real.exp_log hNpos
      have hquarter_le : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2 ≤ Real.log (N : ℝ) / 2 := by
        have h2 : (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1le (by norm_num : (1 : ℝ) / 4 ≤ 1)
        rw [Real.rpow_one] at h2
        linarith
      have hlogNnonneg : 0 ≤ Real.log (N : ℝ) := le_of_lt hLpos
      calc vaughanU N * (1 + Real.log (N : ℝ)) / (N : ℝ)
          = (1 + Real.log (N : ℝ)) * (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2) / Real.exp (Real.log (N : ℝ))) := by
              rw [hvc, hexpN]; ring
        _ = (1 + Real.log (N : ℝ)) * Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2 - Real.log (N : ℝ)) := by
              rw [← Real.exp_sub]
        _ ≤ (1 + Real.log (N : ℝ)) * Real.exp (-Real.log (N : ℝ) / 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              linarith
  -- (C0) bound: |M₁' - M1U| ≤ 1/⌈U⌉₊
  have hm1bd : ∀ᶠ N : ℕ in Filter.atTop, |(∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - M1U (vaughanU N)| ≤ 1 / (⌈vaughanU N⌉₊ : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hN3 : (3 : ℕ) ≤ N := hN
    have hUpos : 0 < vaughanU N := by unfold vaughanU; exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
    have hceilpos : 0 < (⌈vaughanU N⌉₊ : ℝ) := lt_of_lt_of_le hUpos (Nat.le_ceil _)
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    -- U ≤ N
    have hUleN : vaughanU N ≤ (N : ℝ) := by
      unfold vaughanU
      calc Real.sqrt (arcCutoff N) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (arcCutoff_le_N N hN3)
        _ ≤ (N : ℝ) := by
            rw [Real.sqrt_le_left (by positivity)]
            nlinarith [hNpos, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
    -- ⌈U⌉₊ ≤ N
    have hceil_le_N : ⌈vaughanU N⌉₊ ≤ N := by
      have hmlt := Nat.ceil_lt_add_one (le_of_lt hUpos)
      have h1 : ((⌈vaughanU N⌉₊ : ℕ) : ℝ) < (N : ℝ) + 1 := by linarith
      have h2 : ⌈vaughanU N⌉₊ < N + 1 := by exact_mod_cast h1
      omega
    set S0 : Finset ℕ := (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N) with hS0
    set S1 : Finset ℕ := (Finset.range (⌈vaughanU N⌉₊ + 1)).filter (fun d : ℕ => 0 < d) with hS1
    have hM1U : M1U (vaughanU N) = ∑ d ∈ S1, moebius d / (d : ℝ) := by
      simp [S1, M1U]
    have hsub : S0 ⊆ S1 := by
      intro d hd
      rw [hS0, Finset.mem_filter] at hd
      obtain ⟨hmem, hpos, hleU⟩ := hd
      rw [hS1, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hpos⟩
      have hdceil : d ≤ ⌈vaughanU N⌉₊ := by
        have h1 : (d : ℝ) ≤ (⌈vaughanU N⌉₊ : ℝ) := le_trans hleU (Nat.le_ceil _)
        exact_mod_cast h1
      omega
    have hsd : S1 \ S0 ⊆ {⌈vaughanU N⌉₊} := by
      intro d hd
      rw [Finset.mem_sdiff] at hd
      obtain ⟨hdS1, hdS0⟩ := hd
      rw [hS1, Finset.mem_filter, Finset.mem_range] at hdS1
      obtain ⟨hdlt, hdpos⟩ := hdS1
      rw [Finset.mem_singleton]
      by_contra hne
      have hdU : ¬ ((d : ℝ) ≤ vaughanU N) := by
        intro hle
        apply hdS0
        rw [hS0, Finset.mem_filter]
        refine ⟨?_, hdpos, hle⟩
        rw [Finset.mem_range]
        omega
      push_neg at hdU
      have hmlt := Nat.ceil_lt_add_one (le_of_lt hUpos)
      have hd_int : ⌈vaughanU N⌉₊ - 1 < d := by
        have h1 : ((⌈vaughanU N⌉₊ - 1 : ℕ) : ℝ) < vaughanU N := by
          have h2 : ((⌈vaughanU N⌉₊ : ℕ) : ℝ) < vaughanU N + 1 := hmlt
          have h3' : (1 : ℕ) ≤ ⌈vaughanU N⌉₊ := by
            have : 0 < ⌈vaughanU N⌉₊ := Nat.ceil_pos.mpr hUpos
            omega
          have hcast : ((⌈vaughanU N⌉₊ - 1 : ℕ) : ℝ) = ((⌈vaughanU N⌉₊ : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub h3']
            norm_num
          rw [hcast]
          linarith
        exact_mod_cast (lt_trans h1 hdU)
      have hd_le : d ≤ ⌈vaughanU N⌉₊ := by omega
      omega
    have hcard : (S1 \ S0).card ≤ 1 := by
      have h := Finset.card_le_card hsd
      simpa using h
    have hsumdiff : (∑ d ∈ S0, moebius d / (d : ℝ)) - (∑ d ∈ S1, moebius d / (d : ℝ)) = -∑ d ∈ (S1 \ S0), moebius d / (d : ℝ) := by
      have h : (∑ d ∈ (S1 \ S0), moebius d / (d : ℝ)) + (∑ d ∈ S0, moebius d / (d : ℝ)) = (∑ d ∈ S1, moebius d / (d : ℝ)) := Finset.sum_sdiff hsub
      linarith
    rw [hM1U, hsumdiff, abs_neg]
    calc |∑ d ∈ (S1 \ S0), moebius d / (d : ℝ)|
        ≤ ∑ d ∈ (S1 \ S0), |moebius d / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ (S1 \ S0), (1 / (⌈vaughanU N⌉₊ : ℝ)) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd_eq : d = ⌈vaughanU N⌉₊ := by simpa using hsd hd
          rw [hd_eq, abs_div, abs_of_pos hceilpos]
          have hmu1 : |moebius ⌈vaughanU N⌉₊| ≤ 1 := moebius_abs_le_one _
          exact div_le_div_of_nonneg_right hmu1 (le_of_lt hceilpos)
      _ = ((S1 \ S0).card : ℝ) * (1 / (⌈vaughanU N⌉₊ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (1 / (⌈vaughanU N⌉₊ : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = 1 / (⌈vaughanU N⌉₊ : ℝ) := one_mul _
  -- (C) M₁' - M1U → 0
  have hM1diff : Filter.Tendsto (fun N : ℕ => (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - M1U (vaughanU N)) Filter.atTop (nhds 0) := by
    have hceilT : Filter.Tendsto (fun N : ℕ => (⌈vaughanU N⌉₊ : ℕ)) Filter.atTop Filter.atTop :=
      tendsto_nat_ceil_atTop.comp vaughanU_tendsto
    have hinv : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (⌈vaughanU N⌉₊ : ℝ)) Filter.atTop (nhds 0) := by
      have hR : Filter.Tendsto (fun N : ℕ => (⌈vaughanU N⌉₊ : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp hceilT
      have h := tendsto_inv_atTop_zero.comp hR
      have hthis : Filter.Tendsto (fun N : ℕ => ((⌈vaughanU N⌉₊ : ℝ))⁻¹) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def] using h
      refine hthis.congr' ?_
      filter_upwards with N
      rw [one_div]
    have habs : Filter.Tendsto (fun N : ℕ => |(∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - M1U (vaughanU N)|) Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall (fun N => abs_nonneg _)) ?_ hinv
      filter_upwards [hm1bd] with N hN
      exact hN
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  -- (D0) log N/⌈U⌉₊ → 0
  have hinvlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / (⌈vaughanU N⌉₊ : ℝ)) Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun N : ℕ => (Real.log (vaughanU N)) ^ 4 / vaughanU N) Filter.atTop (nhds 0) := by
      have hs : (0 : ℝ) < (1 : ℝ) := by norm_num
      exact ((isLittleO_log_rpow_rpow_atTop 4 hs).tendsto_div_nhds_zero.comp vaughanU_tendsto).congr' (by
        filter_upwards with N
        simp [Real.rpow_one])
    have hmain : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / vaughanU N) Filter.atTop (nhds 0) := by
      have hmain16 : Filter.Tendsto (fun N : ℕ => 16 * ((Real.log (vaughanU N)) ^ 4 / vaughanU N)) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using (hcomp.const_mul 16)
      refine hmain16.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 1] with N hN
      have hUpos : 0 < vaughanU N := by unfold vaughanU; exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
      have hlogU : Real.log (vaughanU N) = (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2 := by
        unfold vaughanU arcCutoff
        rw [Real.log_sqrt (by positivity), Real.log_exp]
      have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (le_of_lt hN))
      have hpow : ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ) / 2) ^ 4 = Real.log (N : ℝ) / 16 := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hlogN]
        norm_num
      rw [hlogU, hpow]
      ring
    refine squeeze_zero' ?_ ?_ hmain
    · filter_upwards [Filter.eventually_gt_atTop 1] with N hN
      have hceilpos : 0 < (⌈vaughanU N⌉₊ : ℝ) := by
        have hUpos : 0 < vaughanU N := by unfold vaughanU; exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
        exact lt_of_lt_of_le hUpos (Nat.le_ceil (vaughanU N))
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (le_of_lt hN))) (le_of_lt hceilpos)
    · filter_upwards [Filter.eventually_gt_atTop 1] with N hN
      have hUpos : 0 < vaughanU N := by unfold vaughanU; exact Real.sqrt_pos_of_pos (arcCutoff_pos N)
      have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (le_of_lt hN))
      exact mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (lt_of_lt_of_le hUpos (Nat.le_ceil (vaughanU N))) hUpos).mpr (Nat.le_ceil (vaughanU N)))
        hlogN
  -- (D) log N·(M₁' - M1U) → 0
  have hlogM1diff : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) * ((∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - M1U (vaughanU N))) Filter.atTop (nhds 0) := by
    have habs : Filter.Tendsto (fun N : ℕ => |Real.log (N : ℝ) * ((∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - M1U (vaughanU N))|) Filter.atTop (nhds 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall (fun N => abs_nonneg _)) ?_ hinvlog
      filter_upwards [Filter.eventually_gt_atTop 1, hm1bd] with N hN hbd
      have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (le_of_lt hN))
      rw [abs_mul, abs_of_nonneg hlogN]
      calc Real.log (N : ℝ) * |((∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - M1U (vaughanU N))| ≤ Real.log (N : ℝ) * (1 / (⌈vaughanU N⌉₊ : ℝ)) := mul_le_mul_of_nonneg_left hbd hlogN
        _ = Real.log (N : ℝ) / (⌈vaughanU N⌉₊ : ℝ) := by ring
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  -- (E) main expression → 1
  have hA : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) * (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))) Filter.atTop (nhds 0) := by
    have h := hM1fast.add hlogM1diff
    simpa [← mul_add, add_sub_cancel] using h
  have hC : Filter.Tendsto (fun N : ℕ => (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))) Filter.atTop (nhds 0) := by
    have h := hM1.add hM1diff
    simpa [add_sub_cancel] using h
  have hlim : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) * (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))) Filter.atTop (nhds 1) := by
    have h := (hA.sub hmu).sub hC
    simpa using h
  -- (F) combination core: ΣΛ₁/N - main → 0
  have hdiff : Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range (N + 1), vaughanLambda1 N n) / (N : ℝ) - (Real.log (N : ℝ) * (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)))) Filter.atTop (nhds 0) := by
    rcases Filter.eventually_atTop.mp sum_vaughanLambda1_decomp with ⟨N₀, hN₀⟩
    -- main bound → 0
    have herr3 : Filter.Tendsto (fun N : ℕ => 6 * (vaughanU N + 2) * (1 + Real.log (N : ℝ)) / (N : ℝ)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun N : ℕ => 6 * (vaughanU N * (1 + Real.log (N : ℝ)) / (N : ℝ))) Filter.atTop (nhds 0) := by
        have h := vaughanU_mul_one_add_log_div.const_mul 6
        simpa [mul_assoc] using h
      have h2 : Filter.Tendsto (fun N : ℕ => 12 * ((1 + Real.log (N : ℝ)) / (N : ℝ))) Filter.atTop (nhds 0) := by
        have h := log_plus_one_div_N_tendsto_zero.const_mul 12
        simpa [mul_assoc] using h
      have h := h1.add h2
      have h' : Filter.Tendsto (fun N : ℕ => 6 * (vaughanU N * (1 + Real.log (N : ℝ)) / (N : ℝ)) + 12 * ((1 + Real.log (N : ℝ)) / (N : ℝ))) Filter.atTop (nhds 0) := by simpa using h
      refine h'.congr' ?_
      filter_upwards with N
      ring
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simp only [Function.comp_def]
    have hnn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ |(∑ n ∈ Finset.range (N + 1), vaughanLambda1 N n) / (N : ℝ) - (Real.log (N : ℝ) * (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)))| :=
      Filter.Eventually.of_forall (fun N => abs_nonneg _)
    refine squeeze_zero' hnn ?_ herr3
    filter_upwards [Filter.eventually_ge_atTop 3, Filter.eventually_ge_atTop N₀] with N hN hNN₀
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    obtain ⟨E, heq, hE⟩ := hN₀ N hNN₀
    -- card ≤ U+2
    have hcard : (((Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)).card : ℝ) ≤ vaughanU N + 2 := by
      have hsub : ((Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)) ⊆ Finset.range (⌈vaughanU N⌉₊ + 1) := by
        intro d hd
        rw [Finset.mem_filter, Finset.mem_range] at hd
        obtain ⟨hdmem, hdpos, hdU⟩ := hd
        rw [Finset.mem_range]
        have h1 : (d : ℝ) ≤ (⌈vaughanU N⌉₊ : ℝ) := le_trans hdU (Nat.le_ceil _)
        have h2 : d ≤ ⌈vaughanU N⌉₊ := by exact_mod_cast h1
        omega
      have h1 : ((Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)).card ≤ ⌈vaughanU N⌉₊ + 1 := by
        have := Finset.card_le_card hsub
        simpa using this
      have h2 : ((⌈vaughanU N⌉₊ : ℕ) : ℝ) < vaughanU N + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      have h3 : (((Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)).card : ℝ) ≤ (⌈vaughanU N⌉₊ : ℝ) + 1 := by exact_mod_cast h1
      linarith
    -- exact: difference = E/N
    set M' : ℝ := ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ) with hM'
    set B' : ℝ := ∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ) with hB'
    rw [heq]
    have h1 : ((N : ℝ) * (Real.log (N : ℝ) * M' - B' - M') + E) / (N : ℝ) - (Real.log (N : ℝ) * M' - B' - M') = E / (N : ℝ) := by
      field_simp
      ring
    rw [h1, abs_div, abs_of_pos hNpos]
    calc |E| / (N : ℝ) ≤ (((Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)).card : ℝ) * (6 * (1 + Real.log (N : ℝ))) / (N : ℝ) :=
            div_le_div_of_nonneg_right hE (le_of_lt hNpos)
      _ ≤ (vaughanU N + 2) * (6 * (1 + Real.log (N : ℝ))) / (N : ℝ) := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
            apply mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 6 * (vaughanU N + 2) * (1 + Real.log (N : ℝ)) / (N : ℝ) := by ring
  -- final combination
  have hfinal : Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range (N + 1), vaughanLambda1 N n) / (N : ℝ)) Filter.atTop (nhds 1) := by
    have h := hlim.add hdiff
    have h' : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ) * (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))) + ((∑ n ∈ Finset.range (N + 1), vaughanLambda1 N n) / (N : ℝ) - (Real.log (N : ℝ) * (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ)) - (∑ d ∈ (Finset.range (N + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))))) Filter.atTop (nhds 1) := by
      simpa only [add_zero] using h
    refine h'.congr' ?_
    filter_upwards with N
    ring
  exact hfinal
/-! ## Harmonic / reciprocal bounds (`Σ_{d≤n} 1/d ≤ 1 + log n`)

These are used both by the Type-I Laplace machinery (`Chapter16c`) and by the pole-cancellation
estimates of Chapter 18, so they live here, upstream of both. -/

lemma sum_Icc_inv_eq_harmonic (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1:ℝ)/(n:ℝ)) = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  apply Finset.sum_congr rfl
  intro i hi
  rw [one_div]

lemma sum_Icc_inv_le_log (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1:ℝ)/(n:ℝ)) ≤ 1 + Real.log (N:ℝ) := by
  rw [sum_Icc_inv_eq_harmonic]
  exact harmonic_le_one_add_log N
