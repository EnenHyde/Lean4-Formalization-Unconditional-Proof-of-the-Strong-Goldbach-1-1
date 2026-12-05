import Goldbach.Literature
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Proof of the `sum_log_sq_primes` estimate (replacing the former axiom)

Σ_{p ≤ X} (log p)² = X log X − X + O(X (log X)^{−C}) for every C > 0.
This module deliberately imports only `Goldbach.Literature`, so that it can be used
by Chapter 5 (which needs the estimate) without creating a cycle.
-/

open scoped BigOperators
open Classical Filter

noncomputable section
/-- `θ(n) = 0` for `n < 2`. -/
lemma sumlog_theta_zero_small (n : ℕ) (hn : n < 2) : chebyshevTheta (n : ℝ) = 0 := by
  unfold chebyshevTheta
  simp only [Nat.floor_natCast]
  have h : (Finset.range (n + 1)).filter (fun p => p.Prime) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    rw [Finset.mem_range] at hp
    intro hpp
    have hp2 : 2 ≤ p := Nat.Prime.two_le hpp
    omega
  rw [h]
  simp

/-- `Nat.sqrt N ≤ Real.sqrt N`. -/
lemma sumlog_nat_sqrt_le_real_sqrt (N : ℕ) : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have hsq : ((Nat.sqrt N : ℝ)) ^ 2 ≤ (N : ℝ) := by
    have h := Nat.sqrt_le' N
    have hcast : ((Nat.sqrt N ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
    simpa [pow_two, Nat.cast_mul] using hcast
  nlinarith [hsq, Real.sq_sqrt (by positivity : (0:ℝ) ≤ (N:ℝ)), Real.sqrt_nonneg (N:ℝ)]

/-- `e^{-c√log x}` is antitone on `[1, ∞)`. -/
lemma sumlog_exp_neg_sqrt_log_antitone (c : ℝ) (hc : 0 < c) :
    ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      Real.exp (-c * Real.sqrt (Real.log b)) ≤ Real.exp (-c * Real.sqrt (Real.log a)) := by
  intro a b ha1 hab
  have hapos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log hapos hab
  have hsqrt : Real.sqrt (Real.log a) ≤ Real.sqrt (Real.log b) := Real.sqrt_le_sqrt hlog
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsqrt (le_of_lt hc)])

/-- Eventually `(log U)/3 ≤ log (Nat.sqrt U)`. -/
lemma sumlog_log_sqrt_ge_third : ∀ᶠ U : ℕ in Filter.atTop,
    (Real.log (U : ℝ)) / 3 ≤ Real.log (Nat.sqrt U : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 64] with U hU
  have hU64 : (64 : ℕ) ≤ U := hU
  have hUpos : 0 < U := by omega
  have hUreal : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hUpos
  have hsqrt_lower : (Real.sqrt (U : ℝ)) / 2 ≤ (Nat.sqrt U : ℝ) := by
    have h1 : Real.sqrt (U : ℝ) ≤ (Nat.sqrt U : ℝ) + 1 := by
      have hlt : Real.sqrt (U : ℝ) < (Nat.sqrt U : ℝ) + 1 := by
        exact (Real.sqrt_lt (by exact_mod_cast (Nat.zero_le U) : 0 ≤ (U : ℝ)) (by positivity : 0 ≤ ((Nat.sqrt U : ℕ) : ℝ) + 1)).mpr (by
          exact_mod_cast (by simpa [pow_two] using (Nat.sqrt_lt.mp (Nat.lt_succ_self (Nat.sqrt U)))))
      exact hlt.le
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (U : ℝ) := by
      have h4U : (4 : ℝ) ≤ (U : ℝ) := by
        have h64 : (64 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU64
        nlinarith
      have h2 : (2 : ℝ) = Real.sqrt (4 : ℝ) := by
        norm_num
      rw [h2]
      exact Real.sqrt_le_sqrt h4U
    nlinarith [h1, hsqrt_ge2]
  have hlog_le : Real.log ((Real.sqrt (U : ℝ)) / 2) ≤ Real.log (Nat.sqrt U : ℝ) := by
    refine Real.log_le_log ?_ hsqrt_lower
    positivity
  have hlog_eq : Real.log ((Real.sqrt (U : ℝ)) / 2) = (Real.log (U : ℝ)) / 2 - Real.log 2 := by
    rw [Real.log_div (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hUpos))) (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Real.log_sqrt (by exact_mod_cast (Nat.zero_le U) : 0 ≤ (U : ℝ))]
  have hmain : (Real.log (U : ℝ)) / 3 ≤ (Real.log (U : ℝ)) / 2 - Real.log 2 := by
    have hlog64 : Real.log (64 : ℝ) ≤ Real.log (U : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hU64)
    have hlog64val : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      norm_num
    nlinarith [hlog64, hlog64val]
  exact le_trans hmain (le_trans hlog_eq.symm.le hlog_le)

/-- Explicit θ error bound extracted from `pnt_effective`. -/
lemma sumlog_theta_error_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ x₀ : ℝ, ∀ t : ℝ, x₀ ≤ t →
      |chebyshevTheta t - t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t)) := by
  rcases pnt_effective with ⟨c, hc, _, hθ, _⟩
  rcases hθ with ⟨C, x₀, hC, h⟩
  refine ⟨C, c, hC, hc, max x₀ 1, ?_⟩
  intro t ht
  have hx0 : x₀ ≤ t := (max_le_iff.mp ht).1
  have ht1 : 1 ≤ t := (max_le_iff.mp ht).2
  have h1 := h t hx0
  rw [abs_of_nonneg (mul_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one ht1)) (Real.exp_nonneg _))] at h1
  simpa [mul_assoc, neg_mul] using h1
theorem exp_neg_c_sqrt_log_isBigO_pow (c C : ℝ) (hc : 0 < c) (_hC : 0 < C) :
    BigO (fun x : ℝ => Real.exp (-c * Real.sqrt (Real.log x)))
      (fun x : ℝ => (Real.log x) ^ (-C)) := by
  have hm : ∃ m : ℕ, C ≤ (m : ℝ) ∧ m ≠ 0 := by
    refine ⟨Nat.ceil C + 1, ?_, by simp⟩
    have h : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    push_cast; linarith
  obtain ⟨m, hmC, hm0⟩ := hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hcm : 0 < c ^ (2 * m) := pow_pos hc _
  have hev : ∀ᶠ u : ℝ in atTop, u ^ (2 * m) * Real.exp (-u) < c ^ (2 * m) := by
    have hten : Tendsto (fun u : ℝ => u ^ (2 * m) * Real.exp (-u)) atTop (nhds 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * m)
    have h : ∀ᶠ u : ℝ in atTop, |u ^ (2 * m) * Real.exp (-u)| < c ^ (2 * m) := by
      simpa [eventually_atTop, dist_eq_norm, sub_zero] using
        (Metric.tendsto_atTop.mp hten (c ^ (2 * m)) hcm)
    exact h.mono (fun u hu => lt_of_le_of_lt (le_abs_self _) hu)
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop := by
    change Tendsto ((fun x : ℝ => √x) ∘ Real.log) atTop atTop
    exact Tendsto.comp Real.tendsto_sqrt_atTop Real.tendsto_log_atTop
  have hscaled : Tendsto (fun x : ℝ => c * Real.sqrt (Real.log x)) atTop atTop :=
    Tendsto.const_mul_atTop hc hsqrt
  have hx : ∀ᶠ x : ℝ in atTop,
      (c * Real.sqrt (Real.log x)) ^ (2 * m) * Real.exp (-(c * Real.sqrt (Real.log x)))
        < c ^ (2 * m) :=
    hscaled.eventually hev
  rcases eventually_atTop.mp hx with ⟨a, ha⟩
  refine ⟨1, max (Real.exp 1) a, by norm_num, ?_⟩
  intro x hx0
  have hxa : a ≤ x := le_of_max_le_right hx0
  have hxexp : Real.exp 1 ≤ x := le_of_max_le_left hx0
  have hxpos : 0 < x := by linarith [Real.exp_pos 1]
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.exp_log hxpos] at hxexp
    exact Real.exp_le_exp.mp hxexp
  have hlogpos : 0 < Real.log x := by linarith
  have hsq : Real.sqrt (Real.log x) ^ (2 * m) = (Real.log x) ^ m := by
    rw [pow_mul, Real.sq_sqrt hlogpos.le]
  have hlt : (Real.log x) ^ m * Real.exp (-c * Real.sqrt (Real.log x)) < 1 := by
    have hlt0 := ha x hxa
    rw [mul_pow, hsq] at hlt0
    have hlt1 : c ^ (2 * m) * ((Real.log x) ^ m * Real.exp (-c * Real.sqrt (Real.log x)))
        < c ^ (2 * m) * 1 := by
      rw [mul_one]
      calc c ^ (2 * m) * ((Real.log x) ^ m * Real.exp (-c * Real.sqrt (Real.log x)))
          = c ^ (2 * m) * (Real.log x) ^ m * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
        _ < c ^ (2 * m) := by simpa [neg_mul] using hlt0
    exact lt_of_mul_lt_mul_left hlt1 hcm.le
  have hexp_le : Real.exp (-c * Real.sqrt (Real.log x)) ≤ (Real.log x) ^ (-C) := by
    have hCm : C ≤ (m : ℝ) := hmC
    have hpow : (Real.log x) ^ C ≤ (Real.log x) ^ m := by
      have := Real.rpow_le_rpow_of_exponent_le hlog hCm
      simpa [Real.rpow_natCast] using this
    have h1 : (Real.log x) ^ C * Real.exp (-c * Real.sqrt (Real.log x)) ≤
        (Real.log x) ^ m * Real.exp (-c * Real.sqrt (Real.log x)) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    have h2 : (Real.log x) ^ C * Real.exp (-c * Real.sqrt (Real.log x)) < 1 :=
      lt_of_le_of_lt h1 hlt
    rw [Real.rpow_neg hlogpos.le, inv_eq_one_div]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogpos C)]
    rw [mul_comm]
    linarith [h2]
  have hexp_abs : |Real.exp (-c * Real.sqrt (Real.log x))|
      = Real.exp (-c * Real.sqrt (Real.log x)) := abs_of_pos (Real.exp_pos _)
  have hlog_abs : |(Real.log x) ^ (-C)| = (Real.log x) ^ (-C) :=
    abs_of_pos (Real.rpow_pos_of_pos hlogpos (-C))
  rw [hexp_abs, hlog_abs]
  simpa using hexp_le

/-- `chebyshevTheta` at an integer as a finite prime sum. -/
lemma chebyshevTheta_natCast (N : ℕ) :
    chebyshevTheta (N : ℝ)
      = ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) := by
  unfold chebyshevTheta
  simp [Nat.floor_natCast]

/-- The step of `chebyshevTheta` at an integer. -/
lemma chebyshevTheta_step (n : ℕ) (hn : 1 ≤ n) :
    chebyshevTheta (n : ℝ) - chebyshevTheta (((n - 1 : ℕ) : ℝ))
      = if n.Prime then Real.log (n : ℝ) else 0 := by
  rw [chebyshevTheta_natCast n, chebyshevTheta_natCast (n - 1)]
  have hcast : n - 1 + 1 = n := by omega
  rw [hcast]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]
  ring

/-- Discrete Abel (summation by parts) for a difference sequence with `b 0 = 0`. -/
lemma sum_range_abel_log (b : ℕ → ℝ) (h0 : b 0 = 0) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (b n - b (n - 1)) * Real.log (n : ℝ))
      = b N * Real.log (N : ℝ) - ∑ n ∈ Finset.range N,
          b n * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hNsub : N + 1 - 1 = N := by omega
      rw [hNsub]
      have hcastlog : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcastlog]
      ring

/-- Discrete Abel for `sum_{p<=N} (log p)^2` in terms of `chebyshevTheta`. -/
theorem sum_log_sq_primes_abel (N : ℕ) :
    (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
      = chebyshevTheta (N : ℝ) * Real.log (N : ℝ)
        - ∑ n ∈ Finset.range N,
            chebyshevTheta (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
  have hLHS : (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
      = ∑ n ∈ Finset.range (N + 1),
          (chebyshevTheta (n : ℝ) - chebyshevTheta ((n - 1 : ℕ) : ℝ)) * Real.log (n : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnp : n.Prime
    · rw [if_pos hnp]
      have hp2 : 2 ≤ n := hnp.two_le
      have hn1 : 1 ≤ n := by omega
      rw [chebyshevTheta_step n hn1, if_pos hnp]
      ring
    · rw [if_neg hnp]
      by_cases hn0 : n = 0
      · subst hn0
        simp
      · have hn1 : 1 ≤ n := by omega
        rw [chebyshevTheta_step n hn1, if_neg hnp]
        ring
  rw [hLHS, sum_range_abel_log (fun n => chebyshevTheta (n : ℝ))
    (sumlog_theta_zero_small 0 (by omega)) N]

/-- Exact evaluation of `sum_{n=0}^{M} n (log(n+1) - log n)`: it equals
`M log(M+1) - log(M!)`. -/
lemma sum_range_mul_log_sub (M : ℕ) :
    (∑ n ∈ Finset.range (M + 1),
        (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)))
      = (M : ℝ) * Real.log ((M : ℝ) + 1) - Real.log ((Nat.factorial M : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
      have hcast : (((M + 1 : ℕ) : ℝ)) = (M : ℝ) + 1 := by push_cast; ring
      have hfac : (((M + 1) * (Nat.factorial M) : ℕ) : ℝ)
          = ((M : ℝ) + 1) * ((Nat.factorial M : ℕ) : ℝ) := by
        push_cast; ring
      rw [hfac]
      have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
      have hF : ((Nat.factorial M : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Real.log_mul hM hF]
      rw [hcast]
      ring

/-- Exact deviation of `log M!` from its main term. -/
lemma log_factorial_sub_main_eq (M : ℕ) (hM : 1 ≤ M) :
    Real.log ((Nat.factorial M : ℕ) : ℝ) - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))
      = 1 / 2 * Real.log (2 * (M : ℝ)) + Real.log (Stirling.stirlingSeq M) := by
  have h := Stirling.log_stirlingSeq_formula M
  have hrw : Real.log ((M : ℝ) / Real.exp 1) = Real.log (M : ℝ) - 1 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp]
  rw [hrw] at h
  linarith [h]

/-- Stirling bound for `log M! - (M log M - M)`. -/
lemma log_factorial_sub_main_le (M : ℕ) (hM : 3 ≤ M) :
    |Real.log ((Nat.factorial M : ℕ) : ℝ) - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))|
      ≤ (1 + |Real.log (Stirling.stirlingSeq 1)| + 1) * Real.log (M : ℝ) := by
  have hM1 : 1 ≤ M := by omega
  have hMne : M ≠ 0 := by omega
  set A : ℝ := |Real.log (Stirling.stirlingSeq 1)| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  rw [log_factorial_sub_main_eq M hM1]
  have hlogMpos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogM1 : 1 ≤ Real.log (M : ℝ) := by
    have h3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    have h32 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    linarith
  have hsqrtpi : Real.sqrt Real.pi ≤ Stirling.stirlingSeq M := Stirling.sqrt_pi_le_stirlingSeq hMne
  have hpi1 : (1 : ℝ) < Real.sqrt Real.pi := by
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    rw [show (1 : ℝ) = Real.sqrt 1 from (Real.sqrt_one).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) hpi
  have hseq_gt1 : 1 < Stirling.stirlingSeq M := lt_of_lt_of_le hpi1 hsqrtpi
  have hseq_pos : 0 < Stirling.stirlingSeq M := lt_trans zero_lt_one hseq_gt1
  have hlogseq_pos : 0 < Real.log (Stirling.stirlingSeq M) := Real.log_pos hseq_gt1
  have hmono : Stirling.stirlingSeq M ≤ Stirling.stirlingSeq 1 := by
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (M - 1))
    simpa [Function.comp, Nat.sub_add_cancel hM1] using h
  have hlogseq_le : Real.log (Stirling.stirlingSeq M) ≤ A := by
    rw [hA]
    exact le_trans (Real.log_le_log hseq_pos hmono) (le_abs_self _)
  have hlog2M : 1 / 2 * Real.log (2 * (M : ℝ)) ≤ Real.log (M : ℝ) := by
    have hpos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    rw [Real.log_mul (by norm_num) (by positivity)]
    have hlog2 : Real.log 2 ≤ Real.log (M : ℝ) := by
      have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 2 ≤ M)
      exact Real.log_le_log (by norm_num) h2M
    linarith
  have hpos_expr : 0 < 1 / 2 * Real.log (2 * (M : ℝ)) + Real.log (Stirling.stirlingSeq M) := by
    have : 0 < 1 / 2 * Real.log (2 * (M : ℝ)) := by
      have : 0 < Real.log (2 * (M : ℝ)) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * M))
      linarith
    linarith
  rw [abs_of_pos hpos_expr]
  have hmain : 1 / 2 * Real.log (2 * (M : ℝ)) + Real.log (Stirling.stirlingSeq M)
      ≤ Real.log (M : ℝ) + A := by linarith
  have hfin : Real.log (M : ℝ) + A ≤ (1 + A + 1) * Real.log (M : ℝ) := by
    nlinarith [hlogM1, mul_le_mul_of_nonneg_left hlogM1 hA0, hA0]
  linarith

/-- Stirling asymptotics in `natBigO` form. -/
theorem natBigO_log_factorial_sub_main :
    natBigO (fun M : ℕ => Real.log ((Nat.factorial M : ℕ) : ℝ) - ((M : ℝ) * Real.log M - (M : ℝ)))
      (fun M : ℕ => Real.log M) := by
  unfold natBigO BigO
  refine ⟨1 + |Real.log (Stirling.stirlingSeq 1)| + 1, 4, ?_, ?_⟩
  · have hA0 : 0 ≤ |Real.log (Stirling.stirlingSeq 1)| := abs_nonneg _
    linarith
  · intro x hx
    have hM3 : 3 ≤ Nat.floor x := Nat.le_floor (show (3:ℝ) ≤ x by linarith)
    have hMpos : (0 : ℝ) < Real.log (↑(Nat.floor x) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.floor x))
    rw [abs_of_pos hMpos]
    exact log_factorial_sub_main_le (Nat.floor x) hM3

open Filter

/-- Block bound: `Σ_{k<M} e^{-c√log k} ≤ 2M e^{-(c/2)√log M}` eventually. -/
lemma sum_exp_neg_bound (c : ℝ) (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop,
      (∑ k ∈ Finset.range M, Real.exp (-c * Real.sqrt (Real.log (k : ℝ))))
        ≤ 2 * (M : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (M : ℝ))) := by
  have hsqrttend : Tendsto (fun M : ℕ => Real.sqrt (Real.log (M : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [sumlog_log_sqrt_ge_third, eventually_ge_atTop 64,
    hsqrttend.eventually_ge_atTop c] with M hN₁ hM64 hbig
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hexpnn : 0 ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log (M : ℝ))) := (Real.exp_pos _).le
  set y : ℕ := Nat.sqrt M with hydef
  have hyM : y ≤ M := Nat.sqrt_le_self M
  have hy8 : 8 ≤ y := by
    rw [hydef]
    exact Nat.le_sqrt.mpr (by omega)
  have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
  have hexp_le : ∀ k : ℕ, y ≤ k →
      Real.exp (-c * Real.sqrt (Real.log (k : ℝ)))
        ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log (M : ℝ))) := by
    intro k hk
    have hkR : (y : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : Real.exp (-c * Real.sqrt (Real.log (k : ℝ)))
        ≤ Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) :=
      sumlog_exp_neg_sqrt_log_antitone c hc _ _ hy1 hkR
    have hsq3 : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 3 := by
      have h3pos : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h3le : Real.sqrt 3 ≤ 2 := by
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg (3:ℝ)]
      exact one_div_le_one_div_of_le h3pos h3le
    have h2 : Real.exp (-c * Real.sqrt (Real.log (y : ℝ)))
        ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log (M : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hlogy : Real.log (M : ℝ) / 3 ≤ Real.log (y : ℝ) := hN₁
      have hsqrtle : Real.sqrt (Real.log (M : ℝ) / 3) ≤ Real.sqrt (Real.log (y : ℝ)) :=
        Real.sqrt_le_sqrt hlogy
      have hsqrt3 : Real.sqrt (Real.log (M : ℝ)) / Real.sqrt 3
          = Real.sqrt (Real.log (M : ℝ) / 3) := by
        exact (Real.sqrt_div' (Real.log (M : ℝ)) (by norm_num : (0:ℝ) ≤ 3)).symm
      have hhalf : (1 / 2) * Real.sqrt (Real.log (M : ℝ)) ≤ Real.sqrt (Real.log (y : ℝ)) := by
        calc (1 / 2) * Real.sqrt (Real.log (M : ℝ))
            ≤ (1 / Real.sqrt 3) * Real.sqrt (Real.log (M : ℝ)) :=
              mul_le_mul_of_nonneg_right hsq3 (Real.sqrt_nonneg _)
          _ = Real.sqrt (Real.log (M : ℝ) / 3) := by rw [div_mul_eq_mul_div, one_mul]; exact hsqrt3
          _ ≤ Real.sqrt (Real.log (y : ℝ)) := hsqrtle
      have hm := mul_le_mul_of_nonneg_left hhalf hc.le
      nlinarith [hm]
    linarith [h1, h2]
  have hsplit : (∑ k ∈ Finset.range M, Real.exp (-c * Real.sqrt (Real.log (k : ℝ))))
      = (∑ k ∈ Finset.range y, Real.exp (-c * Real.sqrt (Real.log (k : ℝ))))
        + (∑ k ∈ Finset.range (M - y), Real.exp (-c * Real.sqrt (Real.log ((y + k : ℕ) : ℝ)))) := by
    conv_lhs => rw [show M = y + (M - y) from (Nat.add_sub_of_le hyM).symm]
    rw [Finset.sum_range_add]
  rw [hsplit]
  have hfirst : (∑ k ∈ Finset.range y, Real.exp (-c * Real.sqrt (Real.log (k : ℝ)))) ≤ (y : ℝ) := by
    calc (∑ k ∈ Finset.range y, Real.exp (-c * Real.sqrt (Real.log (k : ℝ))))
        ≤ ∑ _k ∈ Finset.range y, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Real.exp_le_one_iff]
          have hknn : (0 : ℝ) ≤ Real.sqrt (Real.log (k : ℝ)) := Real.sqrt_nonneg _
          nlinarith [hc]
      _ = (y : ℝ) := by simp
  have hsecond : (∑ k ∈ Finset.range (M - y),
      Real.exp (-c * Real.sqrt (Real.log ((y + k : ℕ) : ℝ))))
      ≤ (M : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (M : ℝ))) := by
    calc (∑ k ∈ Finset.range (M - y), Real.exp (-c * Real.sqrt (Real.log ((y + k : ℕ) : ℝ))))
        ≤ ∑ _k ∈ Finset.range (M - y), Real.exp (-(c / 2) * Real.sqrt (Real.log (M : ℝ))) := by
          apply Finset.sum_le_sum
          intro k hk
          exact hexp_le (y + k) (Nat.le_add_right y k)
      _ = ((M - y : ℕ) : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (M : ℝ))) := by simp
      _ ≤ (M : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (M : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ hexpnn
          exact_mod_cast Nat.sub_le M y
  have hy_le : (y : ℝ) ≤ (M : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (M : ℝ))) := by
    have hy_le_sqrt : (y : ℝ) ≤ Real.sqrt (M : ℝ) := sumlog_nat_sqrt_le_real_sqrt M
    have hsqrt_eq : Real.sqrt (M : ℝ) = Real.exp (Real.log (M : ℝ) / 2) := by
      rw [show Real.sqrt (M : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow M]
      rw [Real.rpow_def_of_pos hMpos]
      congr 1
      ring
    have hM_eq : (M : ℝ) = Real.exp (Real.log (M : ℝ)) := (Real.exp_log hMpos).symm
    have hexp_add : Real.exp (Real.log (M : ℝ)) * Real.exp (-(c / 2) * Real.sqrt (Real.log (M : ℝ)))
        = Real.exp (Real.log (M : ℝ) + (-(c / 2) * Real.sqrt (Real.log (M : ℝ)))) := by
      rw [Real.exp_add]
    have hlogineq : Real.log (M : ℝ) / 2
        ≤ Real.log (M : ℝ) + (-(c / 2) * Real.sqrt (Real.log (M : ℝ))) := by
      have hm := mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg (Real.log (M : ℝ)))
      have hsq := Real.sq_sqrt hlogM
      nlinarith [hm, hsq]
    calc (y : ℝ) ≤ Real.sqrt (M : ℝ) := hy_le_sqrt
      _ = Real.exp (Real.log (M : ℝ) / 2) := hsqrt_eq
      _ ≤ Real.exp (Real.log (M : ℝ) + (-(c / 2) * Real.sqrt (Real.log (M : ℝ)))) :=
          Real.exp_le_exp.mpr hlogineq
      _ = (M : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (M : ℝ))) := by
          rw [hM_eq]
          simp only [Real.log_exp]
          rw [← Real.exp_add]
  nlinarith [hfirst, hsecond, hy_le]

open Filter

/-- Exact formula for the main-term residual, in terms of `K` (where `M = K+1`). -/
lemma main_residual_eq (K : ℕ) (hK : 1 ≤ K) :
    ((K : ℝ) + 1) - ∑ n ∈ Finset.range (K + 1),
        (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
      = 1 - (K : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ))
        + (1 / 2 * Real.log (2 * (K : ℝ)) + Real.log (Stirling.stirlingSeq K)) := by
  have hsum := sum_range_mul_log_sub K
  have hfac := log_factorial_sub_main_eq K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK1pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hfac' : Real.log ((Nat.factorial K : ℕ) : ℝ)
      = ((K : ℝ) * Real.log (K : ℝ) - (K : ℝ))
        + (1 / 2 * Real.log (2 * (K : ℝ)) + Real.log (Stirling.stirlingSeq K)) := by
    linarith [hfac]
  rw [hsum, hfac', Real.log_div hK1pos.ne' hKpos.ne']
  ring

/-- `0 ≤ K log((K+1)/K) ≤ 1`. -/
lemma mul_log_ratio_bounds (K : ℕ) (hK : 1 ≤ K) :
    0 ≤ (K : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ)) ∧
      (K : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ)) ≤ 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog_nn : 0 ≤ Real.log (((K : ℝ) + 1) / (K : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hKpos]; linarith
  have hlog_le : Real.log (((K : ℝ) + 1) / (K : ℝ)) ≤ ((K : ℝ) + 1) / (K : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  constructor
  · exact mul_nonneg (le_of_lt hKpos) hlog_nn
  · have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hKpos)
    have heq : (K : ℝ) * (((K : ℝ) + 1) / (K : ℝ) - 1) = 1 := by
      field_simp
      ring
    linarith [hmul, heq]

open Filter

/-- Residual bound: `|M - Σ_{n<M} n(log(n+1)-log n)| ≤ C log M` for `M ≥ 4`. -/
lemma main_residual_abs_le (M : ℕ) (hM : 4 ≤ M) :
    |(M : ℝ) - ∑ n ∈ Finset.range M,
        (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))|
      ≤ (3 + |Real.log (Stirling.stirlingSeq 1)| + |Real.log (Real.sqrt Real.pi)|)
          * Real.log (M : ℝ) := by
  set A : ℝ := |Real.log (Stirling.stirlingSeq 1)| + |Real.log (Real.sqrt Real.pi)| with hA
  have hA0 : 0 ≤ A := by positivity
  set K : ℕ := M - 1 with hKdef
  have hK3 : 3 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hMnat : M = K + 1 := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
  have hK3' : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
  have hlogKpos : 0 < Real.log ((K : ℝ) + 1) := Real.log_pos (by linarith)
  have hlogK1 : 1 ≤ Real.log ((K : ℝ) + 1) := by
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      have hexp : Real.exp 1 ≤ (4:ℝ) := by linarith [Real.exp_one_lt_three]
      have h := Real.log_le_log (Real.exp_pos 1) hexp
      simpa [Real.log_exp] using h
    have h4K : Real.log 4 ≤ Real.log ((K : ℝ) + 1) := by
      apply Real.log_le_log (by norm_num)
      have h4M : (4 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
        rw [← hMnat]; exact_mod_cast hM
      rwa [hcast] at h4M
    linarith
  rw [hMnat]
  have hmain := main_residual_eq K hK1
  rw [hcast]
  rw [hmain]
  have ht := mul_log_ratio_bounds K hK1
  have ht_abs : |1 - (K : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ))| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hsqrtpi_le : Real.sqrt Real.pi ≤ Stirling.stirlingSeq K :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hpi1 : (0 : ℝ) < Real.sqrt Real.pi :=
    Real.sqrt_pos.mpr (by linarith [Real.pi_gt_three])
  have hseq_le : Stirling.stirlingSeq K ≤ Stirling.stirlingSeq 1 := by
    have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (K - 1))
    simpa [Function.comp, Nat.sub_add_cancel hK1] using h
  have hseq_pos : 0 < Stirling.stirlingSeq K := lt_of_lt_of_le hpi1 hsqrtpi_le
  have hlogseq_abs : |Real.log (Stirling.stirlingSeq K)| ≤ A := by
    rw [hA, abs_le]
    have h_ub : Real.log (Stirling.stirlingSeq K) ≤ |Real.log (Stirling.stirlingSeq 1)| :=
      le_trans (Real.log_le_log hseq_pos hseq_le) (le_abs_self _)
    have h_lb1 : Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq K) :=
      Real.log_le_log hpi1 hsqrtpi_le
    have h_lb2 : -|Real.log (Real.sqrt Real.pi)| ≤ Real.log (Real.sqrt Real.pi) := neg_abs_le _
    constructor
    · have hnn : 0 ≤ |Real.log (Stirling.stirlingSeq 1)| := abs_nonneg _
      linarith
    · have hnn : 0 ≤ |Real.log (Real.sqrt Real.pi)| := abs_nonneg _
      linarith
  have hpos2K : 0 < 1 / 2 * Real.log (2 * (K : ℝ)) := by
    have hK3' : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
    have h2K : (1 : ℝ) < 2 * (K : ℝ) := by linarith
    have : 0 < Real.log (2 * (K : ℝ)) := Real.log_pos h2K
    linarith
  have hlog2K : 1 / 2 * Real.log (2 * (K : ℝ)) ≤ Real.log ((K : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 2 * (K : ℝ) := by positivity
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h1 : Real.log 2 ≤ Real.log ((K : ℝ) + 1) := by
      apply Real.log_le_log (by norm_num); linarith
    have h2 : Real.log (K : ℝ) ≤ Real.log ((K : ℝ) + 1) := by
      apply Real.log_le_log hKpos; linarith
    linarith
  have htri : |1 - (K : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ))
        + (1 / 2 * Real.log (2 * (K : ℝ)) + Real.log (Stirling.stirlingSeq K))|
      ≤ 1 + (1 / 2 * Real.log (2 * (K : ℝ)) + |Real.log (Stirling.stirlingSeq K)|) := by
    have h1 := abs_add_le (1 - (K : ℝ) * Real.log (((K : ℝ) + 1) / (K : ℝ)))
      (1 / 2 * Real.log (2 * (K : ℝ)) + Real.log (Stirling.stirlingSeq K))
    have h2 : |1 / 2 * Real.log (2 * (K : ℝ)) + Real.log (Stirling.stirlingSeq K)|
        ≤ 1 / 2 * Real.log (2 * (K : ℝ)) + |Real.log (Stirling.stirlingSeq K)| := by
      have h := abs_add_le (1 / 2 * Real.log (2 * (K : ℝ))) (Real.log (Stirling.stirlingSeq K))
      rwa [abs_of_pos hpos2K] at h
    linarith [h1, h2, ht_abs]
  have hfinal : 1 + (1 / 2 * Real.log (2 * (K : ℝ)) + |Real.log (Stirling.stirlingSeq K)|)
      ≤ (3 + A) * Real.log ((K : ℝ) + 1) := by
    nlinarith [hlog2K, hlogK1, hA0, hlogseq_abs]
  linarith [htri, hfinal]

open Filter

/-- `θ(n) ≤ n log n + n`. -/
lemma theta_le_mul_log_add (n : ℕ) :
    chebyshevTheta (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) + (n : ℝ) := by
  by_cases hn : n < 2
  · have h0 : chebyshevTheta (n : ℝ) = 0 := sumlog_theta_zero_small n hn
    rw [h0]
    rcases Nat.eq_zero_or_pos n with hz | hpos
    · subst hz; norm_num
    · have hn1 : n = 1 := by omega
      subst hn1; norm_num
  · push_neg at hn
    have hn2 : 2 ≤ n := hn
    have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [chebyshevTheta_natCast]
    have hbound : ∀ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime), Real.log (p:ℝ) ≤ Real.log (n:ℝ) := by
      intro p hp
      obtain ⟨hpr, hpprime⟩ := Finset.mem_filter.mp hp
      have hprime : Nat.Prime p := hpprime
      rw [Finset.mem_range] at hpr
      have hp_le : p ≤ n := by omega
      have hp2 : 2 ≤ p := Nat.Prime.two_le hprime
      have hp_pos : (0:ℝ) < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
      exact Real.log_le_log hp_pos (by exact_mod_cast hp_le)
    have hcard : ((Finset.range (n+1)).filter (fun p => p.Prime)).card ≤ n := by
      have hsub : (Finset.range (n+1)).filter (fun p => p.Prime) ⊆ Finset.Icc 1 n := by
        intro p hp
        obtain ⟨hpr, hpprime⟩ := Finset.mem_filter.mp hp
        have hprime : Nat.Prime p := hpprime
        rw [Finset.mem_range] at hpr
        have hp2 : 2 ≤ p := Nat.Prime.two_le hprime
        have hp1 : 1 ≤ p := by omega
        rw [Finset.mem_Icc]
        exact ⟨hp1, by omega⟩
      have hcard := Finset.card_le_card hsub
      have hIcc : (Finset.Icc 1 n).card = n := by
        rw [Nat.card_Icc]
        omega
      omega
    calc (∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime), Real.log (p:ℝ))
        ≤ ∑ _p ∈ (Finset.range (n+1)).filter (fun p => p.Prime), Real.log (n:ℝ) := Finset.sum_le_sum hbound
      _ = (((Finset.range (n+1)).filter (fun p => p.Prime)).card : ℝ) * Real.log (n:ℝ) := by simp
      _ ≤ (n : ℝ) * Real.log (n:ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
          exact_mod_cast hcard
      _ ≤ (n : ℝ) * Real.log (n:ℝ) + (n:ℝ) := by linarith [show (0:ℝ) ≤ (n:ℝ) by positivity]

open Filter

/-- `θ` is nonnegative. -/
lemma chebyshevTheta_nonneg' (n : ℕ) : 0 ≤ chebyshevTheta (n : ℝ) := by
  rw [chebyshevTheta_natCast]
  apply Finset.sum_nonneg
  intro p hp
  obtain ⟨hpr, hpprime⟩ := Finset.mem_filter.mp hp
  have hprime : Nat.Prime p := hpprime
  have hp2 : 2 ≤ p := Nat.Prime.two_le hprime
  exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))

/-- `log(n+1) - log n ≤ 1/n` for `n ≥ 1`. -/
lemma log_succ_sub_log_le_inv (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hratio : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
    field_simp
  have hlog : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)
      = Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
    rw [Real.log_div (by positivity) hnpos.ne']
  rw [hlog, hratio]
  have h := Real.log_le_sub_one_of_pos (x := 1 + 1 / (n : ℝ)) (by positivity)
  simpa using h

/-- `|θ(n) - n| · (log(n+1) - log n) ≤ log n + 2` for `n ≥ 1`. -/
lemma theta_err_term_le (n : ℕ) (hn : 1 ≤ n) :
    |chebyshevTheta (n : ℝ) - (n : ℝ)| * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
      ≤ Real.log (n : ℝ) + 2 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have htheta := theta_le_mul_log_add n
  have hE : |chebyshevTheta (n : ℝ) - (n : ℝ)| ≤ (n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ) := by
    have h1 : chebyshevTheta (n : ℝ) - (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by linarith
    have h2 : -((n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ)) ≤ chebyshevTheta (n : ℝ) - (n : ℝ) := by
      have h3 : (0 : ℝ) ≤ chebyshevTheta (n : ℝ) := chebyshevTheta_nonneg' n
      have hlognn : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      nlinarith [h3, hlognn]
    rw [abs_le]
    exact ⟨h2, by linarith⟩
  have hdl := log_succ_sub_log_le_inv n hn
  have hdl_nn : 0 ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
    apply sub_nonneg.mpr
    apply Real.log_le_log hnpos
    linarith
  calc |chebyshevTheta (n : ℝ) - (n : ℝ)| * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
      ≤ ((n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ)) * (1 / (n : ℝ)) :=
        mul_le_mul hE hdl hdl_nn (by positivity)
    _ = Real.log (n : ℝ) + 2 := by field_simp

open Filter

/-- Uniform pointwise bound for the θ-error term. -/
lemma theta_err_term_uniform (C c x₀ : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hθ : ∀ t : ℝ, x₀ ≤ t →
      |chebyshevTheta t - t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t))) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ,
      |chebyshevTheta (n : ℝ) - (n : ℝ)| * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
        ≤ C' * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by
  set X : ℝ := max x₀ 2 with hX
  have hX2 : (0 : ℝ) < X := lt_of_lt_of_le (by norm_num) (le_max_right x₀ 2)
  have hXx : x₀ ≤ X := le_max_left x₀ 2
  have hX1 : (1 : ℝ) < X := lt_of_lt_of_le (by norm_num) (le_max_right x₀ 2)
  have hlogXpos : 0 < Real.log X := Real.log_pos hX1
  set C' : ℝ := C + ((Real.log X + 2) / Real.exp (-c * Real.sqrt (Real.log X))) + 1 with hC'def
  have hquotpos : 0 < (Real.log X + 2) / Real.exp (-c * Real.sqrt (Real.log X)) :=
    div_pos (by linarith) (Real.exp_pos _)
  have hC'pos : 0 < C' := by rw [hC'def]; linarith
  have hC'geC : C ≤ C' := by rw [hC'def]; linarith
  have hC'geQ : (Real.log X + 2) / Real.exp (-c * Real.sqrt (Real.log X)) ≤ C' := by
    rw [hC'def]; linarith
  refine ⟨C', hC'pos, ?_⟩
  intro n
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have h0 : chebyshevTheta (((0 : ℕ) : ℝ)) = 0 := sumlog_theta_zero_small 0 (by norm_num)
    have h1 : Real.log ((((0 : ℕ) : ℝ)) + 1) - Real.log (((0 : ℕ) : ℝ)) = 0 := by norm_num
    rw [h0, h1]
    simp only [Nat.cast_zero, sub_zero, abs_zero, zero_mul, Real.log_zero, Real.sqrt_zero,
      mul_zero, Real.exp_zero, mul_one]
    linarith [hC'pos]
  · have hn1 : 1 ≤ n := hnpos
    have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    by_cases hnx : (n : ℝ) ≤ X
    · -- finite regime: use theta_err_term_le and monotonicity in log
      have hterm := theta_err_term_le n hn1
      have hlog_le : Real.log (n : ℝ) ≤ Real.log X := Real.log_le_log hnposR hnx
      have h1 : |chebyshevTheta (n : ℝ) - (n : ℝ)|
            * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ Real.log X + 2 := by linarith [hterm, hlog_le]
      have hexp_ge : Real.exp (-c * Real.sqrt (Real.log X))
          ≤ Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hsqrt : Real.sqrt (Real.log (n : ℝ)) ≤ Real.sqrt (Real.log X) :=
          Real.sqrt_le_sqrt hlog_le
        nlinarith [hc, hsqrt]
      have h2 : Real.log X + 2 ≤ C' * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by
        have hden : (0 : ℝ) < Real.exp (-c * Real.sqrt (Real.log X)) := Real.exp_pos _
        have hmul : (Real.log X + 2) / Real.exp (-c * Real.sqrt (Real.log X))
            * Real.exp (-c * Real.sqrt (Real.log X)) = Real.log X + 2 := by
          field_simp
        have hmul2 : (Real.log X + 2) / Real.exp (-c * Real.sqrt (Real.log X))
            * Real.exp (-c * Real.sqrt (Real.log X))
            ≤ C' * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by
          calc (Real.log X + 2) / Real.exp (-c * Real.sqrt (Real.log X))
                * Real.exp (-c * Real.sqrt (Real.log X))
              = Real.log X + 2 := hmul
            _ = (Real.log X + 2) / Real.exp (-c * Real.sqrt (Real.log X))
                * Real.exp (-c * Real.sqrt (Real.log X)) := hmul.symm
            _ ≤ C' * Real.exp (-c * Real.sqrt (Real.log X)) :=
                mul_le_mul_of_nonneg_right hC'geQ (Real.exp_pos _).le
            _ ≤ C' * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hexp_ge hC'pos.le
        linarith [hmul, hmul2]
      linarith [h1, h2]
    · -- exponential regime
      push_neg at hnx
      have hx0n : x₀ ≤ (n : ℝ) := le_trans hXx hnx.le
      have hE := hθ (n : ℝ) hx0n
      have hdl := log_succ_sub_log_le_inv n hn1
      have hdl_nn : 0 ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
        apply sub_nonneg.mpr
        apply Real.log_le_log hnposR
        linarith
      have hstep : |chebyshevTheta (n : ℝ) - (n : ℝ)|
          * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
          ≤ C * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by
        calc |chebyshevTheta (n : ℝ) - (n : ℝ)|
              * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
            ≤ (C * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))))
              * (1 / (n : ℝ)) := mul_le_mul hE hdl hdl_nn (by positivity)
          _ = C * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by field_simp
      calc |chebyshevTheta (n : ℝ) - (n : ℝ)|
            * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
          ≤ C * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := hstep
        _ ≤ C' * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hC'geC (Real.exp_pos _).le
/-- The θ-error sum is `O(N e^{-(c/2)√log N})`. -/
lemma theta_error_sum_le (C c x₀ : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hθ : ∀ t : ℝ, x₀ ≤ t →
      |chebyshevTheta t - t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t))) :
    ∃ K N₀ : ℝ, 0 < K ∧ ∀ N : ℕ, N₀ ≤ (N : ℝ) →
      (∑ n ∈ Finset.range N,
        |chebyshevTheta (n : ℝ) - (n : ℝ)| * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)))
        ≤ K * (N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by
  obtain ⟨C', hC', hterm⟩ := theta_err_term_uniform C c x₀ hC hc hθ
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (sum_exp_neg_bound c hc)
  refine ⟨C' * 2, (M₀ : ℝ), by linarith [hC'], ?_⟩
  intro N hN
  have hNM : M₀ ≤ N := by exact_mod_cast hN
  have hsum : (∑ n ∈ Finset.range N,
        |chebyshevTheta (n : ℝ) - (n : ℝ)| * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)))
      ≤ ∑ n ∈ Finset.range N, C' * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) :=
    Finset.sum_le_sum (fun n _ => hterm n)
  have hsum2 : (∑ n ∈ Finset.range N, C' * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))))
      = C' * ∑ n ∈ Finset.range N, Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by
    rw [Finset.mul_sum]
  have hbound := hM₀ N hNM
  calc (∑ n ∈ Finset.range N,
        |chebyshevTheta (n : ℝ) - (n : ℝ)| * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)))
      ≤ C' * ∑ n ∈ Finset.range N, Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by
        rw [← hsum2]; exact hsum
    _ ≤ C' * (2 * (N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hbound (le_of_lt hC')
    _ = C' * 2 * (N : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (N : ℝ))) := by ring

open Filter

/-- Eventually `log x ≤ x (log x)^{-C}` (real form). -/
lemma eventually_log_le_mul_rpow_neg (C : ℝ) (hC : 0 < C) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ x * (Real.log x) ^ (-C) := by
  have hlittle : (fun x : ℝ => (Real.log x) ^ (C + 1)) =o[atTop] (fun x : ℝ => x ^ (1:ℝ)) :=
    isLittleO_log_rpow_rpow_atTop (C + 1) (by norm_num)
  have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ (C + 1) / x ^ (1:ℝ)) atTop (nhds 0) :=
    hlittle.tendsto_div_nhds_zero
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_gt_atTop (Real.exp 1)] with x hxlim hx1
  have hxpos : (0 : ℝ) < x := lt_trans (Real.exp_pos 1) hx1
  have h1x : (1 : ℝ) < x := by
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hlogpos : 0 < Real.log x := Real.log_pos h1x
  have hpow_le : (Real.log x) ^ (C + 1) ≤ x := by
    rw [Real.rpow_one, div_le_iff₀ hxpos] at hxlim
    linarith
  have hsplit : (Real.log x) ^ (C + 1) = (Real.log x) ^ C * Real.log x := by
    rw [Real.rpow_add hlogpos, Real.rpow_one]
  have hmul : (Real.log x) ^ C * Real.log x ≤ x := by rw [← hsplit]; exact hpow_le
  have hCpow : 0 < (Real.log x) ^ C := Real.rpow_pos_of_pos hlogpos C
  have hineq : Real.log x ≤ x / (Real.log x) ^ C := by
    rw [le_div_iff₀ hCpow]; linarith
  calc Real.log x ≤ x / (Real.log x) ^ C := hineq
    _ = x * (Real.log x) ^ (-C) := by
        rw [Real.rpow_neg hlogpos.le, div_eq_mul_inv]

/-- Eventual ℕ-version: `log M ≤ M (log M)^{-C}`. -/
lemma exists_log_le_mul_rpow_neg (C : ℝ) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ M : ℕ, N₀ ≤ M → Real.log (M : ℝ) ≤ (M : ℝ) * (Real.log (M : ℝ)) ^ (-C) := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (eventually_log_le_mul_rpow_neg C hC)
  refine ⟨max (Nat.ceil x₀) 3, fun M hM => ?_⟩
  have hx₀le : x₀ ≤ (M : ℝ) := by
    have h1 : x₀ ≤ (Nat.ceil x₀ : ℝ) := Nat.le_ceil x₀
    have h2 : ((Nat.ceil x₀ : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hM)
    linarith
  exact hx₀ (M : ℝ) hx₀le

/-- Eventual ℕ-version of the exponential decay vs power: with constant. -/
lemma exists_exp_le_rpow_neg (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ K N₀ : ℕ, 0 < (K : ℝ) ∧ ∀ M : ℕ, N₀ ≤ M →
      Real.exp (-c * Real.sqrt (Real.log (M : ℝ)))
        ≤ (K : ℝ) * (Real.log (M : ℝ)) ^ (-C) := by
  have hbig := exp_neg_c_sqrt_log_isBigO_pow c C hc hC
  obtain ⟨K, x₀, hK, hbound⟩ := hbig
  have hKpos : 0 < K := hK
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ M : ℕ, N₀ ≤ M → x₀ ≤ (M : ℝ) := by
    refine ⟨max (Nat.ceil x₀) 2, fun M hM => ?_⟩
    have h1 : x₀ ≤ (Nat.ceil x₀ : ℝ) := Nat.le_ceil x₀
    have h2 : ((Nat.ceil x₀ : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hM)
    linarith
  refine ⟨Nat.ceil K + 1, max N₀ 2, ?_, fun M hM => ?_⟩
  · have hKle : K ≤ ((Nat.ceil K + 1 : ℕ) : ℝ) := by
      have h1 : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
      have h2 : ((Nat.ceil K : ℕ) : ℝ) ≤ ((Nat.ceil K + 1 : ℕ) : ℝ) := by
        have : Nat.ceil K ≤ Nat.ceil K + 1 := Nat.le_succ _
        exact_mod_cast this
      linarith
    have hceil : 0 < (Nat.ceil K + 1 : ℕ) := by omega
    exact_mod_cast hceil
  · have hMN₀ : N₀ ≤ M := le_trans (le_max_left _ _) hM
    have hx : x₀ ≤ (M : ℝ) := hN₀ M hMN₀
    have hb := hbound (M : ℝ) hx
    rw [abs_of_pos (Real.exp_pos _)] at hb
    have hlogpos : 0 < Real.log (M : ℝ) := by
      have h2 : (2:ℕ) ≤ M := le_trans (le_max_right _ _) hM
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    rw [abs_of_pos (Real.rpow_pos_of_pos hlogpos (-C))] at hb
    have hKle : K ≤ ((Nat.ceil K + 1 : ℕ) : ℝ) := by
      have h1 : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
      have h2 : ((Nat.ceil K : ℕ) : ℝ) ≤ ((Nat.ceil K + 1 : ℕ) : ℝ) := by
        have : Nat.ceil K ≤ Nat.ceil K + 1 := Nat.le_succ _
        exact_mod_cast this
      linarith
    calc Real.exp (-c * Real.sqrt (Real.log (M : ℝ)))
        ≤ K * (Real.log (M : ℝ)) ^ (-C) := hb
      _ ≤ ((Nat.ceil K + 1 : ℕ) : ℝ) * (Real.log (M : ℝ)) ^ (-C) :=
          mul_le_mul_of_nonneg_right hKle (Real.rpow_pos_of_pos hlogpos (-C)).le

open Filter

/-- Exact decomposition of `sum (log p)^2 - (M log M - M)`. -/
lemma sum_log_sq_sub_target_eq (M : ℕ) :
    (∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
        - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))
      = (chebyshevTheta (M : ℝ) - (M : ℝ)) * Real.log (M : ℝ)
        + ((M : ℝ) - ∑ n ∈ Finset.range M,
            (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)))
        - ∑ n ∈ Finset.range M,
            (chebyshevTheta (n : ℝ) - (n : ℝ))
              * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
  rw [sum_log_sq_primes_abel M]
  have hsub : (∑ n ∈ Finset.range M,
        (chebyshevTheta (n : ℝ) - (n : ℝ))
          * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)))
      = (∑ n ∈ Finset.range M,
          chebyshevTheta (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)))
        - ∑ n ∈ Finset.range M,
            (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hsub]
  ring

/-- `Δlog_n = log(n+1) - log n` is nonnegative. -/
lemma log_succ_sub_log_nonneg (n : ℕ) :
    0 ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0; norm_num
  · apply sub_nonneg.mpr
    apply Real.log_le_log (by exact_mod_cast hnpos)
    linarith [show (0:ℝ) < (n:ℝ) by exact_mod_cast hnpos]

theorem natBigO_sum_log_sq_primes (C : ℝ) (hC : 0 < C) :
    natBigO (fun M : ℕ =>
        (∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
          - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)))
      (fun M : ℕ => (M : ℝ) * (Real.log (M : ℝ)) ^ (-C)) := by
  obtain ⟨C₀, c, hC₀, hc, x₀, hθ⟩ := sumlog_theta_error_bound
  obtain ⟨K₂, N₂, hK₂, hEsum⟩ := theta_error_sum_le C₀ c x₀ hC₀ hc hθ
  obtain ⟨N₃, hlog⟩ := exists_log_le_mul_rpow_neg C hC
  obtain ⟨K₄, N₄, hK₄, hexp⟩ := exists_exp_le_rpow_neg (c / 2) C (by linarith) hC
  obtain ⟨K₅, N₅, hK₅, hexp5⟩ := exists_exp_le_rpow_neg c (C + 1) hc (by linarith)
  set Kres : ℝ := 3 + |Real.log (Stirling.stirlingSeq 1)| + |Real.log (Real.sqrt Real.pi)| with hKres
  have hKres0 : 0 ≤ Kres := by rw [hKres]; positivity
  set N₂' : ℕ := Nat.ceil N₂ with hN₂'
  set N₀ : ℕ := max (max N₂' N₃) (max N₄ (max N₅ (max (Nat.ceil x₀) 4))) with hN₀
  have hN₂ : N₂' ≤ N₀ := le_trans (le_max_left N₂' N₃) (le_max_left _ _)
  have hN₃ : N₃ ≤ N₀ := le_trans (le_max_right N₂' N₃) (le_max_left _ _)
  have hN₄ : N₄ ≤ N₀ := le_trans (le_max_left N₄ _) (le_max_right _ _)
  have hN₅ : N₅ ≤ N₀ := le_trans (le_trans (le_max_left N₅ _) (le_max_right N₄ _)) (le_max_right _ _)
  have hNceil : Nat.ceil x₀ ≤ N₀ :=
    le_trans (le_trans (le_trans (le_max_left (Nat.ceil x₀) 4) (le_max_right N₅ _))
      (le_max_right N₄ _)) (le_max_right _ _)
  have hN4 : 4 ≤ N₀ :=
    le_trans (le_trans (le_trans (le_max_right (Nat.ceil x₀) 4) (le_max_right N₅ _))
      (le_max_right N₄ _)) (le_max_right _ _)
  unfold natBigO BigO
  refine ⟨C₀ * K₅ + K₂ * K₄ + Kres + 1, (N₀ : ℝ) + 1, ?_, ?_⟩
  · nlinarith [hC₀, hK₂, hK₄, hK₅, hKres0]
  · intro x hx
    set M : ℕ := Nat.floor x with hMdef
    have hMge : N₀ ≤ M := by
      rw [hMdef]
      apply Nat.le_floor
      have : (N₀ : ℝ) + 1 ≤ x := hx
      push_cast
      linarith
    have hM₂ : N₂' ≤ M := le_trans hN₂ hMge
    have hM₃ : N₃ ≤ M := le_trans hN₃ hMge
    have hM₄ : N₄ ≤ M := le_trans hN₄ hMge
    have hM₅ : N₅ ≤ M := le_trans hN₅ hMge
    have hMceil : Nat.ceil x₀ ≤ M := le_trans hNceil hMge
    have hM4 : 4 ≤ M := le_trans hN4 hMge
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlogMpos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hlogMnn : 0 ≤ Real.log (M : ℝ) := hlogMpos.le
    set L : ℝ := Real.log (M : ℝ) with hL
    set E : ℝ := Real.exp (-c * Real.sqrt L) with hE
    -- pointwise bounds
    have hres := main_residual_abs_le M hM4
    have hx0M : x₀ ≤ (M : ℝ) := by
      have h := Nat.le_ceil x₀
      exact le_trans (le_trans h (by exact_mod_cast hMceil)) le_rfl
    have hEM : |chebyshevTheta (M : ℝ) - (M : ℝ)| ≤ C₀ * (M : ℝ) * E := by
      have h := hθ (M : ℝ) (by
        have h1 : x₀ ≤ (Nat.ceil x₀ : ℝ) := Nat.le_ceil x₀
        have h2 : ((Nat.ceil x₀ : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMceil
        linarith)
      simpa [hL, hE] using h
    have hE5 := hexp5 M hM₅
    have hexp5' : E ≤ K₅ * L ^ (-(C + 1)) := by
      simpa [hE, hL] using hE5
    have hElog : |chebyshevTheta (M : ℝ) - (M : ℝ)| * Real.log (M : ℝ)
        ≤ C₀ * K₅ * ((M : ℝ) * L ^ (-C)) := by
      have h1 : |chebyshevTheta (M : ℝ) - (M : ℝ)| * Real.log (M : ℝ)
          ≤ (C₀ * (M : ℝ) * E) * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_right hEM hlogMnn
      have h2 : E * Real.log (M : ℝ) ≤ K₅ * L ^ (-C) := by
        have hmul : E * Real.log (M : ℝ) ≤ (K₅ * L ^ (-(C + 1))) * L :=
          mul_le_mul_of_nonneg_right hexp5' hlogMnn
        have hrpow : L ^ (-(C + 1)) * L = L ^ (-C) := by
          have h1 : L ^ (-(C + 1)) * L = L ^ (-(C + 1)) * L ^ (1:ℝ) := by rw [Real.rpow_one]
          rw [h1, ← Real.rpow_add hlogMpos]
          ring_nf
        calc E * Real.log (M : ℝ) ≤ (K₅ * L ^ (-(C + 1))) * L := hmul
          _ = K₅ * (L ^ (-(C + 1)) * L) := by ring
          _ = K₅ * L ^ (-C) := by rw [hrpow]
      calc |chebyshevTheta (M : ℝ) - (M : ℝ)| * Real.log (M : ℝ)
          ≤ (C₀ * (M : ℝ) * E) * Real.log (M : ℝ) := h1
        _ = C₀ * (M : ℝ) * (E * Real.log (M : ℝ)) := by ring
        _ ≤ C₀ * (M : ℝ) * (K₅ * L ^ (-C)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact h2
        _ = C₀ * K₅ * ((M : ℝ) * L ^ (-C)) := by ring
    have hlogAbs : Real.log (M : ℝ) ≤ (M : ℝ) * L ^ (-C) := by
      simpa [hL] using hlog M hM₃
    -- theta error sum bound
    have hEsumM := hEsum M (by
      have h1 : N₂ ≤ (N₂' : ℝ) := Nat.le_ceil N₂
      have h2 : (N₂' : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₂
      linarith)
    have hexpM := hexp M hM₄
    have hu_bound : |∑ n ∈ Finset.range M,
          (chebyshevTheta (n : ℝ) - (n : ℝ))
            * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))|
        ≤ K₂ * K₄ * ((M : ℝ) * L ^ (-C)) := by
      have h1 : |∑ n ∈ Finset.range M,
            (chebyshevTheta (n : ℝ) - (n : ℝ))
              * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))|
          ≤ ∑ n ∈ Finset.range M,
              |(chebyshevTheta (n : ℝ) - (n : ℝ))
                * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      have h2 : (∑ n ∈ Finset.range M,
              |(chebyshevTheta (n : ℝ) - (n : ℝ))
                * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))|)
          = ∑ n ∈ Finset.range M,
              |chebyshevTheta (n : ℝ) - (n : ℝ)|
                * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [abs_mul, abs_of_nonneg (log_succ_sub_log_nonneg n)]
      have h3 : (∑ n ∈ Finset.range M,
              |chebyshevTheta (n : ℝ) - (n : ℝ)|
                * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))) ≤ K₂ * (M : ℝ) * Real.exp (-(c / 2) * Real.sqrt L) := by
        rw [hL]
        exact hEsumM
      have h4 : Real.exp (-(c / 2) * Real.sqrt L) ≤ K₄ * L ^ (-C) := by
        simpa [hL] using hexpM
      have h5 : K₂ * (M : ℝ) * Real.exp (-(c / 2) * Real.sqrt L)
          ≤ K₂ * K₄ * ((M : ℝ) * L ^ (-C)) := by
        have hpos : (0 : ℝ) ≤ K₂ * (M : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ K₂ * (M:ℝ) by positivity)
        nlinarith [this]
      linarith [h1, h2 ▸ h1, h3, h5]
    set Aexpr : ℝ := (chebyshevTheta (M : ℝ) - (M : ℝ)) * Real.log (M : ℝ)
      + ((M : ℝ) - ∑ n ∈ Finset.range M,
          (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))) with hAexpr
    set Bexpr : ℝ := ∑ n ∈ Finset.range M,
      (chebyshevTheta (n : ℝ) - (n : ℝ))
        * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) with hBexpr
    have habsE : |(chebyshevTheta (M : ℝ) - (M : ℝ)) * Real.log (M : ℝ)|
        ≤ C₀ * K₅ * ((M : ℝ) * L ^ (-C)) := by
      rw [abs_mul, abs_of_nonneg hlogMnn]
      exact hElog
    have hres' : |(M : ℝ) - ∑ n ∈ Finset.range M,
          (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))|
        ≤ Kres * Real.log (M : ℝ) := by
      rw [hKres]; exact hres
    have hresB : |(M : ℝ) - ∑ n ∈ Finset.range M,
          (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))|
        ≤ Kres * ((M : ℝ) * L ^ (-C)) := by
      have := mul_le_mul_of_nonneg_left hlogAbs hKres0
      linarith [hres']
    have hB : |Bexpr| ≤ K₂ * K₄ * ((M : ℝ) * L ^ (-C)) := by
      rw [hBexpr]; exact hu_bound
    have hEterm : |(chebyshevTheta (M : ℝ) - (M : ℝ)) * Real.log (M : ℝ)|
        ≤ C₀ * K₅ * ((M : ℝ) * L ^ (-C)) := habsE
    have hRterm : |(M : ℝ) - ∑ n ∈ Finset.range M,
          (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))|
        ≤ Kres * ((M : ℝ) * L ^ (-C)) := hresB
    have hA_bound : |Aexpr| ≤ C₀ * K₅ * ((M : ℝ) * L ^ (-C))
        + Kres * ((M : ℝ) * L ^ (-C)) := by
      rw [hAexpr]
      have := abs_add_le ((chebyshevTheta (M : ℝ) - (M : ℝ)) * Real.log (M : ℝ))
        ((M : ℝ) - ∑ n ∈ Finset.range M,
          (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)))
      linarith [this, hEterm, hRterm]
    have htri : |Aexpr - Bexpr| ≤ C₀ * K₅ * ((M : ℝ) * L ^ (-C))
        + Kres * ((M : ℝ) * L ^ (-C)) + K₂ * K₄ * ((M : ℝ) * L ^ (-C)) := by
      have h := abs_sub_le Aexpr 0 Bexpr
      have h' : |Aexpr - Bexpr| ≤ |Aexpr| + |Bexpr| := by simpa using h
      linarith [h', hA_bound, hB]
    have htarget_pos : (0 : ℝ) ≤ (M : ℝ) * L ^ (-C) := by positivity
    have htarget_abs : |(M : ℝ) * L ^ (-C)| = (M : ℝ) * L ^ (-C) := abs_of_nonneg htarget_pos
    have hconst : C₀ * K₅ * ((M : ℝ) * L ^ (-C)) + Kres * ((M : ℝ) * L ^ (-C))
        + K₂ * K₄ * ((M : ℝ) * L ^ (-C))
        = (C₀ * K₅ + K₂ * K₄ + Kres) * ((M : ℝ) * L ^ (-C)) := by ring
    have hstep : |Aexpr - Bexpr| ≤ (C₀ * K₅ + K₂ * K₄ + Kres) * ((M : ℝ) * L ^ (-C)) := by
      rw [← hconst]
      exact htri
    have hle : (C₀ * K₅ + K₂ * K₄ + Kres) * ((M : ℝ) * L ^ (-C))
        ≤ (C₀ * K₅ + K₂ * K₄ + Kres + 1) * ((M : ℝ) * L ^ (-C)) := by
      have hpos : (0 : ℝ) ≤ (M : ℝ) * L ^ (-C) := htarget_pos
      nlinarith [hpos]
    have hgoal : |(∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
          - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))| = |Aexpr - Bexpr| := by
      have hident := sum_log_sq_sub_target_eq M
      have : (∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
          - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) = Aexpr - Bexpr := by
        rw [hident, hAexpr, hBexpr]
      rw [this]
    rw [hgoal, htarget_abs]
    exact hstep.trans hle

open Filter

/-- The main-term difference between `M = ceil X` and `X` is `O(log X)`. -/
lemma abs_ceil_main_diff_le (X : ℝ) (hX : 4 ≤ X) :
    |((Nat.ceil X : ℝ) * Real.log ((Nat.ceil X : ℝ)) - (Nat.ceil X : ℝ))
        - (X * Real.log X - X)| ≤ 4 * Real.log X := by
  set M : ℕ := Nat.ceil X with hMdef
  have hXle : X ≤ (M : ℝ) := Nat.le_ceil X
  have hMlt : (M : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ X)
  have hXpos : (0 : ℝ) < X := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hXpos hXle
  have hXM_nn : 0 ≤ (M : ℝ) - X := by linarith
  have hXM_1 : (M : ℝ) - X ≤ 1 := by linarith
  have hXM_abs : |(M : ℝ) - X| ≤ 1 := by rw [abs_of_nonneg hXM_nn]; exact hXM_1
  have hX1 : (1 : ℝ) < X := by linarith
  have hlogXpos : 0 < Real.log X := Real.log_pos hX1
  have hlogX1 : 1 ≤ Real.log X := by
    have h4 : (1 : ℝ) ≤ Real.log 4 := by
      have hexp : Real.exp 1 ≤ (4:ℝ) := by linarith [Real.exp_one_lt_three]
      have h := Real.log_le_log (Real.exp_pos 1) hexp
      simpa [Real.log_exp] using h
    have h4X : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    linarith
  -- log M ≤ 2 log X
  have hM2X : (M : ℝ) ≤ 2 * X := by linarith
  have hlogM2 : Real.log (M : ℝ) ≤ 2 * Real.log X := by
    have h1 : Real.log (M : ℝ) ≤ Real.log (2 * X) :=
      Real.log_le_log hMpos hM2X
    have h2 : Real.log (2 * X) = Real.log 2 + Real.log X :=
      Real.log_mul (by norm_num) hXpos.ne'
    have hlog2le : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith : (2:ℝ) ≤ X)
    linarith
  -- X (log M - log X) ≤ 1 and nonnegative
  have hratio : Real.log (M : ℝ) - Real.log X = Real.log ((M : ℝ) / X) := by
    rw [Real.log_div hMpos.ne' hXpos.ne']
  have hratio_nn : 0 ≤ Real.log (M : ℝ) - Real.log X := by
    apply sub_nonneg.mpr
    exact Real.log_le_log hXpos hXle
  have hratio_le : (X : ℝ) * (Real.log (M : ℝ) - Real.log X) ≤ 1 := by
    have hlog_le : Real.log ((M : ℝ) / X) ≤ (M : ℝ) / X - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hmul : X * Real.log ((M : ℝ) / X) ≤ X * ((M : ℝ) / X - 1) :=
      mul_le_mul_of_nonneg_left hlog_le hXpos.le
    have heq : X * ((M : ℝ) / X - 1) = (M : ℝ) - X := by field_simp
    rw [hratio]
    linarith [hmul, heq]
  have hratio_abs : |X * (Real.log (M : ℝ) - Real.log X)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hXpos.le hratio_nn)]
    exact hratio_le
  -- decomposition
  have hdecomp : (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) - (X * Real.log X - X)
      = ((M : ℝ) - X) * Real.log (M : ℝ) + X * (Real.log (M : ℝ) - Real.log X)
        - ((M : ℝ) - X) := by ring
  rw [hdecomp]
  have hlogM_abs : |Real.log (M : ℝ)| ≤ 2 * Real.log X := by
    rw [abs_of_pos (Real.log_pos (by linarith : (1:ℝ) < (M:ℝ)))]
    exact hlogM2
  calc |((M : ℝ) - X) * Real.log (M : ℝ) + X * (Real.log (M : ℝ) - Real.log X)
        - ((M : ℝ) - X)|
      ≤ |((M : ℝ) - X) * Real.log (M : ℝ) + X * (Real.log (M : ℝ) - Real.log X)|
        + |((M : ℝ) - X)| := by
        have h := abs_sub_le (((M : ℝ) - X) * Real.log (M : ℝ)
          + X * (Real.log (M : ℝ) - Real.log X)) 0 ((M : ℝ) - X)
        have h' : |((M : ℝ) - X) * Real.log (M : ℝ) + X * (Real.log (M : ℝ) - Real.log X)
            - ((M : ℝ) - X)|
            ≤ |((M : ℝ) - X) * Real.log (M : ℝ) + X * (Real.log (M : ℝ) - Real.log X)|
              + |((M : ℝ) - X)| := by
          calc |((M : ℝ) - X) * Real.log (M : ℝ) + X * (Real.log (M : ℝ) - Real.log X)
                - ((M : ℝ) - X)|
              ≤ |((M : ℝ) - X) * Real.log (M : ℝ) + X * (Real.log (M : ℝ) - Real.log X) - 0|
                + |0 - ((M : ℝ) - X)| := h
            _ = |((M : ℝ) - X) * Real.log (M : ℝ) + X * (Real.log (M : ℝ) - Real.log X)|
                + |((M : ℝ) - X)| := by simp [sub_zero, abs_sub_comm]
        exact h'
    _ ≤ (|((M : ℝ) - X) * Real.log (M : ℝ)| + |X * (Real.log (M : ℝ) - Real.log X)|)
        + |((M : ℝ) - X)| := by
        have h := abs_add_le (((M : ℝ) - X) * Real.log (M : ℝ))
          (X * (Real.log (M : ℝ) - Real.log X))
        linarith [h]
    _ ≤ 4 * Real.log X := by
        have h1 : |((M : ℝ) - X) * Real.log (M : ℝ)| ≤ 1 * (2 * Real.log X) := by
          rw [abs_mul]
          exact mul_le_mul hXM_abs hlogM_abs (abs_nonneg _) (by norm_num)
        linarith [h1, hratio_abs, hXM_abs, hlogX1]
/-- Real-variable form of `sum_log_sq_primes` (the axiom's statement). -/
theorem sum_log_sq_primes (C : ℝ) (hC : 0 < C) :
    BigO (fun N : ℝ =>
        (∑ p ∈ (Finset.range (⌈N⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
          - (N * Real.log N - N))
      (fun N => N * (Real.log N) ^ (-C)) := by
  have hnat := natBigO_sum_log_sq_primes C hC
  unfold natBigO at hnat
  obtain ⟨K, x₀, hK, hbound⟩ := hnat
  obtain ⟨x₁, hx₁⟩ := eventually_atTop.mp (eventually_log_le_mul_rpow_neg C hC)
  refine ⟨2 * K + 4, max (max x₀ x₁) 4, by nlinarith, ?_⟩
  intro X hX
  have hXx₀ : x₀ ≤ X := le_trans (le_trans (le_max_left x₀ x₁) (le_max_left _ _)) hX
  have hXx₁ : x₁ ≤ X := le_trans (le_trans (le_max_right x₀ x₁) (le_max_left _ _)) hX
  have hX4 : 4 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < X := by linarith
  set M : ℕ := Nat.ceil X with hMdef
  have hMX : X ≤ (M : ℝ) := Nat.le_ceil X
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hXpos hMX
  have hMge : x₀ ≤ (M : ℝ) := le_trans hXx₀ hMX
  have hfM := hbound (M : ℝ) hMge
  have hfM' : |(∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
        - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))|
      ≤ K * ((M : ℝ) * (Real.log (M : ℝ)) ^ (-C)) := by
    have hlogMpos' : 0 < Real.log (M : ℝ) := by
      have h1 : Real.log X ≤ Real.log (M : ℝ) := Real.log_le_log hXpos hMX
      have h2 : 0 < Real.log X := Real.log_pos (by linarith)
      linarith
    simpa [abs_of_pos (Real.rpow_pos_of_pos hlogMpos' (-C))] using hfM
  have hceil : |((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (X * Real.log X - X)|
      ≤ 4 * Real.log X := abs_ceil_main_diff_le X hX4
  -- ratio bounds: M <= 2X, log M >= log X
  have hM2X : (M : ℝ) ≤ 2 * X := by
    have hlt : (M : ℝ) < X + 1 := Nat.ceil_lt_add_one hXpos.le
    linarith
  have hlogMge : Real.log X ≤ Real.log (M : ℝ) := Real.log_le_log hXpos hMX
  have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogMpos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le hlogXpos hlogMge
  have hgMnn : 0 ≤ (M : ℝ) * (Real.log (M : ℝ)) ^ (-C) := by positivity
  have hgMle : K * ((M : ℝ) * (Real.log (M : ℝ)) ^ (-C)) ≤ K * (2 * (X * (Real.log X) ^ (-C))) := by
    have hrpow : (Real.log (M : ℝ)) ^ (-C) ≤ (Real.log X) ^ (-C) := by
      apply Real.rpow_le_rpow_of_nonpos hlogXpos hlogMge
      linarith
    have hg : (M : ℝ) * (Real.log (M : ℝ)) ^ (-C) ≤ (M : ℝ) * (Real.log X) ^ (-C) :=
      mul_le_mul_of_nonneg_left hrpow hMpos.le
    have hg2 : (M : ℝ) * (Real.log X) ^ (-C) ≤ 2 * (X * (Real.log X) ^ (-C)) := by
      rw [show 2 * (X * (Real.log X) ^ (-C)) = 2 * X * (Real.log X) ^ (-C) from by ring]
      apply mul_le_mul_of_nonneg_right hM2X
      positivity
    nlinarith [hg, hg2, hK]
  have hgXpos : 0 < X * (Real.log X) ^ (-C) := by positivity
  have hlogX_le : Real.log X ≤ X * (Real.log X) ^ (-C) := hx₁ X hXx₁
  have hhX : 4 * Real.log X ≤ 4 * (X * (Real.log X) ^ (-C)) := by
    linarith [hlogX_le]
  -- final triangle
  have htri : |(∑ p ∈ (Finset.range (⌈X⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
        - (X * Real.log X - X)|
      ≤ |(∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
          - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))|
        + |((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (X * Real.log X - X)| := by
    have hceil_eq : ⌈X⌉₊ = M := hMdef.symm
    rw [hceil_eq]
    have hd : (∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
          - (X * Real.log X - X)
        = ((∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
            - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)))
          + (((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (X * Real.log X - X)) := by ring
    rw [hd]
    exact abs_add_le _ _
  have hgX_abs : |X * (Real.log X) ^ (-C)| = X * (Real.log X) ^ (-C) := abs_of_nonneg hgXpos.le
  rw [hgX_abs]
  have hsum : |(∑ p ∈ (Finset.range (⌈X⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
        - (X * Real.log X - X)|
      ≤ (2 * K + 4) * (X * (Real.log X) ^ (-C)) := by
    calc _ ≤ |(∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ)) ^ 2)
          - ((M : ℝ) * Real.log (M : ℝ) - (M : ℝ))|
        + |((M : ℝ) * Real.log (M : ℝ) - (M : ℝ)) - (X * Real.log X - X)| := htri
      _ ≤ K * ((M : ℝ) * (Real.log (M : ℝ)) ^ (-C)) + 4 * Real.log X := by linarith [hfM', hceil]
      _ ≤ K * (2 * (X * (Real.log X) ^ (-C))) + 4 * (X * (Real.log X) ^ (-C)) := by linarith [hgMle, hhX]
      _ = (2 * K + 4) * (X * (Real.log X) ^ (-C)) := by ring
  exact hsum
