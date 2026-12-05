/-
Chapter 16c: Laplace-transform infrastructure for the Type I axioms (§15.3, §15.4).

This file starts the formalization of the analytic core behind `Vmin_11_o_of_NL`:
the Laplace sum `L₁(t) = Σ Λ₁(n) e^{-nt}` (defined in Chapter16) is rewritten by
Abel summation against the partial sums of `Λ₁`, the first step of the
"mean of Λ₁ (Lemma 15.7a) → mean pole at s=2 (residue -1/L) → residue cancellation
(Theorem 15.7 step 3) → contour estimate" route of paper §15.3.
-/
import Goldbach.Chapter16_LaplaceMellin

open scoped BigOperators
open Filter

noncomputable section
/-- Abel summation-by-parts identity for a Laplace-type sum (generic sequence). -/
lemma laplace_abel_range (a : ℕ → ℂ) (t : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), a n * Complex.exp (-((n : ℝ) * t)))
      = (∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), a k)
            * (Complex.exp (-((n : ℝ) * t)) - Complex.exp (-(((n + 1 : ℕ) : ℝ) * t))))
        + (∑ k ∈ Finset.range (N + 1), a k) * Complex.exp (-((N : ℝ) * t)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hL : (∑ n ∈ Finset.range (N + 2), a n * Complex.exp (-((n : ℝ) * t)))
          = (∑ n ∈ Finset.range (N + 1), a n * Complex.exp (-((n : ℝ) * t)))
            + a (N + 1) * Complex.exp (-(((N + 1 : ℕ) : ℝ) * t)) := by
        rw [Finset.sum_range_succ]
      have hS : (∑ n ∈ Finset.range (N + 1), (∑ k ∈ Finset.range (n + 1), a k)
            * (Complex.exp (-((n : ℝ) * t)) - Complex.exp (-(((n + 1 : ℕ) : ℝ) * t))))
          = (∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), a k)
              * (Complex.exp (-((n : ℝ) * t)) - Complex.exp (-(((n + 1 : ℕ) : ℝ) * t))))
            + (∑ k ∈ Finset.range (N + 1), a k)
              * (Complex.exp (-((N : ℝ) * t)) - Complex.exp (-(((N + 1 : ℕ) : ℝ) * t))) := by
        rw [Finset.sum_range_succ]
      have hA : (∑ k ∈ Finset.range (N + 2), a k)
          = (∑ k ∈ Finset.range (N + 1), a k) + a (N + 1) := by
        rw [Finset.sum_range_succ]
      rw [hL, hS, hA]
      have ih' := ih
      rw [ih']
      ring
/-- `L₁(t)` as a `range (N+1)` sum. -/
lemma L1t_eq_sum_range (N : ℕ) (t : ℝ) :
    L1t N t = ∑ n ∈ Finset.range (N + 1), (vaughanLambda1 N n : ℂ) * Complex.exp (-((n : ℝ) * t)) := by
  unfold L1t
  rw [show Finset.Icc 1 N = (Finset.range (N + 1)).filter (fun n : ℕ => 0 < n) from by
    ext n
    simp [Finset.mem_Icc, Finset.mem_range]
    omega]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h0 : 0 < n
  · rw [if_pos h0]
  · rw [if_neg h0]
    have hn0 : n = 0 := by omega
    subst hn0
    simp [vaughanLambda1]

/-- Abel identity for `L₁(t)`: sum-by-parts against the partial sums of `Λ₁`. -/
lemma L1t_abel_identity (N : ℕ) (t : ℝ) (hN : 1 ≤ N) :
    L1t N t =
      (∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), (vaughanLambda1 N k : ℂ))
        * (Complex.exp (-((n : ℝ) * t)) - Complex.exp (-(((n + 1 : ℕ) : ℝ) * t))))
      + (∑ k ∈ Finset.range (N + 1), (vaughanLambda1 N k : ℂ)) * Complex.exp (-((N : ℝ) * t)) := by
  have hgen := laplace_abel_range (fun k => (vaughanLambda1 N k : ℂ)) t N
  rw [L1t_eq_sum_range, hgen]


/-- Tendsto form of the weighted Möbius sum at the truncation point `⌊vaughanU N⌋`
(the `B(U)+1 → 0` ingredient of the quantitative mean of `Λ₁`, Lemma 15.7a). -/
lemma moebius_log_div_sum_vaughanU_tendsto :
    Filter.Tendsto
      (fun N : ℕ => ∑ d ∈ Finset.Icc 1 ⌊vaughanU N⌋₊, moebius d * Real.log (d : ℝ) / (d : ℝ))
      Filter.atTop (nhds (-1)) := by
  have hfloor : Filter.Tendsto (fun N : ℕ => ⌊vaughanU N⌋₊) Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp vaughanU_tendsto
  exact moebius_log_div_sum_tendsto.comp hfloor

/-- The Möbius sum `M₁(U) = Σ_{d≤U} μ(d)/d` tends to `0` along the Vaughan truncation
(the `M₁(U) → 0` ingredient of the quantitative mean of `Λ₁`). -/
lemma M1U_vaughan_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => M1U (vaughanU N)) Filter.atTop (nhds 0) :=
  M1U_vaughan_tendsto
/-- Integer-indexed Möbius sum `Σ_{1≤d≤U} μ(d)/d` (matches the real-cutoff sums appearing in
`sum_vaughanLambda1_partial_main_form`). -/
def M1Nat (U : ℕ) : ℝ :=
  ∑ d ∈ (Finset.range (U + 1)).filter (fun d : ℕ => 0 < d), moebius d / (d : ℝ)

/-- `M1Nat ⌊vaughanU N⌋ → 0` (the `M₁(U) → 0` input of Lemma 15.7a in integer form). -/
lemma M1Nat_vaughan_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => M1Nat ⌊vaughanU N⌋₊) Filter.atTop (nhds 0) := by
  have hfloor : Filter.Tendsto (fun N : ℕ => ⌊vaughanU N⌋₊) Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp vaughanU_tendsto
  have hM : Filter.Tendsto (fun U : ℕ => M1U (U : ℝ)) Filter.atTop (nhds 0) := M1U_tendsto_zero
  have hcomp := hM.comp hfloor
  refine hcomp.congr' ?_
  filter_upwards with N
  simp [M1Nat, M1U, Nat.ceil_natCast]

/-- `Σ_{1≤d≤U} μ(d) log d/d` in integer form (the `B(U)` of Lemma 15.7a; limit `-1`). -/
def BNat (U : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 U, moebius d * Real.log (d : ℝ) / (d : ℝ)

/-- `BNat ⌊vaughanU N⌋ → -1`. -/
lemma BNat_vaughan_tendsto :
    Filter.Tendsto (fun N : ℕ => BNat ⌊vaughanU N⌋₊) Filter.atTop (nhds (-1)) := by
  have hfloor : Filter.Tendsto (fun N : ℕ => ⌊vaughanU N⌋₊) Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp vaughanU_tendsto
  exact moebius_log_div_sum_tendsto.comp hfloor

/-- `(log N)^{1/4} → ∞`. -/
lemma tendsto_log_rpow_quarter_atTop :
    Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (1/4 : ℝ)) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hlog

/-- `(log N)^{1/8} → ∞`. -/
lemma tendsto_log_rpow_eighth_atTop :
    Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (1/8 : ℝ)) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp hlog

/-- `x^4 exp(-(c x)) → 0` for `c > 0`. -/
lemma tendsto_pow4_exp_neg_mul (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => x ^ 4 * Real.exp (-(c * x))) Filter.atTop (nhds 0) := by
  have hy : Filter.Tendsto (fun x : ℝ => c * x) Filter.atTop Filter.atTop := by
    simpa using (Filter.Tendsto.const_mul_atTop hc
      (Filter.tendsto_id : Filter.Tendsto (id : ℝ → ℝ) Filter.atTop Filter.atTop))
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hy
  have h2 := h.const_mul (c⁻¹ ^ (4 : ℕ))
  simp only [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards with x
  simp only [Function.comp_apply]
  rw [mul_pow]
  field_simp

/-- `x^16 exp(-(c x)) → 0` for `c > 0`. -/
lemma tendsto_pow16_exp_neg_mul (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => x ^ 16 * Real.exp (-(c * x))) Filter.atTop (nhds 0) := by
  have hy : Filter.Tendsto (fun x : ℝ => c * x) Filter.atTop Filter.atTop := by
    simpa using (Filter.Tendsto.const_mul_atTop hc
      (Filter.tendsto_id : Filter.Tendsto (id : ℝ → ℝ) Filter.atTop Filter.atTop))
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 16).comp hy
  have h2 := h.const_mul (c⁻¹ ^ (16 : ℕ))
  simp only [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards with x
  simp only [Function.comp_apply]
  rw [mul_pow]
  field_simp

/-- `log N · exp(-(c·(log N)^{1/4})) → 0`. -/
lemma tendsto_log_mul_exp_neg_log_rpow_quarter (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun N : ℕ =>
      Real.log (N : ℝ) * Real.exp (-(c * (Real.log (N : ℝ)) ^ (1/4 : ℝ)))) Filter.atTop (nhds 0) := by
  have hcomp := (tendsto_pow4_exp_neg_mul c hc).comp tendsto_log_rpow_quarter_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [Function.comp_apply]
  have hL : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hpow : ((Real.log (N:ℝ)) ^ (1/4:ℝ)) ^ (4:ℕ) = Real.log (N:ℝ) := by
    calc ((Real.log (N:ℝ)) ^ (1/4:ℝ)) ^ (4:ℕ)
        = ((Real.log (N:ℝ)) ^ (1/4:ℝ)) ^ (4:ℝ) := (Real.rpow_natCast _ 4).symm
      _ = (Real.log (N:ℝ)) ^ ((1/4:ℝ) * 4) := (Real.rpow_mul hL (1/4) 4).symm
      _ = Real.log (N:ℝ) := by norm_num [Real.rpow_one]
  rw [hpow]

/-- `(log N)^2 · exp(-(c·(log N)^{1/8})) → 0`. -/
lemma tendsto_log_sq_mul_exp_neg_log_rpow_eighth (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun N : ℕ =>
      (Real.log (N : ℝ)) ^ 2 * Real.exp (-(c * (Real.log (N : ℝ)) ^ (1/8 : ℝ)))) Filter.atTop (nhds 0) := by
  have hcomp := (tendsto_pow16_exp_neg_mul c hc).comp tendsto_log_rpow_eighth_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [Function.comp_apply]
  have hL : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hpow : ((Real.log (N:ℝ)) ^ (1/8:ℝ)) ^ (16:ℕ) = (Real.log (N:ℝ)) ^ 2 := by
    calc ((Real.log (N:ℝ)) ^ (1/8:ℝ)) ^ (16:ℕ)
        = ((Real.log (N:ℝ)) ^ (1/8:ℝ)) ^ (16:ℝ) := (Real.rpow_natCast _ 16).symm
      _ = (Real.log (N:ℝ)) ^ ((1/8:ℝ) * 16) := (Real.rpow_mul hL (1/8) 16).symm
      _ = (Real.log (N:ℝ)) ^ (2:ℝ) := by norm_num
      _ = (Real.log (N:ℝ)) ^ 2 := Real.rpow_two _
  rw [hpow]

/-- A nonnegative sequence tending to `0` is eventually below `ε > 0`. -/
lemma eventually_le_eps_of_tendsto_zero {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0))
    (hfn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ f N)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ N : ℕ in Filter.atTop, f N ≤ ε := by
  have h : ∀ᶠ N : ℕ in Filter.atTop, |f N| < ε := by
    have := (Metric.tendsto_nhds.mp hf) ε hε
    simpa [Real.dist_eq, abs_sub_comm] using this
  filter_upwards [h, hfn] with N h1 h2
  exact le_of_lt (lt_of_le_of_lt (le_abs_self (f N)) h1)

/-- `vaughanU N = exp((log N)^{1/4}/2)`. -/
lemma vaughanU_eq_exp_quarter (N : ℕ) :
    vaughanU N = Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ) / 2) := by
  unfold vaughanU arcCutoff
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1
  ring

/-- `vaughanU N ≤ N` for `N ≥ 3`. -/
lemma vaughanU_le_N (N : ℕ) (hN : 3 ≤ N) : vaughanU N ≤ (N : ℝ) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0:ℝ) < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hLge1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
    have h3 : Real.log 3 ≤ Real.log (N:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have hexp : Real.exp 1 ≤ (3:ℝ) := by linarith [Real.exp_one_lt_three]
    have h1 : 1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    rw [h1]
    exact le_trans (Real.log_le_log (Real.exp_pos 1) hexp) h3
  have hquarter : (Real.log (N:ℝ)) ^ (1/4 : ℝ) ≤ Real.log (N:ℝ) := by
    exact Real.rpow_le_self_of_one_le hLge1 (by norm_num : (1/4:ℝ) ≤ 1)
  have hhalf : (Real.log (N:ℝ)) ^ (1/4 : ℝ) / 2 ≤ Real.log (N:ℝ) := by linarith
  rw [vaughanU_eq_exp_quarter]
  conv_rhs => rw [← Real.exp_log hNpos]
  rw [Real.exp_le_exp]
  exact hhalf

/-- `√(vaughanU N) = exp((log N)^{1/4}/4)`. -/
lemma sqrt_vaughanU_eq_exp (N : ℕ) :
    Real.sqrt (vaughanU N) = Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ) / 4) := by
  rw [vaughanU_eq_exp_quarter, Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1
  ring

/-- The decay of the η₁ growth envelope: all three terms tend to `0`. -/
lemma tendsto_eta1_growth (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    Filter.Tendsto (fun N : ℕ =>
        2 * (Real.log (N : ℝ) * Real.exp (-((1/2 : ℝ) * (Real.log (N : ℝ)) ^ (1/4 : ℝ))))
        + Real.sqrt 2 * (Real.log (N : ℝ) * Real.exp (-((1/4 : ℝ) * (Real.log (N : ℝ)) ^ (1/4 : ℝ))))
        + 16 * (C + 1) *
            ((Real.log (N : ℝ)) ^ 2 * Real.exp (-((c / (2 * Real.sqrt 2)) * (Real.log (N : ℝ)) ^ (1/8 : ℝ)))))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ =>
      2 * (Real.log (N : ℝ) * Real.exp (-((1/2 : ℝ) * (Real.log (N : ℝ)) ^ (1/4 : ℝ)))))
      Filter.atTop (nhds 0) := by
    have := (tendsto_log_mul_exp_neg_log_rpow_quarter (1/2) (by norm_num)).const_mul 2
    simpa using this
  have h2 : Filter.Tendsto (fun N : ℕ =>
      Real.sqrt 2 * (Real.log (N : ℝ) * Real.exp (-((1/4 : ℝ) * (Real.log (N : ℝ)) ^ (1/4 : ℝ)))))
      Filter.atTop (nhds 0) := by
    have := (tendsto_log_mul_exp_neg_log_rpow_quarter (1/4) (by norm_num)).const_mul (Real.sqrt 2)
    simpa using this
  have h3 : Filter.Tendsto (fun N : ℕ =>
      16 * (C + 1) * ((Real.log (N : ℝ)) ^ 2
        * Real.exp (-((c / (2 * Real.sqrt 2)) * (Real.log (N : ℝ)) ^ (1/8 : ℝ)))))
      Filter.atTop (nhds 0) := by
    have hc' : (0:ℝ) < c / (2 * Real.sqrt 2) := by positivity
    have := (tendsto_log_sq_mul_exp_neg_log_rpow_eighth (c / (2 * Real.sqrt 2)) hc').const_mul (16 * (C + 1))
    simpa using this
  simpa [add_assoc] using (h1.add h2).add h3

/-- Axer-type bound for `M1Nat m` in terms of `1/m`, `1/√m` and the exponential term
(the analytic bound side of η₁, before the `log(Nat.sqrt m) ≥ L^{1/4}/8` conversion). -/
lemma M1Nat_abs_le_axer (m : ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) (D₀ : ℕ)
    (hD : ∀ D : ℕ, D₀ ≤ D →
      |axerFracSum D| ≤ (Nat.sqrt D : ℝ)
        + 8 * (C + 1) * (D:ℝ) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt D : ℝ))))
          * (1 + Real.log (D:ℝ)))
    (hm1 : 1 ≤ m) (hmD : D₀ ≤ m) :
    |M1Nat m| ≤ 1 / (m:ℝ) + 1 / Real.sqrt (m:ℝ)
      + 8 * (C + 1) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ)))) * (1 + Real.log (m:ℝ)) := by
  have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm1
  have hfrac := hD m hmD
  have hM1eq : M1Nat m = (1 + axerFracSum m) / (m:ℝ) := by
    have h1 : M1Nat m = M1U ((m:ℝ)) := by
      simp [M1Nat, M1U, Nat.ceil_natCast]
    rw [h1, axer_M1U_natCast m, axer_invSum_eq_div m hm1]
  rw [hM1eq, abs_div, abs_of_pos hmpos]
  have hnum : |1 + axerFracSum m| ≤ 1 + |axerFracSum m| := by
    simpa using abs_add_le (1:ℝ) (axerFracSum m)
  have hnum2 : |1 + axerFracSum m| ≤ 1 + (Nat.sqrt m : ℝ)
      + 8 * (C + 1) * (m:ℝ) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ)))) * (1 + Real.log (m:ℝ)) := by
    have hE : (0:ℝ) ≤ Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ)))) := le_of_lt (Real.exp_pos _)
    have hcoef : (0:ℝ) ≤ 8 * (C + 1) * (m:ℝ) * (1 + Real.log (m:ℝ)) := by
      have h1 : (0:ℝ) ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
      positivity
    nlinarith [hnum, hfrac, mul_nonneg hcoef hE]
  have hmne : (m:ℝ) ≠ 0 := ne_of_gt hmpos
  have hsqrt_nat_le : (Nat.sqrt m : ℝ) ≤ Real.sqrt (m:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' m
  calc |1 + axerFracSum m| / (m:ℝ)
      ≤ (1 + (Nat.sqrt m : ℝ)
          + 8 * (C + 1) * (m:ℝ) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ)))) * (1 + Real.log (m:ℝ))) / (m:ℝ) :=
        div_le_div_of_nonneg_right hnum2 hmpos.le
    _ = 1 / (m:ℝ) + (Nat.sqrt m : ℝ) / (m:ℝ)
          + 8 * (C + 1) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ)))) * (1 + Real.log (m:ℝ)) := by
        field_simp
    _ ≤ 1 / (m:ℝ) + 1 / Real.sqrt (m:ℝ)
          + 8 * (C + 1) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ)))) * (1 + Real.log (m:ℝ)) := by
        have hsq : Real.sqrt (m:ℝ) * Real.sqrt (m:ℝ) = (m:ℝ) := by
          rw [← pow_two]; exact Real.sq_sqrt hmpos.le
        have hratio : (Nat.sqrt m : ℝ) / (m:ℝ) ≤ 1 / Real.sqrt (m:ℝ) := by
          have hs : (0:ℝ) < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr hmpos
          rw [div_le_div_iff₀ hmpos hs, one_mul]
          nlinarith [hsqrt_nat_le, Real.sqrt_nonneg (m:ℝ), hsq]
        linarith [hratio]
