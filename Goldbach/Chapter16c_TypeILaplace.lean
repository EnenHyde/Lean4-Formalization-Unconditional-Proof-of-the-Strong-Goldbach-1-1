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

/-- `Nat.sqrt m ≥ √m/2` for `m ≥ 4`. -/
lemma natSqrt_ge_half_sqrt {m : ℕ} (hm : 4 ≤ m) :
    Real.sqrt (m:ℝ) / 2 ≤ (Nat.sqrt m : ℝ) := by
  have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlt : Real.sqrt (m:ℝ) < (Nat.sqrt m : ℝ) + 1 := by
    have h1 : (m:ℝ) < ((Nat.sqrt m : ℝ) + 1) ^ 2 := by
      have hnat : m < (Nat.sqrt m + 1) ^ 2 := by
        simpa [pow_two] using Nat.lt_succ_sqrt m
      have hcast : ((Nat.sqrt m + 1 : ℕ) : ℝ) = (Nat.sqrt m : ℝ) + 1 := by push_cast; ring
      rw [← hcast]
      exact_mod_cast hnat
    have hsq := Real.sqrt_lt_sqrt (Nat.cast_nonneg m) h1
    rwa [Real.sqrt_sq (by positivity)] at hsq
  have hsqrt_ge2 : (2:ℝ) ≤ Real.sqrt (m:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hm
  nlinarith [Real.sqrt_nonneg (m:ℝ), hsqrt_ge2]

/-- `√(L^{1/4}/8) = L^{1/8}/(2√2)`. -/
lemma sqrt_quarter_div_eight {L : ℝ} (hL : 0 < L) :
    Real.sqrt (L ^ (1/4:ℝ) / 8) = L ^ (1/8:ℝ) / (2 * Real.sqrt 2) := by
  have h8 : Real.sqrt (8:ℝ) = 2 * Real.sqrt 2 := by
    rw [show (8:ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    rw [show Real.sqrt (4:ℝ) = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [Real.sqrt_div (by positivity), h8]
  congr 1
  rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul (le_of_lt hL)]
  norm_num
/-- η₁: `log N · M1Nat ⌊vaughanU N⌋ → 0` (truncation-error smallness in Lemma 15.7a). -/
lemma log_mul_M1Nat_vaughanU_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) * M1Nat ⌊vaughanU N⌋₊) Filter.atTop (nhds 0) := by
  obtain ⟨c, hc, hψ, hθ, hM⟩ := pnt_effective
  obtain ⟨C, x₀, hC, hM⟩ := hM
  have haxer := axer_FracSum_bound c C hc hC x₀ hM
  obtain ⟨D₀, hD⟩ := Filter.eventually_atTop.mp haxer
  have hgrowth := tendsto_eta1_growth C c hC hc
  have hfloor_atTop : Filter.Tendsto (fun N : ℕ => ⌊vaughanU N⌋₊) Filter.atTop Filter.atTop :=
    tendsto_nat_floor_atTop.comp vaughanU_tendsto
  refine (tendsto_zero_iff_abs_tendsto_zero (fun N : ℕ => Real.log (N : ℝ) * M1Nat ⌊vaughanU N⌋₊)).mpr ?_
  refine squeeze_zero' (Eventually.of_forall (fun N => abs_nonneg _)) ?_ hgrowth
  filter_upwards [hfloor_atTop.eventually (eventually_ge_atTop (max D₀ 4)),
    vaughanU_tendsto.eventually (eventually_ge_atTop 2),
    tendsto_log_rpow_quarter_atTop.eventually (eventually_ge_atTop (16 * Real.log 2)),
    eventually_ge_atTop 3] with N hmBig hU2 hLbig hN3
  set m : ℕ := ⌊vaughanU N⌋₊ with hmdef
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0:ℝ) < L := by rw [hLdef]; exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL_nonneg : (0:ℝ) ≤ L := hLpos.le
  have hL1 : (1:ℝ) ≤ L := by
    rw [hLdef]
    have h3 : Real.log 3 ≤ Real.log (N:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
    have hexp : Real.exp 1 ≤ (3:ℝ) := by linarith [Real.exp_one_lt_three]
    have h1 : (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    rw [h1]
    exact le_trans (Real.log_le_log (Real.exp_pos 1) hexp) h3
  have hm1 : 1 ≤ m := by
    have hU1 : (1:ℝ) ≤ vaughanU N := le_trans (by norm_num) hU2
    exact Nat.succ_le_iff.mpr (Nat.floor_pos.mpr hU1)
  have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm1
  have hmD : D₀ ≤ m := le_trans (le_max_left _ _) hmBig
  have hm4 : 4 ≤ m := le_trans (le_max_right _ _) hmBig
  have hm_le_U : (m:ℝ) ≤ vaughanU N := Nat.floor_le (by linarith : (0:ℝ) ≤ vaughanU N)
  have hU_lt_m1 : vaughanU N < (m:ℝ) + 1 := Nat.lt_floor_add_one (vaughanU N)
  have hm_ge_half : vaughanU N / 2 ≤ (m:ℝ) := by linarith
  have hm_le_N : m ≤ N := by
    have h1 : (m:ℝ) ≤ (N:ℝ) := le_trans hm_le_U (vaughanU_le_N N hN3)
    exact_mod_cast h1
  have hlogm_le : Real.log (m:ℝ) ≤ L := by
    rw [hLdef]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hm_le_N
  have hlogU : Real.log (vaughanU N) = L ^ (1/4:ℝ) / 2 := by
    rw [vaughanU_eq_exp_quarter, Real.log_exp, hLdef]
  -- log(Nat.sqrt m) ≥ L^{1/4}/8
  have hlog_nat_sqrt : L ^ (1/4:ℝ) / 8 ≤ Real.log (Nat.sqrt m : ℝ) := by
    have hlogm_ge : L ^ (1/4:ℝ) / 4 + 2 * Real.log 2 ≤ Real.log (m:ℝ) := by
      have hle : Real.log (vaughanU N / 2) ≤ Real.log (m:ℝ) := by
        apply Real.log_le_log (by positivity)
        linarith
      have hsplitU : Real.log (vaughanU N / 2) = L ^ (1/4:ℝ) / 2 - Real.log 2 := by
        rw [Real.log_div (by positivity) (by norm_num), hlogU]
      rw [hsplitU] at hle
      have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have h12 : 12 * Real.log 2 ≤ L ^ (1/4:ℝ) := by linarith
      nlinarith
    have hle2 : Real.log (Real.sqrt (m:ℝ) / 2) ≤ Real.log (Nat.sqrt m : ℝ) := by
      apply Real.log_le_log (by positivity)
      exact natSqrt_ge_half_sqrt hm4
    have hsplit : Real.log (Real.sqrt (m:ℝ) / 2) = Real.log (m:ℝ) / 2 - Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by positivity)]
    rw [hsplit] at hle2
    linarith
  -- exponential decay conversion
  have hdecay : Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ))))
      ≤ Real.exp (-((c / (2 * Real.sqrt 2)) * L ^ (1/8:ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hsqrt_ge : Real.sqrt (L ^ (1/4:ℝ) / 8) ≤ Real.sqrt (Real.log (Nat.sqrt m : ℝ)) :=
      Real.sqrt_le_sqrt hlog_nat_sqrt
    rw [sqrt_quarter_div_eight hLpos] at hsqrt_ge
    have hmul : c * (L ^ (1/8:ℝ) / (2 * Real.sqrt 2)) ≤ c * Real.sqrt (Real.log (Nat.sqrt m : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_ge hc.le
    have heq : c * (L ^ (1/8:ℝ) / (2 * Real.sqrt 2)) = (c / (2 * Real.sqrt 2)) * L ^ (1/8:ℝ) := by ring
    rw [heq] at hmul
    linarith
  -- Axer bound
  have hD' : ∀ D : ℕ, D₀ ≤ D →
      |axerFracSum D| ≤ (Nat.sqrt D : ℝ)
        + 8 * (C + 1) * (D:ℝ) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt D : ℝ))))
          * (1 + Real.log (D:ℝ)) := by
    intro D hDle
    simpa [neg_mul] using hD D hDle
  have hM1 := M1Nat_abs_le_axer m c C hc hC D₀ hD' hm1 hmD
  -- term bounds
  have hUeq : vaughanU N = Real.exp (L ^ (1/4:ℝ) / 2) := by
    rw [vaughanU_eq_exp_quarter, hLdef]
  have h1 : L * (1 / (m:ℝ)) ≤ 2 * (L * Real.exp (-((1/2:ℝ) * L ^ (1/4:ℝ)))) := by
    have hUm : 1 / (m:ℝ) ≤ 2 / vaughanU N := by
      rw [div_le_div_iff₀ hmpos (by positivity : (0:ℝ) < vaughanU N)]
      linarith
    have hUinv : 2 / vaughanU N = 2 * Real.exp (-((1/2:ℝ) * L ^ (1/4:ℝ))) := by
      rw [hUeq, div_eq_mul_inv, ← Real.exp_neg]
      congr 1
      rw [show -(L ^ (1/4:ℝ) / 2) = -((1/2:ℝ) * L ^ (1/4:ℝ)) by ring]
    calc L * (1 / (m:ℝ)) ≤ L * (2 / vaughanU N) := mul_le_mul_of_nonneg_left hUm hL_nonneg
      _ = 2 * (L * Real.exp (-((1/2:ℝ) * L ^ (1/4:ℝ)))) := by rw [hUinv]; ring
  have h2 : L * (1 / Real.sqrt (m:ℝ)) ≤ Real.sqrt 2 * (L * Real.exp (-((1/4:ℝ) * L ^ (1/4:ℝ)))) := by
    have hsqrt_pos_m : (0:ℝ) < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr hmpos
    have hsqrt_pos_U : (0:ℝ) < Real.sqrt (vaughanU N) := Real.sqrt_pos.mpr (by linarith)
    have hle : Real.sqrt (vaughanU N / 2) ≤ Real.sqrt (m:ℝ) := Real.sqrt_le_sqrt hm_ge_half
    have hsqrt_div : Real.sqrt (vaughanU N / 2) = Real.sqrt (vaughanU N) / Real.sqrt 2 :=
      Real.sqrt_div (by linarith : (0:ℝ) ≤ vaughanU N) 2
    rw [hsqrt_div] at hle
    have hUm : 1 / Real.sqrt (m:ℝ) ≤ Real.sqrt 2 / Real.sqrt (vaughanU N) := by
      have hpos : (0:ℝ) < Real.sqrt (vaughanU N) / Real.sqrt 2 := by positivity
      have h1 : 1 / Real.sqrt (m:ℝ) ≤ 1 / (Real.sqrt (vaughanU N) / Real.sqrt 2) :=
        one_div_le_one_div_of_le hpos hle
      have h2' : 1 / (Real.sqrt (vaughanU N) / Real.sqrt 2) = Real.sqrt 2 / Real.sqrt (vaughanU N) := by
        field_simp
      rwa [h2'] at h1
    have hUeqS : Real.sqrt (vaughanU N) = Real.exp (L ^ (1/4:ℝ) / 4) := by
      rw [sqrt_vaughanU_eq_exp, hLdef]
    have hUinv : Real.sqrt 2 / Real.sqrt (vaughanU N) = Real.sqrt 2 * Real.exp (-((1/4:ℝ) * L ^ (1/4:ℝ))) := by
      rw [hUeqS, div_eq_mul_inv, ← Real.exp_neg]
      congr 1
      rw [show -(L ^ (1/4:ℝ) / 4) = -((1/4:ℝ) * L ^ (1/4:ℝ)) by ring]
    calc L * (1 / Real.sqrt (m:ℝ)) ≤ L * (Real.sqrt 2 / Real.sqrt (vaughanU N)) :=
          mul_le_mul_of_nonneg_left hUm hL_nonneg
      _ = Real.sqrt 2 * (L * Real.exp (-((1/4:ℝ) * L ^ (1/4:ℝ)))) := by rw [hUinv]; ring
  have h3 : L * (8 * (C + 1) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ))))
        * (1 + Real.log (m:ℝ)))
      ≤ 16 * (C + 1) * (L ^ 2 * Real.exp (-((c / (2 * Real.sqrt 2)) * L ^ (1/8:ℝ)))) := by
    have hlogm : 1 + Real.log (m:ℝ) ≤ 2 * L := by linarith
    have hCnn : (0:ℝ) ≤ 8 * (C + 1) * L := by positivity
    have hexpnn : (0:ℝ) ≤ Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ)))) := le_of_lt (Real.exp_pos _)
    have hstep : L * (8 * (C + 1) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ))))
          * (1 + Real.log (m:ℝ)))
        ≤ L * (8 * (C + 1) * Real.exp (-((c / (2 * Real.sqrt 2)) * L ^ (1/8:ℝ))) * (2 * L)) := by
      gcongr
    calc L * (8 * (C + 1) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ))))
          * (1 + Real.log (m:ℝ)))
        ≤ L * (8 * (C + 1) * Real.exp (-((c / (2 * Real.sqrt 2)) * L ^ (1/8:ℝ))) * (2 * L)) := hstep
      _ = 16 * (C + 1) * (L ^ 2 * Real.exp (-((c / (2 * Real.sqrt 2)) * L ^ (1/8:ℝ)))) := by ring
  -- assemble
  have hmain : |Real.log (N : ℝ) * M1Nat m| ≤
      2 * (L * Real.exp (-((1/2:ℝ) * L ^ (1/4:ℝ))))
        + Real.sqrt 2 * (L * Real.exp (-((1/4:ℝ) * L ^ (1/4:ℝ))))
        + 16 * (C + 1) * (L ^ 2 * Real.exp (-((c / (2 * Real.sqrt 2)) * L ^ (1/8:ℝ)))) := by
    have habs : |Real.log (N : ℝ) * M1Nat m| = L * |M1Nat m| := by
      rw [hLdef, abs_mul, abs_of_nonneg hL_nonneg]
    rw [habs]
    calc L * |M1Nat m|
        ≤ L * (1 / (m:ℝ) + 1 / Real.sqrt (m:ℝ)
            + 8 * (C + 1) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ)))) * (1 + Real.log (m:ℝ))) :=
          mul_le_mul_of_nonneg_left hM1 hL_nonneg
      _ = L * (1 / (m:ℝ)) + L * (1 / Real.sqrt (m:ℝ))
            + L * (8 * (C + 1) * Real.exp (-(c * Real.sqrt (Real.log (Nat.sqrt m : ℝ))))
                * (1 + Real.log (m:ℝ))) := by ring
      _ ≤ 2 * (L * Real.exp (-((1/2:ℝ) * L ^ (1/4:ℝ))))
            + Real.sqrt 2 * (L * Real.exp (-((1/4:ℝ) * L ^ (1/4:ℝ))))
            + 16 * (C + 1) * (L ^ 2 * Real.exp (-((c / (2 * Real.sqrt 2)) * L ^ (1/8:ℝ)))) := by
          linarith [h1, h2, h3]
  simpa [hmdef, hLdef, Function.comp_apply] using hmain

/-- Quantitative Lemma 15.7a (uniform mean of `Λ₁`). -/
lemma exists_sum_vaughanLambda1_mean_uniform :
    ∃ X₁ : ℝ, 1 ≤ X₁ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∀ u : ℕ,
      ⌈X₁ * vaughanU N⌉₊ ≤ u → u ≤ N →
      |(∑ n ∈ Finset.range (u + 1), vaughanLambda1 N n) - (u : ℝ)|
        ≤ ε * (u : ℝ) + 12 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) := by
  rcases Filter.eventually_atTop.mp sum_log_factorial_estimate_real with ⟨X₀, hX₀⟩
  set X₁ : ℝ := max X₀ 1 with hX₁def
  have hX₁1 : (1:ℝ) ≤ X₁ := le_max_right _ _
  have hX₁ge : X₀ ≤ X₁ := le_max_left _ _
  have hStirl : ∀ x : ℝ, X₁ ≤ x →
      |(∑ m ∈ Finset.range (⌊x⌋₊ + 1), Real.log (m : ℝ)) - (x * Real.log x - x)|
        ≤ 6 * (1 + Real.log x) :=
    fun x hx => hX₀ x (le_trans hX₁ge hx)
  refine ⟨X₁, hX₁1, ?_⟩
  intro ε hε
  have hconst : Filter.Tendsto (fun _ : ℕ => (-1:ℝ)) Filter.atTop (nhds (-1)) := tendsto_const_nhds
  have hη1 : ∀ᶠ N : ℕ in Filter.atTop, |Real.log (N:ℝ)| * |M1Nat ⌊vaughanU N⌋₊| ≤ ε/4 := by
    have habs : Filter.Tendsto (fun N : ℕ => |Real.log (N:ℝ)| * |M1Nat ⌊vaughanU N⌋₊|) Filter.atTop (nhds 0) := by
      have h := log_mul_M1Nat_vaughanU_tendsto_zero.abs
      simpa [abs_mul] using h
    exact eventually_le_eps_of_tendsto_zero habs (Eventually.of_forall (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) (by positivity : (0:ℝ) < ε/4)
  have hB : ∀ᶠ N : ℕ in Filter.atTop, |BNat ⌊vaughanU N⌋₊ - (-1)| ≤ ε/4 := by
    have h0 : Filter.Tendsto (fun N : ℕ => BNat ⌊vaughanU N⌋₊ - (-1)) Filter.atTop (nhds 0) := by
      have := BNat_vaughan_tendsto.sub hconst
      simpa using this
    have habs : Filter.Tendsto (fun N : ℕ => |BNat ⌊vaughanU N⌋₊ - (-1)|) Filter.atTop (nhds 0) := by
      simpa using h0.abs
    exact eventually_le_eps_of_tendsto_zero habs (Eventually.of_forall (fun _ => abs_nonneg _)) (by positivity : (0:ℝ) < ε/4)
  have hM1 : ∀ᶠ N : ℕ in Filter.atTop, |M1Nat ⌊vaughanU N⌋₊| ≤ ε/4 := by
    have habs : Filter.Tendsto (fun N : ℕ => |M1Nat ⌊vaughanU N⌋₊|) Filter.atTop (nhds 0) := by
      simpa using M1Nat_vaughan_tendsto_zero.abs
    exact eventually_le_eps_of_tendsto_zero habs (Eventually.of_forall (fun _ => abs_nonneg _)) (by positivity : (0:ℝ) < ε/4)
  filter_upwards [sum_vaughanLambda1_partial_main_form X₁ hX₁1 hStirl, hη1, hB, hM1,
    vaughanU_tendsto.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 3] with N hmain hη1' hB' hM1' hU1 hN3
  intro u hu hle
  set m : ℕ := ⌊vaughanU N⌋₊ with hmdef
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hUpos : (0:ℝ) < vaughanU N := by linarith
  have hmpos : (0:ℝ) < (m:ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.floor_pos.mpr hU1))
  have hm_le_U : (m:ℝ) ≤ vaughanU N := Nat.floor_le (by linarith)
  have hm_le_u : m ≤ u := by
    have hXU : vaughanU N ≤ X₁ * vaughanU N := by
      have := mul_le_mul_of_nonneg_right hX₁1 (le_of_lt hUpos)
      simpa using this
    have hceil : X₁ * vaughanU N ≤ (⌈X₁ * vaughanU N⌉₊ : ℝ) := Nat.le_ceil _
    have hu' : (⌈X₁ * vaughanU N⌉₊ : ℝ) ≤ (u:ℝ) := by exact_mod_cast hu
    have h1 : (m:ℝ) ≤ (u:ℝ) := by linarith
    exact_mod_cast h1
  have hu_pos : 1 ≤ u := le_trans (Nat.succ_le_iff.mpr (Nat.floor_pos.mpr hU1)) hm_le_u
  have hlogu_nonneg : (0:ℝ) ≤ Real.log (u:ℝ) := Real.log_nonneg (by exact_mod_cast hu_pos)
  have hlogu_le : Real.log (u:ℝ) ≤ L := by
    rw [hLdef]
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < u))
    exact_mod_cast hle
  have hLpos : (0:ℝ) < L := by
    rw [hLdef]
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  -- filter equality
  have hfilter : (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)
      = (Finset.range (m + 1)).filter (fun d : ℕ => 0 < d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hdu, hd0, hdU⟩
      have hdm : d ≤ m := by
        rw [hmdef]
        exact Nat.le_floor hdU
      omega
    · rintro ⟨hdm, hd0⟩
      have hdm' : d ≤ m := by omega
      have hdu : d < u + 1 := by omega
      have hdU : (d:ℝ) ≤ vaughanU N := by
        have h1 : (d:ℝ) ≤ (m:ℝ) := by exact_mod_cast hdm'
        linarith
      exact ⟨hdu, hd0, hdU⟩
  obtain ⟨E, hE, hsum⟩ := hmain u hu hle
  have hsum' : (∑ n ∈ Finset.range (u + 1), vaughanLambda1 N n)
      = (u:ℝ) * (Real.log (u:ℝ) * M1Nat m - BNat m - M1Nat m) + E := by
    rw [hsum]
    have h1 : (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) = M1Nat m := by
      rw [hfilter]
      unfold M1Nat
      rfl
    have h2 : (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N),
          moebius d * Real.log (d : ℝ) / (d : ℝ)) = BNat m := by
      have hIcc : Finset.Icc 1 m = (Finset.range (m + 1)).filter (fun d : ℕ => 0 < d) := by
        ext d; simp [Finset.mem_Icc, Finset.mem_range]; omega
      rw [hfilter, ← hIcc]
      rfl
    rw [h1, h2]
  -- the three small quantities
  have hη1'' : |Real.log (u:ℝ) * M1Nat m| ≤ ε/4 := by
    rw [abs_mul]
    have h1 : (0:ℝ) ≤ |M1Nat m| := abs_nonneg _
    have h := hη1'
    rw [hmdef] at h
    have hLabs : |L| = L := abs_of_pos hLpos
    calc |Real.log (u:ℝ)| * |M1Nat m| ≤ L * |M1Nat m| := by
          apply mul_le_mul_of_nonneg_right _ h1
          rw [abs_of_nonneg hlogu_nonneg]
          exact hlogu_le
      _ = |L| * |M1Nat m| := by rw [hLabs]
      _ ≤ ε/4 := h
  have hB'' : |(-BNat m - 1)| ≤ ε/4 := by
    have h := hB'
    rw [hmdef] at h
    have hre : -BNat m - 1 = -(BNat m + 1) := by ring
    rw [hre, abs_neg]
    have h3 : |BNat m - (-1)| = |BNat m + 1| := by
      congr 1
      ring
    rwa [h3] at h
  have hM1'' : |(-M1Nat m)| ≤ ε/4 := by
    have h := hM1'
    rw [hmdef] at h
    simpa using h
  have hcomb : |Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m)| ≤ 3 * (ε/4) := by
    have h1 := abs_add_le (Real.log (u:ℝ) * M1Nat m + (-BNat m - 1)) (-M1Nat m)
    have h2 := abs_add_le (Real.log (u:ℝ) * M1Nat m) (-BNat m - 1)
    linarith
  have hu_nonneg : (0:ℝ) ≤ (u:ℝ) := by positivity
  calc |(∑ n ∈ Finset.range (u + 1), vaughanLambda1 N n) - (u : ℝ)|
      = |(u:ℝ) * (Real.log (u:ℝ) * M1Nat m - BNat m - M1Nat m) + E - (u:ℝ)| := by rw [hsum']
    _ = |(u:ℝ) * (Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m)) + E| := by
        congr 1
        ring
    _ ≤ (u:ℝ) * |Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m)| + |E| := by
        have h1 := abs_add_le ((u : ℝ) * (Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m))) E
        have h2 : |(u : ℝ) * (Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m))|
            = (u:ℝ) * |Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m)| := by
          rw [abs_mul, abs_of_nonneg hu_nonneg]
        rw [h2] at h1
        linarith
    _ ≤ ε * (u:ℝ) + 12 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) := by
        have h1 : (u:ℝ) * |Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m)| ≤ ε * (u:ℝ) := by
          have h2 : (u:ℝ) * |Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m)| ≤ (u:ℝ) * (3*(ε/4)) :=
            mul_le_mul_of_nonneg_left hcomb hu_nonneg
          nlinarith [h2, hu_nonneg, hε]
        linarith [h1, hE]

/-- Telescoping identity: `Σ_{n<N} (g n − g (n+1)) = g 0 − g N`. -/
lemma sum_range_telescope_exp (N : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.range N,
        (((n : ℂ) * Complex.exp (-((n : ℝ) * t)))
          - ((n + 1 : ℕ) : ℂ) * Complex.exp (-(((n + 1 : ℕ) : ℝ) * t))))
      = -((N : ℂ) * Complex.exp (-((N : ℝ) * t))) := by
  have h := Finset.sum_range_sub'
    (fun m : ℕ => (m : ℂ) * Complex.exp (-((m : ℝ) * t))) N
  rw [h]
  simp

/-- Abel main-term identity: `Σ_{n<N} n(f_n − f_{n+1}) + N f_N = Σ_{n<N} f_{n+1}`
for `f_n = e^{-nt}`. -/
lemma sum_range_abel_main (N : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.range N,
        ((n : ℂ) * (Complex.exp (-((n : ℝ) * t)) - Complex.exp (-(((n + 1 : ℕ) : ℝ) * t)))))
      + (N : ℂ) * Complex.exp (-((N : ℝ) * t))
      = ∑ n ∈ Finset.range N, Complex.exp (-(((n + 1 : ℕ) : ℝ) * t)) := by
  have htelescope := sum_range_telescope_exp N t
  have hsplit : (∑ n ∈ Finset.range N,
        ((n : ℂ) * (Complex.exp (-((n : ℝ) * t)) - Complex.exp (-(((n + 1 : ℕ) : ℝ) * t)))))
      = (∑ n ∈ Finset.range N,
          ((n : ℂ) * Complex.exp (-((n : ℝ) * t))
            - ((n : ℂ) + 1) * Complex.exp (-(((n + 1 : ℕ) : ℝ) * t))))
        + ∑ n ∈ Finset.range N, Complex.exp (-(((n + 1 : ℕ) : ℝ) * t)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hsplit]
  have hshift : (∑ n ∈ Finset.range N,
        ((n : ℂ) * Complex.exp (-((n : ℝ) * t))
          - ((n : ℂ) + 1) * Complex.exp (-(((n + 1 : ℕ) : ℝ) * t))))
      = -((N : ℂ) * Complex.exp (-((N : ℝ) * t))) := by
    rw [← htelescope]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  rw [hshift]
  ring
noncomputable section


/-- Telescoping: `(e^t − 1)·Σ_{n<N} e^{−(n+1)t} = 1 − e^{−Nt}`. -/
lemma sum_range_exp_neg_one_telescope (N : ℕ) (t : ℝ) :
    (Real.exp t - 1) * (∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))
      = 1 - Real.exp (-((N : ℝ) * t)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hstep : (Real.exp t - 1) * Real.exp (-(((N + 1 : ℕ) : ℝ) * t))
          = Real.exp (-((N : ℝ) * t)) - Real.exp (-(((N + 1 : ℕ) : ℝ) * t)) := by
        rw [sub_mul, one_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hstep]
      ring

/-- Division form of the geometric sum. -/
lemma sum_range_exp_neg_one_eq_div (N : ℕ) (t : ℝ) (ht : 0 < t) :
    (∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))
      = (1 - Real.exp (-((N : ℝ) * t))) / (Real.exp t - 1) := by
  have hpos : 0 < Real.exp t - 1 := by
    have h := Real.add_one_le_exp t
    linarith
  rw [eq_div_iff hpos.ne']
  rw [mul_comm]
  exact sum_range_exp_neg_one_telescope N t

/-- Main-term estimate: `Σ_{n<N} e^{−(n+1)t} = 1/t + O(1) + O(e^{−Nt}/t)` for `0 < t ≤ 1`. -/
lemma sum_range_exp_neg_one_main_bound (N : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |(∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t))) - 1 / t|
      ≤ 1 + Real.exp (-((N : ℝ) * t)) / t := by
  set S : ℝ := ∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) with hSdef
  have he1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht0
  have hden : 0 < Real.exp t - 1 := by linarith
  have hprod : 0 < t * (Real.exp t - 1) := mul_pos ht0 hden
  have hS_eq : S = (1 - Real.exp (-((N : ℝ) * t))) / (Real.exp t - 1) := by
    rw [hSdef]
    exact sum_range_exp_neg_one_eq_div N t ht0
  have hkey : S - 1 / t
      = ((t - Real.exp t + 1) - t * Real.exp (-((N : ℝ) * t))) / (t * (Real.exp t - 1)) := by
    rw [hS_eq]
    have htne : t ≠ 0 := ne_of_gt ht0
    have hdne : Real.exp t - 1 ≠ 0 := ne_of_gt hden
    field_simp
    ring
  have hy : |t| ≤ 1 := by
    rw [abs_of_pos ht0]
    exact ht1
  have hy' : ‖t‖ ≤ 1 := by
    simpa [Real.norm_eq_abs] using hy
  have hexp_bound : |Real.exp t - 1 - t| ≤ t ^ 2 := by
    have h := Real.norm_exp_sub_one_sub_id_le hy'
    simpa [Real.norm_eq_abs, abs_of_pos ht0] using h
  have hnum : |(t - Real.exp t + 1) - t * Real.exp (-((N : ℝ) * t))|
      ≤ t ^ 2 + t * Real.exp (-((N : ℝ) * t)) := by
    have h1 : (t - Real.exp t + 1) - t * Real.exp (-((N : ℝ) * t))
        = (t - Real.exp t + 1) + -(t * Real.exp (-((N : ℝ) * t))) := by ring
    rw [h1]
    have h2 : |(t - Real.exp t + 1) + -(t * Real.exp (-((N : ℝ) * t)))|
        ≤ |Real.exp t - 1 - t| + t * Real.exp (-((N : ℝ) * t)) := by
      have hx : t - Real.exp t + 1 = -(Real.exp t - 1 - t) := by ring
      have h3 : |-(t * Real.exp (-((N : ℝ) * t)))| = t * Real.exp (-((N : ℝ) * t)) := by
        rw [abs_neg, abs_of_nonneg (by positivity)]
      calc |(t - Real.exp t + 1) + -(t * Real.exp (-((N : ℝ) * t)))|
          = |(-(Real.exp t - 1 - t)) + -(t * Real.exp (-((N : ℝ) * t)))| := by rw [hx]
        _ ≤ |-(Real.exp t - 1 - t)| + |-(t * Real.exp (-((N : ℝ) * t)))| := abs_add_le _ _
        _ = |Real.exp t - 1 - t| + t * Real.exp (-((N : ℝ) * t)) := by rw [abs_neg, h3]
    linarith
  have hstep1 : |S - 1 / t| ≤ (t ^ 2 + t * Real.exp (-((N : ℝ) * t))) / (t * (Real.exp t - 1)) := by
    rw [hkey, abs_div, abs_of_pos hprod]
    exact div_le_div_of_nonneg_right hnum hprod.le
  have hstep2 : (t ^ 2 + t * Real.exp (-((N : ℝ) * t))) / (t * (Real.exp t - 1))
      = (t + Real.exp (-((N : ℝ) * t))) / (Real.exp t - 1) := by
    have htne : t ≠ 0 := ne_of_gt ht0
    have hdne : Real.exp t - 1 ≠ 0 := ne_of_gt hden
    field_simp
  have hexpge : t ≤ Real.exp t - 1 := by
    have h := Real.add_one_le_exp t
    linarith
  have hstep3 : (t + Real.exp (-((N : ℝ) * t))) / (Real.exp t - 1)
      ≤ 1 + Real.exp (-((N : ℝ) * t)) / t := by
    have hnum_nonneg : 0 ≤ t + Real.exp (-((N : ℝ) * t)) := by positivity
    have h1 : (t + Real.exp (-((N : ℝ) * t))) / (Real.exp t - 1)
        ≤ (t + Real.exp (-((N : ℝ) * t))) / t :=
      div_le_div_of_nonneg_left hnum_nonneg ht0 hexpge
    have h2 : (t + Real.exp (-((N : ℝ) * t))) / t = 1 + Real.exp (-((N : ℝ) * t)) / t := by
      rw [add_div, div_self ht0.ne']
    linarith [h1, h2]
  calc |S - 1 / t| ≤ (t ^ 2 + t * Real.exp (-((N : ℝ) * t))) / (t * (Real.exp t - 1)) := hstep1
    _ = (t + Real.exp (-((N : ℝ) * t))) / (Real.exp t - 1) := hstep2
    _ ≤ 1 + Real.exp (-((N : ℝ) * t)) / t := hstep3

/-- For `0 < t ≤ 1`: `t/2 ≤ 1 − e^{−t}`. -/
lemma one_sub_exp_neg_ge_half (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) := by
  have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h3 : Real.exp (-t) * (1 + t) ≤ 1 := by
    have hmul : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add]
      simp
    have h2 : Real.exp (-t) * (t + 1) ≤ Real.exp (-t) * Real.exp t :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    linarith
  have h4 : Real.exp (-t) ≤ 1 / (1 + t) := by
    rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 + t)]
    linarith
  have h5 : 1 / (1 + t) ≤ 1 - t / 2 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 + t)]
    nlinarith
  linarith

/-- Telescoping: `(1 − e^{−t})·Σ_{n<N} e^{−nt} = 1 − e^{−Nt}`. -/
lemma sum_range_exp_neg_geometric (N : ℕ) (t : ℝ) :
    (1 - Real.exp (-t)) * (∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t)))
      = 1 - Real.exp (-((N : ℝ) * t)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hstep : (1 - Real.exp (-t)) * Real.exp (-((N : ℝ) * t))
          = Real.exp (-((N : ℝ) * t)) - Real.exp (-(((N + 1 : ℕ) : ℝ) * t)) := by
        rw [sub_mul, one_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hstep]
      ring

/-- `Σ_{n<N} e^{−nt} ≤ 2/t` for `0 < t ≤ 1`. -/
lemma sum_range_exp_neg_le_two_inv (N : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t))) ≤ 2 / t := by
  have hgeo := sum_range_exp_neg_geometric N t
  have h2 : t / 2 ≤ 1 - Real.exp (-t) := one_sub_exp_neg_ge_half t ht0 ht1
  have hSnn : 0 ≤ ∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t)) :=
    Finset.sum_nonneg fun n _ => (Real.exp_pos _).le
  have hA : t / 2 * (∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t)))
      ≤ (1 - Real.exp (-t)) * (∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t))) :=
    mul_le_mul_of_nonneg_right h2 hSnn
  have hB : (1 - Real.exp (-t)) * (∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t))) ≤ 1 := by
    rw [hgeo]
    have : 0 < Real.exp (-((N : ℝ) * t)) := Real.exp_pos _
    linarith
  have hC : t / 2 * (∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t))) ≤ 1 := le_trans hA hB
  rw [le_div_iff₀ ht0]
  nlinarith [hC, ht0]

/-- Telescoping for the Abel main term: `(1 − e^{−t})·Σ_{n<N} n e^{−nt} = Σ_{n<N} e^{−(n+1)t} − N e^{−Nt}`. -/
lemma sum_range_mul_exp_neg_geometric (N : ℕ) (t : ℝ) :
    (1 - Real.exp (-t)) * (∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t)))
      = (∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))
        - (N : ℝ) * Real.exp (-((N : ℝ) * t)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hsum : (∑ n ∈ Finset.range (N + 1), (n : ℝ) * Real.exp (-((n : ℝ) * t)))
          = (∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t)))
            + (N : ℝ) * Real.exp (-((N : ℝ) * t)) := by
        rw [Finset.sum_range_succ]
      have hS : (∑ n ∈ Finset.range (N + 1), Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))
          = (∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))
            + Real.exp (-(((N + 1 : ℕ) : ℝ) * t)) := by
        rw [Finset.sum_range_succ]
      rw [hsum, hS, mul_add, ih]
      have hstep : (1 - Real.exp (-t)) * ((N : ℝ) * Real.exp (-((N : ℝ) * t)))
          = (N : ℝ) * Real.exp (-((N : ℝ) * t))
            - (N : ℝ) * Real.exp (-(((N + 1 : ℕ) : ℝ) * t)) := by
        rw [sub_mul, one_mul]
        have hre : Real.exp (-t) * ((N : ℝ) * Real.exp (-((N : ℝ) * t)))
            = (N : ℝ) * (Real.exp (-t) * Real.exp (-((N : ℝ) * t))) := by ring
        rw [hre]
        have hexp : Real.exp (-t) * Real.exp (-((N : ℝ) * t))
            = Real.exp (-(((N + 1 : ℕ) : ℝ) * t)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp]
      rw [hstep]
      push_cast
      ring

/-- Real-valued Type-I Laplace sum `F₁(t) = Σ_{1≤n≤N} Λ₁(n)e^{−nt}` (`L₁(t)` of Chapter 16, real part). -/
noncomputable def L1tR (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, vaughanLambda1 N n * Real.exp (-((n : ℝ) * t))

/-- Partial sums of `Λ₁`: `A(u) = Σ_{n≤u} Λ₁(n)`. -/
noncomputable def Lambda1Sum (N u : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (u + 1), vaughanLambda1 N k

/-- `L₁(t)` is the complexification of its real version. -/
lemma L1t_eq_ofReal_L1tR (N : ℕ) (t : ℝ) : L1t N t = (L1tR N t : ℂ) := by
  unfold L1t L1tR
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  ring

/-- Abel summation-by-parts identity over `ℝ` (real analogue of `laplace_abel_range`). -/
lemma laplace_abel_range_real (a : ℕ → ℝ) (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), a n * f n)
      = (∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), a k) * (f n - f (n + 1)))
        + (∑ k ∈ Finset.range (N + 1), a k) * f N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hL : (∑ n ∈ Finset.range (N + 2), a n * f n)
          = (∑ n ∈ Finset.range (N + 1), a n * f n) + a (N + 1) * f (N + 1) := by
        rw [Finset.sum_range_succ]
      have hS : (∑ n ∈ Finset.range (N + 1),
            (∑ k ∈ Finset.range (n + 1), a k) * (f n - f (n + 1)))
          = (∑ n ∈ Finset.range N, (∑ k ∈ Finset.range (n + 1), a k) * (f n - f (n + 1)))
            + (∑ k ∈ Finset.range (N + 1), a k) * (f N - f (N + 1)) := by
        rw [Finset.sum_range_succ]
      have hA : (∑ k ∈ Finset.range (N + 2), a k)
          = (∑ k ∈ Finset.range (N + 1), a k) + a (N + 1) := by
        rw [Finset.sum_range_succ]
      rw [hL, hS, hA, ih]
      ring

/-- `L₁(t)` as a `range (N+1)` sum (real version). -/
lemma L1tR_eq_sum_range (N : ℕ) (t : ℝ) :
    L1tR N t = ∑ n ∈ Finset.range (N + 1), vaughanLambda1 N n * Real.exp (-((n : ℝ) * t)) := by
  unfold L1tR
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

/-- Abel identity for `L₁(t)` (real version): sum-by-parts against `A(u) = Σ_{n≤u}Λ₁(n)`. -/
lemma L1tR_abel_identity (N : ℕ) (t : ℝ) :
    L1tR N t =
      (∑ n ∈ Finset.range N, Lambda1Sum N n
        * (Real.exp (-((n : ℝ) * t)) - Real.exp (-(((n + 1 : ℕ) : ℝ) * t))))
      + Lambda1Sum N N * Real.exp (-((N : ℝ) * t)) := by
  have hgen := laplace_abel_range_real (fun k => vaughanLambda1 N k) (fun n => Real.exp (-((n : ℝ) * t))) N
  rw [L1tR_eq_sum_range, hgen]
  rfl

/-- The geometric shift identity `e^{−nt} − e^{−(n+1)t} = (1 − e^{−t})e^{−nt}`. -/
lemma exp_neg_sub_exp_neg_succ (n : ℕ) (t : ℝ) :
    Real.exp (-((n : ℝ) * t)) - Real.exp (-(((n + 1 : ℕ) : ℝ) * t))
      = (1 - Real.exp (-t)) * Real.exp (-((n : ℝ) * t)) := by
  have h : Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) = Real.exp (-t) * Real.exp (-((n : ℝ) * t)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  ring

/-- Abel main-term identity (real version): `Σ_{n<N} n(f_n − f_{n+1}) + N f_N = Σ_{n<N} f_{n+1}`
for `f_n = e^{−nt}`. -/
lemma sum_range_abel_main_real (N : ℕ) (t : ℝ) :
    (∑ n ∈ Finset.range N,
        ((n : ℝ) * (Real.exp (-((n : ℝ) * t)) - Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))))
      + (N : ℝ) * Real.exp (-((N : ℝ) * t))
      = ∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) := by
  have hgeo := sum_range_mul_exp_neg_geometric N t
  have hleft : (∑ n ∈ Finset.range N,
        ((n : ℝ) * (Real.exp (-((n : ℝ) * t)) - Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))))
      = (1 - Real.exp (-t)) * (∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [exp_neg_sub_exp_neg_succ n t]
    ring
  rw [hleft]
  linarith [hgeo]

/-- `Σ_{n<N} n e^{−nt} ≤ 4/t²` for `0 < t ≤ 1`. -/
lemma sum_range_n_mul_exp_neg_le (N : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t))) ≤ 4 / t ^ 2 := by
  have hgeo := sum_range_mul_exp_neg_geometric N t
  have hS := sum_range_exp_neg_le_two_inv N t ht0 ht1
  have hSle : (∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))
      ≤ ∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t)) := by
    apply Finset.sum_le_sum
    intro n _
    apply Real.exp_le_exp.mpr
    have h1 : ((n : ℝ) * t) ≤ (((n + 1 : ℕ) : ℝ) * t) := by
      push_cast
      nlinarith [ht0]
    linarith
  have hNterm : (0:ℝ) ≤ (N : ℝ) * Real.exp (-((N : ℝ) * t)) := by positivity
  have h1 : (1 - Real.exp (-t)) * (∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t)))
      ≤ 2 / t := by
    rw [hgeo]
    linarith [hSle, hS, hNterm]
  have h2 : t / 2 ≤ 1 - Real.exp (-t) := one_sub_exp_neg_ge_half t ht0 ht1
  have hSnn : 0 ≤ ∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t)) := by
    apply Finset.sum_nonneg
    intro n _
    positivity
  have h3 : t / 2 * (∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t)))
      ≤ (1 - Real.exp (-t)) * (∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t))) :=
    mul_le_mul_of_nonneg_right h2 hSnn
  have h4 : t / 2 * (∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t))) ≤ 2 / t :=
    le_trans h3 h1
  have h5 : t * (t / 2 * (∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t))))
      ≤ t * (2 / t) := mul_le_mul_of_nonneg_left h4 ht0.le
  have h6 : t * (2 / t) = 2 := by
    field_simp
  rw [le_div_iff₀ (by positivity : (0:ℝ) < t ^ 2)]
  nlinarith [h5, h6]

/-- Log-weighted error sum: `Σ_{n<N} (1 + log(n+2)) e^{−nt} ≤ 12(1 + log(1/t))/t` for `0 < t ≤ 1`. -/
lemma sum_range_log_mul_exp_neg_le (N : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (∑ n ∈ Finset.range N, (1 + Real.log ((n : ℝ) + 2)) * Real.exp (-((n : ℝ) * t)))
      ≤ 12 * (1 + Real.log (1 / t)) / t := by
  have hlog1 : (0:ℝ) ≤ Real.log (1 / t) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ ht0]
    linarith
  have hterm : ∀ n : ℕ, (1 + Real.log ((n : ℝ) + 2)) * Real.exp (-((n : ℝ) * t))
      ≤ (Real.log (1 / t) + t * ((n : ℝ) + 2)) * Real.exp (-((n : ℝ) * t)) := by
    intro n
    have hlog : Real.log ((n : ℝ) + 2) ≤ Real.log (1 / t) + t * ((n : ℝ) + 2) - 1 := by
      have hposn : (0:ℝ) < (n : ℝ) + 2 := by positivity
      have hpos1 : (0:ℝ) < 1 / t := by positivity
      have hpos2 : (0:ℝ) < t * ((n : ℝ) + 2) := by positivity
      have h1 : Real.log ((n : ℝ) + 2) = Real.log (1 / t) + Real.log (t * ((n : ℝ) + 2)) := by
        rw [← Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2)]
        congr 1
        field_simp
      have h2 : Real.log (t * ((n : ℝ) + 2)) ≤ t * ((n : ℝ) + 2) - 1 :=
        Real.log_le_sub_one_of_pos hpos2
      linarith
    have hexpnn : (0:ℝ) ≤ Real.exp (-((n : ℝ) * t)) := (Real.exp_pos _).le
    nlinarith [hlog, hexpnn]
  have hsum_le : (∑ n ∈ Finset.range N, (1 + Real.log ((n : ℝ) + 2)) * Real.exp (-((n : ℝ) * t)))
      ≤ ∑ n ∈ Finset.range N, (Real.log (1 / t) + t * ((n : ℝ) + 2)) * Real.exp (-((n : ℝ) * t)) :=
    Finset.sum_le_sum fun n _ => hterm n
  have hsplit : (∑ n ∈ Finset.range N, (Real.log (1 / t) + t * ((n : ℝ) + 2)) * Real.exp (-((n : ℝ) * t)))
      = Real.log (1 / t) * (∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t)))
        + t * (∑ n ∈ Finset.range N, ((n : ℝ) + 2) * Real.exp (-((n : ℝ) * t))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hS := sum_range_exp_neg_le_two_inv N t ht0 ht1
  have hSn := sum_range_n_mul_exp_neg_le N t ht0 ht1
  have hS2 : (∑ n ∈ Finset.range N, ((n : ℝ) + 2) * Real.exp (-((n : ℝ) * t)))
      = (∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t)))
        + 2 * (∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hsplit] at hsum_le
  have h8 : t * (∑ n ∈ Finset.range N, ((n : ℝ) + 2) * Real.exp (-((n : ℝ) * t)))
      ≤ t * (4 / t ^ 2 + 2 * (2 / t)) := by
    rw [hS2]
    have hb : (∑ n ∈ Finset.range N, (n : ℝ) * Real.exp (-((n : ℝ) * t)))
        + 2 * (∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t))) ≤ 4 / t ^ 2 + 2 * (2 / t) := by
      linarith
    exact mul_le_mul_of_nonneg_left hb ht0.le
  have h9 : t * (4 / t ^ 2 + 2 * (2 / t)) = 4 / t + 4 := by
    field_simp
    ring
  have h10 : Real.log (1 / t) * (∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t)))
      ≤ Real.log (1 / t) * (2 / t) :=
    mul_le_mul_of_nonneg_left hS hlog1
  have h11 : Real.log (1 / t) * (2 / t) + (4 / t + 4) ≤ 12 * (1 + Real.log (1 / t)) / t := by
    have hlog1' : (0:ℝ) ≤ Real.log (1 / t) := hlog1
    have h4t : 4 / t + 4 ≤ (10 + 8 * Real.log (1 / t)) / t := by
      rw [le_div_iff₀ ht0]
      have hnorm : (4 / t + 4) * t = 4 + 4 * t := by
        field_simp
      rw [hnorm]
      nlinarith [hlog1', ht1]
    have h2t : Real.log (1 / t) * (2 / t) ≤ 4 * Real.log (1 / t) / t := by
      rw [le_div_iff₀ ht0]
      have hnorm : (Real.log (1 / t) * (2 / t)) * t = 2 * Real.log (1 / t) := by
        field_simp
      rw [hnorm]
      linarith
    have hstep : 4 * Real.log (1 / t) / t + (10 + 8 * Real.log (1 / t)) / t
        = (10 + 12 * Real.log (1 / t)) / t := by
      field_simp
      ring
    have hle : (10 + 12 * Real.log (1 / t)) / t ≤ 12 * (1 + Real.log (1 / t)) / t := by
      apply div_le_div_of_nonneg_right _ ht0.le
      nlinarith [hlog1']
    linarith [h4t, h2t, hstep, hle]
  linarith [hsum_le, h10, h8, h9, h11]

/-- Pull a constant factor out of the `(1 − e^{−t})e^{−nt}` Abel weight. -/
lemma sum_range_mul_factor_exp_neg (N : ℕ) (t : ℝ) (a : ℕ → ℝ) :
    (∑ n ∈ Finset.range N, a n * ((1 - Real.exp (-t)) * Real.exp (-((n : ℝ) * t))))
      = (1 - Real.exp (-t)) * (∑ n ∈ Finset.range N, a n * Real.exp (-((n : ℝ) * t))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- Abel decomposition of `L₁(t)`: main geometric sum + partial-sum error terms. -/
lemma L1tR_abel_decomp (N : ℕ) (t : ℝ) :
    L1tR N t
      = (∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))
        + (1 - Real.exp (-t))
          * (∑ n ∈ Finset.range N, (Lambda1Sum N n - (n : ℝ)) * Real.exp (-((n : ℝ) * t)))
        + (Lambda1Sum N N - (N : ℝ)) * Real.exp (-((N : ℝ) * t)) := by
  rw [L1tR_abel_identity N t]
  have hsplit : (∑ n ∈ Finset.range N, Lambda1Sum N n
        * (Real.exp (-((n : ℝ) * t)) - Real.exp (-(((n + 1 : ℕ) : ℝ) * t))))
      = (∑ n ∈ Finset.range N, (n : ℝ)
          * (Real.exp (-((n : ℝ) * t)) - Real.exp (-(((n + 1 : ℕ) : ℝ) * t))))
        + (∑ n ∈ Finset.range N, (Lambda1Sum N n - (n : ℝ))
          * (Real.exp (-((n : ℝ) * t)) - Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hsplit]
  simp only [exp_neg_sub_exp_neg_succ]
  rw [sum_range_mul_factor_exp_neg N t (fun n => (n : ℝ)),
    sum_range_mul_factor_exp_neg N t (fun n => Lambda1Sum N n - (n : ℝ))]
  have hgeo := sum_range_mul_exp_neg_geometric N t
  rw [hgeo]
  have hAN : Lambda1Sum N N = (N : ℝ) + (Lambda1Sum N N - (N : ℝ)) := by ring
  rw [hAN]
  ring

/-- Explicit quantitative error coefficient of the uniform mean of `Λ₁` (tends to `0`). -/
noncomputable def eta1Quant (N : ℕ) : ℝ :=
  |Real.log (N : ℝ)| * |M1Nat ⌊vaughanU N⌋₊| + |BNat ⌊vaughanU N⌋₊ + 1| + |M1Nat ⌊vaughanU N⌋₊|

lemma eta1Quant_tendsto_zero : Filter.Tendsto eta1Quant Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun N : ℕ => |Real.log (N : ℝ)| * |M1Nat ⌊vaughanU N⌋₊|)
      Filter.atTop (nhds 0) := by
    have h := log_mul_M1Nat_vaughanU_tendsto_zero.abs
    simpa [abs_mul] using h
  have h2 : Filter.Tendsto (fun N : ℕ => |BNat ⌊vaughanU N⌋₊ + 1|) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun _ : ℕ => (-1:ℝ)) Filter.atTop (nhds (-1)) := tendsto_const_nhds
    have h := (BNat_vaughan_tendsto.sub h0).abs
    have h' : Filter.Tendsto (fun N : ℕ => |BNat ⌊vaughanU N⌋₊ - (-1)|) Filter.atTop (nhds 0) := by
      simpa using h
    have heq : ∀ N : ℕ, BNat ⌊vaughanU N⌋₊ + 1 = BNat ⌊vaughanU N⌋₊ - (-1) := fun N => by ring
    simp only [heq]
    exact h'
  have h3 : Filter.Tendsto (fun N : ℕ => |M1Nat ⌊vaughanU N⌋₊|) Filter.atTop (nhds 0) := by
    simpa using M1Nat_vaughan_tendsto_zero.abs
  have hsum := (h1.add h2).add h3
  have hEt : eta1Quant = fun N : ℕ => |Real.log (N : ℝ)| * |M1Nat ⌊vaughanU N⌋₊|
      + (|BNat ⌊vaughanU N⌋₊ + 1| + |M1Nat ⌊vaughanU N⌋₊|) := by
    funext N
    simp [eta1Quant, add_assoc]
  rw [hEt]
  simpa [add_assoc] using hsum

/-- Quantitative uniform mean of `Λ₁` with explicit (tendsto-zero) error coefficient. -/
lemma exists_sum_vaughanLambda1_mean_uniform_quant :
    ∃ X₁ : ℝ, 1 ≤ X₁ ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ u : ℕ,
      ⌈X₁ * vaughanU N⌉₊ ≤ u → u ≤ N →
      |(∑ n ∈ Finset.range (u + 1), vaughanLambda1 N n) - (u : ℝ)|
        ≤ eta1Quant N * (u : ℝ) + 12 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) := by
  rcases Filter.eventually_atTop.mp sum_log_factorial_estimate_real with ⟨X₀, hX₀⟩
  set X₁ : ℝ := max X₀ 1 with hX₁def
  have hX₁1 : (1:ℝ) ≤ X₁ := le_max_right _ _
  have hX₁ge : X₀ ≤ X₁ := le_max_left _ _
  have hStirl : ∀ x : ℝ, X₁ ≤ x →
      |(∑ m ∈ Finset.range (⌊x⌋₊ + 1), Real.log (m : ℝ)) - (x * Real.log x - x)|
        ≤ 6 * (1 + Real.log x) :=
    fun x hx => hX₀ x (le_trans hX₁ge hx)
  refine ⟨X₁, hX₁1, ?_⟩
  filter_upwards [sum_vaughanLambda1_partial_main_form X₁ hX₁1 hStirl,
    vaughanU_tendsto.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 3] with N hmain hU1 hN3
  intro u hu hle
  set m : ℕ := ⌊vaughanU N⌋₊ with hmdef
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hUpos : (0:ℝ) < vaughanU N := by linarith
  have hmpos : (0:ℝ) < (m:ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.floor_pos.mpr hU1))
  have hm_le_U : (m:ℝ) ≤ vaughanU N := Nat.floor_le (by linarith)
  have hm_le_u : m ≤ u := by
    have hXU : vaughanU N ≤ X₁ * vaughanU N := by
      have := mul_le_mul_of_nonneg_right hX₁1 (le_of_lt hUpos)
      simpa using this
    have hceil : X₁ * vaughanU N ≤ (⌈X₁ * vaughanU N⌉₊ : ℝ) := Nat.le_ceil _
    have hu' : (⌈X₁ * vaughanU N⌉₊ : ℝ) ≤ (u:ℝ) := by exact_mod_cast hu
    have h1 : (m:ℝ) ≤ (u:ℝ) := by linarith
    exact_mod_cast h1
  have hu_pos : 1 ≤ u := le_trans (Nat.succ_le_iff.mpr (Nat.floor_pos.mpr hU1)) hm_le_u
  have hlogu_nonneg : (0:ℝ) ≤ Real.log (u:ℝ) := Real.log_nonneg (by exact_mod_cast hu_pos)
  have hlogu_le : Real.log (u:ℝ) ≤ L := by
    rw [hLdef]
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < u))
    exact_mod_cast hle
  have hLpos : (0:ℝ) < L := by
    rw [hLdef]
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hfilter : (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)
      = (Finset.range (m + 1)).filter (fun d : ℕ => 0 < d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hdu, hd0, hdU⟩
      have hdm : d ≤ m := by
        rw [hmdef]
        exact Nat.le_floor hdU
      omega
    · rintro ⟨hdm, hd0⟩
      have hdm' : d ≤ m := by omega
      have hdu : d < u + 1 := by omega
      have hdU : (d:ℝ) ≤ vaughanU N := by
        have h1 : (d:ℝ) ≤ (m:ℝ) := by exact_mod_cast hdm'
        linarith
      exact ⟨hdu, hd0, hdU⟩
  obtain ⟨E, hE, hsum⟩ := hmain u hu hle
  have hsum' : (∑ n ∈ Finset.range (u + 1), vaughanLambda1 N n)
      = (u:ℝ) * (Real.log (u:ℝ) * M1Nat m - BNat m - M1Nat m) + E := by
    rw [hsum]
    have h1 : (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ)) = M1Nat m := by
      rw [hfilter]
      unfold M1Nat
      rfl
    have h2 : (∑ d ∈ (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N),
          moebius d * Real.log (d : ℝ) / (d : ℝ)) = BNat m := by
      have hIcc : Finset.Icc 1 m = (Finset.range (m + 1)).filter (fun d : ℕ => 0 < d) := by
        ext d; simp [Finset.mem_Icc, Finset.mem_range]; omega
      rw [hfilter, ← hIcc]
      rfl
    rw [h1, h2]
  -- the combined quantitative error coefficient
  have hcomb : |Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m)| ≤ eta1Quant N := by
    have h1 := abs_add_le (Real.log (u:ℝ) * M1Nat m + (-BNat m - 1)) (-M1Nat m)
    have h2 := abs_add_le (Real.log (u:ℝ) * M1Nat m) (-BNat m - 1)
    rw [abs_neg] at h1
    have h3 : |Real.log (u:ℝ) * M1Nat m| ≤ |Real.log (N:ℝ)| * |M1Nat m| := by
      rw [abs_mul]
      have hLu : |Real.log (u:ℝ)| ≤ |Real.log (N:ℝ)| := by
        rw [abs_of_nonneg hlogu_nonneg, ← hLdef, abs_of_pos hLpos]
        exact hlogu_le
      exact mul_le_mul_of_nonneg_right hLu (abs_nonneg _)
    have h4 : |-BNat m - 1| = |BNat m + 1| := by
      have heq : -BNat m - 1 = -(BNat m + 1) := by ring
      rw [heq, abs_neg]
    have h5 : |-M1Nat m| = |M1Nat m| := abs_neg _
    have h2' : |Real.log (u:ℝ) * M1Nat m + (-BNat m - 1)| ≤ |Real.log (N:ℝ)| * |M1Nat m| + |BNat m + 1| := by
      linarith [h2, h3, h4]
    unfold eta1Quant
    rw [hmdef]
    linarith [h1, h2']
  have hu_nonneg : (0:ℝ) ≤ (u:ℝ) := by positivity
  calc |(∑ n ∈ Finset.range (u + 1), vaughanLambda1 N n) - (u : ℝ)|
      = |(u:ℝ) * (Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m)) + E| := by
        rw [hsum']
        congr 1
        ring
    _ ≤ (u:ℝ) * |Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m)| + |E| := by
        have h1 := abs_add_le ((u : ℝ) * (Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m))) E
        have h2 : |(u : ℝ) * (Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m))|
            = (u:ℝ) * |Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m)| := by
          rw [abs_mul, abs_of_nonneg hu_nonneg]
        rw [h2] at h1
        linarith
    _ ≤ eta1Quant N * (u : ℝ) + 12 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) := by
        have h1 : (u:ℝ) * |Real.log (u:ℝ) * M1Nat m + (-BNat m - 1) + (-M1Nat m)|
            ≤ (u:ℝ) * eta1Quant N := mul_le_mul_of_nonneg_left hcomb hu_nonneg
        linarith [h1, hE]

/-- Crude bound on the partial sums of `Λ₁`: `|A(u)| ≤ u·log u·(1 + log U)` (`u ≤ N`). -/
lemma Lambda1Sum_abs_le (N u : ℕ) (hu : 1 ≤ u) (huN : u ≤ N) (hV : 1 ≤ vaughanU N) :
    |Lambda1Sum N u| ≤ (u : ℝ) * (Real.log (N : ℝ) + 1) * (1 + Real.log (vaughanU N)) := by
  have hN1 : 1 ≤ N := le_trans hu huN
  have hlogN_nonneg : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hlogV_nonneg : (0:ℝ) ≤ Real.log (vaughanU N) := Real.log_nonneg hV
  have hVpos : (0:ℝ) < vaughanU N := vaughanU_pos N
  rw [Lambda1Sum, sum_vaughanLambda1_partial N u]
  set S : Finset ℕ := (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d:ℝ) ≤ vaughanU N) with hSdef
  have hterm : ∀ d ∈ S,
      |moebius d * (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m:ℝ))|
        ≤ ((u:ℝ)/(d:ℝ)) * Real.log ((u:ℝ)/(d:ℝ)) := by
    intro d hd
    have hd' := hd
    rw [hSdef] at hd'
    obtain ⟨hdr, hd0, hdU⟩ := Finset.mem_filter.mp hd'
    rw [Finset.mem_range] at hdr
    have hd0' : 0 < d := hd0
    have hdu : d ≤ u := by omega
    have hq1 : 1 ≤ u / d := by
      rw [Nat.one_le_div_iff hd0']
      exact hdu
    have hXnn : (0:ℝ) ≤ ∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m:ℝ) := by
      apply Finset.sum_nonneg
      intro m hm
      exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hm).2)
    have hcard : ((Finset.range (u / d + 1)).filter (fun m => 0 < m)).card = u / d := by
      rw [show (Finset.range (u / d + 1)).filter (fun m => 0 < m) = Finset.Icc 1 (u / d) from by
        ext m; simp [Finset.mem_Icc, Finset.mem_range]; omega]
      rw [Nat.card_Icc]
      omega
    have hXle : (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m:ℝ))
        ≤ ((u / d : ℕ) : ℝ) * Real.log ((u / d : ℕ) : ℝ) := by
      calc (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m:ℝ))
          ≤ ∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log ((u / d : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro m hm
            have hm0 : 0 < m := (Finset.mem_filter.mp hm).2
            have hmr : m ∈ Finset.range (u / d + 1) := (Finset.mem_filter.mp hm).1
            rw [Finset.mem_range] at hmr
            exact Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast (by omega : m ≤ u / d))
        _ = ((u / d : ℕ) : ℝ) * Real.log ((u / d : ℕ) : ℝ) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hq_pos : (0:ℝ) < ((u / d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < u / d)
    have hqd_le : ((u / d : ℕ) : ℝ) ≤ (u:ℝ)/(d:ℝ) := by
      simpa using Nat.cast_div_le (α := ℝ) (m := u) (n := d)
    have hlogq_le : Real.log ((u / d : ℕ) : ℝ) ≤ Real.log ((u:ℝ)/(d:ℝ)) :=
      Real.log_le_log hq_pos hqd_le
    have hlogq_nonneg : (0:ℝ) ≤ Real.log ((u / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
    have hprod_le : ((u / d : ℕ) : ℝ) * Real.log ((u / d : ℕ) : ℝ)
        ≤ ((u:ℝ)/(d:ℝ)) * Real.log ((u:ℝ)/(d:ℝ)) :=
      mul_le_mul hqd_le hlogq_le hlogq_nonneg (by positivity)
    calc |moebius d * (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m:ℝ))|
        = |moebius d| * (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m:ℝ)) := by
          rw [abs_mul, abs_of_nonneg hXnn]
      _ ≤ 1 * (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m:ℝ)) :=
          mul_le_mul_of_nonneg_right (moebius_abs_le_one d) hXnn
      _ ≤ ((u / d : ℕ) : ℝ) * Real.log ((u / d : ℕ) : ℝ) := by rw [one_mul]; exact hXle
      _ ≤ ((u:ℝ)/(d:ℝ)) * Real.log ((u:ℝ)/(d:ℝ)) := hprod_le
  have hSsum : (∑ d ∈ S, (1:ℝ)/(d:ℝ)) ≤ 1 + Real.log (vaughanU N) := by
    have hSsub : S ⊆ Finset.Icc 1 ⌊vaughanU N⌋₊ := by
      intro d hd
      have hd' := hd
      rw [hSdef] at hd'
      obtain ⟨hdr, hd0, hdU⟩ := Finset.mem_filter.mp hd'
      rw [Finset.mem_range] at hdr
      exact Finset.mem_Icc.mpr ⟨hd0, Nat.le_floor hdU⟩
    calc (∑ d ∈ S, (1:ℝ)/(d:ℝ)) ≤ ∑ d ∈ Finset.Icc 1 ⌊vaughanU N⌋₊, (1:ℝ)/(d:ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun _ _ _ => by positivity)
      _ ≤ 1 + Real.log ((⌊vaughanU N⌋₊ : ℕ) : ℝ) := sum_Icc_inv_le_log _
      _ ≤ 1 + Real.log (vaughanU N) := by
          have hfl : ((⌊vaughanU N⌋₊ : ℕ) : ℝ) ≤ vaughanU N := Nat.floor_le (le_of_lt hVpos)
          have hfpos : (0:ℝ) < ((⌊vaughanU N⌋₊ : ℕ)) := by exact_mod_cast (Nat.floor_pos.mpr hV)
          have hlogfl := Real.log_le_log hfpos hfl
          linarith
  calc |∑ d ∈ S, moebius d * (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m:ℝ))|
      ≤ ∑ d ∈ S, |moebius d * (∑ m ∈ (Finset.range (u / d + 1)).filter (fun m => 0 < m), Real.log (m:ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ S, ((u:ℝ)/(d:ℝ)) * Real.log ((u:ℝ)/(d:ℝ)) := Finset.sum_le_sum hterm
    _ ≤ ∑ d ∈ S, ((u:ℝ)/(d:ℝ)) * Real.log (u:ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd' := hd
        rw [hSdef] at hd'
        obtain ⟨hdr, hd0, hdU⟩ := Finset.mem_filter.mp hd'
        have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
        have hqu_pos : (0:ℝ) < (u:ℝ)/(d:ℝ) := by positivity
        have hdge1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
        have hle : (u:ℝ)/(d:ℝ) ≤ (u:ℝ) := by
          rw [div_le_iff₀ hdpos]
          nlinarith [hdge1, show (0:ℝ) ≤ (u:ℝ) by positivity]
        have hlog_le : Real.log ((u:ℝ)/(d:ℝ)) ≤ Real.log (u:ℝ) := Real.log_le_log hqu_pos hle
        exact mul_le_mul_of_nonneg_left hlog_le (le_of_lt hqu_pos)
    _ = (u:ℝ) * Real.log (u:ℝ) * (∑ d ∈ S, (1:ℝ)/(d:ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hd' := hd
        rw [hSdef] at hd'
        obtain ⟨hdr, hd0, hdU⟩ := Finset.mem_filter.mp hd'
        have hdne : (d:ℝ) ≠ 0 := by
          have : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
          exact ne_of_gt this
        field_simp
    _ ≤ (u:ℝ) * Real.log (u:ℝ) * (1 + Real.log (vaughanU N)) := by
        have hfac_nn : (0:ℝ) ≤ (u:ℝ) * Real.log (u:ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hSsum hfac_nn
    _ ≤ (u:ℝ) * (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) := by
        have hlogu_le : Real.log (u:ℝ) ≤ Real.log (N:ℝ) :=
          Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast huN)
        have h1 : Real.log (u:ℝ) ≤ Real.log (N:ℝ) + 1 := by linarith
        have hfac_nn : (0:ℝ) ≤ (u:ℝ) * (1 + Real.log (vaughanU N)) := by
          have h2 : (0:ℝ) ≤ 1 + Real.log (vaughanU N) := by linarith
          positivity
        have hmul := mul_le_mul_of_nonneg_right h1 hfac_nn
        nlinarith [hmul]

/-- Error envelope for the quantitative Step-2 asymptotics of `L₁(t)` (§15.3). -/
noncomputable def L1tErrorEnv (X₁ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-((N : ℝ) * t)) / t
    + (2 * eta1Quant N / t + 144 * vaughanU N * (1 + Real.log (1 / t)))
    + (min (((Real.log (N : ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (t * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2))
           (((Real.log (N : ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1) * (4 / t)))
    + ((eta1Quant N * (N : ℝ) + 12 * vaughanU N * (1 + Real.log ((N : ℝ) + 2)))
        * Real.exp (-((N : ℝ) * t)))

/-- Geometric main part: `Σ_{n<N} e^{−(n+1)t}` differs from `1/(e^t − 1)` by `≤ e^{−Nt}/t`. -/
lemma L1tR_geom_main_bound (N : ℕ) (t : ℝ) (ht0 : 0 < t) :
    |(∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t))) - 1 / (Real.exp t - 1)|
      ≤ Real.exp (-((N : ℝ) * t)) / t := by
  have hden : 0 < Real.exp t - 1 := by
    have h := Real.add_one_le_exp t
    linarith
  have hS := sum_range_exp_neg_one_eq_div N t ht0
  have hsub : (∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))
        - 1 / (Real.exp t - 1)
      = -(Real.exp (-((N : ℝ) * t)) / (Real.exp t - 1)) := by
    rw [hS]
    field_simp
    ring
  rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
  have hexpge : t ≤ Real.exp t - 1 := by
    have h := Real.add_one_le_exp t
    linarith
  exact div_le_div_of_nonneg_left (by positivity) ht0 hexpge

/-- Boundary term: the `E(N)e^{−Nt}` term is controlled by the quantitative mean at `u = N`. -/
lemma L1tR_boundary_bound (X₁ : ℝ) (N : ℕ) (t : ℝ)
    (hquant : ∀ u : ℕ, ⌈X₁ * vaughanU N⌉₊ ≤ u → u ≤ N →
      |Lambda1Sum N u - (u:ℝ)| ≤ eta1Quant N * (u:ℝ) + 12 * vaughanU N * (1 + Real.log ((u:ℝ)+2)))
    (hn₀N : ⌈X₁ * vaughanU N⌉₊ ≤ N) :
    |Lambda1Sum N N - (N:ℝ)| * Real.exp (-((N:ℝ)*t))
      ≤ (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ)+2)))
        * Real.exp (-((N:ℝ)*t)) := by
  have h := hquant N hn₀N (le_refl N)
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- Small-`u` region (`u < ⌈X₁U⌉`): the crude bound `|A(u)| ≤ u·C_E` gives an `O(1)` contribution. -/
lemma L1tR_small_region_bound (X₁ : ℝ) (N : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hV1 : 1 ≤ vaughanU N) (hN1 : 1 ≤ N) :
    (1 - Real.exp (-t)) *
        |∑ n ∈ (Finset.range N).filter (fun n => n < ⌈X₁ * vaughanU N⌉₊),
          (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
      ≤ min (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (t * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2))
           (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1) * (4 / t)) := by
  set n₀ : ℕ := ⌈X₁ * vaughanU N⌉₊ with hn₀def
  set CE : ℝ := (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1 with hCEdef
  have hlogN_nonneg : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have hlogV_nonneg : (0:ℝ) ≤ Real.log (vaughanU N) := Real.log_nonneg hV1
  have hCE_nonneg : 0 ≤ CE := by
    have h3 : (0:ℝ) ≤ (Real.log (N:ℝ)+1) * (1 + Real.log (vaughanU N)) := by positivity
    rw [hCEdef]
    linarith
  have hterm : ∀ n ∈ (Finset.range N).filter (fun n => n < n₀),
      |(Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))| ≤ (n:ℝ) * CE * Real.exp (-((n:ℝ)*t)) := by
    intro n hn
    obtain ⟨hnN, hnn₀⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_range] at hnN
    have hEn : |Lambda1Sum N n - (n:ℝ)| ≤ (n:ℝ) * CE := by
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · subst hn0
        have hzero : Lambda1Sum N 0 = 0 := by
          unfold Lambda1Sum
          simp [vaughanLambda1]
        rw [hzero]
        simp
      · have hnN' : n ≤ N := le_of_lt hnN
        have hA := Lambda1Sum_abs_le N n (by omega) hnN' hV1
        have habs : |Lambda1Sum N n - (n:ℝ)| ≤ |Lambda1Sum N n| + (n:ℝ) := by
          have he : Lambda1Sum N n - (n:ℝ) = Lambda1Sum N n + (-(n:ℝ)) := by ring
          rw [he]
          have h := abs_add_le (Lambda1Sum N n) (-(n:ℝ))
          rw [abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ))] at h
          linarith
        have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
        calc |Lambda1Sum N n - (n:ℝ)| ≤ |Lambda1Sum N n| + (n:ℝ) := habs
          _ ≤ (n:ℝ) * (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + (n:ℝ) := by linarith
          _ ≤ (n:ℝ) * CE := by
              rw [hCEdef]
              nlinarith [hn0]
    calc |(Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
        = |Lambda1Sum N n - (n:ℝ)| * Real.exp (-((n:ℝ)*t)) := by
          rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      _ ≤ ((n:ℝ) * CE) * Real.exp (-((n:ℝ)*t)) :=
          mul_le_mul_of_nonneg_right hEn (Real.exp_pos _).le
      _ = (n:ℝ) * CE * Real.exp (-((n:ℝ)*t)) := by ring
  have hS_abs : |∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
        (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
      ≤ ∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (n:ℝ) * CE * Real.exp (-((n:ℝ)*t)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have hS_simpl : (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
        (n:ℝ) * CE * Real.exp (-((n:ℝ)*t)))
      = CE * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (n:ℝ) * Real.exp (-((n:ℝ)*t))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hfilter_sub : (Finset.range N).filter (fun n => n < n₀) ⊆ Finset.range n₀ := by
    intro n hn
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_range]
    exact hlt
  have hsum_le_range : (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
        (n:ℝ) * Real.exp (-((n:ℝ)*t)))
      ≤ ∑ n ∈ Finset.range n₀, (n:ℝ) * Real.exp (-((n:ℝ)*t)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hfilter_sub (fun n _ _ => by positivity)
  have hsum_quad : (∑ n ∈ Finset.range n₀, (n:ℝ) * Real.exp (-((n:ℝ)*t))) ≤ ((n₀:ℝ)) ^ 2 := by
    have h1 : ∀ n ∈ Finset.range n₀, (n:ℝ) * Real.exp (-((n:ℝ)*t)) ≤ (n:ℝ) := by
      intro n _
      have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
      have hexp : Real.exp (-((n:ℝ)*t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hn0' : (0:ℝ) ≤ (n:ℝ) := by positivity
        nlinarith [ht0]
      calc (n:ℝ) * Real.exp (-((n:ℝ)*t)) ≤ (n:ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hexp hn0
        _ = (n:ℝ) := by ring
    have h2 : (∑ n ∈ Finset.range n₀, (n:ℝ)) ≤ ((n₀:ℝ)) ^ 2 := by
      calc (∑ n ∈ Finset.range n₀, (n:ℝ)) ≤ ∑ n ∈ Finset.range n₀, ((n₀:ℝ)) := by
            apply Finset.sum_le_sum
            intro n hn
            rw [Finset.mem_range] at hn
            exact_mod_cast le_of_lt hn
        _ = (n₀:ℝ) * (n₀:ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((n₀:ℝ)) ^ 2 := by ring
    calc (∑ n ∈ Finset.range n₀, (n:ℝ) * Real.exp (-((n:ℝ)*t)))
        ≤ ∑ n ∈ Finset.range n₀, (n:ℝ) := Finset.sum_le_sum h1
      _ ≤ ((n₀:ℝ)) ^ 2 := h2
  have hSle_CE : |∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
        (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
      ≤ CE * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (n:ℝ) * Real.exp (-((n:ℝ)*t))) :=
    hS_abs.trans (le_of_eq hS_simpl)
  have hr_le_t : (1 - Real.exp (-t)) ≤ t := by
    have h := Real.add_one_le_exp (-t)
    linarith
  have hr_nonneg : (0:ℝ) ≤ 1 - Real.exp (-t) := by
    have h : Real.exp (-t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    linarith
  have hsum_nn : (0:ℝ) ≤ ∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
      (n:ℝ) * Real.exp (-((n:ℝ)*t)) := by positivity
  have hquad : (1 - Real.exp (-t)) *
        (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (n:ℝ) * Real.exp (-((n:ℝ)*t))) ≤ t * ((n₀:ℝ)) ^ 2 := by
    have h1 : (1 - Real.exp (-t)) * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (n:ℝ) * Real.exp (-((n:ℝ)*t)))
        ≤ t * (∑ n ∈ Finset.range n₀, (n:ℝ) * Real.exp (-((n:ℝ)*t))) :=
      mul_le_mul hr_le_t hsum_le_range hsum_nn ht0.le
    have h2 : t * (∑ n ∈ Finset.range n₀, (n:ℝ) * Real.exp (-((n:ℝ)*t))) ≤ t * ((n₀:ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_quad ht0.le
    linarith [h1, h2]
  have hinv : (1 - Real.exp (-t)) *
        (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (n:ℝ) * Real.exp (-((n:ℝ)*t))) ≤ 4 / t := by
    have h1 : (1 - Real.exp (-t)) * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (n:ℝ) * Real.exp (-((n:ℝ)*t)))
        ≤ t * (4 / t ^ 2) := by
      apply mul_le_mul hr_le_t
      · calc (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
              (n:ℝ) * Real.exp (-((n:ℝ)*t)))
            ≤ ∑ n ∈ Finset.range n₀, (n:ℝ) * Real.exp (-((n:ℝ)*t)) := hsum_le_range
          _ ≤ 4 / t ^ 2 := sum_range_n_mul_exp_neg_le n₀ t ht0 ht1
      · exact hsum_nn
      · exact ht0.le
    have h2 : t * (4 / t ^ 2) = 4 / t := by field_simp
    linarith [h1, h2]
  have hA : (1 - Real.exp (-t)) *
        |∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
      ≤ CE * (t * ((n₀:ℝ)) ^ 2) := by
    have h1 : (1 - Real.exp (-t)) *
          |∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
            (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
        ≤ (1 - Real.exp (-t)) * (CE * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
            (n:ℝ) * Real.exp (-((n:ℝ)*t)))) :=
      mul_le_mul_of_nonneg_left hSle_CE hr_nonneg
    have h2 : (1 - Real.exp (-t)) * (CE * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (n:ℝ) * Real.exp (-((n:ℝ)*t))))
        = CE * ((1 - Real.exp (-t)) * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
            (n:ℝ) * Real.exp (-((n:ℝ)*t)))) := by ring
    have h3 : CE * ((1 - Real.exp (-t)) * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (n:ℝ) * Real.exp (-((n:ℝ)*t)))) ≤ CE * (t * ((n₀:ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hquad hCE_nonneg
    linarith [h1, h2, h3]
  have hB : (1 - Real.exp (-t)) *
        |∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
      ≤ CE * (4 / t) := by
    have h1 : (1 - Real.exp (-t)) *
          |∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
            (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
        ≤ (1 - Real.exp (-t)) * (CE * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
            (n:ℝ) * Real.exp (-((n:ℝ)*t)))) :=
      mul_le_mul_of_nonneg_left hSle_CE hr_nonneg
    have h2 : (1 - Real.exp (-t)) * (CE * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (n:ℝ) * Real.exp (-((n:ℝ)*t))))
        = CE * ((1 - Real.exp (-t)) * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
            (n:ℝ) * Real.exp (-((n:ℝ)*t)))) := by ring
    have h3 : CE * ((1 - Real.exp (-t)) * (∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
          (n:ℝ) * Real.exp (-((n:ℝ)*t)))) ≤ CE * (4 / t) :=
      mul_le_mul_of_nonneg_left hinv hCE_nonneg
    linarith [h1, h2, h3]
  rw [hn₀def, hCEdef] at hA hB ⊢
  exact le_min hA hB

/-- Mean region (`n ≥ ⌈X₁U⌉`): inserting the quantitative uniform mean of `Λ₁`. -/
lemma L1tR_mean_region_bound (X₁ : ℝ) (N : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hV1 : 1 ≤ vaughanU N) (hN3 : 3 ≤ N)
    (hquant : ∀ u : ℕ, ⌈X₁ * vaughanU N⌉₊ ≤ u → u ≤ N →
      |Lambda1Sum N u - (u:ℝ)| ≤ eta1Quant N * (u:ℝ) + 12 * vaughanU N * (1 + Real.log ((u:ℝ)+2))) :
    (1 - Real.exp (-t)) *
        |∑ n ∈ (Finset.range N).filter (fun n => ¬ n < ⌈X₁ * vaughanU N⌉₊),
          (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
      ≤ 2 * eta1Quant N / t + 144 * vaughanU N * (1 + Real.log (1 / t)) := by
  set n₀ : ℕ := ⌈X₁ * vaughanU N⌉₊ with hn₀def
  have heta_nonneg : 0 ≤ eta1Quant N := by
    unfold eta1Quant
    positivity
  have hV_nonneg : (0:ℝ) ≤ vaughanU N := by
    have := vaughanU_pos N
    linarith
  have hlog1_nonneg : (0:ℝ) ≤ Real.log (1 / t) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ ht0]
    linarith
  have hterm : ∀ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
      |(Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
        ≤ eta1Quant N * (n:ℝ) * Real.exp (-((n:ℝ)*t))
          + 12 * vaughanU N * (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t)) := by
    intro n hn
    obtain ⟨hnN, hnn₀⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_range] at hnN
    have hge : n₀ ≤ n := by omega
    have hnN' : n ≤ N := le_of_lt hnN
    have h := hquant n hge hnN'
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    calc |Lambda1Sum N n - (n:ℝ)| * Real.exp (-((n:ℝ)*t))
        ≤ (eta1Quant N * (n:ℝ) + 12 * vaughanU N * (1 + Real.log ((n:ℝ)+2)))
            * Real.exp (-((n:ℝ)*t)) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = eta1Quant N * (n:ℝ) * Real.exp (-((n:ℝ)*t))
            + 12 * vaughanU N * (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t)) := by ring
  have hS_abs : |∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
        (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
      ≤ ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
          (eta1Quant N * (n:ℝ) * Real.exp (-((n:ℝ)*t))
            + 12 * vaughanU N * (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t))) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have hsplit : (∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
        (eta1Quant N * (n:ℝ) * Real.exp (-((n:ℝ)*t))
          + 12 * vaughanU N * (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t))))
      = eta1Quant N * (∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
          (n:ℝ) * Real.exp (-((n:ℝ)*t)))
        + 12 * vaughanU N * (∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
          (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t))) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro n _
      ring
    · apply Finset.sum_congr rfl
      intro n _
      ring
  have hsub1 : (Finset.range N).filter (fun n => ¬ n < n₀) ⊆ Finset.range N :=
    Finset.filter_subset _ _
  have hsum_n_le : (∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
        (n:ℝ) * Real.exp (-((n:ℝ)*t)))
      ≤ ∑ n ∈ Finset.range N, (n:ℝ) * Real.exp (-((n:ℝ)*t)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun n _ _ => by positivity)
  have hsum_log_le : (∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
        (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t)))
      ≤ ∑ n ∈ Finset.range N, (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub1
    intro n _ _
    have h1 : (0:ℝ) ≤ 1 + Real.log ((n:ℝ)+2) := by
      have h2 : (0:ℝ) ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by
        have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
        linarith)
      linarith
    exact mul_nonneg h1 (Real.exp_pos _).le
  -- the two key sums over the full range
  have hgeo := sum_range_mul_exp_neg_geometric N t
  have hSle : (∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t)))
      ≤ ∑ n ∈ Finset.range N, Real.exp (-((n : ℝ) * t)) := by
    apply Finset.sum_le_sum
    intro n _
    apply Real.exp_le_exp.mpr
    have h1 : ((n : ℝ) * t) ≤ (((n + 1 : ℕ) : ℝ) * t) := by
      push_cast
      nlinarith [ht0]
    linarith
  have hSinv := sum_range_exp_neg_le_two_inv N t ht0 ht1
  have hlogsum := sum_range_log_mul_exp_neg_le N t ht0 ht1
  have hfull1 : (1 - Real.exp (-t)) * (∑ n ∈ Finset.range N, (n:ℝ) * Real.exp (-((n:ℝ)*t)))
      ≤ 2 / t := by
    rw [hgeo]
    have hNterm : (0:ℝ) ≤ (N:ℝ) * Real.exp (-((N:ℝ)*t)) := by positivity
    linarith
  have hfull2 : (1 - Real.exp (-t)) * (∑ n ∈ Finset.range N,
        (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t)))
      ≤ 12 * (1 + Real.log (1 / t)) := by
    have hr_le_t : (1 - Real.exp (-t)) ≤ t := by
      have h := Real.add_one_le_exp (-t)
      linarith
    have hsum_nn : (0:ℝ) ≤ ∑ n ∈ Finset.range N,
        (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t)) := by
      apply Finset.sum_nonneg
      intro n _
      have h1 : (0:ℝ) ≤ 1 + Real.log ((n:ℝ)+2) := by
        have h2 : (0:ℝ) ≤ Real.log ((n:ℝ)+2) := Real.log_nonneg (by
        have hn : (0:ℝ) ≤ (n:ℝ) := by positivity
        linarith)
        linarith
      exact mul_nonneg h1 (Real.exp_pos _).le
    have h1 : (1 - Real.exp (-t)) * (∑ n ∈ Finset.range N,
          (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t)))
        ≤ t * (12 * (1 + Real.log (1 / t)) / t) := by
      apply mul_le_mul hr_le_t hlogsum hsum_nn ht0.le
    have h2 : t * (12 * (1 + Real.log (1 / t)) / t) = 12 * (1 + Real.log (1 / t)) := by
      field_simp
    linarith [h1, h2]
  have hr_nonneg : (0:ℝ) ≤ 1 - Real.exp (-t) := by
    have h : Real.exp (-t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    linarith
  -- assemble
  calc (1 - Real.exp (-t)) *
        |∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
          (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t))|
      ≤ (1 - Real.exp (-t)) *
          ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
            (eta1Quant N * (n:ℝ) * Real.exp (-((n:ℝ)*t))
              + 12 * vaughanU N * (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t))) :=
        mul_le_mul_of_nonneg_left hS_abs hr_nonneg
    _ = (1 - Real.exp (-t)) *
          (eta1Quant N * (∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
              (n:ℝ) * Real.exp (-((n:ℝ)*t)))
            + 12 * vaughanU N * (∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
              (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t)))) := by rw [hsplit]
    _ = eta1Quant N * ((1 - Real.exp (-t)) *
          ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀), (n:ℝ) * Real.exp (-((n:ℝ)*t)))
          + 12 * vaughanU N * ((1 - Real.exp (-t)) *
          ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
            (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t))) := by ring
    _ ≤ eta1Quant N * (2 / t) + 12 * vaughanU N * (12 * (1 + Real.log (1 / t))) := by
        have hA : (1 - Real.exp (-t)) *
              ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
                (n:ℝ) * Real.exp (-((n:ℝ)*t)) ≤ 2 / t := by
          have h1 : (1 - Real.exp (-t)) *
                ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
                  (n:ℝ) * Real.exp (-((n:ℝ)*t))
              ≤ (1 - Real.exp (-t)) * ∑ n ∈ Finset.range N, (n:ℝ) * Real.exp (-((n:ℝ)*t)) :=
            mul_le_mul_of_nonneg_left hsum_n_le hr_nonneg
          linarith [h1, hfull1]
        have hB : (1 - Real.exp (-t)) *
              ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
                (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t))
              ≤ 12 * (1 + Real.log (1 / t)) := by
          have h1 : (1 - Real.exp (-t)) *
                ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
                  (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t))
              ≤ (1 - Real.exp (-t)) * ∑ n ∈ Finset.range N,
                  (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t)) :=
            mul_le_mul_of_nonneg_left hsum_log_le hr_nonneg
          linarith [h1, hfull2]
        have hAB : eta1Quant N * ((1 - Real.exp (-t)) *
              ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
                (n:ℝ) * Real.exp (-((n:ℝ)*t)))
            + 12 * vaughanU N * ((1 - Real.exp (-t)) *
              ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
                (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t)))
            ≤ eta1Quant N * (2 / t) + 12 * vaughanU N * (12 * (1 + Real.log (1 / t))) := by
          have h1 : eta1Quant N * ((1 - Real.exp (-t)) *
                ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
                  (n:ℝ) * Real.exp (-((n:ℝ)*t))) ≤ eta1Quant N * (2 / t) :=
            mul_le_mul_of_nonneg_left hA heta_nonneg
          have h2 : 12 * vaughanU N * ((1 - Real.exp (-t)) *
                ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
                  (1 + Real.log ((n:ℝ)+2)) * Real.exp (-((n:ℝ)*t)))
              ≤ 12 * vaughanU N * (12 * (1 + Real.log (1 / t))) := by
            apply mul_le_mul_of_nonneg_left hB
            positivity
          linarith
        exact hAB
    _ = 2 * eta1Quant N / t + 144 * vaughanU N * (1 + Real.log (1 / t)) := by ring

/-- Quantitative Step-2 asymptotics of `L₁(t)` (§15.3): main term `1/(e^t − 1)` (mean pole at `s = 2`)
plus a fully explicit error envelope `L1tErrorEnv`. -/
theorem exists_L1tR_abel_asymptotic :
    ∃ X₁ : ℝ, 1 ≤ X₁ ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ t : ℝ,
      1 / (N : ℝ) ≤ t → t ≤ 1 →
      |L1tR N t - 1 / (Real.exp t - 1)| ≤ L1tErrorEnv X₁ N t := by
  rcases exists_sum_vaughanLambda1_mean_uniform_quant with ⟨X₁, hX₁1, hquant⟩
  refine ⟨X₁, hX₁1, ?_⟩
  have hceilN : ∀ᶠ N : ℕ in Filter.atTop, ⌈X₁ * vaughanU N⌉₊ ≤ N := by
    have hXpos : (0:ℝ) < X₁ := by linarith
    have hpos : (0:ℝ) < 1 / X₁ := by positivity
    have h1 : ∀ᶠ N : ℕ in Filter.atTop, vaughanU N / (N:ℝ) < 1 / X₁ :=
      (tendsto_order.1 vaughanU_div_N_tendsto_zero).2 (1 / X₁) hpos
    filter_upwards [h1, eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [Nat.ceil_le]
    rw [div_lt_iff₀ hNpos] at hN
    have hXpos0 : (0:ℝ) < X₁ := by linarith
    have hmul : X₁ * vaughanU N < X₁ * (1 / X₁ * (N:ℝ)) := mul_lt_mul_of_pos_left hN hXpos0
    have hsimp : X₁ * (1 / X₁ * (N:ℝ)) = (N:ℝ) := by
      field_simp
    linarith
  filter_upwards [hquant, hceilN, vaughanU_tendsto.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 3] with N hquantN hceil hV1 hN3
  intro t htge htle
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/(N:ℝ)) htge
  have hN1 : 1 ≤ N := by omega
  set n₀ : ℕ := ⌈X₁ * vaughanU N⌉₊ with hn₀def
  set CE : ℝ := (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1 with hCEdef
  have hr_nonneg : (0:ℝ) ≤ 1 - Real.exp (-t) := by
    have h : Real.exp (-t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    linarith
  have hmain := L1tR_geom_main_bound N t ht0
  have hsmall := L1tR_small_region_bound X₁ N t ht0 htle hV1 hN1
  have hmean := L1tR_mean_region_bound X₁ N t ht0 htle hV1 hN3 hquantN
  have hbound := L1tR_boundary_bound X₁ N t hquantN hceil
  rw [← hn₀def] at hsmall hmean
  have hdecomp := L1tR_abel_decomp N t
  set Ssmall : ℝ := ∑ n ∈ (Finset.range N).filter (fun n => n < n₀),
      (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t)) with hSsmalldef
  set Smean : ℝ := ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < n₀),
      (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t)) with hSmeandef
  have hsplit : (∑ n ∈ Finset.range N, (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t)))
      = Ssmall + Smean := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => n < n₀)
      (fun n => (Lambda1Sum N n - (n:ℝ)) * Real.exp (-((n:ℝ)*t)))
    rw [hSsmalldef, hSmeandef]
    exact h.symm
  set SN : ℝ := ∑ n ∈ Finset.range N, Real.exp (-(((n + 1 : ℕ) : ℝ) * t)) with hSNdef
  set EN : ℝ := (Lambda1Sum N N - (N:ℝ)) * Real.exp (-((N:ℝ)*t)) with hENdef
  have hAB : |Lambda1Sum N N - (N:ℝ)| * Real.exp (-((N:ℝ)*t))
      ≤ (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ)+2)))
        * Real.exp (-((N:ℝ)*t)) := hbound
  have htri : |SN + (1 - Real.exp (-t)) * (Ssmall + Smean) + EN - 1 / (Real.exp t - 1)|
      ≤ |SN - 1 / (Real.exp t - 1)| + (1 - Real.exp (-t)) * |Ssmall|
        + (1 - Real.exp (-t)) * |Smean| + |Lambda1Sum N N - (N:ℝ)| * Real.exp (-((N:ℝ)*t)) := by
    have h1 : SN + (1 - Real.exp (-t)) * (Ssmall + Smean) + EN - 1 / (Real.exp t - 1)
        = (SN - 1 / (Real.exp t - 1)) + (1 - Real.exp (-t)) * Ssmall
          + (1 - Real.exp (-t)) * Smean + EN := by ring
    rw [h1]
    have e2 : |(1 - Real.exp (-t)) * Ssmall| = (1 - Real.exp (-t)) * |Ssmall| := by
      rw [abs_mul, abs_of_nonneg hr_nonneg]
    have e3 : |(1 - Real.exp (-t)) * Smean| = (1 - Real.exp (-t)) * |Smean| := by
      rw [abs_mul, abs_of_nonneg hr_nonneg]
    have eEN : |EN| = |Lambda1Sum N N - (N:ℝ)| * Real.exp (-((N:ℝ)*t)) := by
      rw [hENdef, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have h2 : |(SN - 1 / (Real.exp t - 1)) + (1 - Real.exp (-t)) * Ssmall
          + (1 - Real.exp (-t)) * Smean + EN|
        ≤ |(SN - 1 / (Real.exp t - 1)) + (1 - Real.exp (-t)) * Ssmall
            + (1 - Real.exp (-t)) * Smean| + |EN| := abs_add_le _ _
    have h3 : |(SN - 1 / (Real.exp t - 1)) + (1 - Real.exp (-t)) * Ssmall
            + (1 - Real.exp (-t)) * Smean|
        ≤ |(SN - 1 / (Real.exp t - 1)) + (1 - Real.exp (-t)) * Ssmall|
            + |(1 - Real.exp (-t)) * Smean| := abs_add_le _ _
    have h4 : |(SN - 1 / (Real.exp t - 1)) + (1 - Real.exp (-t)) * Ssmall|
        ≤ |SN - 1 / (Real.exp t - 1)| + |(1 - Real.exp (-t)) * Ssmall| := abs_add_le _ _
    calc |(SN - 1 / (Real.exp t - 1)) + (1 - Real.exp (-t)) * Ssmall
          + (1 - Real.exp (-t)) * Smean + EN|
        ≤ |(SN - 1 / (Real.exp t - 1)) + (1 - Real.exp (-t)) * Ssmall
            + (1 - Real.exp (-t)) * Smean| + |EN| := h2
      _ ≤ (|(SN - 1 / (Real.exp t - 1)) + (1 - Real.exp (-t)) * Ssmall|
            + |(1 - Real.exp (-t)) * Smean|) + |EN| := by linarith [h3]
      _ ≤ ((|SN - 1 / (Real.exp t - 1)| + |(1 - Real.exp (-t)) * Ssmall|)
            + |(1 - Real.exp (-t)) * Smean|) + |EN| := by linarith [h4]
      _ = |SN - 1 / (Real.exp t - 1)| + (1 - Real.exp (-t)) * |Ssmall|
            + (1 - Real.exp (-t)) * |Smean|
            + |Lambda1Sum N N - (N:ℝ)| * Real.exp (-((N:ℝ)*t)) := by
          rw [e2, e3, eEN]
  rw [hdecomp, hsplit]
  have hmain' : |SN - 1 / (Real.exp t - 1)| ≤ Real.exp (-((N:ℝ)*t)) / t := hmain
  calc |SN + (1 - Real.exp (-t)) * (Ssmall + Smean) + EN - 1 / (Real.exp t - 1)|
      ≤ |SN - 1 / (Real.exp t - 1)| + (1 - Real.exp (-t)) * |Ssmall|
        + (1 - Real.exp (-t)) * |Smean| + |Lambda1Sum N N - (N:ℝ)| * Real.exp (-((N:ℝ)*t)) := htri
    _ ≤ Real.exp (-((N:ℝ)*t)) / t
          + min (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
                  * (t * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2))
               (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1) * (4 / t))
          + (2 * eta1Quant N / t + 144 * vaughanU N * (1 + Real.log (1 / t)))
          + (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ)+2)))
              * Real.exp (-((N:ℝ)*t)) := by
        have hs := hsmall
        have hm := hmean
        linarith [hmain', hs, hm, hAB]
    _ = L1tErrorEnv X₁ N t := by
        unfold L1tErrorEnv
        ring
