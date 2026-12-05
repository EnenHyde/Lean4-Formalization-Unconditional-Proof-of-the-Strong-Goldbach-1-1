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