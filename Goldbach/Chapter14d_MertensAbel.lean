/-
Chapter 14d: Mertens bound (from the classical axiom) for the `Λ₃` prefix-sum evaluation.

Lemma 14.10 (`Σ_{n≤X} Λ₃(n) = −M₁(U)X log X + O(X)`) is evaluated through discrete Abel summation of
Möbius weights (`moebius_sum_abel` in Chapter 15).  This file extracts from `pnt_effective` the
Mertens bound in the ℕ-indexed shape needed there.
-/
import Goldbach.AxerM1U
import Goldbach.Chapter15_TypeIEstimate
import Goldbach.Chapter14c_Lambda3Prefix

open Finset
open scoped BigOperators

noncomputable section

namespace Goldbach

/-! ## Mertens bound extracted from the classical axiom `pnt_effective`

Lemma 14.10 needs the Mertens-type bound `M(x) = O(x e^{−c√log x})` in the `ℕ`-indexed form used by
the discrete Abel summation `moebius_sum_abel`.  This file extracts it once from the classical input
`pnt_effective` and records the two immediate corollaries used later. -/

/-- Extraction of the effective Mertens bound from `pnt_effective`. -/
theorem exists_mertensM_bound :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧
      ∀ x : ℝ, x₀ ≤ x → |mertensM x| ≤ C * (x * Real.exp (-c * Real.sqrt (Real.log x))) := by
  obtain ⟨c, hc, _hψ, _hθ, hM⟩ := pnt_effective
  unfold BigO at hM
  obtain ⟨C, x₀, hC, hM⟩ := hM
  refine ⟨c, C, max x₀ 1, hc, hC, fun x hx => ?_⟩
  have hx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have h := hM x hx₀
  have hexp : |Real.exp (-c * Real.sqrt (Real.log x))| = Real.exp (-c * Real.sqrt (Real.log x)) :=
    abs_of_pos (Real.exp_pos _)
  have hxabs : |x| = x := abs_of_nonneg (by linarith)
  rw [show |x * Real.exp (-c * Real.sqrt (Real.log x))|
      = |x| * |Real.exp (-c * Real.sqrt (Real.log x))| from abs_mul _ _,
    hexp, hxabs] at h
  exact h

/-- The Mertens bound along natural numbers, in the form used by `moebius_sum_abel`. -/
theorem eventually_mertensM_abs_le :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, x₀ ≤ (n : ℝ) →
      |mertensM (n : ℝ)| ≤ C * ((n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) := by
  obtain ⟨c, C, x₀, hc, hC, hM⟩ := exists_mertensM_bound
  exact ⟨c, C, x₀, hc, hC, fun n => hM (n : ℝ)⟩

/-- Normalized form: `|M(n)|/n ≤ C e^{−c√log n}` for `n ≥ x₀`. -/
theorem eventually_mertensM_div_abs_le :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n → x₀ ≤ (n : ℝ) →
      |mertensM (n : ℝ)| / (n : ℝ)
        ≤ C * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by
  obtain ⟨c, C, x₀, hc, hC, hM⟩ := exists_mertensM_bound
  refine ⟨c, C, max x₀ 1, hc, hC, fun n hn1 hx => ?_⟩
  have hxn : x₀ ≤ (n : ℝ) := le_trans (le_max_left _ _) hx
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h := hM (n : ℝ) hxn
  rw [div_le_iff₀ hnpos]
  calc |mertensM (n : ℝ)| ≤ C * ((n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) := h
    _ = (C * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) * (n : ℝ) := by ring

/-- Full-range Möbius floor identity: `Σ_{n≤D} μ(n)⌊D/n⌋ = 1` for `D ≥ 1`
(the `n = 0` term vanishes since `μ(0) = 0`). -/
lemma sum_moebius_mul_div_eq_one (D : ℕ) (hD : 1 ≤ D) :
    (∑ n ∈ Finset.range (D + 1), moebius n * ((D / n : ℕ) : ℝ)) = 1 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (D + 1))
    (fun n : ℕ => 0 < n) (fun n => moebius n * ((D / n : ℕ) : ℝ))
  have hzero : (∑ n ∈ (Finset.range (D + 1)).filter (fun n : ℕ => ¬ 0 < n),
      moebius n * ((D / n : ℕ) : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    simp [moebius_zero]
  have hconv : (∑ n ∈ (Finset.range (D + 1)).filter (fun n : ℕ => 0 < n),
      moebius n * ((D / n : ℕ) : ℝ))
      = (∑ n ∈ (Finset.range (D + 1)).filter (fun n : ℕ => 0 < n),
          moebius n * ((Nat.floor ((D : ℝ) / (n : ℝ)) : ℕ) : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.floor_div_eq_div]
  rw [← hsplit, hzero, add_zero, hconv]
  exact axer_sum_moebius_floor_eq_one D hD

/-- A single Möbius-weighted count: `Σ_{d≤X} μ(d)⌊⌊X/d⌋/e⌋ = 1` for `1 ≤ e ≤ X`. -/
lemma sum_moebius_mul_div_div_eq_one (X e : ℕ) (he : 1 ≤ e) (heX : e ≤ X) :
    (∑ d ∈ Finset.range (X + 1), moebius d * (((X / d) / e : ℕ) : ℝ)) = 1 := by
  have hY : 1 ≤ X / e := Nat.div_pos heX he
  have hterm : ∀ d : ℕ, ((X / d) / e : ℕ) = ((X / e) / d : ℕ) := by
    intro d
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hsubset : (∑ d ∈ Finset.range ((X / e) + 1), moebius d * (((X / e) / d : ℕ) : ℝ))
      = ∑ d ∈ Finset.range (X + 1), moebius d * (((X / e) / d : ℕ) : ℝ) := by
    apply Finset.sum_subset
    · intro d hd
      rw [Finset.mem_range] at hd ⊢
      have := Nat.div_le_self X e
      omega
    · intro d hd hnot
      rw [Finset.mem_range] at hd
      have hlt : X / e < d := by
        by_contra h
        exact hnot (Finset.mem_range.mpr (by omega))
      rw [show ((X / e) / d : ℕ) = 0 by exact Nat.div_eq_of_lt hlt]
      simp
  rw [← hsubset]
  exact sum_moebius_mul_div_eq_one (X / e) hY

/-- **The `ψ(V)` bookkeeping identity**: swapping the Möbius sum with the `V`-truncation sum
`S_V(m) = Σ_{e≤V} Λ(e)⌊m/e⌋` gives the plain von-Mangoldt prefix sum
`Σ_d μ(d)·S_V(⌊X/d⌋) = Σ_{e≤V} Λ(e)`. -/
theorem sum_moebius_mul_SV_eq (N X : ℕ) :
    (∑ d ∈ Finset.range (X + 1), moebius d *
        (∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N),
            vonMangoldt e * (((X / d) / e : ℕ) : ℝ)))
      = ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N),
          vonMangoldt e := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (X + 1))
    (t := (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N))]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mem_filter] at he
  obtain ⟨hemem, heV⟩ := he
  by_cases he0 : e = 0
  · subst he0
    simp [moebius_zero, vonMangoldt_zero]
  · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
    have heX : e ≤ X := by
      have := Finset.mem_range.mp hemem
      omega
    have hinner : (∑ d ∈ Finset.range (X + 1),
        moebius d * (vonMangoldt e * (((X / d) / e : ℕ) : ℝ)))
        = vonMangoldt e * (∑ d ∈ Finset.range (X + 1),
            moebius d * (((X / d) / e : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    rw [hinner, sum_moebius_mul_div_div_eq_one X e he1 heX]
    ring

/-- `Λ(n) = Σ_{d|n} μ(d)·log(n/d)`: the `μ * log` decomposition of von Mangoldt. -/
lemma vonMangoldt_eq_sum_moebius_log (n : ℕ) :
    vonMangoldt n = ∑ d ∈ n.divisors, moebius d * Real.log ((n / d : ℕ) : ℝ) := by
  have h := congrFun (congrArg DFunLike.coe LambdaArith_eq_moebius_mul_log) n
  rw [LambdaArith_apply] at h
  rw [h]
  show (∑ x ∈ Nat.divisorsAntidiagonal n, moebius x.1 * ArithmeticFunction.log x.2)
      = ∑ d ∈ n.divisors, moebius d * Real.log ((n / d : ℕ) : ℝ)
  rw [Nat.sum_divisorsAntidiagonal (fun d m => moebius d * ArithmeticFunction.log m)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.mem_divisors] at hd
  obtain ⟨hdvd, hn0⟩ := hd
  have hdm : n / d ≠ 0 := by
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) hdpos).ne'
  simp only [ArithmeticFunction.log_apply, if_neg hdm]

/-- **`ψ(X) = Σ_{d} μ(d)·log((X/d)!)`** (the "all-`d`" Möbius/log-factorial identity):
`ψ(X) = Σ_{n≤X} Λ(n) = Σ_{d≤X} μ(d) Σ_{m≤X/d} log m`. -/
theorem chebyshevPsi_eq_sum_mu_log_factorial (X : ℕ) :
    chebyshevPsi (X : ℝ)
      = ∑ d ∈ Finset.range (X + 1), moebius d * Real.log (((X / d).factorial : ℕ) : ℝ) := by
  classical
  have hpsi : chebyshevPsi (X : ℝ) = ∑ n ∈ Finset.range (X + 1), vonMangoldt n := by
    unfold chebyshevPsi
    simp
  rw [hpsi]
  have hexp : (∑ n ∈ Finset.range (X + 1), vonMangoldt n)
      = ∑ n ∈ Finset.range (X + 1), ∑ d ∈ n.divisors,
          moebius d * Real.log ((n / d : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [vonMangoldt_eq_sum_moebius_log n]
  rw [hexp]
  rw [sum_divisors_swap (M := ℝ) X (fun d m => moebius d * Real.log (m : ℝ))]
  -- reduce the inner sum to `log((X/d)!)`
  have hinner : ∀ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => 0 < d),
      (∑ m ∈ (Finset.range (X / d + 1)).filter (fun m : ℕ => 0 < m),
          moebius d * Real.log (m : ℝ))
        = moebius d * Real.log (((X / d).factorial : ℕ) : ℝ) := by
    intro d hd
    rw [← Finset.mul_sum]
    congr 1
    rw [log_factorial_cast (X / d)]
    rw [Finset.sum_filter]
    rw [Finset.sum_range_succ']
    simp
  rw [Finset.sum_congr rfl hinner]
  -- extend the `d > 0` filter to the full range (`μ(0) = 0`)
  have hR : (∑ d ∈ Finset.range (X + 1), moebius d * Real.log (((X / d).factorial : ℕ) : ℝ))
      = ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => 0 < d),
          moebius d * Real.log (((X / d).factorial : ℕ) : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases h : 0 < d
    · rw [if_pos h]
    · have h0 : d = 0 := by omega
      subst h0
      rw [if_neg h, moebius_zero, zero_mul]
  exact hR.symm

/-- **Stirling bound with `O(log n)` error** (needed for the Lemma 14.10 Stirling step):
there is `C > 0` with
`|log(n!) − (n log n − n)| ≤ C·(1 + log n)` for every `n ≥ 1`.
Derived from mathlib's Stirling sequence bounds (`√π ≤ stirlingSeq n ≤ stirlingSeq 1`). -/
theorem exists_log_factorial_stirling_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |Real.log ((n.factorial : ℕ) : ℝ) - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))|
        ≤ C * (1 + Real.log (n : ℝ)) := by
  -- constants from the two-sided bound on `log (stirlingSeq n)`
  have hlow : Real.sqrt Real.pi ≤ Stirling.stirlingSeq 1 := by
    simpa using Stirling.sqrt_pi_le_stirlingSeq (n := 1) (by norm_num)
  have hanti : Antitone (fun n : ℕ => Stirling.stirlingSeq (n + 1)) := Stirling.stirlingSeq'_antitone
  have hhi : ∀ n : ℕ, Stirling.stirlingSeq (n + 1) ≤ Stirling.stirlingSeq 1 := by
    intro n
    simpa using hanti (Nat.zero_le n)
  -- `log n! = log (stirlingSeq n) + (1/2) log (2n) + n log (n/e)`, and `n log (n/e) = n log n - n`
  have hformula : ∀ n : ℕ, 1 ≤ n →
      Real.log ((n.factorial : ℕ) : ℝ)
        = Real.log (Stirling.stirlingSeq n) + (1 / 2) * Real.log (2 * (n : ℝ))
          + ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ)) := by
    intro n hn
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h := Stirling.log_stirlingSeq_formula n
    have hexp : Real.log ((n : ℝ) / Real.exp 1) = Real.log (n : ℝ) - 1 := by
      rw [Real.log_div (ne_of_gt hn') (Real.exp_ne_zero 1), Real.log_exp]
    rw [hexp] at h
    rw [h]
    ring
  -- two-sided bounds on `log (stirlingSeq n)`
  have hlog_low : ∀ n : ℕ, 1 ≤ n → Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq n) := by
    intro n hn
    have hn0 : (0 : ℝ) < Stirling.stirlingSeq n := by
      have : 0 < n := hn
      unfold Stirling.stirlingSeq
      have hfac : (0:ℝ) < (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos n
      have hsqrt : (0:ℝ) < Real.sqrt (2 * (n : ℝ)) := by
        have : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
        positivity
      positivity
    exact Real.log_le_log (by positivity) (Stirling.sqrt_pi_le_stirlingSeq (by omega))
  have hlog_hi : ∀ n : ℕ, 1 ≤ n → Real.log (Stirling.stirlingSeq n) ≤ Real.log (Stirling.stirlingSeq 1) := by
    intro n hn
    have hn0 : (0 : ℝ) < Stirling.stirlingSeq n := by
      unfold Stirling.stirlingSeq
      have hfac : (0:ℝ) < (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos n
      have hsqrt : (0:ℝ) < Real.sqrt (2 * (n : ℝ)) := by
        have : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
        positivity
      positivity
    have hpos1 : (0 : ℝ) < Stirling.stirlingSeq 1 := by
      rw [Stirling.stirlingSeq_one]
      positivity
    refine Real.log_le_log hn0 ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hhi m
  refine ⟨|Real.log (Stirling.stirlingSeq 1)| + |Real.log (Real.sqrt Real.pi)|
    + (1 / 2) * |Real.log 2| + 1, by positivity, fun n hn => ?_⟩
  set C : ℝ := |Real.log (Stirling.stirlingSeq 1)| + |Real.log (Real.sqrt Real.pi)|
    + (1 / 2) * |Real.log 2| + 1 with hCdef
  have hCpos : (0:ℝ) < C := by rw [hCdef]; positivity
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogpos : (0:ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlogabs : |Real.log (n : ℝ)| = Real.log (n : ℝ) := abs_of_nonneg hlogpos
  have hlog2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
    Real.log_mul (by norm_num) (ne_of_gt hn0)
  have hb_low := hlog_low n hn
  have hb_hi := hlog_hi n hn
  have h1 : |(1 / 2 : ℝ) * Real.log (2 * (n : ℝ))|
      ≤ (1 / 2) * (|Real.log 2| + Real.log (n : ℝ)) := by
    rw [hlog2n, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    have habs : |Real.log 2 + Real.log (n : ℝ)| ≤ |Real.log 2| + Real.log (n : ℝ) := by
      simpa [hlogabs] using abs_add_le (Real.log 2) (Real.log (n : ℝ))
    nlinarith [habs]
  have h2 : |Real.log (Stirling.stirlingSeq n)|
      ≤ |Real.log (Stirling.stirlingSeq 1)| + |Real.log (Real.sqrt Real.pi)| := by
    rw [abs_le]
    constructor
    · have h := neg_abs_le (Real.log (Real.sqrt Real.pi))
      linarith [hb_low, h, abs_nonneg (Real.log (Stirling.stirlingSeq 1))]
    · have h := le_abs_self (Real.log (Stirling.stirlingSeq 1))
      linarith [hb_hi, h, abs_nonneg (Real.log (Real.sqrt Real.pi))]
  have hmain := hformula n hn
  rw [hmain]
  have htri : |Real.log (Stirling.stirlingSeq n) + (1 / 2) * Real.log (2 * (n : ℝ))
        + ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))
        - ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ))|
      = |Real.log (Stirling.stirlingSeq n) + (1 / 2) * Real.log (2 * (n : ℝ))| := by ring_nf
  rw [htri]
  calc |Real.log (Stirling.stirlingSeq n) + (1 / 2) * Real.log (2 * (n : ℝ))|
      ≤ |Real.log (Stirling.stirlingSeq n)| + |(1 / 2) * Real.log (2 * (n : ℝ))| := abs_add_le _ _
    _ ≤ (|Real.log (Stirling.stirlingSeq 1)| + |Real.log (Real.sqrt Real.pi)|)
          + (1 / 2) * (|Real.log 2| + Real.log (n : ℝ)) := by linarith
    _ ≤ C * (1 + Real.log (n : ℝ)) := by
        rw [hCdef]
        nlinarith [hlogpos, abs_nonneg (Real.log (Stirling.stirlingSeq 1)),
          abs_nonneg (Real.log (Real.sqrt Real.pi)), abs_nonneg (Real.log 2)]

/-- Elementary exponential decay bound: `u^3 · e^{−cu} ≤ 6/c³` for `u ≥ 0`, `c > 0`.
(From `(cu)^3/3! ≤ e^{cu}`.)  Per-term bound behind the summability of
`Σ e^{−c√log n}/n` used for the bounded Möbius weights in Lemma 14.10. -/
lemma pow_three_mul_exp_neg_le {c : ℝ} (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 * Real.exp (-(c * u)) ≤ 6 / c ^ 3 := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have : (0:ℝ) ≤ 6 / c ^ 3 := by positivity
    simpa using this
  have hcu : 0 ≤ c * u := mul_nonneg hc.le hu_pos.le
  have hlow : (c * u) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (c * u) :=
    Real.pow_div_factorial_le_exp (x := c * u) hcu 3
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at hlow
  have hcube : c ^ 3 * u ^ 3 / 6 ≤ Real.exp (c * u) := by
    have hc3 : (c * u) ^ 3 = c ^ 3 * u ^ 3 := by ring
    rwa [hc3] at hlow
  have hexp_neg : Real.exp (-(c * u)) = (Real.exp (c * u))⁻¹ := Real.exp_neg _
  have hcube' : c ^ 3 * u ^ 3 ≤ 6 * Real.exp (c * u) := by
    nlinarith [hcube, Real.exp_pos (c * u)]
  rw [hexp_neg, le_div_iff₀ (by positivity : (0:ℝ) < c ^ 3)]
  have heq : u ^ 3 * (Real.exp (c * u))⁻¹ * c ^ 3 = (c ^ 3 * u ^ 3) / Real.exp (c * u) := by
    field_simp
  rw [heq, div_le_iff₀ (Real.exp_pos (c * u))]
  linarith

/-- Pointwise bound: for `x > 1` and `c > 0`,
`e^{−c√log x} ≤ 6 / (c³ · (√log x)³)`. -/
lemma exp_neg_sqrt_log_le {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 1 < x) :
    Real.exp (-c * Real.sqrt (Real.log x))
      ≤ 6 / (c ^ 3 * (Real.sqrt (Real.log x)) ^ 3) := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hsqrt : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hlog
  have hkey := pow_three_mul_exp_neg_le hc hsqrt.le
  rw [le_div_iff₀ (by positivity : (0:ℝ) < c ^ 3 * (Real.sqrt (Real.log x)) ^ 3)]
  calc Real.exp (-c * Real.sqrt (Real.log x)) * (c ^ 3 * (Real.sqrt (Real.log x)) ^ 3)
      = ((Real.sqrt (Real.log x)) ^ 3 * Real.exp (-(c * Real.sqrt (Real.log x)))) * c ^ 3 := by
        ring
    _ ≤ (6 / c ^ 3) * c ^ 3 := by
        apply mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = 6 := by
        have hc3 : (0:ℝ) < c ^ 3 := by positivity
        field_simp

/-- `u^4 · e^{−cu} ≤ 120/(c^5 · u)` for `u ≥ 1`, `c > 0` (from `(cu)^5/5! ≤ e^{cu}`). -/
lemma pow_four_mul_exp_neg_le {c : ℝ} (hc : 0 < c) {u : ℝ} (hu1 : 1 ≤ u) :
    u ^ 4 * Real.exp (-(c * u)) ≤ 120 / (c ^ 5 * u) := by
  have hupos : 0 < u := by linarith
  have hcu : 0 ≤ c * u := mul_nonneg hc.le hupos.le
  have hlow : (c * u) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (c * u) :=
    Real.pow_div_factorial_le_exp (c * u) hcu 5
  have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hfac] at hlow
  have hexp_pos : 0 < Real.exp (c * u) := Real.exp_pos _
  have hcube5 : (c * u) ^ 5 ≤ 120 * Real.exp (c * u) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 120)] at hlow
    linarith
  have hstep : (c * u) ^ 5 * (Real.exp (c * u))⁻¹ ≤ 120 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    linarith
  have hexp_neg : Real.exp (-(c * u)) = (Real.exp (c * u))⁻¹ := Real.exp_neg _
  rw [hexp_neg, le_div_iff₀ (by positivity : (0:ℝ) < c ^ 5 * u)]
  have heq : u ^ 4 * (Real.exp (c * u))⁻¹ * (c ^ 5 * u) = (c * u) ^ 5 * (Real.exp (c * u))⁻¹ := by
    field_simp
  rw [heq]
  linarith

/-- `k^2 · e^{−c√k} ≤ 120/(c^5 · √k)` for `k ≥ 1`. -/
lemma sq_mul_exp_neg_sqrt_le_inv {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * Real.exp (-c * Real.sqrt (k : ℝ)) ≤ 120 / (c ^ 5 * Real.sqrt (k : ℝ)) := by
  have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0:ℝ) < (k : ℝ) := by linarith
  have hu1 : 1 ≤ Real.sqrt (k : ℝ) := by
    simpa using Real.sqrt_le_sqrt hk1
  have h := pow_four_mul_exp_neg_le hc hu1
  -- `k^2 = (√k)^4`
  have hku : (k : ℝ) ^ 2 = Real.sqrt (k : ℝ) ^ 4 := by
    have h := Real.sq_sqrt hkpos.le
    rw [← h, Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring
  rw [hku, show -c * Real.sqrt (k:ℝ) = -(c * Real.sqrt (k:ℝ)) by ring]
  exact h

/-- Eventually `k^2 · e^{−c√k} ≤ 1`. -/
lemma eventually_sq_mul_exp_neg_sqrt_le_one {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ 2 * Real.exp (-c * Real.sqrt (k : ℝ)) ≤ 1 := by
  set M : ℝ := (120 / c ^ 5) ^ 2 with hM
  filter_upwards [Filter.eventually_ge_atTop (max 1 (Nat.ceil M + 1))] with k hk
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkM : M ≤ (k : ℝ) := by
    have h2 : (Nat.ceil M : ℝ) ≤ (k : ℝ) := by
      have : Nat.ceil M + 1 ≤ k := le_trans (le_max_right _ _) hk
      exact_mod_cast (by omega : Nat.ceil M ≤ k)
    have hMle : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    linarith
  have hkpos : (0:ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsqrtpos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
  have hsq := sq_mul_exp_neg_sqrt_le_inv hc hk1
  have hc5 : (0:ℝ) < c ^ 5 := by positivity
  -- `120/(c^5 √k) ≤ 1` because `√k ≥ 120/c^5`
  have hMnonneg : (0:ℝ) ≤ 120 / c ^ 5 := by positivity
  have hsqrtge : 120 / c ^ 5 ≤ Real.sqrt (k : ℝ) := by
    have hsq2 : M ≤ (Real.sqrt (k:ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hkpos.le]; exact hkM
    have h1 := Real.sqrt_le_sqrt hsq2
    rw [Real.sqrt_sq hMnonneg, Real.sqrt_sq (Real.sqrt_nonneg _)] at h1
    exact h1
  have hle : 120 / (c ^ 5 * Real.sqrt (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc 120 = (120 / c ^ 5) * c ^ 5 := by field_simp
      _ ≤ Real.sqrt (k : ℝ) * c ^ 5 := by
          apply mul_le_mul_of_nonneg_right hsqrtge hc5.le
      _ = c ^ 5 * Real.sqrt (k : ℝ) := by ring
  linarith [hsq, hle]

/-- Summability of `Σ e^{−c√k}` via eventual comparison with `Σ 4/(k+1)^2`. -/
lemma summable_exp_neg_sqrt {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (-c * Real.sqrt (k : ℝ))) := by
  have hg : Summable (fun k : ℕ => 4 * (1 / ((k : ℝ) + 1) ^ 2)) := by
    have h0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have hshift : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).mpr h0
      simpa [Nat.cast_add, Nat.cast_one] using this
    exact hshift.mul_left 4
  refine Summable.of_norm_bounded_eventually hg ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_sq_mul_exp_neg_sqrt_le_one hc,
    Filter.eventually_ge_atTop 1] with k hk hk1
  have hkpos : (0:ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkp1 : (0:ℝ) < (k : ℝ) + 1 := by linarith
  have hexpnn : 0 ≤ Real.exp (-c * Real.sqrt (k : ℝ)) := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg hexpnn]
  -- `e^{−c√k} ≤ 1/k^2 ≤ 4/(k+1)^2`
  have h1 : Real.exp (-c * Real.sqrt (k : ℝ)) ≤ 1 / (k : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < (k:ℝ)^2)]
    nlinarith [hk]
  have h2 : (1:ℝ) / (k : ℝ) ^ 2 ≤ 4 * (1 / ((k : ℝ) + 1) ^ 2) := by
    have hk1' : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [show (4:ℝ) * (1 / ((k : ℝ) + 1) ^ 2) = 4 / ((k : ℝ) + 1) ^ 2 by ring]
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (k:ℝ)^2) (by positivity : (0:ℝ) < ((k:ℝ)+1)^2)]
    nlinarith [hk1', hkpos]
  linarith

/-- The summability weight `f n = e^{−c√log n}/n` is nonnegative. -/
lemma exp_neg_sqrt_log_div_nonneg {c : ℝ} (n : ℕ) :
    0 ≤ Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hnpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast h
    positivity

/-- The summability weight `f n = e^{−c√log n}/n` is eventually antitone. -/
lemma eventually_antitone_exp_neg_sqrt_log_div {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in Filter.atTop,
      Real.exp (-c * Real.sqrt (Real.log ((k + 1 : ℕ) : ℝ))) / ((k + 1 : ℕ) : ℝ)
        ≤ Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) / (k : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkpos : (0:ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1pos : (0:ℝ) < ((k:ℝ) + 1) := by linarith
  have hlogmono : Real.log (k : ℝ) ≤ Real.log ((k:ℝ) + 1) :=
    Real.log_le_log hkpos (by linarith)
  have hsqrt : Real.sqrt (Real.log (k : ℝ)) ≤ Real.sqrt (Real.log ((k:ℝ) + 1)) :=
    Real.sqrt_le_sqrt hlogmono
  have hexp : Real.exp (-c * Real.sqrt (Real.log ((k:ℝ) + 1)))
      ≤ Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) := by
    rw [Real.exp_le_exp]
    nlinarith [hsqrt, hc]
  have hcast : ((k + 1 : ℕ) : ℝ) = (k:ℝ) + 1 := by push_cast; ring
  rw [hcast, div_eq_mul_inv, div_eq_mul_inv]
  have hexpnn : 0 ≤ Real.exp (-c * Real.sqrt (Real.log ((k:ℝ) + 1))) := (Real.exp_pos _).le
  have hexpnn2 : 0 ≤ Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) := (Real.exp_pos _).le
  have hinv : ((k:ℝ) + 1)⁻¹ ≤ ((k:ℝ))⁻¹ := by
    rw [inv_le_inv₀ hk1pos hkpos]
    linarith
  calc Real.exp (-c * Real.sqrt (Real.log ((k:ℝ) + 1))) * ((k:ℝ) + 1)⁻¹
      ≤ Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) * ((k:ℝ) + 1)⁻¹ := by
        apply mul_le_mul_of_nonneg_right hexp (by positivity)
    _ ≤ Real.exp (-c * Real.sqrt (Real.log (k : ℝ))) * ((k:ℝ))⁻¹ := by
        exact mul_le_mul_of_nonneg_left hinv hexpnn2

/-- The condensed series of `e^{−c√log n}/n` is summable:
`2^k·f(2^k) = e^{−(c√log2)√k}`. -/
lemma summable_condensed_exp_neg_sqrt_log_div {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ =>
      (2 : ℝ) ^ k * (Real.exp (-c * Real.sqrt (Real.log (((2 ^ k : ℕ) : ℝ))))
        / (((2 ^ k : ℕ) : ℝ)))) := by
  have hc' : 0 < c * Real.sqrt (Real.log 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsqrt2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
    positivity
  have hbase := summable_exp_neg_sqrt hc'
  refine hbase.congr ?_
  intro k
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have h2pow_pos : (0:ℝ) < (2:ℝ) ^ k := by positivity
  have hcast2 : (((2 ^ k : ℕ)) : ℝ) = (2:ℝ) ^ k := by push_cast; ring
  have hlogpow : Real.log (((2 ^ k : ℕ) : ℝ)) = (k : ℝ) * Real.log 2 := by
    rw [hcast2, Real.log_pow]
  have hsqrt_mul : Real.sqrt ((k : ℝ) * Real.log 2)
      = Real.sqrt (k : ℝ) * Real.sqrt (Real.log 2) :=
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ (k:ℝ)) (Real.log 2)
  have harg : -c * Real.sqrt (Real.log (((2 ^ k : ℕ) : ℝ)))
      = -(c * Real.sqrt (Real.log 2)) * Real.sqrt (k:ℝ) := by
    rw [hlogpow, hsqrt_mul]
    ring
  rw [harg, hcast2]
  field_simp

/-- **Summability of `Σ e^{−c√log n}/n`** (Cauchy condensation). -/
theorem summable_exp_neg_sqrt_log_div {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) / (n : ℝ)) := by
  refine (summable_condensed_iff_of_eventually_nonneg ?_ ?_).mp
    (summable_condensed_exp_neg_sqrt_log_div hc)
  · filter_upwards with n
    exact exp_neg_sqrt_log_div_nonneg n
  · exact eventually_antitone_exp_neg_sqrt_log_div hc

/-- **Bounded partial sums**: `∃ K > 0, ∀ D, Σ_{n≤D} e^{−c√log n}/n ≤ K`. -/
theorem exists_partial_sum_bound_exp_neg_sqrt_log_div {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ D : ℕ,
      (∑ n ∈ Finset.range (D + 1),
        Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) / (n : ℝ)) ≤ K := by
  have hsum := summable_exp_neg_sqrt_log_div hc
  refine ⟨∑' n : ℕ, Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) / (n : ℝ), ?_, ?_⟩
  · have hle := hsum.sum_le_tsum ({1} : Finset ℕ)
      (fun i _ => exp_neg_sqrt_log_div_nonneg i)
    have h1 : (∑ i ∈ ({1} : Finset ℕ),
        Real.exp (-c * Real.sqrt (Real.log (i : ℝ))) / (i : ℝ)) = 1 := by
      simp
    rw [h1] at hle
    linarith
  · intro D
    exact hsum.sum_le_tsum (Finset.range (D + 1))
      (fun i _ => exp_neg_sqrt_log_div_nonneg i)

/-- Difference bound for the Abel weight `g n = log n / n`:
`|log n/n − log(n+1)/(n+1)| ≤ 2(1+log n)/n²` for `n ≥ 1`.
(Via `a − b = (a − c) + (c − b)` with `c = log(n+1)/n`; both pieces are monotone differences.) -/
lemma abs_log_div_sub_log_succ_div_le {n : ℕ} (hn : 1 ≤ n) :
    |Real.log (n : ℝ) / (n : ℝ) - Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)|
      ≤ 2 * (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2 := by
  have hnpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0:ℝ) < (n : ℝ) + 1 := by linarith
  have hlogn : (0:ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hn1le : (n:ℝ) + 1 ≤ 2 * (n:ℝ) := by
    have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  -- split through `c = log(n+1)/n`
  have hsplit : Real.log (n : ℝ) / (n : ℝ) - Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)
      = (Real.log (n : ℝ) / (n : ℝ) - Real.log ((n : ℝ) + 1) / (n : ℝ))
        + (Real.log ((n : ℝ) + 1) / (n : ℝ)
          - Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) := by
    field_simp
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  -- first piece: `(log(n+1) − log n)/n ≤ 1/n²`
  have hA : |Real.log (n : ℝ) / (n : ℝ) - Real.log ((n : ℝ) + 1) / (n : ℝ)|
      ≤ 1 / (n : ℝ) ^ 2 := by
    have heq : Real.log (n : ℝ) / (n : ℝ) - Real.log ((n : ℝ) + 1) / (n : ℝ)
        = -(Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) / (n : ℝ) := by
      field_simp
      ring
    rw [heq, abs_div, abs_neg, abs_of_pos hnpos]
    have hlogdiff : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)
        ≤ 1 / (n : ℝ) := by
      have hlt : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)
          = Real.log (((n:ℝ) + 1) / (n:ℝ)) := by
        rw [Real.log_div (ne_of_gt hn1) (ne_of_gt hnpos)]
      rw [hlt]
      have hpos : (0:ℝ) < ((n:ℝ) + 1) / (n:ℝ) := by positivity
      have := Real.log_le_sub_one_of_pos hpos
      have heq2 : ((n:ℝ) + 1) / (n:ℝ) - 1 = 1 / (n:ℝ) := by
        field_simp
        ring
      linarith
    have hlogdiff0 : 0 ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
      have := Real.log_le_log hnpos (by linarith : (n:ℝ) ≤ (n:ℝ)+1)
      linarith
    rw [abs_of_nonneg hlogdiff0]
    rw [div_le_div_iff₀ hnpos (by positivity : (0:ℝ) < (n:ℝ)^2)]
    have hmul : (Real.log ((n:ℝ) + 1) - Real.log (n:ℝ)) * (n:ℝ)^2
        ≤ (1 / (n:ℝ)) * (n:ℝ)^2 :=
      mul_le_mul_of_nonneg_right hlogdiff (by positivity)
    have hnn : (1 / (n:ℝ)) * (n:ℝ)^2 = (n:ℝ) := by field_simp
    linarith [hmul, hnn]
  -- second piece: `log(n+1)/(n(n+1)) ≤ log(n+1)/n²`
  have hB : |Real.log ((n : ℝ) + 1) / (n : ℝ) - Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)|
      ≤ Real.log ((n : ℝ) + 1) / (n : ℝ) ^ 2 := by
    have heq : Real.log ((n : ℝ) + 1) / (n : ℝ) - Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)
        = Real.log ((n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)) := by
      field_simp
      ring
    rw [heq]
    have hlog1 : (0:ℝ) ≤ Real.log ((n : ℝ) + 1) := by
      apply Real.log_nonneg; linarith
    rw [abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)*((n:ℝ)+1)) (by positivity : (0:ℝ) < (n:ℝ)^2)]
    nlinarith [hlog1, hnpos, hn1]
  refine (add_le_add hA hB).trans ?_
  -- final: `1/n² + log(n+1)/n² ≤ 2(1+log n)/n²`
  have hlog_succ : Real.log ((n : ℝ) + 1) ≤ Real.log (n : ℝ) + 1 := by
    have hle : Real.log ((n:ℝ)+1) ≤ Real.log (2 * (n:ℝ)) :=
      Real.log_le_log hn1 hn1le
    have h2 : Real.log (2 * (n:ℝ)) = Real.log 2 + Real.log (n:ℝ) :=
      Real.log_mul (by norm_num) (ne_of_gt hnpos)
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    linarith
  rw [show 1 / (n : ℝ) ^ 2 + Real.log ((n : ℝ) + 1) / (n : ℝ) ^ 2
      = (1 + Real.log ((n : ℝ) + 1)) / (n : ℝ) ^ 2 by ring]
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2) (by positivity : (0:ℝ) < (n:ℝ)^2)]
  nlinarith [hlog_succ, hlogn, hnpos]

/-- Real-variable bound: `(1+u^2)·e^{−cu} ≤ 2 + 6/c³` for `u ≥ 0`, `c > 0`. -/
lemma one_add_sq_mul_exp_neg_le {c : ℝ} (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u ^ 2) * Real.exp (-(c * u)) ≤ 2 + 6 / c ^ 3 := by
  by_cases hu1 : 1 ≤ u
  · have hcp : 0 < c := hc
    have hc3 : (0:ℝ) < c ^ 3 := by positivity
    have hkey := pow_three_mul_exp_neg_le hc hu
    have hsq_le : u ^ 2 * Real.exp (-(c * u)) ≤ 6 / c ^ 3 := by
      have hupos : 0 < u := by linarith
      have heq : u ^ 2 * Real.exp (-(c * u)) = (u ^ 3 * Real.exp (-(c * u))) / u := by
        field_simp
      rw [heq]
      calc (u ^ 3 * Real.exp (-(c * u))) / u ≤ (6 / c ^ 3) / u := by
            apply div_le_div_of_nonneg_right hkey hupos.le
        _ ≤ 6 / c ^ 3 := by
            rw [div_le_iff₀ hupos]
            calc 6 / c ^ 3 = (6 / c ^ 3) * 1 := by ring
              _ ≤ (6 / c ^ 3) * u := by
                  apply mul_le_mul_of_nonneg_left hu1 (by positivity : (0:ℝ) ≤ 6 / c ^ 3)
    have hexp_le : Real.exp (-(c * u)) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show -(c * u) ≤ 0 by nlinarith)
      simpa using h
    have hexpnn : 0 ≤ Real.exp (-(c * u)) := (Real.exp_pos _).le
    -- `(1+u^2)e^{-cu} = e^{-cu} + u^2 e^{-cu} ≤ 1 + 6/c³`
    calc (1 + u ^ 2) * Real.exp (-(c * u))
        = Real.exp (-(c * u)) + u ^ 2 * Real.exp (-(c * u)) := by ring
      _ ≤ 1 + 6 / c ^ 3 := by linarith
      _ ≤ 2 + 6 / c ^ 3 := by linarith
  · have hu1' : u < 1 := lt_of_not_ge hu1
    have hexp_le : Real.exp (-(c * u)) ≤ 1 := by
      have h : -(c * u) ≤ 0 := by nlinarith
      have := Real.exp_le_exp.mpr h
      simpa using this
    have hexpnn : 0 ≤ Real.exp (-(c * u)) := (Real.exp_pos _).le
    have hsq_le : u ^ 2 ≤ 1 := by nlinarith
    calc (1 + u ^ 2) * Real.exp (-(c * u))
        ≤ (1 + 1) * 1 := by
          apply mul_le_mul (by linarith) hexp_le hexpnn (by norm_num)
      _ = 2 := by ring
      _ ≤ 2 + 6 / c ^ 3 := by
          have : (0:ℝ) ≤ 6 / c ^ 3 := by positivity
          linarith

/-- Pointwise boundedness of the log-weight: `(1+log n)·e^{−(c/2)√log n} ≤ K`. -/
lemma exists_one_add_log_mul_exp_neg_half_sqrt_log_le {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      (1 + Real.log (n : ℝ)) * Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))) ≤ K := by
  have hc2 : 0 < c / 2 := by positivity
  refine ⟨2 + 6 / (c / 2) ^ 3, by positivity, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp only [Nat.cast_zero, Real.log_zero, Real.sqrt_zero, mul_zero, neg_zero, Real.exp_zero]
    have h0 : (0:ℝ) ≤ 6 / (c/2)^3 := by positivity
    linarith
  · have hnpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast h
    have hlogn : (0:ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast h)
    -- substitute `u = √log n` BEFORE rewriting `log n`
    set u : ℝ := Real.sqrt (Real.log (n : ℝ)) with hu
    have hlogn_eq : Real.log (n : ℝ) = u ^ 2 := by
      rw [hu]
      exact (Real.sq_sqrt hlogn).symm
    have hunonneg : 0 ≤ u := by rw [hu]; exact Real.sqrt_nonneg _
    rw [hlogn_eq]
    simpa [mul_assoc, neg_mul] using one_add_sq_mul_exp_neg_le hc2 hunonneg

/-- The Abel weight `g(n) = log n / n` (with `g 0 = 0`). -/
noncomputable def abelLogWeight (n : ℕ) : ℝ := if n = 0 then 0 else Real.log (n : ℝ) / (n : ℝ)

/-- The Abel weight `g(n) = 1 / n` (with `g 0 = 0`). -/
noncomputable def abelInvWeight (n : ℕ) : ℝ := if n = 0 then 0 else 1 / (n : ℝ)

lemma abelLogWeight_zero : abelLogWeight 0 = 0 := by simp [abelLogWeight]
lemma abelInvWeight_zero : abelInvWeight 0 = 0 := by simp [abelInvWeight]

lemma abelLogWeight_of_pos {n : ℕ} (hn : 0 < n) :
    abelLogWeight n = Real.log (n : ℝ) / (n : ℝ) := by
  unfold abelLogWeight
  rw [if_neg (by omega)]

lemma abelInvWeight_of_pos {n : ℕ} (hn : 0 < n) :
    abelInvWeight n = 1 / (n : ℝ) := by
  unfold abelInvWeight
  rw [if_neg (by omega)]

/-- `|M(n)| ≤ n+1` (trivial bound on the Mertens sum). -/
lemma abs_mertensM_le_succ (n : ℕ) : |mertensM (n : ℝ)| ≤ (n : ℝ) + 1 := by
  rw [mertensM_natCast]
  calc |∑ k ∈ Finset.range (n + 1), moebius k|
      ≤ ∑ k ∈ Finset.range (n + 1), |moebius k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        have h : |ArithmeticFunction.moebius k| ≤ (1 : ℤ) := ArithmeticFunction.abs_moebius_le_one
        have h' : |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ (1 : ℝ) := by
          exact_mod_cast h
        simpa [moebius] using h'
    _ = (n : ℝ) + 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        push_cast
        ring

/-- Difference bound for the log Abel weight, valid for all `n` (the `n = 0` case is degenerate). -/
lemma abs_abelLogWeight_diff_le (n : ℕ) :
    |abelLogWeight n - abelLogWeight (n + 1)|
      ≤ 2 * (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [abelLogWeight_zero]
    have h1 : abelLogWeight 1 = 0 := by
      have := abelLogWeight_of_pos (n := 1) (by omega)
      rw [this]
      simp
    rw [h1]
    simp
  · have hn : 1 ≤ n := h
    rw [abelLogWeight_of_pos (n := n) (by omega),
      abelLogWeight_of_pos (n := n + 1) (by omega)]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact abs_log_div_sub_log_succ_div_le hn

/-- Difference bound for the inverse Abel weight (for `n ≥ 1`). -/
lemma abs_abelInvWeight_diff_le {n : ℕ} (hn : 1 ≤ n) :
    |abelInvWeight n - abelInvWeight (n + 1)| ≤ 1 / (n : ℝ) ^ 2 := by
  have hnpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0:ℝ) < (n : ℝ) + 1 := by linarith
  rw [abelInvWeight_of_pos (n := n) (by omega),
    abelInvWeight_of_pos (n := n + 1) (by omega)]
  have hcast : ((n + 1 : ℕ) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have heq : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
    field_simp
    ring
  rw [heq, abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ) * ((n:ℝ)+1))
    (by positivity : (0:ℝ) < (n:ℝ)^2)]
  nlinarith [hnpos, hn1]

/-- Bound for the first Abel term: `|M(U)·g(U)|` for the log weight. -/
lemma abs_mertensM_mul_abelLogWeight_le {c C x₀ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hM : ∀ n : ℕ, x₀ ≤ (n : ℝ) →
      |mertensM (n : ℝ)| ≤ C * ((n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))))
    (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (hthresh : ∀ n : ℕ, N₀ ≤ n → x₀ ≤ (n : ℝ)) :
    ∀ U : ℕ, |mertensM (U : ℝ) * abelLogWeight U|
      ≤ C * max 1 (6 / c ^ 3) + ((N₀ : ℝ) + 1) * (1 + Real.log ((N₀ : ℝ) + 1)) := by
  intro U
  have hmax : (0:ℝ) < max 1 (6 / c ^ 3) := by positivity
  have hlogpos : ∀ m : ℕ, 1 ≤ m → (0:ℝ) ≤ Real.log (m : ℝ) := fun m hm =>
    Real.log_nonneg (by exact_mod_cast hm)
  rcases Nat.lt_or_ge U N₀ with hU | hU
  · -- crude bound on the finite range
    have hgl : |abelLogWeight U| ≤ 1 + Real.log (U : ℝ) := by
      rcases Nat.eq_zero_or_pos U with h0 | h0
      · subst h0
        rw [abelLogWeight_zero]
        simp
      · rw [abelLogWeight_of_pos h0]
        have hUp : (0:ℝ) < (U:ℝ) := by exact_mod_cast h0
        have hlog : (0:ℝ) ≤ Real.log (U:ℝ) := Real.log_nonneg (by exact_mod_cast h0)
        rw [abs_of_nonneg (div_nonneg hlog (le_of_lt hUp))]
        have hle : Real.log (U:ℝ) / (U:ℝ) ≤ Real.log (U:ℝ) := by
          exact div_le_self hlog (by exact_mod_cast h0 : (1:ℝ) ≤ (U:ℝ))
        linarith
    have hMle : |mertensM (U:ℝ)| ≤ (U:ℝ) + 1 := abs_mertensM_le_succ U
    have hlogle : Real.log (U : ℝ) ≤ Real.log ((N₀ : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos U with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, Real.log_zero]
        have : (0:ℝ) ≤ Real.log ((N₀:ℝ) + 1) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₀ + 1))
        linarith
      · apply Real.log_le_log (by exact_mod_cast h0)
        have : (U:ℝ) ≤ (N₀:ℝ) := by exact_mod_cast (by omega : U ≤ N₀)
        linarith
    have hUle : (U:ℝ) + 1 ≤ (N₀ : ℝ) + 1 := by
      have : (U:ℝ) ≤ (N₀:ℝ) := by exact_mod_cast (by omega : U ≤ N₀)
      linarith
    calc |mertensM (U : ℝ) * abelLogWeight U|
        = |mertensM (U:ℝ)| * |abelLogWeight U| := abs_mul _ _
      _ ≤ ((U:ℝ) + 1) * (1 + Real.log (U:ℝ)) :=
          mul_le_mul hMle hgl (abs_nonneg _) (by positivity)
      _ ≤ ((N₀ : ℝ) + 1) * (1 + Real.log ((N₀ : ℝ) + 1)) := by
          apply mul_le_mul hUle (by linarith) (by positivity) (by positivity)
      _ ≤ C * max 1 (6 / c ^ 3) + ((N₀ : ℝ) + 1) * (1 + Real.log ((N₀ : ℝ) + 1)) := by
          have h1 : (0:ℝ) ≤ C * max 1 (6 / c ^ 3) := by positivity
          linarith
  · -- threshold range
    have hUpos : (0:ℝ) < (U:ℝ) := by
      have h1 : 1 ≤ U := le_trans hN₀ hU
      exact_mod_cast (by omega : 0 < U)
    have hlogU : (0:ℝ) ≤ Real.log (U:ℝ) := Real.log_nonneg (by
      have : (1:ℝ) ≤ (U:ℝ) := by exact_mod_cast (le_trans hN₀ hU)
      linarith)
    have hMle := hM U (hthresh U hU)
    rw [abelLogWeight_of_pos (by omega : 0 < U)]
    have hgl_nonneg : (0:ℝ) ≤ Real.log (U:ℝ) / (U:ℝ) :=
      div_nonneg hlogU (le_of_lt hUpos)
    have hlogU_abs : |Real.log (U:ℝ) / (U:ℝ)| = Real.log (U:ℝ) / (U:ℝ) :=
      abs_of_nonneg hgl_nonneg
    rw [abs_mul, hlogU_abs]
    -- `|M U| * (log U/U) ≤ C·logU·e^{−c√logU}`
    have hprod : |mertensM (U:ℝ)| * (Real.log (U:ℝ) / (U:ℝ))
        ≤ C * (Real.log (U:ℝ) * Real.exp (-c * Real.sqrt (Real.log (U:ℝ)))) := by
      have hexpnn : 0 ≤ Real.exp (-c * Real.sqrt (Real.log (U:ℝ))) := (Real.exp_pos _).le
      calc |mertensM (U:ℝ)| * (Real.log (U:ℝ) / (U:ℝ))
          ≤ C * ((U:ℝ) * Real.exp (-c * Real.sqrt (Real.log (U:ℝ))))
              * (Real.log (U:ℝ) / (U:ℝ)) := by
            apply mul_le_mul_of_nonneg_right hMle hgl_nonneg
        _ = C * (Real.log (U:ℝ) * Real.exp (-c * Real.sqrt (Real.log (U:ℝ)))) := by
            field_simp
    refine hprod.trans ?_
    -- `logU·e^{−c√logU} ≤ max 1 (6/c³)`
    set u : ℝ := Real.sqrt (Real.log (U:ℝ)) with hu
    have hu0 : 0 ≤ u := by rw [hu]; exact Real.sqrt_nonneg _
    have hlogs : Real.log (U:ℝ) = u ^ 2 := by rw [hu]; exact (Real.sq_sqrt hlogU).symm
    have hb : u ^ 2 * Real.exp (-(c * u)) ≤ max 1 (6 / c ^ 3) := by
      by_cases hu1 : 1 ≤ u
      · have hkey := pow_three_mul_exp_neg_le hc hu0
        have hupos : 0 < u := by linarith
        have heq : u ^ 2 * Real.exp (-(c * u)) = (u ^ 3 * Real.exp (-(c * u))) / u := by
          field_simp
        rw [heq]
        calc (u ^ 3 * Real.exp (-(c * u))) / u ≤ (6 / c ^ 3) / u := by
              apply div_le_div_of_nonneg_right hkey hupos.le
          _ ≤ 6 / c ^ 3 := by
              rw [div_le_iff₀ hupos]
              calc 6 / c ^ 3 = (6 / c ^ 3) * 1 := by ring
                _ ≤ (6 / c ^ 3) * u := by
                    apply mul_le_mul_of_nonneg_left hu1 (by positivity : (0:ℝ) ≤ 6 / c ^ 3)
          _ ≤ max 1 (6 / c ^ 3) := le_max_right _ _
      · have hu1' : u < 1 := lt_of_not_ge hu1
        have hexp1 : Real.exp (-(c * u)) ≤ 1 := by
          have h : -(c * u) ≤ 0 := by nlinarith
          have := Real.exp_le_exp.mpr h
          simpa using this
        have hsq : u ^ 2 ≤ 1 := by nlinarith
        have hexpnn : 0 ≤ Real.exp (-(c * u)) := (Real.exp_pos _).le
        have h11 : (1:ℝ) * 1 ≤ max 1 (6 / c ^ 3) := by
          calc (1:ℝ) * 1 = 1 := by ring
            _ ≤ max 1 (6 / c ^ 3) := le_max_left _ _
        calc u ^ 2 * Real.exp (-(c * u)) ≤ 1 * 1 := by
              apply mul_le_mul hsq hexp1 hexpnn (by norm_num)
          _ ≤ max 1 (6 / c ^ 3) := h11
    have hb' : Real.log (U:ℝ) * Real.exp (-c * Real.sqrt (Real.log (U:ℝ)))
        ≤ max 1 (6 / c ^ 3) := by
      have harg : -c * Real.sqrt (Real.log (U:ℝ)) = -(c * u) := by
        rw [hu]
        ring
      rw [harg, hlogs]
      exact hb
    calc C * (Real.log (U:ℝ) * Real.exp (-c * Real.sqrt (Real.log (U:ℝ))))
        ≤ C * max 1 (6 / c ^ 3) := by
          apply mul_le_mul_of_nonneg_left hb' hC.le
      _ ≤ C * max 1 (6 / c ^ 3) + ((N₀ : ℝ) + 1) * (1 + Real.log ((N₀ : ℝ) + 1)) := by
          have hlogN : (0:ℝ) ≤ Real.log ((N₀ : ℝ) + 1) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₀ + 1))
          have h1 : (0:ℝ) ≤ ((N₀ : ℝ) + 1) * (1 + Real.log ((N₀ : ℝ) + 1)) := by positivity
          linarith

/-- Finite-prefix bound: for `D ≤ N₀`,
`Σ_{n≤D} |M(n)|·|g(n)−g(n+1)| ≤ N₀·(2(N₀+1)(1+log(N₀+1)))` for the log Abel weight. -/
lemma sum_abs_mertensM_mul_abelLogWeight_diff_le_finite (N₀ D : ℕ) (hD : D ≤ N₀) :
    (∑ n ∈ Finset.range D,
        |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|)
      ≤ (N₀ : ℝ) * (2 * ((N₀ : ℝ) + 1) * (1 + Real.log ((N₀ : ℝ) + 1))) := by
  have hlogN0 : (0:ℝ) ≤ Real.log ((N₀ : ℝ) + 1) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₀ + 1))
  rcases Nat.eq_zero_or_pos N₀ with h0 | hN₀
  · have hD0 : D = 0 := by omega
    subst hD0
    simp
    have : (0:ℝ) ≤ (N₀ : ℝ) * (2 * ((N₀ : ℝ) + 1) * (1 + Real.log ((N₀ : ℝ) + 1))) := by
      positivity
    exact this
  have hle1 : (∑ n ∈ Finset.range D,
        |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|)
      ≤ ∑ n ∈ Finset.range N₀,
        |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))| := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn
      rw [Finset.mem_range] at hn ⊢
      omega
    · intro n hn1 hn2
      exact abs_nonneg _
  refine hle1.trans ?_
  have hterm : ∀ n ∈ Finset.range N₀,
      |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|
        ≤ 2 * ((N₀ : ℝ) + 1) * (1 + Real.log ((N₀ : ℝ) + 1)) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hMn : |mertensM (n : ℝ)| ≤ (n : ℝ) + 1 := abs_mertensM_le_succ n
    have hΔ : |abelLogWeight n - abelLogWeight (n + 1)|
        ≤ 2 * (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2 := abs_abelLogWeight_diff_le n
    have hnl : (n : ℝ) + 1 ≤ (N₀ : ℝ) + 1 := by
      have : (n:ℝ) ≤ (N₀:ℝ) := by exact_mod_cast (by omega : n ≤ N₀)
      linarith
    have hlogl : Real.log (n : ℝ) ≤ Real.log ((N₀ : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp only [Nat.cast_zero, Real.log_zero]
        exact hlogN0
      · apply Real.log_le_log (by exact_mod_cast h0)
        have : (n:ℝ) ≤ (N₀:ℝ) := by exact_mod_cast (by omega : n ≤ N₀)
        linarith
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      rw [Nat.cast_zero, abelLogWeight_zero]
      have h1 : abelLogWeight 1 = 0 := by
        rw [abelLogWeight_of_pos (n := 1) (by omega)]; simp
      rw [h1]
      have h2 : mertensM (0:ℝ) = 0 := by
        have := mertensM_natCast 0
        simpa [moebius] using this
      rw [h2]
      simp only [zero_mul, sub_zero, abs_zero]
      exact (by positivity : (0:ℝ) ≤ 2 * ((N₀ : ℝ) + 1) * (1 + Real.log ((N₀ : ℝ) + 1)))
    · have hnp : (0:ℝ) < (n : ℝ) := by exact_mod_cast h0
      have hterm1 : |mertensM (n : ℝ)| * |abelLogWeight n - abelLogWeight (n + 1)|
          ≤ ((n : ℝ) + 1) * (2 * (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2) :=
        mul_le_mul hMn hΔ (abs_nonneg _) (by positivity)
      rw [abs_mul]
      refine hterm1.trans ?_
      have hn1 : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast h0
      have hsq1 : (1:ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [show ((n:ℝ) + 1) * (2 * (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2)
          = ((n:ℝ) + 1) * (2 * (1 + Real.log (n : ℝ))) / (n : ℝ) ^ 2 by ring]
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (n : ℝ)^2)]
      have hprod : ((n:ℝ) + 1) * (2 * (1 + Real.log (n:ℝ)))
          ≤ ((N₀:ℝ) + 1) * (2 * (1 + Real.log ((N₀:ℝ) + 1))) := by
        apply mul_le_mul hnl (by linarith) (by positivity) (by positivity)
      have hpos : (0:ℝ) ≤ ((N₀:ℝ) + 1) * (2 * (1 + Real.log ((N₀:ℝ) + 1))) := by positivity
      nlinarith [hprod, hsq1, hpos]
  calc (∑ n ∈ Finset.range N₀,
        |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|)
      ≤ ∑ n ∈ Finset.range N₀,
          2 * ((N₀ : ℝ) + 1) * (1 + Real.log ((N₀ : ℝ) + 1)) :=
        Finset.sum_le_sum hterm
    _ = (N₀ : ℝ) * (2 * ((N₀ : ℝ) + 1) * (1 + Real.log ((N₀ : ℝ) + 1))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Tail bound for the Abel difference sum of the log weight: for `n ≥ N₀`,
`|M(n)||g(n)−g(n+1)| ≤ 2C·K₂·e^{−(c/2)√log n}/n`, hence the tail sum is `≤ 2C K₂ K₃`. -/
lemma sum_abs_mertensM_mul_abelLogWeight_diff_le_tail {c C x₀ K₂ K₃ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hK₂pos : 0 < K₂) (hK₃pos : 0 < K₃)
    (hM : ∀ n : ℕ, x₀ ≤ (n : ℝ) →
      |mertensM (n : ℝ)| ≤ C * ((n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))))
    (hK₂ : ∀ n : ℕ,
      (1 + Real.log (n : ℝ)) * Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))) ≤ K₂)
    (hK₃ : ∀ D : ℕ,
      (∑ n ∈ Finset.range (D + 1),
        Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))) / (n : ℝ)) ≤ K₃)
    (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (hthresh : ∀ n : ℕ, N₀ ≤ n → x₀ ≤ (n : ℝ)) :
    ∀ U : ℕ,
      (∑ n ∈ (Finset.range U).filter (fun n : ℕ => N₀ ≤ n),
        |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|)
        ≤ 2 * C * K₂ * K₃ := by
  intro U
  -- termwise bound on the filtered set
  have hterm : ∀ n ∈ (Finset.range U).filter (fun n : ℕ => N₀ ≤ n),
      |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|
        ≤ 2 * C * K₂ * (Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))) / (n : ℝ)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnU, hnN⟩ := hn
    have hnp : (0:ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    have hth : x₀ ≤ (n:ℝ) := hthresh n hnN
    have hMn := hM n hth
    have hΔ : |abelLogWeight n - abelLogWeight (n + 1)|
        ≤ 2 * (1 + Real.log (n : ℝ)) / (n : ℝ) ^ 2 := abs_abelLogWeight_diff_le n
    rw [abs_mul]
    have hterm1 := mul_le_mul hMn hΔ (abs_nonneg _) (by positivity)
    refine hterm1.trans ?_
    rw [show C * ((n:ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))))
          * (2 * (1 + Real.log (n:ℝ)) / (n:ℝ)^2)
        = 2 * C * (1 + Real.log (n:ℝ))
            * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) / (n:ℝ) by
      field_simp]
    have hpair : (1 + Real.log (n:ℝ)) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))
        = ((1 + Real.log (n:ℝ)) * Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))))
          * Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))) := by
      rw [show -c * Real.sqrt (Real.log (n:ℝ))
          = -(c/2) * Real.sqrt (Real.log (n:ℝ)) + -(c/2) * Real.sqrt (Real.log (n:ℝ)) by ring,
        Real.exp_add]
      ring
    have hexpnn : 0 ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))) := (Real.exp_pos _).le
    have hbracket := hK₂ n
    have hassoc : 2 * C * (1 + Real.log (n:ℝ)) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) / (n:ℝ)
        = 2 * C * ((1 + Real.log (n:ℝ)) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) / (n:ℝ) := by
      ring
    rw [hassoc, hpair]
    calc 2 * C * (((1 + Real.log (n:ℝ)) * Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))))
            * Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ)))) / (n:ℝ)
        ≤ 2 * C * (K₂ * Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ)))) / (n:ℝ) := by
          apply div_le_div_of_nonneg_right _ hnp.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hbracket hexpnn
      _ = 2 * C * K₂ * (Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))) / (n : ℝ)) := by
          field_simp
  have hle : (∑ n ∈ (Finset.range U).filter (fun n : ℕ => N₀ ≤ n),
        |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|)
      ≤ ∑ n ∈ Finset.range (U + 1),
        2 * C * K₂ * (Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))) / (n : ℝ)) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (s := (Finset.range U).filter (fun n : ℕ => N₀ ≤ n)) (t := Finset.range (U + 1))
      (f := fun n : ℕ => 2 * C * K₂ * (Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))) / (n : ℝ))) ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      exact Finset.mem_range.mpr (by omega)
    · intro n hn1 hn2
      positivity
  refine hle.trans ?_
  have hcomm : (∑ n ∈ Finset.range (U + 1),
      2 * C * K₂ * (Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))) / (n : ℝ)))
      = 2 * C * K₂ * (∑ n ∈ Finset.range (U + 1),
          Real.exp (-(c / 2) * Real.sqrt (Real.log (n : ℝ))) / (n : ℝ)) := by
    rw [Finset.mul_sum]
  rw [hcomm]
  exact mul_le_mul_of_nonneg_left (hK₃ U) (by positivity)

/-- **Bounded Möbius log-weight `C(U) = Σ_{d≤U} μ(d) log d / d = O(1)`**: the Abel sum
`Σ_{n≤U} μ(n)·log n/n` is uniformly bounded. -/
theorem exists_bound_moebius_log_div :
    ∃ K : ℝ, 0 < K ∧ ∀ U : ℕ,
      |∑ n ∈ Finset.range (U + 1), moebius n * abelLogWeight n| ≤ K := by
  obtain ⟨c, C, x₀, hc, hC, hM⟩ := eventually_mertensM_abs_le
  obtain ⟨K₂, hK₂pos, hK₂⟩ := exists_one_add_log_mul_exp_neg_half_sqrt_log_le hc
  have hc2 : (0:ℝ) < c / 2 := by positivity
  obtain ⟨K₃, hK₃pos, hK₃⟩ := exists_partial_sum_bound_exp_neg_sqrt_log_div hc2
  -- threshold beyond the Mertens range
  set M₀ : ℝ := max x₀ 1 with hM₀def
  set N₀ : ℕ := Nat.ceil M₀ + 1 with hN₀def
  have hN₀1 : 1 ≤ N₀ := by omega
  have hM₀_le_N₀ : M₀ ≤ (N₀:ℝ) := by
    have h1 : M₀ ≤ (Nat.ceil M₀ : ℝ) := Nat.le_ceil M₀
    have h2 : ((Nat.ceil M₀ : ℕ) : ℝ) ≤ (N₀ : ℝ) := by
      have hle : Nat.ceil M₀ ≤ N₀ := by omega
      exact_mod_cast hle
    linarith
  have hthresh : ∀ n : ℕ, N₀ ≤ n → x₀ ≤ (n:ℝ) := by
    intro n hn
    have hx₀ : x₀ ≤ M₀ := le_max_left _ _
    have hcast : (N₀:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hlogN0 : (0:ℝ) ≤ Real.log ((N₀:ℝ)+1) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₀+1))
  refine ⟨C * max 1 (6/c^3) + ((N₀:ℝ)+1)*(1+Real.log ((N₀:ℝ)+1))
      + (N₀:ℝ)*(2*((N₀:ℝ)+1)*(1+Real.log ((N₀:ℝ)+1))) + 2*C*K₂*K₃ + 1, ?_, fun U => ?_⟩
  · -- positivity of the constant
    have hmax : (0:ℝ) < max 1 (6/c^3) := by positivity
    have h1 : (0:ℝ) < C * max 1 (6/c^3) := mul_pos hC hmax
    have h2 : (0:ℝ) ≤ ((N₀:ℝ)+1)*(1+Real.log ((N₀:ℝ)+1)) := by
      apply mul_nonneg (by positivity)
      linarith
    have h3 : (0:ℝ) ≤ (N₀:ℝ)*(2*((N₀:ℝ)+1)*(1+Real.log ((N₀:ℝ)+1))) := by
      apply mul_nonneg (by positivity)
      apply mul_nonneg (by positivity)
      linarith
    have h4 : (0:ℝ) ≤ 2*C*K₂*K₃ := by positivity
    linarith
  · rw [moebius_sum_abel U abelLogWeight]
    have hfirst := abs_mertensM_mul_abelLogWeight_le hc hC hM N₀ hN₀1 hthresh U
    have hsecond : |∑ n ∈ Finset.range U,
          mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|
        ≤ (N₀:ℝ)*(2*((N₀:ℝ)+1)*(1+Real.log ((N₀:ℝ)+1))) + 2*C*K₂*K₃ := by
      refine (Finset.abs_sum_le_sum_abs
        (fun n : ℕ => mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1)))
        (Finset.range U)).trans ?_
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range U)
        (fun n : ℕ => n < N₀)
        (fun n : ℕ => |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|)
      rw [← hsplit]
      refine add_le_add ?_ ?_
      · -- finite prefix
        have hle : (∑ n ∈ (Finset.range U).filter (fun n : ℕ => n < N₀),
              |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|)
            ≤ ∑ n ∈ Finset.range N₀,
              |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (s := (Finset.range U).filter (fun n : ℕ => n < N₀))
            (t := Finset.range N₀)
            (f := fun n : ℕ => |mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|) ?_ ?_
          · intro n hn
            rw [Finset.mem_filter, Finset.mem_range] at hn
            exact Finset.mem_range.mpr (by omega)
          · intro n hn1 hn2
            exact abs_nonneg _
        exact hle.trans (sum_abs_mertensM_mul_abelLogWeight_diff_le_finite N₀ N₀ (le_refl N₀))
      · -- tail
        have hfilter : (Finset.range U).filter (fun n : ℕ => ¬ n < N₀)
            = (Finset.range U).filter (fun n : ℕ => N₀ ≤ n) := by
          apply Finset.filter_congr
          intro n hn
          omega
        rw [hfilter]
        exact sum_abs_mertensM_mul_abelLogWeight_diff_le_tail hc hC hK₂pos hK₃pos hM hK₂ hK₃
          N₀ hN₀1 hthresh U
    calc |mertensM (U:ℝ) * abelLogWeight U
          + ∑ n ∈ Finset.range U, mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))|
        ≤ |mertensM (U:ℝ) * abelLogWeight U|
          + |∑ n ∈ Finset.range U, mertensM (n : ℝ) * (abelLogWeight n - abelLogWeight (n + 1))| :=
          abs_add_le _ _
      _ ≤ (C * max 1 (6/c^3) + ((N₀:ℝ)+1)*(1+Real.log ((N₀:ℝ)+1)))
          + ((N₀:ℝ)*(2*((N₀:ℝ)+1)*(1+Real.log ((N₀:ℝ)+1))) + 2*C*K₂*K₃) :=
          add_le_add hfirst hsecond
      _ ≤ C * max 1 (6/c^3) + ((N₀:ℝ)+1)*(1+Real.log ((N₀:ℝ)+1))
          + (N₀:ℝ)*(2*((N₀:ℝ)+1)*(1+Real.log ((N₀:ℝ)+1))) + 2*C*K₂*K₃ + 1 := by
          linarith

/-- **Bounded Möbius harmonic weight `M₁(U) = Σ_{d≤U} μ(d)/d = O(1)`** (the discrete Abel sum
`Σ_{n≤U} μ(n)/n` is uniformly bounded). -/
theorem exists_bound_moebius_inv_div :
    ∃ K : ℝ, 0 < K ∧ ∀ U : ℕ,
      |∑ n ∈ Finset.range (U + 1), moebius n * abelInvWeight n| ≤ K := by
  obtain ⟨c, C, x₀, hc, hC, hM⟩ := eventually_mertensM_abs_le
  have hc2 : (0:ℝ) < c / 2 := by positivity
  obtain ⟨K₃, hK₃pos, hK₃⟩ := exists_partial_sum_bound_exp_neg_sqrt_log_div hc2
  set M₀ : ℝ := max x₀ 1 with hM₀def
  set N₀ : ℕ := Nat.ceil M₀ + 1 with hN₀def
  have hN₀1 : 1 ≤ N₀ := by omega
  have hM₀_le_N₀ : M₀ ≤ (N₀:ℝ) := by
    have h1 : M₀ ≤ (Nat.ceil M₀ : ℝ) := Nat.le_ceil M₀
    have h2 : ((Nat.ceil M₀ : ℕ) : ℝ) ≤ (N₀ : ℝ) := by
      have hle : Nat.ceil M₀ ≤ N₀ := by omega
      exact_mod_cast hle
    linarith
  have hthresh : ∀ n : ℕ, N₀ ≤ n → x₀ ≤ (n:ℝ) := by
    intro n hn
    have hx₀ : x₀ ≤ M₀ := le_max_left _ _
    have hcast : (N₀:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  refine ⟨C + 2 * ((N₀:ℝ) + 1) + 2 * N₀ + C * K₃ + 1, ?_, fun U => ?_⟩
  · have h1 : (0:ℝ) ≤ 2 * ((N₀:ℝ) + 1) := by positivity
    have h2 : (0:ℝ) ≤ 2 * N₀ := by positivity
    have h3 : (0:ℝ) ≤ C * K₃ := by positivity
    linarith
  rw [moebius_sum_abel U abelInvWeight]
  refine (abs_add_le _ _).trans ?_
  -- first term `|M(U)/U|`
  have hfirst : |mertensM (U:ℝ) * abelInvWeight U| ≤ C + ((N₀:ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos U with h0 | h0
    · subst h0
      rw [abelInvWeight_zero, mul_zero, abs_zero]
      have : (0:ℝ) ≤ C + ((N₀:ℝ) + 1) := by positivity
      exact this
    · have hUp : (0:ℝ) < (U:ℝ) := by exact_mod_cast h0
      rw [abelInvWeight_of_pos h0]
      rcases Nat.lt_or_ge U N₀ with hlt | hge
      · -- finite crude bound
        have hMn : |mertensM (U:ℝ)| ≤ (U:ℝ) + 1 := abs_mertensM_le_succ U
        have hinv : (0:ℝ) < 1 / (U:ℝ) := by positivity
        rw [abs_mul, abs_of_pos hinv]
        have hUle : (U:ℝ) + 1 ≤ (N₀:ℝ) + 1 := by
          have : (U:ℝ) ≤ (N₀:ℝ) := by exact_mod_cast (by omega : U ≤ N₀)
          linarith
        have hinv1 : 1 / (U:ℝ) ≤ 1 := by
          rw [div_le_one hUp]
          exact_mod_cast h0
        have hle : ((U:ℝ) + 1) * (1 / (U:ℝ)) ≤ ((N₀:ℝ) + 1) := by
          have hmul := mul_le_mul hUle hinv1 (by positivity) (by positivity)
          rwa [mul_one] at hmul
        calc |mertensM (U:ℝ)| * (1 / (U:ℝ))
            ≤ ((U:ℝ) + 1) * (1 / (U:ℝ)) := by
              apply mul_le_mul_of_nonneg_right hMn hinv.le
          _ ≤ ((N₀:ℝ) + 1) := hle
          _ ≤ C + ((N₀:ℝ) + 1) := by linarith [hC.le]
      · -- threshold: `|M(U)|/U ≤ C`
        have hMn := hM U (hthresh U hge)
        have hinv : (0:ℝ) < 1 / (U:ℝ) := by positivity
        rw [abs_mul, abs_of_pos hinv]
        calc |mertensM (U:ℝ)| * (1 / (U:ℝ))
            ≤ C * ((U:ℝ) * Real.exp (-c * Real.sqrt (Real.log (U:ℝ)))) * (1 / (U:ℝ)) := by
              apply mul_le_mul_of_nonneg_right hMn hinv.le
          _ = C * Real.exp (-c * Real.sqrt (Real.log (U:ℝ))) := by
              field_simp
          _ ≤ C * 1 := by
              apply mul_le_mul_of_nonneg_left _ hC.le
              have hexp : Real.exp (-c * Real.sqrt (Real.log (U:ℝ))) ≤ 1 := by
                rw [Real.exp_le_one_iff]
                have hs : 0 ≤ Real.sqrt (Real.log (U:ℝ)) := Real.sqrt_nonneg _
                nlinarith [hc]
              exact hexp
          _ = C := by ring
          _ ≤ C + ((N₀:ℝ) + 1) := by
              have : (0:ℝ) ≤ (N₀:ℝ) + 1 := by positivity
              linarith
  -- second term: the difference sum
  have hsecond : |∑ n ∈ Finset.range U,
        mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))|
      ≤ ((N₀:ℝ) + 1) + 2 * N₀ + C * K₃ := by
    refine (Finset.abs_sum_le_sum_abs
      (fun n : ℕ => mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1)))
      (Finset.range U)).trans ?_
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range U)
      (fun n : ℕ => n < N₀)
      (fun n : ℕ => |mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))|)
    rw [← hsplit]
    have hfin : (∑ n ∈ (Finset.range U).filter (fun n : ℕ => n < N₀),
          |mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))|)
        ≤ ((N₀:ℝ) + 1) + 2 * N₀ := by
      -- crude bound: each term `≤ 2`, and the `n = 0` term vanishes
      have hle : (∑ n ∈ (Finset.range U).filter (fun n : ℕ => n < N₀),
            |mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))|)
          ≤ ∑ n ∈ Finset.range N₀, |mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (s := (Finset.range U).filter (fun n : ℕ => n < N₀))
          (t := Finset.range N₀)
          (f := fun n : ℕ => |mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))|) ?_ ?_
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_range] at hn
          exact Finset.mem_range.mpr (by omega)
        · intro n hn1 hn2
          exact abs_nonneg _
      refine hle.trans ?_
      have hterm : ∀ n ∈ Finset.range N₀,
          |mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))| ≤ 2 := by
        intro n hn
        rw [Finset.mem_range] at hn
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · -- `n = 0`: `M(0) = 0`, so the term vanishes
          subst h0
          have hM0 : mertensM (0:ℝ) = 0 := by
            have := mertensM_natCast 0
            simpa [moebius] using this
          rw [Nat.cast_zero, hM0, zero_mul, abs_zero]
          norm_num
        · have hnp : (0:ℝ) < (n:ℝ) := by exact_mod_cast h0
          have hMn : |mertensM (n:ℝ)| ≤ (n:ℝ) + 1 := abs_mertensM_le_succ n
          have hΔ : |abelInvWeight n - abelInvWeight (n + 1)| ≤ 1 / (n:ℝ)^2 :=
            abs_abelInvWeight_diff_le (by omega : 1 ≤ n)
          have hinv : (0:ℝ) < 1 / (n:ℝ)^2 := by positivity
          rw [abs_mul]
          have h1 : |mertensM (n:ℝ)| * |abelInvWeight n - abelInvWeight (n + 1)|
              ≤ ((n:ℝ) + 1) * (1 / (n:ℝ)^2) := by
            apply mul_le_mul hMn hΔ (abs_nonneg _) (by positivity)
          refine h1.trans ?_
          -- `(n+1)/n² ≤ 2`
          rw [show ((n:ℝ) + 1) * (1 / (n:ℝ) ^ 2) = ((n:ℝ) + 1) / (n:ℝ)^2 by ring]
          rw [div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2)]
          have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h0
          nlinarith [hn1, hnp, sq_nonneg ((n:ℝ) - 1)]
      calc (∑ n ∈ Finset.range N₀,
            |mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))|)
          ≤ ∑ n ∈ Finset.range N₀, (2:ℝ) := Finset.sum_le_sum hterm
        _ = 2 * N₀ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
        _ ≤ ((N₀:ℝ) + 1) + 2 * N₀ := by
            have : (0:ℝ) ≤ (N₀:ℝ) + 1 := by positivity
            linarith
    have htail : (∑ n ∈ (Finset.range U).filter (fun n : ℕ => ¬ n < N₀),
          |mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))|)
        ≤ C * K₃ := by
      have hfilter : (Finset.range U).filter (fun n : ℕ => ¬ n < N₀)
          = (Finset.range U).filter (fun n : ℕ => N₀ ≤ n) := by
        apply Finset.filter_congr
        intro n hn
        omega
      rw [hfilter]
      have hterm_t : ∀ n ∈ (Finset.range U).filter (fun n : ℕ => N₀ ≤ n),
          |mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))|
            ≤ C * (Real.exp (-(c/2) * Real.sqrt (Real.log (n:ℝ))) / (n:ℝ)) := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_range] at hn
        obtain ⟨hnU, hnN⟩ := hn
        have hnp : (0:ℝ) < (n:ℝ) := by
          have : 0 < n := by omega
          exact_mod_cast this
        have hMn := hM n (hthresh n hnN)
        have hΔ : |abelInvWeight n - abelInvWeight (n + 1)| ≤ 1 / (n:ℝ)^2 :=
          abs_abelInvWeight_diff_le (by omega : 1 ≤ n)
        rw [abs_mul]
        have h1 : |mertensM (n:ℝ)| * |abelInvWeight n - abelInvWeight (n + 1)|
            ≤ C * ((n:ℝ) * Real.exp (-c * Real.sqrt (Real.log (n:ℝ)))) * (1 / (n:ℝ)^2) :=
          mul_le_mul hMn hΔ (abs_nonneg _) (by positivity)
        refine h1.trans ?_
        rw [show C * ((n:ℝ) * Real.exp (-c * Real.sqrt (Real.log (n:ℝ)))) * (1 / (n:ℝ)^2)
            = C * (Real.exp (-c * Real.sqrt (Real.log (n:ℝ))) / (n:ℝ)) by
          field_simp]
        apply mul_le_mul_of_nonneg_left _ hC.le
        rw [div_le_div_iff₀ hnp hnp]
        apply mul_le_mul_of_nonneg_right _ hnp.le
        rw [Real.exp_le_exp]
        nlinarith [Real.sqrt_nonneg (Real.log (n:ℝ)), hc]
      have hle : (∑ n ∈ (Finset.range U).filter (fun n : ℕ => N₀ ≤ n),
            |mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))|)
          ≤ ∑ n ∈ Finset.range (U + 1),
            C * (Real.exp (-(c/2) * Real.sqrt (Real.log (n:ℝ))) / (n:ℝ)) := by
        refine (Finset.sum_le_sum hterm_t).trans ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (s := (Finset.range U).filter (fun n : ℕ => N₀ ≤ n)) (t := Finset.range (U + 1))
          (f := fun n : ℕ => C * (Real.exp (-(c/2) * Real.sqrt (Real.log (n:ℝ))) / (n:ℝ))) ?_ ?_
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_range] at hn
          exact Finset.mem_range.mpr (by omega)
        · intro n hn1 hn2
          positivity
      refine hle.trans ?_
      have hcomm : (∑ n ∈ Finset.range (U + 1),
          C * (Real.exp (-(c/2) * Real.sqrt (Real.log (n:ℝ))) / (n:ℝ)))
          = C * (∑ n ∈ Finset.range (U + 1),
            Real.exp (-(c/2) * Real.sqrt (Real.log (n:ℝ))) / (n:ℝ)) := by
        rw [Finset.mul_sum]
      rw [hcomm]
      exact mul_le_mul_of_nonneg_left (hK₃ U) hC.le
    exact add_le_add hfin htail
  have htri : |mertensM (U:ℝ) * abelInvWeight U
        + ∑ n ∈ Finset.range U, mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))|
      ≤ |mertensM (U:ℝ) * abelInvWeight U|
        + |∑ n ∈ Finset.range U, mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))| :=
    abs_add_le _ _
  have hstep : |mertensM (U:ℝ) * abelInvWeight U|
        + |∑ n ∈ Finset.range U, mertensM (n : ℝ) * (abelInvWeight n - abelInvWeight (n + 1))|
      ≤ (C + ((N₀:ℝ) + 1)) + (((N₀:ℝ) + 1) + 2 * N₀ + C * K₃) :=
    add_le_add hfirst hsecond
  linarith

/-- The `V`-truncated von-Mangoldt sum `ψ_V = Σ_{e≤V} Λ(e)`. -/
noncomputable def psiTrunc (N X : ℕ) : ℝ :=
  ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N), vonMangoldt e

/-- The truncated inner sum `S_V(m) = Σ_{e≤V} Λ(e)⌊m/e⌋`. -/
noncomputable def SVsum (N X m : ℕ) : ℝ :=
  ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N),
    vonMangoldt e * ((m / e : ℕ) : ℝ)

/-- **Lemma 14.10, decomposition step**: the `Λ₃` prefix sum equals
`ψ(X) − ψ_V(N) − Σ_{d≤U} μ(d)[log((X/d)!) − S_V(⌊X/d⌋)]`. -/
theorem sum_Lambda3_eq_psi_sub_small (N X : ℕ) :
    (∑ n ∈ Finset.range (X + 1), vaughanLambda3 N n)
      = chebyshevPsi (X : ℝ) - psiTrunc N X
        - ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N),
            moebius d * (Real.log (((X / d).factorial : ℕ) : ℝ) - SVsum N X (X / d)) := by
  classical
  -- the "big" part (d > U) from the factorial form
  have hfact0 := sum_Lambda3_eq_factorial N X
  have hfact : (∑ n ∈ Finset.range (X + 1), vaughanLambda3 N n)
      = ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => vaughanU N < (d:ℝ)),
          moebius d * (Real.log (((X / d).factorial : ℕ) : ℝ) - SVsum N X (X / d)) := by
    rw [hfact0]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [SVsum]
  -- split the range `d ≤ X` at `d > U`
  have hnot : (Finset.range (X + 1)).filter (fun d : ℕ => ¬ vaughanU N < (d:ℝ))
      = (Finset.range (X + 1)).filter (fun d : ℕ => (d:ℝ) ≤ vaughanU N) := by
    apply Finset.filter_congr
    intro d hd
    exact not_lt
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (X + 1))
    (fun d : ℕ => vaughanU N < (d:ℝ))
    (fun d => moebius d *
      (Real.log (((X / d).factorial : ℕ) : ℝ) - SVsum N X (X / d)))
  -- the all-`d` sum equals `ψ(X) − ψ_V`
  have hall : (∑ d ∈ Finset.range (X + 1),
        moebius d * (Real.log (((X / d).factorial : ℕ) : ℝ) - SVsum N X (X / d)))
      = chebyshevPsi (X : ℝ) - psiTrunc N X := by
    have h1 : (∑ d ∈ Finset.range (X + 1), moebius d * Real.log (((X / d).factorial : ℕ) : ℝ))
        = chebyshevPsi (X : ℝ) := (chebyshevPsi_eq_sum_mu_log_factorial X).symm
    have h2 : (∑ d ∈ Finset.range (X + 1), moebius d * SVsum N X (X / d))
        = psiTrunc N X := sum_moebius_mul_SV_eq N X
    have hdist : (∑ d ∈ Finset.range (X + 1),
          moebius d * (Real.log (((X / d).factorial : ℕ) : ℝ) - SVsum N X (X / d)))
        = (∑ d ∈ Finset.range (X + 1), moebius d * Real.log (((X / d).factorial : ℕ) : ℝ))
          - ∑ d ∈ Finset.range (X + 1), moebius d * SVsum N X (X / d) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    rw [hdist, h1, h2]
  -- rewrite the big part as `all − small`
  have hbig : (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => vaughanU N < (d:ℝ)),
        moebius d * (Real.log (((X / d).factorial : ℕ) : ℝ) - SVsum N X (X / d)))
      = (chebyshevPsi (X : ℝ) - psiTrunc N X)
        - ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d:ℝ) ≤ vaughanU N),
            moebius d * (Real.log (((X / d).factorial : ℕ) : ℝ) - SVsum N X (X / d)) := by
    conv_rhs => rw [← hall]
    rw [← hsplit, hnot]
    ring
  rw [hfact, hbig]

/-- Stirling expansion with explicit error (from §245). -/
theorem log_factorial_stirling_err :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      |Real.log ((m.factorial : ℕ) : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ))|
        ≤ C * (1 + Real.log (m : ℝ)) :=
  exists_log_factorial_stirling_bound

/-- Floor comparison: `X/d ≤ m + 1` for `m = X/d`, `d ≥ 1`. -/
lemma cast_div_le_floor_add_one {X d : ℕ} (hd : 1 ≤ d) :
    (X : ℝ) / (d : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by
  obtain ⟨q, r, hr, hXeq⟩ : ∃ q r : ℕ, r < d ∧ X = q * d + r := by
    refine ⟨X / d, X % d, Nat.mod_lt _ (by omega), ?_⟩
    exact (Nat.div_add_mod X d).symm.trans (by ring_nf)
  have hdr : (0:ℝ) < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcast : (X:ℝ) = (q:ℝ) * (d:ℝ) + (r:ℝ) := by
    rw [hXeq]; push_cast; ring
  have hrle : (r:ℝ) < (d:ℝ) := by exact_mod_cast hr
  have hdiv : (X:ℝ) / (d:ℝ) = (q:ℝ) + (r:ℝ) / (d:ℝ) := by
    rw [hcast]; field_simp
  have hlt : (r:ℝ) / (d:ℝ) < 1 := by
    rw [div_lt_one hdr]; exact hrle
  have hq : q = X / d := by
    have hdiv : X / d = q := by
      rw [hXeq, show q * d + r = d * q + r by ring, Nat.mul_add_div (by omega : 0 < d),
        Nat.div_eq_of_lt hr, add_zero]
    omega
  rw [hdiv, hq]
  linarith

/-- **Shifted-log comparison (upper side)**: for `d ≥ 1`, `d ≤ X`,
`m·log(X/d) − m·log m ≤ 1` where `m = ⌊X/d⌋`. -/
lemma mul_log_div_sub_mul_log_floor_le {X d : ℕ} (hd : 1 ≤ d) (hX : d ≤ X) :
    (X / d : ℕ) * Real.log ((X : ℝ) / (d : ℝ))
        - (X / d : ℕ) * Real.log ((X / d : ℕ) : ℝ) ≤ 1 := by
  set m : ℕ := X / d with hm
  have hm1 : 1 ≤ m := Nat.div_pos hX hd
  have hmpos : (0:ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hdr : (0:ℝ) < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hXpos : (0:ℝ) < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hmle : (m : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hmlt : (X : ℝ) / (d : ℝ) ≤ (m : ℝ) + 1 := by
    have h := cast_div_le_floor_add_one (X := X) (d := d) hd
    rw [← hm] at h
    exact h
  have hlogdiff : Real.log ((X:ℝ) / (d:ℝ)) - Real.log ((m : ℕ) : ℝ) ≤ 1 / (m : ℝ) := by
    have hposd : (0:ℝ) < (X:ℝ) / (d:ℝ) := by positivity
    have h1 : Real.log ((X:ℝ) / (d:ℝ)) - Real.log ((m:ℕ) : ℝ)
        = Real.log (((X:ℝ) / (d:ℝ)) / ((m:ℕ) : ℝ)) := by
      rw [Real.log_div (ne_of_gt hposd) (ne_of_gt hmpos)]
    rw [h1]
    have hratio : ((X:ℝ) / (d:ℝ)) / ((m:ℕ) : ℝ) ≤ 1 + 1 / (m:ℝ) := by
      rw [div_le_iff₀ hmpos]
      calc (X:ℝ) / (d:ℝ) ≤ (m:ℝ) + 1 := hmlt
        _ = (1 + 1 / (m:ℝ)) * (m:ℝ) := by field_simp
    have hlog_le : Real.log (((X:ℝ) / (d:ℝ)) / ((m:ℕ) : ℝ)) ≤ 1 / (m:ℝ) := by
      have hpos : (0:ℝ) < ((X:ℝ) / (d:ℝ)) / ((m:ℕ) : ℝ) := by positivity
      have := Real.log_le_sub_one_of_pos hpos
      have hsub : ((X:ℝ) / (d:ℝ)) / ((m:ℕ) : ℝ) - 1 ≤ 1 / (m:ℝ) := by linarith
      linarith
    exact hlog_le
  calc (m : ℝ) * Real.log ((X : ℝ) / (d : ℝ)) - (m : ℝ) * Real.log ((X / d : ℕ) : ℝ)
      = (m : ℝ) * (Real.log ((X : ℝ) / (d : ℝ)) - Real.log ((m : ℕ) : ℝ)) := by
        rw [hm]; ring
    _ ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hlogdiff hmpos.le
    _ = 1 := by field_simp

/-- **Shifted-log comparison (lower side)**: `m·log m ≤ m·log(X/d)`. -/
lemma mul_log_floor_le {X d : ℕ} (hd : 1 ≤ d) (hX : d ≤ X) :
    (X / d : ℕ) * Real.log ((X / d : ℕ) : ℝ) ≤ (X / d : ℕ) * Real.log ((X : ℝ) / (d : ℝ)) := by
  set m : ℕ := X / d with hm
  have hm1 : 1 ≤ m := Nat.div_pos hX hd
  have hmpos : (0:ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hdr : (0:ℝ) < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  apply mul_le_mul_of_nonneg_left _ hmpos.le
  apply Real.log_le_log hmpos
  exact Nat.cast_div_le

/-- `S_V(m) = Σ_{e≤V} Λ(e)⌊m/e⌋` differs from `m·A_V` by at most `Σ_{e≤V}Λ(e)`:
`|S_V(m) − m·A_V| ≤ Σ_{e≤V}Λ(e)`. -/
lemma abs_SVsum_sub_mul_AV_le (N X m : ℕ) :
    |SVsum N X m - (m : ℝ) * (∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e:ℝ) ≤ vaughanV N),
        vonMangoldt e / (e : ℝ))|
      ≤ ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e:ℝ) ≤ vaughanV N), vonMangoldt e := by
  unfold SVsum
  have hsplit : (∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e:ℝ) ≤ vaughanV N),
        vonMangoldt e * ((m / e : ℕ) : ℝ))
      - (m : ℝ) * (∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e:ℝ) ≤ vaughanV N),
        vonMangoldt e / (e : ℝ))
      = ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e:ℝ) ≤ vaughanV N),
        vonMangoldt e * (((m / e : ℕ) : ℝ) - (m:ℝ) / (e:ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e he
    ring
  rw [hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro e he
  rw [Finset.mem_filter] at he
  obtain ⟨hemem, heV⟩ := he
  by_cases he0 : e = 0
  · subst he0
    simp [vonMangoldt_zero]
  · have hepos : (0:ℝ) < (e:ℝ) := by
      have : 0 < e := Nat.pos_of_ne_zero he0
      exact_mod_cast this
    have hfloor : |((m / e : ℕ) : ℝ) - (m:ℝ) / (e:ℝ)| ≤ 1 := by
      have h1 : ((m / e : ℕ) : ℝ) ≤ (m:ℝ) / (e:ℝ) := Nat.cast_div_le
      have h2 : (m:ℝ) / (e:ℝ) ≤ ((m / e : ℕ) : ℝ) + 1 :=
        cast_div_le_floor_add_one (X := m) (d := e) (by omega : 1 ≤ e)
      rw [abs_le]
      constructor <;> linarith
    have hΛnn : 0 ≤ vonMangoldt e := vonMangoldt_nonneg e
    calc |vonMangoldt e * (((m / e : ℕ) : ℝ) - (m:ℝ) / (e:ℝ))|
        = vonMangoldt e * |((m / e : ℕ) : ℝ) - (m:ℝ) / (e:ℝ)| := by
          rw [abs_mul, abs_of_nonneg hΛnn]
      _ ≤ vonMangoldt e * 1 := mul_le_mul_of_nonneg_left hfloor hΛnn
      _ = vonMangoldt e := by ring

/-- **`M1U` versus the floor-cut sum**: for `U ≥ 1` and `X ≥ U`,
`|Σ_{d≤⌊U⌋} μ(d)/d − M1U(U)| ≤ 1/U` (the two differ only at `d = ⌈U⌉`). -/
theorem abs_sum_moebius_div_cut_sub_M1U_le (U : ℝ) (hU1 : 1 ≤ U) (X : ℕ) (hUX : U ≤ (X : ℝ)) :
    |(∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U), moebius d / (d : ℝ))
        - M1U U| ≤ 1 / U := by
  have hUpos : (0:ℝ) < U := by linarith
  have hceilpos : (0:ℝ) < (⌈U⌉₊ : ℝ) := lt_of_lt_of_le hUpos (Nat.le_ceil U)
  have hceil1 : 1 ≤ ⌈U⌉₊ := Nat.ceil_pos.mpr hUpos
  have hceil_le_X : ⌈U⌉₊ ≤ X := by
    have h1 : ((⌈U⌉₊ : ℕ) : ℝ) < U + 1 := Nat.ceil_lt_add_one (le_of_lt hUpos)
    have h2 : ((⌈U⌉₊ : ℕ) : ℝ) < (X : ℝ) + 1 := by linarith
    have h3 : ⌈U⌉₊ < X + 1 := by exact_mod_cast h2
    omega
  -- S0 (d ≤ U) and S1 (d ≤ ⌈U⌉) inside `range(X+1)`; the `d = 0` term vanishes
  set S0 : Finset ℕ := (Finset.range (X + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ U) with hS0
  set S1 : Finset ℕ := (Finset.range (X + 1)).filter (fun d : ℕ => 0 < d ∧ d ≤ ⌈U⌉₊) with hS1
  -- the target sum (over all `d ≤ U`) equals the `S0` sum
  have htoS0 : (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d / (d : ℝ)) = ∑ d ∈ S0, moebius d / (d : ℝ) := by
    have hsub0 : S0 ⊆ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U) := by
      intro d hd
      rw [hS0, Finset.mem_filter] at hd
      exact Finset.mem_filter.mpr ⟨hd.1, hd.2.2⟩
    have hout : ∀ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        d ∉ S0 → moebius d / (d : ℝ) = 0 := by
      intro d hd hdnot
      rw [Finset.mem_filter] at hd
      have hd0 : d = 0 := by
        rw [hS0, Finset.mem_filter] at hdnot
        by_contra h
        exact hdnot ⟨hd.1, Nat.pos_of_ne_zero h, hd.2⟩
      subst hd0
      simp [moebius_zero]
    exact (Finset.sum_subset hsub0 hout).symm
  -- `M1U U` equals the `S1` sum
  have hM1U : M1U U = ∑ d ∈ S1, moebius d / (d : ℝ) := by
    unfold M1U
    rw [hS1]
    apply Finset.sum_subset
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd ⊢
      omega
    · intro d hd hnot
      rw [Finset.mem_filter, Finset.mem_range] at hd
      obtain ⟨_, hdpos, hdceil⟩ := hd
      exfalso
      apply hnot
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hdpos⟩
  have hsub : S0 ⊆ S1 := by
    intro d hd
    rw [hS0, Finset.mem_filter] at hd
    obtain ⟨hdmem, hdpos, hdU⟩ := hd
    have hd_ceil : d ≤ ⌈U⌉₊ := by
      have h1 : (d : ℝ) ≤ (⌈U⌉₊ : ℝ) := le_trans hdU (Nat.le_ceil U)
      exact_mod_cast h1
    rw [hS1]
    exact Finset.mem_filter.mpr ⟨hdmem, hdpos, hd_ceil⟩
  -- `S1 \ S0 ⊆ {⌈U⌉}`
  have hsd : S1 \ S0 ⊆ {⌈U⌉₊} := by
    intro d hd
    rw [Finset.mem_sdiff] at hd
    obtain ⟨hdS1, hdS0⟩ := hd
    rw [hS1, Finset.mem_filter, Finset.mem_range] at hdS1
    obtain ⟨hdlt, hdpos, hdceil⟩ := hdS1
    rw [Finset.mem_singleton]
    by_contra hne
    apply hdS0
    rw [hS0, Finset.mem_filter, Finset.mem_range]
    refine ⟨hdlt, ?_⟩
    -- from `d ≤ ⌈U⌉` and `d ≠ ⌈U⌉`: `d < ⌈U⌉`, hence `d ≤ U`
    have hdltceil : d < ⌈U⌉₊ := lt_of_le_of_ne hdceil hne
    have hd_le_U : (d : ℝ) ≤ U := by
      -- `d ≤ ⌈U⌉ - 1` and `U > ⌈U⌉ - 1`
      have hd1 : d ≤ ⌈U⌉₊ - 1 := by omega
      have hcast : (d : ℝ) ≤ ((⌈U⌉₊ : ℕ) : ℝ) - 1 := by
        have : (d : ℝ) ≤ ((⌈U⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hd1
        rcases Nat.eq_zero_or_pos ⌈U⌉₊ with h0 | h0
        · omega
        · rw [Nat.cast_sub h0] at this
          simpa using this
      have hUgt : ((⌈U⌉₊ : ℕ) : ℝ) - 1 < U := by
        have h := Nat.ceil_lt_add_one (le_of_lt hUpos)
        linarith
      linarith
    exact ⟨hdpos, hd_le_U⟩
  -- sum comparison
  have hsumdiff : (∑ d ∈ S0, moebius d / (d : ℝ)) - (∑ d ∈ S1, moebius d / (d : ℝ))
      = -∑ d ∈ (S1 \ S0), moebius d / (d : ℝ) := by
    have h := Finset.sum_sdiff (f := fun d : ℕ => moebius d / (d : ℝ)) hsub
    linarith
  rw [htoS0, hM1U, hsumdiff, abs_neg]
  calc |∑ d ∈ (S1 \ S0), moebius d / (d : ℝ)|
      ≤ ∑ d ∈ (S1 \ S0), |moebius d / (d : ℝ)| :=
        Finset.abs_sum_le_sum_abs (fun d => moebius d / (d : ℝ)) (S1 \ S0)
    _ ≤ ∑ d ∈ (S1 \ S0), (1 / U) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd_eq : d = ⌈U⌉₊ := by simpa using hsd hd
        rw [hd_eq, abs_div, abs_of_pos hceilpos]
        have hmu1 : |moebius ⌈U⌉₊| ≤ 1 := by
          have h := ArithmeticFunction.abs_moebius_le_one (n := ⌈U⌉₊)
          have h' : |((ArithmeticFunction.moebius ⌈U⌉₊ : ℤ) : ℝ)| ≤ (1:ℝ) := by exact_mod_cast h
          simpa [moebius] using h'
        have hceil_ge_U : U ≤ (⌈U⌉₊ : ℝ) := Nat.le_ceil U
        calc |moebius ⌈U⌉₊| / (⌈U⌉₊ : ℝ)
            ≤ 1 / (⌈U⌉₊ : ℝ) := by
              apply div_le_div_of_nonneg_right hmu1 hceilpos.le
          _ ≤ 1 / U := by
              apply div_le_div_of_nonneg_left (by norm_num) hUpos hceil_ge_U
    _ = ((S1 \ S0).card : ℝ) * (1 / U) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * (1 / U) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard : (S1 \ S0).card ≤ 1 := by
          have h := Finset.card_le_card hsd
          simpa using h
        exact_mod_cast hcard
    _ = 1 / U := one_mul _

/-- **Floor-error bound** for the Möbius sum: for `d ≥ 1`, `|⌊X/d⌋ − X/d| < 1`, so
the total floor error is at most the number of terms `≤ U+1`. -/
lemma abs_sum_moebius_floor_sub_div_le (N X : ℕ) :
    |(∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N),
        moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)))|
      ≤ vaughanU N + 1 := by
  have hzero : ∀ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N),
      d = 0 → moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) = 0 := by
    intro d hd hd0
    subst hd0
    simp [moebius_zero]
  -- bound the sum by the number of terms (each term `< 1` in absolute value)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcard : ((Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N)).card
      ≤ ⌊vaughanU N⌋₊ + 1 := by
    calc ((Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N)).card
        ≤ (Finset.range (⌊vaughanU N⌋₊ + 1)).card := by
          refine Finset.card_le_card ?_
          intro d hd
          rw [Finset.mem_filter, Finset.mem_range] at hd
          rw [Finset.mem_range]
          have : d ≤ ⌊vaughanU N⌋₊ := Nat.le_floor hd.2
          omega
      _ = ⌊vaughanU N⌋₊ + 1 := Finset.card_range _
  have hterm : ∀ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N),
      |moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ))| ≤ 1 := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    by_cases hd0 : d = 0
    · subst hd0
      simp [moebius_zero]
    · have hdpos : (0:ℝ) < (d:ℝ) := by
        have : 0 < d := Nat.pos_of_ne_zero hd0
        exact_mod_cast this
      have hfloor : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hupper : (X : ℝ) / (d : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 :=
        cast_div_le_floor_add_one (X := X) (d := d) (by omega : 1 ≤ d)
      have hmu : |moebius d| ≤ 1 := by
        have h := ArithmeticFunction.abs_moebius_le_one (n := d)
        have h' : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ (1:ℝ) := by exact_mod_cast h
        simpa [moebius] using h'
      rw [abs_mul]
      have hb : |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      calc |moebius d| * |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)|
          ≤ 1 * 1 := by
            apply mul_le_mul hmu hb (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
  calc (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N),
        |moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ))|)
      ≤ ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N), (1:ℝ) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((⌊vaughanU N⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ vaughanU N + 1 := by
        have : ((⌊vaughanU N⌋₊ : ℕ) : ℝ) ≤ vaughanU N := Nat.floor_le (vaughanU_nonneg N)
        push_cast
        linarith

/-- **The Möbius floor sum at the `U`-cut**: for `U = vaughanU N ≥ 1`, `X ≥ U`,
`Σ_{d≤U} μ(d)⌊X/d⌋ = X·M1U(U) + O(X/U + U)`. -/
theorem abs_sum_moebius_mul_floor_sub_mul_M1U_le (N X : ℕ) (hU1 : 1 ≤ vaughanU N)
    (hX : vaughanU N ≤ (X : ℝ)) :
    |(∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N),
        moebius d * ((X / d : ℕ) : ℝ)) - (X : ℝ) * M1U (vaughanU N)|
      ≤ (X : ℝ) * (1 / vaughanU N) + (vaughanU N + 1) := by
  set U : ℝ := vaughanU N with hUdef
  -- split into `X·(cut sum)` plus the floor error
  have hsplit : (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * ((X / d : ℕ) : ℝ)) - (X : ℝ) * M1U U
      = ((X : ℝ) * (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
            moebius d / (d : ℝ)) - (X : ℝ) * M1U U)
        + (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
            moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ))) := by
    have hdiff : (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)))
        = (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
            moebius d * ((X / d : ℕ) : ℝ))
          - ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
            moebius d * ((X : ℝ) / (d : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    have hX : (X : ℝ) * (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d / (d : ℝ))
        = ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
            moebius d * ((X : ℝ) / (d : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    rw [hdiff, hX]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(X : ℝ) * (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d / (d : ℝ)) - (X : ℝ) * M1U U| ≤ (X : ℝ) * (1 / U) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (X : ℝ))]
    have hXnn : (0:ℝ) ≤ (X : ℝ) := by positivity
    apply mul_le_mul_of_nonneg_left _ hXnn
    exact abs_sum_moebius_div_cut_sub_M1U_le U hU1 X hX
  have h2 : |(∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)))| ≤ U + 1 :=
    abs_sum_moebius_floor_sub_div_le N X
  linarith

/-- The uniformly bounded Möbius log-weight sum `C(U) = Σ_{d≤⌈U⌉, d>0} μ(d)·log d / d`
(the `⌈U⌉`-cut version, analogous to `M1U`). -/
noncomputable def C1U (U : ℝ) : ℝ :=
  ∑ d ∈ (Finset.range (⌈U⌉₊ + 1)).filter (fun d : ℕ => 0 < d),
    moebius d * Real.log (d : ℝ) / (d : ℝ)

/-- `C1U` equals the `abelLogWeight` Möbius sum (the `d = 0` term vanishes). -/
lemma C1U_eq_abelLogWeight_sum (U : ℝ) :
    C1U U = ∑ d ∈ Finset.range (⌈U⌉₊ + 1), moebius d * abelLogWeight d := by
  unfold C1U
  have hsub : (Finset.range (⌈U⌉₊ + 1)).filter (fun d : ℕ => 0 < d)
      ⊆ Finset.range (⌈U⌉₊ + 1) := Finset.filter_subset _ _
  have hzero : ∀ d ∈ Finset.range (⌈U⌉₊ + 1),
      d ∉ (Finset.range (⌈U⌉₊ + 1)).filter (fun d : ℕ => 0 < d)
      → moebius d * abelLogWeight d = 0 := by
    intro d hd hnot
    have hd0 : d = 0 := by
      by_contra h
      exact hnot (Finset.mem_filter.mpr ⟨hd, Nat.pos_of_ne_zero h⟩)
    subst hd0
    simp [abelLogWeight, moebius_zero]
  rw [← Finset.sum_subset hsub hzero]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_filter] at hd
  obtain ⟨-, hdpos⟩ := hd
  rw [abelLogWeight_of_pos hdpos]
  ring

/-- **Uniform boundedness of `C1U`** (from §255). -/
lemma C1U_bounded : ∃ K : ℝ, 0 < K ∧ ∀ U : ℝ, |C1U U| ≤ K := by
  obtain ⟨K, hKpos, hK⟩ := exists_bound_moebius_log_div
  refine ⟨K, hKpos, fun U => ?_⟩
  rw [C1U_eq_abelLogWeight_sum U]
  exact hK ⌈U⌉₊

/-- **`C1U` versus the floor-cut log-weight sum**: for `U ≥ 1` and `X ≥ U`,
`|Σ_{d≤⌊U⌋} μ(d)log d/d − C1U(U)| ≤ 1` (the two differ only at `d = ⌈U⌉`). -/
theorem abs_sum_moebius_log_div_cut_sub_C1U_le (U : ℝ) (hU1 : 1 ≤ U) (X : ℕ)
    (hUX : U ≤ (X : ℝ)) :
    |(∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * Real.log (d : ℝ) / (d : ℝ)) - C1U U| ≤ 1 := by
  have hUpos : (0:ℝ) < U := by linarith
  have hceilpos : (0:ℝ) < (⌈U⌉₊ : ℝ) := lt_of_lt_of_le hUpos (Nat.le_ceil U)
  have hceil_le_X : ⌈U⌉₊ ≤ X := by
    have h1 : ((⌈U⌉₊ : ℕ) : ℝ) < U + 1 := Nat.ceil_lt_add_one (le_of_lt hUpos)
    have h2 : ((⌈U⌉₊ : ℕ) : ℝ) < (X : ℝ) + 1 := by linarith
    have h3 : ⌈U⌉₊ < X + 1 := by exact_mod_cast h2
    omega
  set S0 : Finset ℕ := (Finset.range (X + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ U) with hS0
  set S1 : Finset ℕ := (Finset.range (X + 1)).filter (fun d : ℕ => 0 < d ∧ d ≤ ⌈U⌉₊) with hS1
  -- the target sum equals the `S0` sum (the `d = 0` term vanishes)
  have htoS0 : (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * Real.log (d : ℝ) / (d : ℝ))
      = ∑ d ∈ S0, moebius d * Real.log (d : ℝ) / (d : ℝ) := by
    have hsub0 : S0 ⊆ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U) := by
      intro d hd
      rw [hS0, Finset.mem_filter] at hd
      exact Finset.mem_filter.mpr ⟨hd.1, hd.2.2⟩
    have hout : ∀ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        d ∉ S0 → moebius d * Real.log (d : ℝ) / (d : ℝ) = 0 := by
      intro d hd hdnot
      rw [Finset.mem_filter] at hd
      have hd0 : d = 0 := by
        rw [hS0, Finset.mem_filter] at hdnot
        by_contra h
        exact hdnot ⟨hd.1, Nat.pos_of_ne_zero h, hd.2⟩
      subst hd0
      simp [moebius_zero]
    exact (Finset.sum_subset hsub0 hout).symm
  -- `C1U U` equals the `S1` sum
  have hC1U : C1U U = ∑ d ∈ S1, moebius d * Real.log (d : ℝ) / (d : ℝ) := by
    unfold C1U
    rw [hS1]
    refine Finset.sum_subset ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd ⊢
      exact ⟨by omega, hd.2, by omega⟩
    · intro d hd hnot
      rw [Finset.mem_filter, Finset.mem_range] at hd
      obtain ⟨_, hdpos, hdceil⟩ := hd
      exfalso
      apply hnot
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hdpos⟩
  have hsub : S0 ⊆ S1 := by
    intro d hd
    rw [hS0, Finset.mem_filter] at hd
    obtain ⟨hdmem, hdpos, hdU⟩ := hd
    have hd_ceil : d ≤ ⌈U⌉₊ := by
      have h1 : (d : ℝ) ≤ (⌈U⌉₊ : ℝ) := le_trans hdU (Nat.le_ceil U)
      exact_mod_cast h1
    rw [hS1]
    exact Finset.mem_filter.mpr ⟨hdmem, hdpos, hd_ceil⟩
  have hsd : S1 \ S0 ⊆ {⌈U⌉₊} := by
    intro d hd
    rw [Finset.mem_sdiff] at hd
    obtain ⟨hdS1, hdS0⟩ := hd
    rw [hS1, Finset.mem_filter, Finset.mem_range] at hdS1
    obtain ⟨hdlt, hdpos, hdceil⟩ := hdS1
    rw [Finset.mem_singleton]
    by_contra hne
    apply hdS0
    rw [hS0, Finset.mem_filter, Finset.mem_range]
    refine ⟨hdlt, ?_⟩
    have hdltceil : d < ⌈U⌉₊ := lt_of_le_of_ne hdceil hne
    have hd_le_U : (d : ℝ) ≤ U := by
      have hd1 : d ≤ ⌈U⌉₊ - 1 := by omega
      have hcast : (d : ℝ) ≤ ((⌈U⌉₊ : ℕ) : ℝ) - 1 := by
        have : (d : ℝ) ≤ ((⌈U⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hd1
        rcases Nat.eq_zero_or_pos ⌈U⌉₊ with h0 | h0
        · omega
        · rw [Nat.cast_sub h0] at this
          simpa using this
      have hUgt : ((⌈U⌉₊ : ℕ) : ℝ) - 1 < U := by
        have h := Nat.ceil_lt_add_one (le_of_lt hUpos)
        linarith
      linarith
    exact ⟨hdpos, hd_le_U⟩
  have hsumdiff : (∑ d ∈ S0, moebius d * Real.log (d : ℝ) / (d : ℝ))
      - (∑ d ∈ S1, moebius d * Real.log (d : ℝ) / (d : ℝ))
      = -∑ d ∈ (S1 \ S0), moebius d * Real.log (d : ℝ) / (d : ℝ) := by
    have h := Finset.sum_sdiff (f := fun d : ℕ => moebius d * Real.log (d : ℝ) / (d : ℝ)) hsub
    linarith
  rw [htoS0, hC1U, hsumdiff, abs_neg]
  refine (Finset.abs_sum_le_sum_abs
    (fun d : ℕ => moebius d * Real.log (d : ℝ) / (d : ℝ)) (S1 \ S0)).trans ?_
  have hcard : (S1 \ S0).card ≤ 1 := by
    have h := Finset.card_le_card hsd
    simpa using h
  calc (∑ d ∈ (S1 \ S0), |moebius d * Real.log (d : ℝ) / (d : ℝ)|)
      ≤ ∑ d ∈ (S1 \ S0), (1:ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd_eq : d = ⌈U⌉₊ := by simpa using hsd hd
        rw [hd_eq, abs_div, abs_mul, abs_of_pos hceilpos]
        have hmu1 : |moebius ⌈U⌉₊| ≤ 1 := by
          have h := ArithmeticFunction.abs_moebius_le_one (n := ⌈U⌉₊)
          have h' : |((ArithmeticFunction.moebius ⌈U⌉₊ : ℤ) : ℝ)| ≤ (1:ℝ) := by
            exact_mod_cast h
          simpa [moebius] using h'
        have hlog_le : |Real.log (⌈U⌉₊ : ℝ)| ≤ (⌈U⌉₊ : ℝ) := by
          by_cases h1 : (⌈U⌉₊ : ℝ) ≤ 1
          · have hpos1 : (⌈U⌉₊ : ℝ) = 1 := by
              have h1' : (1:ℝ) ≤ (⌈U⌉₊ : ℝ) := by
                exact_mod_cast (Nat.ceil_pos.mpr hUpos)
              linarith
            rw [hpos1]
            norm_num
          · rw [abs_of_nonneg (Real.log_nonneg (lt_of_not_ge h1).le)]
            have h := Real.log_le_sub_one_of_pos hceilpos
            linarith
        have hnum : |moebius ⌈U⌉₊| * |Real.log (⌈U⌉₊ : ℝ)| ≤ (⌈U⌉₊ : ℝ) := by
          calc |moebius ⌈U⌉₊| * |Real.log (⌈U⌉₊ : ℝ)| ≤ 1 * (⌈U⌉₊ : ℝ) := by
                apply mul_le_mul hmu1 hlog_le (abs_nonneg _) (by norm_num)
            _ = (⌈U⌉₊ : ℝ) := one_mul _
        exact (div_le_one hceilpos).mpr hnum
    _ = ((S1 \ S0).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 1 := by exact_mod_cast hcard

/-- **Weighted floor sum at the `U`-cut**: for `U = vaughanU N ≥ 1`, `X ≥ U`,
`Σ_{d≤U} μ(d)⌊X/d⌋·log d = X·C1U(U) + O(X + U·log U)`. -/
theorem abs_sum_moebius_floor_mul_log_sub_mul_C1U_le (N X : ℕ) (hU1 : 1 ≤ vaughanU N)
    (hUX : vaughanU N ≤ (X : ℝ)) :
    |(∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ vaughanU N),
        moebius d * ((X / d : ℕ) : ℝ) * Real.log (d : ℝ)) - (X : ℝ) * C1U (vaughanU N)|
      ≤ (X : ℝ) + (vaughanU N + 1) * Real.log (vaughanU N) := by
  set U : ℝ := vaughanU N with hUdef
  have hUpos : (0:ℝ) < U := by linarith
  have hlogUnn : (0:ℝ) ≤ Real.log U := Real.log_nonneg hU1
  -- split into the main part `X·Σ μ logd/d` and the floor error
  have hsplit : (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * ((X / d : ℕ) : ℝ) * Real.log (d : ℝ)) - (X : ℝ) * C1U U
      = ((X : ℝ) * (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
            moebius d * Real.log (d : ℝ) / (d : ℝ)) - (X : ℝ) * C1U U)
        + (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
            moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * Real.log (d : ℝ)) := by
    have hX : (X : ℝ) * (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
          moebius d * Real.log (d : ℝ) / (d : ℝ))
        = ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
            moebius d * ((X : ℝ) / (d : ℝ)) * Real.log (d : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    have hdiff : (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
          moebius d * ((X / d : ℕ) : ℝ) * Real.log (d : ℝ))
        = (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
            moebius d * ((X : ℝ) / (d : ℝ)) * Real.log (d : ℝ))
          + ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
              moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * Real.log (d : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    rw [hdiff, ← hX]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(X : ℝ) * (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * Real.log (d : ℝ) / (d : ℝ)) - (X : ℝ) * C1U U| ≤ (X : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (X : ℝ))]
    have hXnn : (0:ℝ) ≤ (X : ℝ) := by positivity
    calc (X : ℝ) * |(∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
          moebius d * Real.log (d : ℝ) / (d : ℝ)) - C1U U|
        ≤ (X : ℝ) * 1 := by
          apply mul_le_mul_of_nonneg_left _ hXnn
          exact abs_sum_moebius_log_div_cut_sub_C1U_le U hU1 X hUX
      _ = (X : ℝ) := by ring
  have h2 : |(∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * Real.log (d : ℝ))|
      ≤ (U + 1) * Real.log U := by
    have hterm : ∀ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        |moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * Real.log (d : ℝ)|
          ≤ Real.log U := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd
      obtain ⟨hdmem, hdU⟩ := hd
      by_cases hd0 : d = 0
      · subst hd0
        simp [moebius_zero]
        exact hlogUnn
      · have hdpos_nat : 0 < d := Nat.pos_of_ne_zero hd0
        have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast hdpos_nat
        have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hdpos_nat
        have hlogd : Real.log (d:ℝ) ≤ Real.log U := Real.log_le_log hdpos hdU
        have hlogdnn : (0:ℝ) ≤ Real.log (d:ℝ) := Real.log_nonneg hd1
        have hfloor : |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
          have hle : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
          have hle2 : (X : ℝ) / (d : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 :=
            cast_div_le_floor_add_one (X := X) (d := d) hdpos_nat
          rw [abs_le]
          constructor <;> linarith
        have hmu : |moebius d| ≤ 1 := by
          have h := ArithmeticFunction.abs_moebius_le_one (n := d)
          have h' : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ (1:ℝ) := by exact_mod_cast h
          simpa [moebius] using h'
        rw [abs_mul, abs_mul, abs_of_nonneg hlogdnn]
        calc |moebius d| * |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| * Real.log (d : ℝ)
            ≤ 1 * 1 * Real.log U := by
              apply mul_le_mul (mul_le_mul hmu hfloor (abs_nonneg _) (by norm_num)) hlogd
                hlogdnn (by norm_num)
          _ = Real.log U := by ring
    refine (Finset.abs_sum_le_sum_abs
      (fun d : ℕ => moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * Real.log (d : ℝ))
      ((Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U))).trans ?_
    calc (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
          |moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * Real.log (d : ℝ)|)
        ≤ ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U), Real.log U :=
          Finset.sum_le_sum hterm
      _ = (((Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U)).card : ℝ) * Real.log U := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((⌊U⌋₊ + 1 : ℕ) : ℝ) * Real.log U := by
          apply mul_le_mul_of_nonneg_right _ hlogUnn
          have hcard : ((Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U)).card
              ≤ ⌊U⌋₊ + 1 := by
            calc ((Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U)).card
                ≤ (Finset.range (⌊U⌋₊ + 1)).card := by
                  refine Finset.card_le_card ?_
                  intro d hd
                  rw [Finset.mem_filter, Finset.mem_range] at hd
                  rw [Finset.mem_range]
                  have : d ≤ ⌊U⌋₊ := Nat.le_floor hd.2
                  omega
              _ = ⌊U⌋₊ + 1 := Finset.card_range _
          exact_mod_cast hcard
      _ ≤ (U + 1) * Real.log U := by
          have hFloorU : ((⌊U⌋₊ : ℕ) : ℝ) ≤ U := Nat.floor_le (le_of_lt hUpos)
          have : ((⌊U⌋₊ + 1 : ℕ) : ℝ) ≤ U + 1 := by
            push_cast
            linarith
          exact mul_le_mul_of_nonneg_right this hlogUnn
  linarith

/-- The **paper's** coefficient `M₁(U) = Σ_{d≤U} μ(d)/d` (the true `d ≤ ⌊U⌋` cut, unlike the
`⌈U⌉`-cut `M1U`). -/
noncomputable def M1Ufloor (U : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (⌊U⌋₊ + 1), moebius d / (d : ℝ)

/-- The **paper's** log-weight coefficient `C₁(U) = Σ_{d≤U} μ(d)log d/d` (the `⌊U⌋` cut). -/
noncomputable def C1Ufloor (U : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (⌊U⌋₊ + 1), moebius d * Real.log (d : ℝ) / (d : ℝ)

/-- The `d ≤ U` filter inside `range (X+1)` equals `range (⌊U⌋+1)` when `0 ≤ U ≤ X`. -/
lemma filter_le_floor_eq_range {U : ℝ} (hU0 : 0 ≤ U) {X : ℕ} (hUX : U ≤ (X : ℝ)) :
    (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U)
      = Finset.range (⌊U⌋₊ + 1) := by
  ext d
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  have hfloorX : ⌊U⌋₊ ≤ X := by
    exact_mod_cast (le_trans (Nat.floor_le hU0) hUX)
  constructor
  · intro h
    have hle : d ≤ ⌊U⌋₊ := Nat.le_floor h.2
    omega
  · intro h
    have hd : d ≤ ⌊U⌋₊ := by omega
    refine ⟨by omega, ?_⟩
    exact le_trans (by exact_mod_cast hd : (d:ℝ) ≤ (⌊U⌋₊ : ℝ)) (Nat.floor_le hU0)

/-- General floor-error bound: for any `U ≥ 0` with `U ≤ X`,
`|Σ_{d≤U} μ(d)(⌊X/d⌋ − X/d)| ≤ U + 1`. -/
lemma abs_sum_moebius_floor_sub_div_le' {U : ℝ} (hU0 : 0 ≤ U) (X : ℕ) (hUX : U ≤ (X : ℝ)) :
    |(∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)))| ≤ U + 1 := by
  have hfil := filter_le_floor_eq_range hU0 hUX
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
      |moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ))| ≤ 1 := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    by_cases hd0 : d = 0
    · subst hd0
      simp [moebius_zero]
    · have hdpos_nat : 0 < d := Nat.pos_of_ne_zero hd0
      have hfloor : |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
        have hle : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
        have hle2 : (X : ℝ) / (d : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 :=
          cast_div_le_floor_add_one (X := X) (d := d) hdpos_nat
        rw [abs_le]
        constructor <;> linarith
      have hmu : |moebius d| ≤ 1 := by
        have h := ArithmeticFunction.abs_moebius_le_one (n := d)
        have h' : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ (1:ℝ) := by exact_mod_cast h
        simpa [moebius] using h'
      rw [abs_mul]
      calc |moebius d| * |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)|
          ≤ 1 * 1 := mul_le_mul hmu hfloor (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
  have hcard : ((Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U)).card
      ≤ ⌊U⌋₊ + 1 := by
    rw [hfil, Finset.card_range]
  calc (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        |moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ))|)
      ≤ ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U), (1:ℝ) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((⌊U⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ U + 1 := by
        have : ((⌊U⌋₊ : ℕ) : ℝ) ≤ U := Nat.floor_le hU0
        push_cast
        linarith

/-- **Floor-cut main sum**: `Σ_{d≤U} μ(d)⌊X/d⌋ = X·M1Ufloor(U) + O(U)`. -/
theorem abs_sum_moebius_mul_floor_sub_mul_M1Ufloor_le {U : ℝ} (hU0 : 0 ≤ U) (X : ℕ)
    (hUX : U ≤ (X : ℝ)) :
    |(∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * ((X / d : ℕ) : ℝ)) - (X : ℝ) * M1Ufloor U| ≤ U + 1 := by
  have hfil := filter_le_floor_eq_range hU0 hUX
  -- the `X/d` part is exactly `X·M1Ufloor`
  have hmain : (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * ((X : ℝ) / (d : ℝ))) = (X : ℝ) * M1Ufloor U := by
    rw [hfil, M1Ufloor, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have hsplit : (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * ((X / d : ℕ) : ℝ)) - (X : ℝ) * M1Ufloor U
      = ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
          moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) := by
    rw [← hmain, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [hsplit]
  exact abs_sum_moebius_floor_sub_div_le' hU0 X hUX

/-- **Floor-cut log-weighted sum**: `Σ_{d≤U} μ(d)⌊X/d⌋ log d = X·C1Ufloor(U) + O(U log U)`. -/
theorem abs_sum_moebius_floor_mul_log_sub_mul_C1Ufloor_le {U : ℝ} (hU1 : 1 ≤ U) (X : ℕ)
    (hUX : U ≤ (X : ℝ)) :
    |(∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * ((X / d : ℕ) : ℝ) * Real.log (d : ℝ)) - (X : ℝ) * C1Ufloor U|
      ≤ (U + 1) * Real.log U := by
  have hU0 : 0 ≤ U := by linarith
  have hfil := filter_le_floor_eq_range hU0 hUX
  have hlogUnn : (0:ℝ) ≤ Real.log U := Real.log_nonneg hU1
  have hmain : (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * ((X : ℝ) / (d : ℝ)) * Real.log (d : ℝ)) = (X : ℝ) * C1Ufloor U := by
    rw [hfil, C1Ufloor, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have hsplit : (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        moebius d * ((X / d : ℕ) : ℝ) * Real.log (d : ℝ)) - (X : ℝ) * C1Ufloor U
      = ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
          moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * Real.log (d : ℝ) := by
    rw [← hmain, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [hsplit]
  -- floor-error bound
  have hterm : ∀ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
      |moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * Real.log (d : ℝ)|
        ≤ Real.log U := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdmem, hdU⟩ := hd
    by_cases hd0 : d = 0
    · subst hd0
      simp [moebius_zero]
      exact hlogUnn
    · have hdpos_nat : 0 < d := Nat.pos_of_ne_zero hd0
      have hdpos : (0:ℝ) < (d:ℝ) := by exact_mod_cast hdpos_nat
      have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hdpos_nat
      have hlogd : Real.log (d:ℝ) ≤ Real.log U := Real.log_le_log hdpos hdU
      have hlogdnn : (0:ℝ) ≤ Real.log (d:ℝ) := Real.log_nonneg hd1
      have hfloor : |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
        have hle : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
        have hle2 : (X : ℝ) / (d : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 :=
          cast_div_le_floor_add_one (X := X) (d := d) hdpos_nat
        rw [abs_le]
        constructor <;> linarith
      have hmu : |moebius d| ≤ 1 := by
        have h := ArithmeticFunction.abs_moebius_le_one (n := d)
        have h' : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ (1:ℝ) := by exact_mod_cast h
        simpa [moebius] using h'
      rw [abs_mul, abs_mul, abs_of_nonneg hlogdnn]
      calc |moebius d| * |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| * Real.log (d : ℝ)
          ≤ 1 * 1 * Real.log U := by
            apply mul_le_mul (mul_le_mul hmu hfloor (abs_nonneg _) (by norm_num)) hlogd
              hlogdnn (by norm_num)
        _ = Real.log U := by ring
  refine (Finset.abs_sum_le_sum_abs
    (fun d : ℕ => moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * Real.log (d : ℝ))
    ((Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U))).trans ?_
  calc (∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U),
        |moebius d * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) * Real.log (d : ℝ)|)
      ≤ ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U), Real.log U :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range (X + 1)).filter (fun d : ℕ => (d : ℝ) ≤ U)).card : ℝ) * Real.log U := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((U + 1)) * Real.log U := by
        apply mul_le_mul_of_nonneg_right _ hlogUnn
        rw [hfil, Finset.card_range]
        push_cast
        have : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le hU0
        linarith

/-- The `V`-truncated harmonic von-Mangoldt sum `A_V = Σ_{e≤V} Λ(e)/e`. -/
noncomputable def AVsum (N X : ℕ) : ℝ :=
  ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N),
    vonMangoldt e / (e : ℝ)

/-- Crude bound: `|A_V| ≤ ⌊V⌋+1` (each term `Λ(e)/e ≤ 1`). -/
lemma abs_AVsum_le (N X : ℕ) : |AVsum N X| ≤ ((⌊vaughanV N⌋₊ + 1 : ℕ) : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N),
      |vonMangoldt e / (e : ℝ)| ≤ 1 := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨hemem, heV⟩ := he
    by_cases he0 : e = 0
    · subst he0
      simp [vonMangoldt_zero]
    · have hepos_nat : 0 < e := Nat.pos_of_ne_zero he0
      have hepos : (0:ℝ) < (e:ℝ) := by exact_mod_cast hepos_nat
      have hΛnn : 0 ≤ vonMangoldt e := vonMangoldt_nonneg e
      have hΛle : vonMangoldt e ≤ (e:ℝ) := by
        have hlog : vonMangoldt e ≤ Real.log (e:ℝ) := vonMangoldt_le_log e
        have hlog_e : Real.log (e:ℝ) ≤ (e:ℝ) := by
          have h := Real.log_le_sub_one_of_pos hepos
          linarith
        linarith
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ vonMangoldt e / (e:ℝ))]
      rw [div_le_one hepos]
      exact hΛle
  calc (∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N),
        |vonMangoldt e / (e : ℝ)|)
      ≤ ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N), (1:ℝ) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((⌊vaughanV N⌋₊ + 1 : ℕ) : ℝ) := by
        have hcard : ((Finset.range (X + 1)).filter
            (fun e : ℕ => (e : ℝ) ≤ vaughanV N)).card ≤ ⌊vaughanV N⌋₊ + 1 := by
          by_cases hVX : vaughanV N ≤ (X : ℝ)
          · rw [filter_le_floor_eq_range (vaughanV_nonneg N) hVX, Finset.card_range]
          · push_neg at hVX
            have h1 : ((Finset.range (X + 1)).filter
                (fun e : ℕ => (e : ℝ) ≤ vaughanV N)).card ≤ X + 1 := by
              calc ((Finset.range (X + 1)).filter
                    (fun e : ℕ => (e : ℝ) ≤ vaughanV N)).card
                  ≤ (Finset.range (X + 1)).card :=
                    Finset.card_le_card (Finset.filter_subset _ _)
                _ = X + 1 := Finset.card_range _
            have h2 : X ≤ ⌊vaughanV N⌋₊ := Nat.le_floor (le_of_lt hVX)
            omega
        exact_mod_cast hcard

/-- Crude bound on the `V`-truncated von-Mangoldt sum: `|ψ_V| ≤ (⌊V⌋+1)²`. -/
lemma abs_psiTrunc_le (N X : ℕ) :
    |psiTrunc N X| ≤ (((⌊vaughanV N⌋₊ + 1 : ℕ)) : ℝ) ^ 2 := by
  have hV0 : (0:ℝ) ≤ vaughanV N := vaughanV_nonneg N
  have hVbound : ∀ e : ℕ, (e:ℝ) ≤ vaughanV N → e ≤ ⌊vaughanV N⌋₊ := fun e he =>
    Nat.le_floor he
  have hterm : ∀ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N),
      |vonMangoldt e| ≤ ((⌊vaughanV N⌋₊ + 1 : ℕ) : ℝ) := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_range] at he
    obtain ⟨hemem, heV⟩ := he
    have hΛnn : 0 ≤ vonMangoldt e := vonMangoldt_nonneg e
    rw [abs_of_nonneg hΛnn]
    have hlog : vonMangoldt e ≤ Real.log (e:ℝ) := vonMangoldt_le_log e
    have he_le : (e:ℝ) ≤ ((⌊vaughanV N⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hVbound e heV
    have h1 : vonMangoldt e ≤ (e:ℝ) := by
      by_cases he0 : e = 0
      · subst he0
        simp [vonMangoldt_zero]
      · have hepos : (0:ℝ) < (e:ℝ) := by
          have : 0 < e := Nat.pos_of_ne_zero he0
          exact_mod_cast this
        have h2 : Real.log (e:ℝ) ≤ (e:ℝ) := by
          have h := Real.log_le_sub_one_of_pos hepos
          linarith
        linarith
    have h3 : (e:ℝ) ≤ ((⌊vaughanV N⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    linarith
  unfold psiTrunc
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc (∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N),
        |vonMangoldt e|)
      ≤ ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N),
          ((⌊vaughanV N⌋₊ + 1 : ℕ) : ℝ) := Finset.sum_le_sum hterm
    _ = (((Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N)).card : ℝ)
          * ((⌊vaughanV N⌋₊ + 1 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((⌊vaughanV N⌋₊ + 1 : ℕ) : ℝ) * ((⌊vaughanV N⌋₊ + 1 : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard : ((Finset.range (X + 1)).filter
            (fun e : ℕ => (e : ℝ) ≤ vaughanV N)).card ≤ ⌊vaughanV N⌋₊ + 1 := by
          by_cases hVX : vaughanV N ≤ (X : ℝ)
          · rw [filter_le_floor_eq_range (vaughanV_nonneg N) hVX, Finset.card_range]
          · push Not at hVX
            have h1 : ((Finset.range (X + 1)).filter
                (fun e : ℕ => (e : ℝ) ≤ vaughanV N)).card ≤ X + 1 := by
              calc ((Finset.range (X + 1)).filter
                    (fun e : ℕ => (e : ℝ) ≤ vaughanV N)).card
                  ≤ (Finset.range (X + 1)).card :=
                    Finset.card_le_card (Finset.filter_subset _ _)
                _ = X + 1 := Finset.card_range _
            have h2 : X ≤ ⌊vaughanV N⌋₊ := Nat.le_floor (le_of_lt hVX)
            omega
        exact_mod_cast hcard
    _ = (((⌊vaughanV N⌋₊ + 1 : ℕ)) : ℝ) ^ 2 := by ring


/-- **Pointwise expansion** of `log((X/d)!) − S_V(⌊X/d⌋)`:
`= ⌊X/d⌋·log(X/d) − (1+A_V)·⌊X/d⌋ + err` with
`|err| ≤ C₁(1+log⌊X/d⌋) + 1 + ψ_V`. -/
lemma log_factorial_sub_SVsum_expansion (N X d : ℕ) (C₁ : ℝ) (hStir : ∀ m : ℕ, 1 ≤ m →
      |Real.log ((m.factorial : ℕ) : ℝ) - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ))|
        ≤ C₁ * (1 + Real.log (m : ℝ)))
    (hd : 1 ≤ d) (hdX : d ≤ X) :
    ∃ err : ℝ,
      Real.log (((X / d).factorial : ℕ) : ℝ) - SVsum N X (X / d)
        = ((X / d : ℕ) : ℝ) * Real.log ((X : ℝ) / (d : ℝ))
            - (1 + AVsum N X) * ((X / d : ℕ) : ℝ) + err
      ∧ |err| ≤ C₁ * (1 + Real.log ((X / d : ℕ) : ℝ)) + 1 + |psiTrunc N X| := by
  set m : ℕ := X / d with hm
  have hm1 : 1 ≤ m := Nat.div_pos hdX hd
  have hstir := hStir m hm1
  obtain ⟨ε, hεeq, hεbound⟩ : ∃ ε : ℝ,
      Real.log ((m.factorial : ℕ) : ℝ) = ((m:ℝ) * Real.log (m:ℝ) - (m:ℝ)) + ε
      ∧ |ε| ≤ C₁ * (1 + Real.log (m:ℝ)) := by
    refine ⟨Real.log ((m.factorial : ℕ) : ℝ) - ((m:ℝ) * Real.log (m:ℝ) - (m:ℝ)),
      by ring, ?_⟩
    exact hstir
  obtain ⟨η, hηeq, hηnn, hηle⟩ : ∃ η : ℝ,
      (m:ℝ) * Real.log (m:ℝ) = (m:ℝ) * Real.log ((X:ℝ)/(d:ℝ)) - η ∧ 0 ≤ η ∧ η ≤ 1 := by
    refine ⟨(m:ℝ) * Real.log ((X:ℝ)/(d:ℝ)) - (m:ℝ) * Real.log (m:ℝ), by ring, ?_, ?_⟩
    · have h := mul_log_floor_le (X := X) (d := d) hd hdX
      simp only [hm] at h ⊢
      linarith
    · have h := mul_log_div_sub_mul_log_floor_le (X := X) (d := d) hd hdX
      linarith
  obtain ⟨ρ, hρeq, hρbound⟩ : ∃ ρ : ℝ,
      SVsum N X (X / d) = (m:ℝ) * AVsum N X + ρ ∧ |ρ| ≤ |psiTrunc N X| := by
    refine ⟨SVsum N X (X / d) - (m:ℝ) * AVsum N X, by ring, ?_⟩
    have h := abs_SVsum_sub_mul_AV_le N X (X / d)
    have hnn : 0 ≤ psiTrunc N X := by
      unfold psiTrunc
      exact Finset.sum_nonneg (fun e _ => vonMangoldt_nonneg e)
    rw [abs_of_nonneg hnn]
    simpa [psiTrunc, AVsum] using h
  refine ⟨-η + ε - ρ, ?_, ?_⟩
  · rw [show Real.log (((X / d).factorial : ℕ) : ℝ) = ((m:ℝ) * Real.log (m:ℝ) - (m:ℝ)) + ε
        from hεeq]
    rw [show SVsum N X (X / d) = (m:ℝ) * AVsum N X + ρ from hρeq]
    rw [show (m:ℝ) * Real.log (m:ℝ) = (m:ℝ) * Real.log ((X:ℝ)/(d:ℝ)) - η from hηeq]
    ring
  · have hεb : |ε| ≤ C₁ * (1 + Real.log (m:ℝ)) := hεbound
    have hρb : |ρ| ≤ |psiTrunc N X| := hρbound
    have step : |-η + ε - ρ| ≤ |η| + |ε| + |ρ| := by
      have h1 := abs_add_le (-η + ε) (-ρ)
      have h2 := abs_add_le (-η) ε
      calc |-η + ε - ρ| = |(-η + ε) + (-ρ)| := by ring_nf
        _ ≤ |-η + ε| + |-ρ| := h1
        _ ≤ (|-η| + |ε|) + |-ρ| := by linarith
        _ = |η| + |ε| + |ρ| := by rw [abs_neg, abs_neg]
    have hηabs : |η| = η := abs_of_nonneg hηnn
    calc |-η + ε - ρ| ≤ |η| + |ε| + |ρ| := step
      _ ≤ η + C₁ * (1 + Real.log (m:ℝ)) + |psiTrunc N X| := by
          rw [hηabs] at *
          nlinarith [hεb, hρb, hηle, hηnn]
      _ ≤ 1 + C₁ * (1 + Real.log (m:ℝ)) + |psiTrunc N X| := by linarith
      _ = C₁ * (1 + Real.log ((X / d : ℕ) : ℝ)) + 1 + |psiTrunc N X| := by
          rw [← hm]; ring

end Goldbach
