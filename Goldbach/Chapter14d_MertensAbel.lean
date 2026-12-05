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

end Goldbach
