/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Prop 17.9 (S-weighted κ sum): proof development

The paper's Proposition 17.9 (17.12) bounds
`Σ_k κ(k) 𝔖(N+k)(N+k)/L² = o(N/L)`.

Proof outline (paper §17.4):
1. Ramanujan/Euler expansion of the singular series as a sum over squarefree odd divisors:
   `𝔖(M) = 2C₂·1_{2|M}·Σ_{d odd squarefree} 1_{d|M}/φ₂(d)`,
   where `φ₂(d) = ∏_{p|d}(p−2)`.
2. Interchange with the `k`-sum; bound the `d > P` tail.
3. Bound the `d ≤ P` main part using the weighted class-sum bound (Lemma 17.9a).

This file develops the necessary ingredients. The singular series expansion (Step 1, powerset form)
is proved here.
-/

import Goldbach.Chapter17_Ramanujan
import Goldbach.Chapter21_Synthesis
import Goldbach.Chapter18_PoleCancellation
import Goldbach.Chapter16b_MajorArcDecomp

open scoped BigOperators
open Complex Classical

namespace Goldbach

/-- `φ₂(d) = ∏_{p ∣ d} (p − 2)`, the multiplicative function with `φ₂(p) = p − 2`. -/
noncomputable def phi2 (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, ((p : ℝ) - 2)

/-- The primes `p` with `2 < p` and `p ∣ M`, as a finset. -/
def singularPrimes (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ M)

lemma singularPrimes_eq (M : ℕ) :
    singularPrimes M = (Finset.range (M + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ M) := rfl

lemma phi2_one : phi2 1 = 1 := by
  simp [phi2]

/-- The singular series, written as a sum over subsets of the primes `> 2` dividing `M`
(Euler-product expansion, `∏ (1 + 1/(p−2))`). -/
theorem singularSeries_eq_powerset_sum (M : ℕ) :
    singularSeries M =
      2 * twinPrimeConst * (if 2 ∣ M then (1 : ℝ) else 0) *
        ∑ t ∈ (singularPrimes M).powerset, (∏ p ∈ t, (1 / ((p : ℝ) - 2))) := by
  rw [singular_series_euler_product]
  change 2 * twinPrimeConst * (∏ p ∈ singularPrimes M, ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (if 2 ∣ M then (1 : ℝ) else 0) =
    2 * twinPrimeConst * (if 2 ∣ M then (1 : ℝ) else 0) *
      ∑ t ∈ (singularPrimes M).powerset, (∏ p ∈ t, (1 / ((p : ℝ) - 2)))
  have hfactor : ∀ p ∈ singularPrimes M, ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
    intro p hp
    rw [singularPrimes] at hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2.1
    have hne : ((p : ℝ) - 2) ≠ 0 := by
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      linarith
    field_simp
    ring
  have hprod : (∏ p ∈ singularPrimes M, ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
      ∑ t ∈ (singularPrimes M).powerset, (∏ p ∈ t, (1 / ((p : ℝ) - 2))) := by
    rw [Finset.prod_congr rfl hfactor]
    exact Finset.prod_one_add (s := singularPrimes M) (f := fun p : ℕ => 1 / ((p : ℝ) - 2))
  rw [hprod]
  ring

/-- `φ₂` is positive on odd numbers. -/
lemma phi2_pos {d : ℕ} (hd : Odd d) : 0 < phi2 d := by
  unfold phi2
  refine Finset.prod_pos ?_
  intro p hp
  have hp2 : 2 < p := by
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_contra h
    have hp2' : p = 2 := by
      have := hprime.two_le
      omega
    have h2dvd : 2 ∣ d := hp2' ▸ Nat.dvd_of_mem_primeFactors hp
    exact hd.not_two_dvd_nat h2dvd
  have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  linarith

/-- If a prime divides a product of primes, it equals one of the factors. -/
lemma prime_dvd_prod_primes {q : ℕ} (hq : q.Prime) {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hd : q ∣ ∏ p ∈ s, p) : ∃ p ∈ s, q = p := by
  induction s using Finset.induction with
  | empty => simp at hd; exact absurd hd hq.ne_one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha] at hd
      rcases (hq.dvd_mul.mp hd) with h | h
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        exact (Nat.prime_dvd_prime_iff_eq hq (hs a (Finset.mem_insert_self a s))).mp h
      · obtain ⟨p, hp, hqp⟩ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp)) h
        exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩

/-- A product of distinct primes is squarefree. -/
lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hdvd
  have hq_dvd : q ∣ ∏ p ∈ s, p := dvd_trans (dvd_mul_right q q) hdvd
  obtain ⟨p, hp, hqp⟩ := prime_dvd_prod_primes hq hs hq_dvd
  subst p
  have hprod : (∏ x ∈ s, x) = q * ∏ x ∈ s.erase q, x :=
    (Finset.mul_prod_erase s (fun x => x) hp).symm
  rw [hprod] at hdvd
  have hqR : q ∣ ∏ x ∈ s.erase q, x := (mul_dvd_mul_iff_left (hs q hp).ne_zero).mp hdvd
  obtain ⟨x, hx, hqx⟩ :=
    prime_dvd_prod_primes hq (fun x hx => hs x (Finset.mem_of_mem_erase hx)) hqR
  have hxmem := Finset.mem_erase.mp hx
  subst x
  exact hxmem.1 rfl

/-- A product of primes all exceeding 2 is odd. -/
lemma odd_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (h2 : ∀ p ∈ s, 2 < p) :
    Odd (∏ p ∈ s, p) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have haOdd : Odd a := (hs a (Finset.mem_insert_self a s)).odd_iff.mpr (by
        have := h2 a (Finset.mem_insert_self a s)
        omega)
      have ih' := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
        (fun p hp => h2 p (Finset.mem_insert_of_mem hp))
      exact haOdd.mul ih'

/-- Reindexing: the powerset sum over the primes `> 2` dividing `M` equals the sum over the
odd squarefree divisors of `M`, with `φ₂` in the denominator. -/
lemma powerset_sum_eq_divisor_sum (M : ℕ) (hM : 1 ≤ M) :
    (∑ t ∈ (singularPrimes M).powerset, (∏ p ∈ t, (1 / ((p : ℝ) - 2))))
      = ∑ d ∈ M.divisors.filter (fun d => Squarefree d ∧ Odd d), (1 / phi2 d) := by
  classical
  have hMpos : 0 < M := by omega
  -- membership of a prime `p ∈ singularPrimes M` in `M.primeFactors`
  have hmem : ∀ p ∈ singularPrimes M, p ∈ M.primeFactors := by
    intro p hp
    rw [singularPrimes] at hp
    obtain ⟨-, hprime, h2, hdvd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, hdvd, hMpos.ne'⟩
  refine Finset.sum_bij (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_
  · -- image: an odd squarefree divisor of `M`
    intro t ht
    have htS : t ⊆ singularPrimes M := Finset.mem_powerset.mp ht
    have hprime : ∀ p ∈ t, p.Prime := by
      intro p hp
      rw [singularPrimes] at htS
      exact (Finset.mem_filter.mp (htS hp)).2.1
    have hodd : Odd (∏ p ∈ t, p) := by
      refine odd_prod_primes hprime ?_
      intro p hp
      rw [singularPrimes] at htS
      exact (Finset.mem_filter.mp (htS hp)).2.2.1
    have hdvd : (∏ p ∈ t, p) ∣ M := by
      have hsub : t ⊆ M.primeFactors := fun p hp => hmem p (htS hp)
      have h1 : (∏ p ∈ t, p) ∣ ∏ p ∈ M.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset t M.primeFactors _ hsub
      exact h1.trans (Nat.prod_primeFactors_dvd M)
    have hsq : Squarefree (∏ p ∈ t, p) := squarefree_prod_primes hprime
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hdvd, hMpos.ne'⟩, hsq, hodd⟩
  · -- injectivity
    intro t₁ ht₁ t₂ ht₂ heq
    have hprime₁ : ∀ p ∈ t₁, p.Prime := by
      intro p hp
      rw [singularPrimes] at ht₁
      exact (Finset.mem_filter.mp (Finset.mem_powerset.mp ht₁ hp)).2.1
    have hprime₂ : ∀ p ∈ t₂, p.Prime := by
      intro p hp
      rw [singularPrimes] at ht₂
      exact (Finset.mem_filter.mp (Finset.mem_powerset.mp ht₂ hp)).2.1
    have h1 := Nat.primeFactors_prod (s := t₁) hprime₁
    have h2 := Nat.primeFactors_prod (s := t₂) hprime₂
    rw [heq] at h1
    rw [← h1, h2]
  · -- surjectivity
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, hMne⟩, hsq, hodd⟩ := hd
    refine ⟨d.primeFactors, ?_, ?_⟩
    · rw [Finset.mem_powerset, singularPrimes]
      intro p hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpdvdM : p ∣ M := hpdvd.trans hdvd
      have hp2 : 2 < p := by
        by_contra h
        have : p = 2 := by
          have := hpprime.two_le
          omega
        subst this
        exact hodd.not_two_dvd_nat hpdvd
      have hpM : p ≤ M := Nat.le_of_dvd hMpos hpdvdM
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hpprime, hp2, hpdvdM⟩
    · exact Nat.prod_primeFactors_of_squarefree hsq
  · -- value compatibility
    intro t ht
    have hprime : ∀ p ∈ t, p.Prime := by
      intro p hp
      rw [singularPrimes] at ht
      exact (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2.1
    rw [phi2, Nat.primeFactors_prod (s := t) hprime]
    rw [one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [one_div]

/-- **Step 1 of Prop 17.9** (Euler-product expansion of the singular series as a divisor sum):
for `M ≥ 1`,
`𝔖(M) = 2C₂·1_{2|M}·Σ_{d odd squarefree, d|M} 1/φ₂(d)`. -/
theorem singularSeries_eq_divisor_sum (M : ℕ) (hM : 1 ≤ M) :
    singularSeries M =
      2 * twinPrimeConst * (if 2 ∣ M then (1 : ℝ) else 0) *
        ∑ d ∈ M.divisors.filter (fun d => Squarefree d ∧ Odd d), (1 / phi2 d) := by
  rw [singularSeries_eq_powerset_sum, powerset_sum_eq_divisor_sum M hM]

/-! ## Step 2: rewriting the S-weighted κ sum as a double sum

`Sw_N = Σ_{|k|≤N} κ(k)·𝔖(N+k)(N+k)/L²`.  Reindexing `m = N+k` and inserting the divisor
expansion of `𝔖(m)` turns it into a sum over odd squarefree `d` of the weighted class sums
`Σ_{m ≡ 0 (2d)} κ(m−N)·m`. -/

/-- The summand of the S-weighted κ sum (the `RtildeSm` formula, spelled out). -/
noncomputable def SwTerm (N : ℕ) (k : ℤ) : ℝ :=
  kappa N k *
    (singularSeries ((N : ℤ) + k).toNat * ((((N : ℤ) + k).toNat : ℕ) : ℝ) / (logN N) ^ 2)

/-- Reindexed summand: `m = N + k`. -/
lemma SwTerm_sub (N m : ℕ) :
    SwTerm N ((m : ℤ) - (N : ℤ)) =
      kappa N ((m : ℤ) - (N : ℤ)) * (singularSeries m * (m : ℝ) / (logN N) ^ 2) := by
  unfold SwTerm
  have h : ((N : ℤ) + ((m : ℤ) - (N : ℤ))) = (m : ℤ) := by ring
  rw [h]
  have htoNat : ((m : ℤ)).toNat = m := by simp
  rw [htoNat]

/-- The S-weighted κ sum, reindexed as `Σ_{m=0}^{2N} κ(m−N)·𝔖(m)·m/L²`. -/
lemma symPartialSum_sw_eq_range (N : ℕ) :
    symPartialSum N (fun k => SwTerm N k)
      = (1 / (logN N) ^ 2) *
          ∑ m ∈ Finset.range (2 * N + 1),
            kappa N ((m : ℤ) - (N : ℤ)) * ((singularSeries m : ℝ) * (m : ℝ)) := by
  rw [← sum_range_sym N (fun k => SwTerm N k)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [SwTerm_sub]
  field_simp

/-- `𝔖(m)·m` with the divisor expansion inserted (valid also at `m = 0`, where both sides vanish). -/
lemma singularSeries_mul_eq (m : ℕ) :
    singularSeries m * (m : ℝ) =
      2 * twinPrimeConst * (if 2 ∣ m then (1 : ℝ) else 0) *
        (∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), (1 / phi2 d)) * (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [Nat.divisors_zero, Finset.filter_empty, Finset.sum_empty]
    simp
  · rw [singularSeries_eq_divisor_sum m (by omega)]

/-- For `m ≥ 1` divisible by `2`, the odd squarefree divisors of `m` are exactly the odd
squarefree `d ≤ N` with `2d ∣ m` (for `m ≤ 2N`). -/
lemma divisors_filter_eq {N m : ℕ} (hm : 1 ≤ m) (h2 : 2 ∣ m) (hmN : m ≤ 2 * N) :
    m.divisors.filter (fun d => Squarefree d ∧ Odd d) =
      ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
        (fun d => (2 * d) ∣ m) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range]
  constructor
  · rintro ⟨⟨hdvd, -⟩, hsq, hodd⟩
    obtain ⟨t, ht⟩ := h2
    have hcop : d.Coprime 2 := Nat.coprime_two_right.mpr hodd
    have hdt : d ∣ t := by
      have hmem : d ∣ t * 2 := by rw [mul_comm]; rw [← ht]; exact hdvd
      exact hcop.dvd_mul_right.mp hmem
    have h2d : 2 * d ∣ m := by
      rw [ht]
      exact mul_dvd_mul_left 2 hdt
    have hdN : d ≤ N := by
      have hle : 2 * d ≤ m := Nat.le_of_dvd (by omega) h2d
      omega
    exact ⟨⟨by omega, hodd, hsq⟩, h2d⟩
  · rintro ⟨⟨hdN, hodd, hsq⟩, h2d⟩
    have hdvd : d ∣ m := (show d ∣ 2 * d from dvd_mul_left d 2).trans h2d
    exact ⟨⟨hdvd, by omega⟩, hsq, hodd⟩

/-- The divisor sum of `m` rewritten over the constant index set `d ≤ N`, for `m ≥ 1`, `2 ∣ m`. -/
lemma divisor_sum_eq_constant (N m : ℕ) (hm : 1 ≤ m) (h2 : 2 ∣ m) (hmN : m ≤ 2 * N) :
    (∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), (1 / phi2 d))
      = ∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d),
          (if (2 * d) ∣ m then (1 / phi2 d) else 0) := by
  rw [← Finset.sum_filter, ← divisors_filter_eq hm h2 hmN]

/-- **Step 3 (double-sum form of Prop 17.9)**: the S-weighted κ sum equals
`(2C₂/L²)·Σ_{d odd squarefree, d≤N} (1/φ₂(d))·Σ_{m≡0 (2d), m≤2N} κ(m−N)·m`. -/
theorem Sw_eq_double_sum (N : ℕ) :
    symPartialSum N (fun k => SwTerm N k) =
      (2 * twinPrimeConst / (logN N) ^ 2) *
        ∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d),
          (1 / phi2 d) *
            (∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => (2 * d) ∣ m),
              kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ)) := by
  classical
  set C : Finset ℕ := (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d) with hC
  -- Step A: insert the divisor expansion of `𝔖(m)`
  have hstepA :
      (∑ m ∈ Finset.range (2 * N + 1),
          kappa N ((m : ℤ) - (N : ℤ)) * ((singularSeries m : ℝ) * (m : ℝ)))
        = 2 * twinPrimeConst *
            ∑ m ∈ Finset.range (2 * N + 1),
              kappa N ((m : ℤ) - (N : ℤ)) *
                ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
                  (∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), (1 / phi2 d))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [singularSeries_mul_eq]
    ring
  -- Step B: replace the `m`-dependent divisor sets by the constant index set `C`
  have hstepB :
      (∑ m ∈ Finset.range (2 * N + 1),
          kappa N ((m : ℤ) - (N : ℤ)) *
            ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
              (∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), (1 / phi2 d))))
        = ∑ m ∈ Finset.range (2 * N + 1),
            kappa N ((m : ℤ) - (N : ℤ)) *
              ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
                (∑ d ∈ C, (if (2 * d) ∣ m then (1 / phi2 d) else 0))) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases hm0 : 0 < m
    · have hm1 : 1 ≤ m := hm0
      have hmN : m ≤ 2 * N := by omega
      by_cases h2 : 2 ∣ m
      · rw [divisor_sum_eq_constant N m hm1 h2 hmN]
      · simp [if_neg h2]
    · have hmzero : m = 0 := by omega
      subst hmzero
      simp
  -- Step C: rewrite as a double sum and exchange the order
  have hstepC :
      (∑ m ∈ Finset.range (2 * N + 1),
          kappa N ((m : ℤ) - (N : ℤ)) *
            ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
              (∑ d ∈ C, (if (2 * d) ∣ m then (1 / phi2 d) else 0))))
        = ∑ d ∈ C, ∑ m ∈ Finset.range (2 * N + 1),
            kappa N ((m : ℤ) - (N : ℤ)) *
              ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
                (if (2 * d) ∣ m then (1 / phi2 d) else 0)) := by
    rw [show (∑ m ∈ Finset.range (2 * N + 1),
          kappa N ((m : ℤ) - (N : ℤ)) *
            ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
              (∑ d ∈ C, (if (2 * d) ∣ m then (1 / phi2 d) else 0))))
        = ∑ m ∈ Finset.range (2 * N + 1), ∑ d ∈ C,
            kappa N ((m : ℤ) - (N : ℤ)) *
              ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
                (if (2 * d) ∣ m then (1 / phi2 d) else 0)) from ?_]
    · exact Finset.sum_comm
    · apply Finset.sum_congr rfl
      intro m hm
      have hmul : kappa N ((m : ℤ) - (N : ℤ)) *
            ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
              (∑ d ∈ C, (if (2 * d) ∣ m then (1 / phi2 d) else 0)))
          = (kappa N ((m : ℤ) - (N : ℤ)) * ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ))) *
              (∑ d ∈ C, (if (2 * d) ∣ m then (1 / phi2 d) else 0)) := by ring
      rw [hmul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
  -- Step D: for each `d`, the `m`-sum collapses onto `2d ∣ m`
  have hstepD : ∀ d ∈ C,
      (∑ m ∈ Finset.range (2 * N + 1),
          kappa N ((m : ℤ) - (N : ℤ)) *
            ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
              (if (2 * d) ∣ m then (1 / phi2 d) else 0)))
        = (1 / phi2 d) *
            (∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => (2 * d) ∣ m),
              kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ)) := by
    intro d hd
    have hpt : ∀ m : ℕ,
        kappa N ((m : ℤ) - (N : ℤ)) *
            ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
              (if (2 * d) ∣ m then (1 / phi2 d) else 0))
          = if (2 * d) ∣ m then
              kappa N ((m : ℤ) - (N : ℤ)) *
                ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) * (1 / phi2 d)) else 0 := by
      intro m
      by_cases h : (2 * d) ∣ m <;> simp [h]
    rw [Finset.sum_congr rfl (fun m _ => hpt m), ← Finset.sum_filter]
    have hind : ∀ m ∈ (Finset.range (2 * N + 1)).filter (fun m => (2 * d) ∣ m),
        (if 2 ∣ m then (1 : ℝ) else 0) = 1 := by
      intro m hm
      have h2 : 2 ∣ m := dvd_trans (dvd_mul_right 2 d) (Finset.mem_filter.mp hm).2
      simp [h2]
    rw [show (∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => (2 * d) ∣ m),
            kappa N ((m : ℤ) - (N : ℤ)) *
              ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) * (1 / phi2 d)))
          = (1 / phi2 d) *
              (∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => (2 * d) ∣ m),
                kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ)) from by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        rw [hind m hm]
        ring]
  -- assemble
  calc symPartialSum N (fun k => SwTerm N k)
      = (1 / (logN N) ^ 2) *
          ∑ m ∈ Finset.range (2 * N + 1),
            kappa N ((m : ℤ) - (N : ℤ)) * ((singularSeries m : ℝ) * (m : ℝ)) :=
        symPartialSum_sw_eq_range N
    _ = (1 / (logN N) ^ 2) * (2 * twinPrimeConst *
          ∑ m ∈ Finset.range (2 * N + 1),
            kappa N ((m : ℤ) - (N : ℤ)) *
              ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
                (∑ d ∈ m.divisors.filter (fun d => Squarefree d ∧ Odd d), (1 / phi2 d)))) := by
        rw [hstepA]
    _ = (1 / (logN N) ^ 2) * (2 * twinPrimeConst *
          ∑ m ∈ Finset.range (2 * N + 1),
            kappa N ((m : ℤ) - (N : ℤ)) *
              ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
                (∑ d ∈ C, (if (2 * d) ∣ m then (1 / phi2 d) else 0)))) := by
        rw [hstepB]
    _ = (1 / (logN N) ^ 2) * (2 * twinPrimeConst *
          ∑ d ∈ C, ∑ m ∈ Finset.range (2 * N + 1),
            kappa N ((m : ℤ) - (N : ℤ)) *
              ((if 2 ∣ m then (1 : ℝ) else 0) * (m : ℝ) *
                (if (2 * d) ∣ m then (1 / phi2 d) else 0))) := by
        rw [hstepC]
    _ = (1 / (logN N) ^ 2) * (2 * twinPrimeConst *
          ∑ d ∈ C, (1 / phi2 d) *
            (∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => (2 * d) ∣ m),
              kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ))) := by
        rw [Finset.sum_congr rfl hstepD]
    _ = (2 * twinPrimeConst / (logN N) ^ 2) *
        ∑ d ∈ C, (1 / phi2 d) *
          (∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => (2 * d) ∣ m),
            kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ)) := by
        by_cases hL : logN N = 0
        · simp [hL]
        · field_simp [hL]
          try ring

/-! ## Step 4: distance of minor arcs from rationals (`q ≤ P`)

The class-sum bound (Lemma 17.9a) rests on the fact that on the minor arcs every reduced rational
`a/q` with `q ≤ P` stays at distance at least `Δ_q = arcHalfWidth N q` from the arcs. -/

/-- On the minor arcs, a reduced rational `a/q` with `q ≤ P` has distance at least `Δ_q`. -/
lemma arcHalfWidth_le_distToInteger_of_mem_minorArcs (N q a : ℕ) {x : ℝ}
    (hx : x ∈ minorArcs N) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ arcCutoff N) (ha : a < q)
    (hcop : Nat.Coprime a q) :
    arcHalfWidth N q ≤ distToInteger (x - (a : ℝ) / (q : ℝ)) := by
  by_contra h
  push_neg at h
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := hx.1
  have hxnot : x ∉ majorArcs N := hx.2
  apply hxnot
  rw [mem_majorArcs_iff]
  refine ⟨q, a, hq, hqP, ha, hcop, ?_⟩
  unfold majorArc
  refine ⟨hxI.1, hxI.2, ?_⟩
  have hdelta : paramDelta N q = arcHalfWidth N q := by
    unfold paramDelta paramQ arcHalfWidth
    rfl
  rw [hdelta]
  exact le_of_lt h

/-- A rational `r ∈ [0,1)` with reduced denominator `q` keeps the distance of a minor-arc point
from `x + r` above `1/(q Q)`. -/
lemma inv_mul_paramQ_le_distToInteger_add_rat (N : ℕ) {x : ℝ} (hx : x ∈ minorArcs N)
    (hP1 : 1 ≤ arcCutoff N) {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hqP : (r.den : ℝ) ≤ arcCutoff N) :
    (1 / ((r.den : ℝ) * paramQ N)) ≤ distToInteger (x + (r : ℝ)) := by
  have hqpos : 0 < r.den := r.den_pos
  have hq1 : 1 ≤ r.den := r.den_pos
  have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
  have hnum_lt : r.num < (r.den : ℤ) := Rat.num_lt_denom_iff.mpr hr1
  rcases eq_or_ne r.num 0 with hnum0 | hnumpos
  · -- r = 0 and the reduced denominator is 1
    have hr_eq : r = 0 := by
      rw [← Rat.num_div_den r, hnum0]
      simp
    have hden1 : r.den = 1 := by
      have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
      rw [hnum0] at hcop
      simpa [Nat.Coprime, Nat.gcd_zero_left] using hcop
    have hx' : x + (r : ℝ) = x - (0 : ℝ) / ((1 : ℕ) : ℝ) := by
      rw [hr_eq]; norm_num
    rw [hx']
    have harc := arcHalfWidth_le_distToInteger_of_mem_minorArcs N 1 0 hx
      (by norm_num) (by exact_mod_cast hP1) (by norm_num) (by simp : Nat.Coprime 0 1)
    calc 1 / ((r.den : ℝ) * paramQ N) = arcHalfWidth N 1 := by
          norm_num [arcHalfWidth, paramQ, hden1]
      _ ≤ _ := by simpa using harc
  · -- r > 0: write `r = a/q` with `0 < a < q` and use `a' = q - a`
    have hnum_nn : (0 : ℤ) ≤ r.num := le_of_lt (lt_of_le_of_ne hnum_nonneg (Ne.symm hnumpos))
    set a : ℕ := r.num.toNat with ha_def
    have hnum_a : (r.num : ℝ) = (a : ℝ) := by
      have h : ((a : ℤ) : ℝ) = (r.num : ℝ) := by
        rw [ha_def]
        exact_mod_cast Int.toNat_of_nonneg hnum_nn
      exact h.symm
    have ha_lt : a < r.den := by
      have h : (a : ℤ) < (r.den : ℤ) := by
        rw [ha_def]; rw [Int.toNat_of_nonneg hnum_nn]; exact hnum_lt
      exact_mod_cast h
    have ha_pos : 0 < a := by
      rw [ha_def]
      have hcast : ((r.num.toNat : ℤ)) = r.num := Int.toNat_of_nonneg hnum_nn
      omega
    have hgcd : Nat.Coprime (r.den - a) r.den := by
      rw [Nat.coprime_self_sub_left (le_of_lt ha_lt)]
      have hred : Nat.Coprime r.num.natAbs r.den := r.reduced
      have hnatAbs : r.num.natAbs = a := by
        rw [ha_def]
        have h1 : ((r.num.natAbs : ℤ)) = r.num := Int.natAbs_of_nonneg hnum_nn
        have h2 : ((r.num.toNat : ℤ)) = r.num := Int.toNat_of_nonneg hnum_nn
        have : ((r.num.natAbs : ℤ)) = ((r.num.toNat : ℤ)) := by rw [h1, h2]
        exact_mod_cast this
      rwa [hnatAbs] at hred
    have hr_cast : (r : ℝ) = (a : ℝ) / (r.den : ℝ) := by
      have h := congrArg (fun t : ℚ => (t : ℝ)) (Rat.num_div_den r)
      push_cast at h
      rw [← h, hnum_a]
    have hsplit : x + (r : ℝ) = (x - ((r.den - a : ℕ) : ℝ) / (r.den : ℝ)) + 1 := by
      rw [hr_cast]
      have hcast : ((r.den - a : ℕ) : ℝ) = (r.den : ℝ) - (a : ℝ) := by
        rw [Nat.cast_sub (le_of_lt ha_lt)]
      rw [hcast]
      have hqne : ((r.den : ℝ)) ≠ 0 := by
        have : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hqpos
        linarith
      field_simp
      ring
    rw [hsplit, distToInteger_add_one]
    have harc := arcHalfWidth_le_distToInteger_of_mem_minorArcs N r.den (r.den - a) hx
      hq1 hqP (by omega) hgcd
    calc 1 / ((r.den : ℝ) * paramQ N) = arcHalfWidth N r.den := by
          unfold arcHalfWidth paramQ
          rfl
      _ ≤ distToInteger (x - ((r.den - a : ℕ) : ℝ) / (r.den : ℝ)) := harc

/-- Minor-arc points stay away from any rational `b/m` with `m ≤ P`: the shift `b/m` moves the
nearest singularities of the mirrored "singular series" main term out of the minor arcs. -/
lemma inv_mul_paramQ_le_distToInteger_shift (N : ℕ) (hN : 0 < N) {m : ℕ} (hm : 1 ≤ m)
    (hmP : (m : ℝ) ≤ arcCutoff N) (hP1 : 1 ≤ arcCutoff N) {x : ℝ} (hx : x ∈ minorArcs N)
    {b : ℕ} (hb : b < m) :
    (1 / ((m : ℝ) * paramQ N)) ≤ distToInteger (x + (b : ℝ) / (m : ℝ)) := by
  set r : ℚ := Rat.divInt (b : ℤ) (m : ℤ) with hr
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (show 0 < m by omega)
  have hr0 : 0 ≤ r := by
    rw [hr]
    have hcast : ((Rat.divInt (b : ℤ) (m : ℤ) : ℚ) : ℝ) = (b : ℝ) / (m : ℝ) := Rat.cast_divInt _ _
    -- nonnegativity from the ℝ cast
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have : (0 : ℝ) ≤ ((Rat.divInt (b : ℤ) (m : ℤ) : ℚ) : ℝ) := by
      rw [hcast]; positivity
    exact_mod_cast this
  have hr1 : r < 1 := by
    rw [hr]
    have hcast : ((Rat.divInt (b : ℤ) (m : ℤ) : ℚ) : ℝ) = (b : ℝ) / (m : ℝ) := Rat.cast_divInt _ _
    have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hbr : (b : ℝ) < (m : ℝ) := by exact_mod_cast hb
    have : ((Rat.divInt (b : ℤ) (m : ℤ) : ℚ) : ℝ) < 1 := by
      rw [hcast, div_lt_one hmr]; exact hbr
    exact_mod_cast this
  have hden_dvd : ((r.den : ℤ) ∣ (m : ℤ)) := by
    rw [hr]
    simpa using Rat.den_dvd (b : ℤ) (m : ℤ)
  have hden_le : r.den ≤ m := Nat.le_of_dvd (show 0 < m by omega) (by exact_mod_cast hden_dvd)
  have hqP : (r.den : ℝ) ≤ arcCutoff N := le_trans (by exact_mod_cast hden_le) hmP
  have hmain := inv_mul_paramQ_le_distToInteger_add_rat N hx hP1 hr0 hr1 hqP
  have hrc : (r : ℝ) = (b : ℝ) / (m : ℝ) := by
    rw [hr]; exact Rat.cast_divInt _ _
  rw [hrc] at hmain
  have hden_leR : (r.den : ℝ) ≤ (m : ℝ) := by exact_mod_cast hden_le
  have hQpos : 0 < paramQ N := by
    unfold paramQ arcScale
    positivity
  have hdenposR : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hstep : 1 / ((m : ℝ) * paramQ N) ≤ 1 / ((r.den : ℝ) * paramQ N) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right hden_leR hQpos.le
  exact le_trans hstep hmain

/-- Triangle-inequality form of `Sw_eq_double_sum`: the proof of Prop 17.9 reduces to bounding the
weighted class sums `T_d = Σ_{m ≡ 0 (2d), m ≤ 2N} κ(m−N)·m`. -/
lemma Sw_abs_le_double_sum (N : ℕ) :
    |symPartialSum N (fun k => SwTerm N k)|
      ≤ 2 * |twinPrimeConst| / (logN N) ^ 2 *
          ∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d),
            (1 / phi2 d) *
              |∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => (2 * d) ∣ m),
                kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ)| := by
  rw [Sw_eq_double_sum, abs_mul]
  have hL2 : 0 ≤ (logN N) ^ 2 := sq_nonneg _
  have hC : |2 * twinPrimeConst / (logN N) ^ 2| = 2 * |twinPrimeConst| / (logN N) ^ 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg hL2]
  rw [hC]
  have hnonneg : 0 ≤ 2 * |twinPrimeConst| / (logN N) ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hnonneg
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro d hd
  have hphi : 0 ≤ 1 / phi2 d := by
    apply div_nonneg (by norm_num)
    rw [Finset.mem_filter] at hd
    exact le_of_lt (phi2_pos hd.2.1)
  rw [abs_mul, abs_of_nonneg hphi]

/-! ## Step 4a: Abel summation bound for weighted geometric sums

On the minor arcs the ratio `x = e(2dα)` keeps `‖1 − x‖ = 2|sin(2πdα)| ≥ 4/Q`; the weighted
sum `Σ_j j x^j` is then bounded with one factor `1/‖1−x‖` (not squared) by summation by parts. -/

/-- Abel/summation-by-parts bound: for `‖x‖ = 1`, `x ≠ 1`,
`‖Σ_{j<J} (j+1)·x^{j+1}‖ ≤ 4J/‖1−x‖`. -/
lemma abs_sum_range_succ_mul_cexp_le (J : ℕ) {x : ℂ} (hx1 : x ≠ 1) (hnorm : ‖x‖ = 1) :
    ‖∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℂ) * x ^ (j + 1)‖
      ≤ 4 * (J : ℝ) / ‖1 - x‖ := by
  have hxne : ‖1 - x‖ ≠ 0 := by
    intro h
    rw [norm_eq_zero] at h
    exact hx1 (by linear_combination -h)
  have hxne' : ‖x - 1‖ ≠ 0 := by
    simpa [norm_sub_rev] using hxne
  -- partial sums `P j = x + ⋯ + x^j`
  let P : ℕ → ℂ := fun j => ∑ i ∈ Finset.range j, x ^ (i + 1)
  have hPbound : ∀ j : ℕ, ‖P j‖ ≤ 2 / ‖1 - x‖ := by
    intro j
    have h1 : P j = x * ∑ i ∈ Finset.range j, x ^ i := by
      simp only [P]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, geom_sum_eq hx1 j]
    have hnormj : ‖x ^ j‖ = 1 := by
      rw [norm_pow, hnorm]; simp
    calc ‖x * ((x ^ j - 1) / (x - 1))‖
        = ‖x‖ * (‖x ^ j - 1‖ / ‖x - 1‖) := by
          rw [norm_mul, norm_div]
      _ ≤ 1 * ((‖x ^ j‖ + 1) / ‖x - 1‖) := by
          have hnum : ‖x ^ j - 1‖ ≤ ‖x ^ j‖ + 1 := by
            simpa using norm_sub_le (x ^ j) 1
          have hden : 0 < ‖x - 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxne')
          rw [hnorm]
          simpa [one_mul] using div_le_div_of_nonneg_right hnum hden.le
      _ = 2 / ‖1 - x‖ := by
          rw [hnormj, norm_sub_rev]
          ring
  -- summation by parts identity
  have hT : (∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℂ) * x ^ (j + 1))
      = (J : ℂ) * P J - ∑ j ∈ Finset.range J, P j := by
    induction J with
    | zero => simp [P]
    | succ n ih =>
        have hPsucc : P (n + 1) = P n + x ^ (n + 1) := by
          simp only [P, Finset.sum_range_succ]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hPsucc]
        push_cast
        ring
  rw [hT]
  have hJ : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hbound : ‖∑ j ∈ Finset.range J, P j‖ ≤ (J : ℝ) * (2 / ‖1 - x‖) := by
    calc ‖∑ j ∈ Finset.range J, P j‖ ≤ ∑ j ∈ Finset.range J, ‖P j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range J, (2 / ‖1 - x‖) := by
          apply Finset.sum_le_sum
          intro j _
          exact hPbound j
      _ = (J : ℝ) * (2 / ‖1 - x‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖(J : ℂ) * P J - ∑ j ∈ Finset.range J, P j‖
      ≤ ‖(J : ℂ) * P J‖ + ‖∑ j ∈ Finset.range J, P j‖ := norm_sub_le _ _
    _ ≤ (J : ℝ) * (2 / ‖1 - x‖) + (J : ℝ) * (2 / ‖1 - x‖) := by
        apply add_le_add
        · rw [norm_mul]
          have hJnorm : ‖(J : ℂ)‖ = (J : ℝ) := by
            rw [show (J : ℂ) = ((J : ℝ) : ℂ) by push_cast; ring]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ]
          rw [hJnorm]
          exact mul_le_mul_of_nonneg_left (hPbound J) hJ
        · exact hbound
    _ = 4 * (J : ℝ) / ‖1 - x‖ := by ring_nf

/-! ## Step 4c: the full-circle/major-arc split of the weighted class sum (paper §17.4)

Matching the manuscript's derivation of Lemma 17.9a: the weighted class sum over `m ≡ 0 (d)` is
`N·1_{d|N}` (the `k = 0` / full-circle term) minus the integral of the corresponding cosine sum over
the major arcs.  This is the exact starting point for the `≪ mQ·polylog` bound. -/

/-- The weighted cosine sum over `m ≡ 0 (d)`, `m ≤ 2N`. -/
noncomputable def classCos (N d : ℕ) (α : ℝ) : ℝ :=
  ∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => d ∣ m),
    (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α)

/-- The weighted class sum of `κ` as the minor-arc integral of its cosine sum. -/
lemma classSum_eq_integral_minor (N d : ℕ) :
    (∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => d ∣ m),
        kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ))
      = ∫ α in minorArcs N, classCos N d α := by
  classical
  set s := (Finset.range (2 * N + 1)).filter (fun m => d ∣ m) with hs
  have hmeas : MeasurableSet (minorArcs N) := by
    unfold minorArcs
    exact measurableSet_Icc.diff (majorArcs_measurable N)
  have hsub : minorArcs N ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact hx.1
  have hterm : ∀ m ∈ s, kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ)
      = ∫ α in minorArcs N, (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α) := by
    intro m hm
    have hκ : kappa N ((m : ℤ) - (N : ℤ))
        = ∫ α in minorArcs N, Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α) := by
      simpa [kappa, e_re, mul_assoc, Int.cast_sub, Int.cast_natCast] using rfl
    rw [hκ, mul_comm, ← MeasureTheory.integral_const_mul]
  have hint : ∀ m ∈ s, MeasureTheory.IntegrableOn
      (fun α : ℝ => (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α))
      (minorArcs N) := by
    intro m hm
    have hcont : Continuous (fun α : ℝ => (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α)) := by
      fun_prop
    exact (hcont.integrableOn_Icc).mono_set hsub
  calc (∑ m ∈ s, kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ))
      = ∑ m ∈ s, ∫ α in minorArcs N, (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α) :=
        Finset.sum_congr rfl hterm
    _ = ∫ α in minorArcs N, ∑ m ∈ s, (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α) := by
        rw [MeasureTheory.integral_finsetSum s hint]
    _ = ∫ α in minorArcs N, classCos N d α := by
        rw [hs]; rfl

/-- The full-circle integral of `classCos` is the `k = 0` term `N·1_{d|N}`. -/
lemma integral_Icc_classCos (N d : ℕ) :
    (∫ α in Set.Icc (0 : ℝ) 1, classCos N d α) = (N : ℝ) * (if d ∣ N then (1 : ℝ) else 0) := by
  classical
  set s := (Finset.range (2 * N + 1)).filter (fun m => d ∣ m) with hs
  have hcos_int : ∀ j : ℤ,
      (∫ α in Set.Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * (j : ℝ) * α)) = if j = 0 then (1 : ℝ) else 0 := by
    intro j
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg hj]; exact integral_cos_unit j hj
  have hint : ∀ m ∈ s, MeasureTheory.IntegrableOn
      (fun α : ℝ => (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α))
      (Set.Icc (0 : ℝ) 1) := by
    intro m hm
    have hcont : Continuous (fun α : ℝ => (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α)) := by
      fun_prop
    exact hcont.integrableOn_Icc
  have hswap : (∫ α in Set.Icc (0 : ℝ) 1, classCos N d α)
      = ∑ m ∈ s, ∫ α in Set.Icc (0 : ℝ) 1,
          (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α) := by
    rw [hs]
    exact MeasureTheory.integral_finsetSum s hint
  rw [hswap]
  have hterm : ∀ m ∈ s, (∫ α in Set.Icc (0 : ℝ) 1,
        (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α))
      = (m : ℝ) * (if m = N then (1 : ℝ) else 0) := by
    intro m hm
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hcast : (((m : ℤ) - (N : ℤ) : ℤ) : ℝ) = (m : ℝ) - (N : ℝ) := by push_cast; ring
    have h := hcos_int ((m : ℤ) - (N : ℤ))
    rw [hcast] at h
    rw [h]
    by_cases hmN : m = N
    · have hz : ((m : ℤ) - (N : ℤ)) = 0 := by rw [hmN]; simp
      rw [if_pos hz, if_pos hmN]
    · have hz : ((m : ℤ) - (N : ℤ)) ≠ 0 := by
        intro h0
        apply hmN
        have : (m : ℤ) = (N : ℤ) := by omega
        exact_mod_cast this
      rw [if_neg hz, if_neg hmN]
  rw [Finset.sum_congr rfl hterm]
  -- only the `m = N` term survives
  have hmemN : N ∈ s ↔ d ∣ N := by
    rw [hs, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hdvd⟩; exact hdvd
    · intro hdvd; exact ⟨by omega, hdvd⟩
  have hsingle : ∀ m ∈ s, (m : ℝ) * (if m = N then (1 : ℝ) else 0)
      = if m = N then (N : ℝ) else 0 := by
    intro m hm
    by_cases h : m = N
    · subst h; simp
    · rw [if_neg h, if_neg h]; ring
  rw [Finset.sum_congr rfl hsingle]
  rw [Finset.sum_ite_eq' s N (fun _ => (N : ℝ))]
  by_cases hN : N ∈ s
  · rw [if_pos hN, if_pos (hmemN.mp hN)]
    ring
  · rw [if_neg hN]
    have : ¬ d ∣ N := by simpa [hmemN] using hN
    rw [if_neg this]
    ring

/-- **Full-circle/major-arc split of the weighted class sum** (paper §17.4, the identity behind
Lemma 17.9a): the weighted class sum equals `N·1_{d|N}` minus the major-arc integral of the
cosine sum `classCos`. -/
theorem classSum_eq_fullCircle_sub_majorArc (N d : ℕ) :
    (∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => d ∣ m),
        kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ))
      = (N : ℝ) * (if d ∣ N then (1 : ℝ) else 0)
        - ∫ α in majorArcs N, classCos N d α := by
  classical
  rw [classSum_eq_integral_minor N d]
  -- split the full circle into minor + major arcs
  have hmaj : MeasurableSet (majorArcs N) := majorArcs_measurable N
  have hfull : MeasureTheory.IntegrableOn (classCos N d) (Set.Icc (0 : ℝ) 1) := by
    have hcont : Continuous (classCos N d) := by
      unfold classCos
      apply continuous_finsetSum
      intro m hm
      fun_prop
    exact hcont.integrableOn_Icc
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1, hx.2.1⟩
  have hsplit : (∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N, classCos N d α)
      = (∫ α in Set.Icc (0 : ℝ) 1, classCos N d α) - ∫ α in majorArcs N, classCos N d α :=
    MeasureTheory.setIntegral_sdiff hmaj hfull hsub
  have hminor : minorArcs N = Set.Icc (0 : ℝ) 1 \ majorArcs N := rfl
  rw [hminor, hsplit, integral_Icc_classCos]

/-! ## Step 4d: arc-by-arc evaluation of the major-arc integral of `classCos`

This is the manuscript's `majorArc` integration step inside Lemma 17.9a:
`∫_{M(q,a)} cos(2πkα) = cos(2πka/q)·sin(2πkΔ_q)/(πk)` (`majorArc_integral_cos`), summed over all
major arcs (`majorArcs_integral_eq_sum`). -/

/-- Arc-by-arc evaluation of `∫_{𝔐} classCos_d`. -/
theorem integral_majorArcs_classCos_eq_sum (N d : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ∫ α in majorArcs N, classCos N d α
      = ∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => d ∣ m),
          if m = N then (m : ℝ) * (MeasureTheory.volume (majorArcs N)).toReal
          else
            (m : ℝ) * ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
              ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * (a : ℝ) / (q : ℝ)) *
                  Real.sin (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * paramDelta N q) /
                    (Real.pi * ((m : ℝ) - (N : ℝ))) := by
  classical
  have hNpos : 0 < N := hNpos_of_hN N hN
  have hN3 : 3 ≤ N := hN3_of_hN N hN
  have hmajsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1, hx.2.1⟩
  -- interchange the finite sum with the major-arc integral
  unfold classCos
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    by_cases hmN : m = N
    · subst hmN
      rw [show (fun α : ℝ => (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (m : ℝ)) * α))
            = fun _ => (m : ℝ) by
        funext α; simp]
      simp [MeasureTheory.integral_const, MeasureTheory.measureReal_def]
      ring
    · rw [if_neg hmN, MeasureTheory.integral_const_mul]
      congr 1
      have hk : ((m : ℤ) - (N : ℤ)) ≠ 0 := by
        intro h0
        apply hmN
        have : (m : ℤ) = (N : ℤ) := by omega
        exact_mod_cast this
      have harg : ((m : ℝ) - (N : ℝ)) = ((((m : ℤ) - (N : ℤ)) : ℤ) : ℝ) := by push_cast; ring
      have hfun : (fun α : ℝ => Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α))
          = fun α : ℝ => Real.cos (2 * Real.pi * ((((m : ℤ) - (N : ℤ)) : ℤ) : ℝ) * α) := by
        funext α; rw [harg]
      rw [hfun]
      rw [majorArcs_integral_eq_sum N ((m : ℤ) - (N : ℤ)) hN]
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro a ha
      have hqpos : 0 < q := (Finset.mem_filter.mp hq).2
      have hlt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have harc := majorArc_integral_cos N q a ((m : ℤ) - (N : ℤ)) hk hNpos hqpos hlt hN3 hN
      rw [harc]
      push_cast
      ring
  · intro m hm
    have hcont : Continuous (fun α : ℝ => (m : ℝ) * Real.cos (2 * Real.pi * ((m : ℝ) - (N : ℝ)) * α)) := by
      fun_prop
    exact (hcont.integrableOn_Icc).mono_set hmajsub

/-! ## Step 4e: the Dirichlet-kernel IBP bound on arbitrary intervals at distance `1/Q` from the
integers (the paper's "distance computation" input to Lemma 17.9a).

The Chapter 18 bound `dirichlet_kernel_integral_subinterval_le Q M` is stated on subintervals of
`[1/Q, 1-1/Q]`.  For class sums one needs it on *shifted* intervals `[a,b]` whose singularities are
at integers; the shift by an integer changes the Dirichlet kernel by the sign `(-1)^(Mn-n)` only,
so the same bound applies. -/

/-- Dirichlet-kernel IBP bound on a shifted interval at distance `1/Q` from the integers:
if `[a - n, b - n] ⊆ [1/Q, 1 - 1/Q]` for some integer `n`, then
`|∫_a^b sin(πMx)/sin(πx)| ≤ 2Q/M`. -/
lemma abs_integral_sin_pi_mul_div_sin_pi_shift_le (Q : ℝ) (hQ2 : 2 < Q) (M : ℕ) (hM : 0 < M)
    {a b : ℝ} (n : ℤ) (ha : 1 / Q ≤ a - (n : ℝ)) (hb : b - (n : ℝ) ≤ 1 - 1 / Q) (hab : a ≤ b) :
    |∫ x in a..b, Real.sin (Real.pi * (M : ℝ) * x) / Real.sin (Real.pi * x)|
      ≤ 2 * Q / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hQpos : 0 < Q := by linarith
  -- the integer shift changes the integrand by the sign `c`
  set c : ℝ := (-1 : ℝ) ^ ((M : ℤ) * n) * ((-1 : ℝ) ^ n)⁻¹ with hc
  have hpt : ∀ y : ℝ,
      Real.sin (Real.pi * (M : ℝ) * (y + (n : ℝ))) / Real.sin (Real.pi * (y + (n : ℝ)))
        = c * (Real.sin (Real.pi * (M : ℝ) * y) / Real.sin (Real.pi * y)) := by
    intro y
    have hcast : ((((M : ℤ) * n : ℤ)) : ℝ) = (M : ℝ) * (n : ℝ) := by push_cast; ring
    have hsinM : Real.sin (Real.pi * (M : ℝ) * (y + (n : ℝ)))
        = (-1 : ℝ) ^ ((M : ℤ) * n) * Real.sin (Real.pi * (M : ℝ) * y) := by
      have harg : Real.pi * (M : ℝ) * (y + (n : ℝ))
          = Real.pi * (M : ℝ) * y + (((M : ℤ) * n : ℤ) : ℝ) * Real.pi := by
        rw [hcast]; ring
      rw [harg, Real.sin_add_int_mul_pi]
    have hsin1 : Real.sin (Real.pi * (y + (n : ℝ)))
        = (-1 : ℝ) ^ n * Real.sin (Real.pi * y) := by
      have harg : Real.pi * (y + (n : ℝ)) = Real.pi * y + (n : ℝ) * Real.pi := by ring
      rw [harg, Real.sin_add_int_mul_pi]
    rw [hsinM, hsin1, hc]
    field_simp
  have hcomp : (∫ y in (a - (n : ℝ))..(b - (n : ℝ)),
        Real.sin (Real.pi * (M : ℝ) * (y + (n : ℝ))) / Real.sin (Real.pi * (y + (n : ℝ))))
      = ∫ x in a..b, Real.sin (Real.pi * (M : ℝ) * x) / Real.sin (Real.pi * x) := by
    have h := intervalIntegral.integral_comp_add_right (a := a - (n : ℝ)) (b := b - (n : ℝ))
      (fun x : ℝ => Real.sin (Real.pi * (M : ℝ) * x) / Real.sin (Real.pi * x)) (n : ℝ)
    simpa [sub_eq_add_neg, add_assoc] using h
  rw [← hcomp, intervalIntegral.integral_congr (fun y _ => hpt y), intervalIntegral.integral_const_mul,
    abs_mul]
  have hc1 : |c| = 1 := by
    rw [hc, abs_mul, abs_inv, abs_zpow, abs_zpow, abs_neg, abs_one]
    simp
  rw [hc1, one_mul]
  exact dirichlet_kernel_integral_subinterval_le Q (M : ℝ) hQ2 hMpos
    (show (1 : ℝ) / Q ≤ a - (n : ℝ) from ha) (by linarith) hb

/-! ## Step 4f: Ramanujan orthogonality on an arithmetic progression

`(1/m)Σ_{b<m} e(cb/m) = 1_{m | c}` — the identity behind the manuscript's formula (2251)
`Σ_{k≡a(m)} f(k) = (1/m)Σ_b e(-ab/m) Σ_k f(k)e(kb/m)` and behind the `b`-summed estimates in
Lemma 17.9a. -/

/-- Arithmetic-progression orthogonality: `Σ_{b<m} e(cb/m) = m` if `m ∣ c`, else `0`. -/
lemma sum_range_e_div_eq (m : ℕ) (hm : 0 < m) (c : ℤ) :
    (∑ b ∈ Finset.range m, e ((c : ℝ) * (b : ℝ) / (m : ℝ)))
      = if (m : ℤ) ∣ c then (m : ℂ) else 0 := by
  have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  set x : ℂ := e ((c : ℝ) / (m : ℝ)) with hx
  have hterm : ∀ b : ℕ, e ((c : ℝ) * (b : ℝ) / (m : ℝ)) = x ^ b := by
    intro b
    have harg : (c : ℝ) * (b : ℝ) / (m : ℝ) = (b : ℝ) * ((c : ℝ) / (m : ℝ)) := by ring
    rw [harg, e_nat_mul, hx]
  have hxm : x ^ m = 1 := by
    rw [hx, ← e_nat_mul m ((c : ℝ) / (m : ℝ))]
    have harg : (m : ℝ) * ((c : ℝ) / (m : ℝ)) = (c : ℝ) := by
      field_simp
    rw [harg, e_int c]
  have hx1iff : x = 1 ↔ (m : ℤ) ∣ c := by
    constructor
    · intro hx1
      have hexp : Complex.exp (2 * Real.pi * Complex.I * (((c : ℝ) / (m : ℝ) : ℝ) : ℂ)) = 1 := by
        simpa [e, hx] using hx1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
      have h2pi_ne : (2 * Real.pi * Complex.I) ≠ 0 := by
        norm_num [Complex.I_ne_zero, Real.pi_ne_zero]
      have hcm : (c : ℝ) / (m : ℝ) = (n : ℝ) := by
        have hn' : (2 * Real.pi * Complex.I) * (((c : ℝ) / (m : ℝ) : ℝ) : ℂ)
            = (2 * Real.pi * Complex.I) * (n : ℂ) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hn
        field_simp [h2pi_ne] at hn'
        exact_mod_cast hn'
      have hmR : (m : ℝ) ≠ 0 := by positivity
      have hc : (c : ℝ) = (m : ℝ) * (n : ℝ) := by
        field_simp [hmR] at hcm
        linarith
      have hcZ : c = (m : ℤ) * n := by exact_mod_cast hc
      exact ⟨n, hcZ⟩
    · intro hdiv
      obtain ⟨t, ht⟩ := hdiv
      rw [hx]
      have harg : (c : ℝ) / (m : ℝ) = (t : ℝ) := by
        rw [ht]
        push_cast
        field_simp
      rw [harg, e_int t]
  rw [Finset.sum_congr rfl (fun b _ => hterm b)]
  by_cases hdiv : (m : ℤ) ∣ c
  · rw [if_pos hdiv]
    have hx1 : x = 1 := hx1iff.mpr hdiv
    simp [hx1]
  · rw [if_neg hdiv]
    have hxne : x ≠ 1 := fun h => hdiv (hx1iff.mp h)
    rw [geom_sum_eq hxne m, hxm]
    simp

/-! ## Step 4g: class sums as shifted Dirichlet-kernel sums (paper (2251))

For `q ≥ 1` the exponential sum over the residue class `k ≡ a (q)`, `|k| ≤ N` is the `b`-average of
shifted Dirichlet kernels `D_N(α + b/q)`: this is the finite form of the manuscript's formula (2251)
`Σ_{k≡a(m)} f(k) = (1/m)Σ_{b<m} e(−ab/m) Σ_k f(k)e(kb/m)` behind the class-sum bound of
Lemma 17.9a. -/

/-- Orthogonality step of (2251): `Σ_{b<q} e(−ab/q)·D_N(α+b/q) = q·Σ_{|k|≤N, k≡a(q)} e(kα)`. -/
lemma shift_kernel_class_sum (N q : ℕ) (hq : 0 < q) (a : ℤ) (α : ℝ) :
    (∑ b ∈ Finset.range q,
        e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) * dirichletKernel N (α + (b : ℝ) / (q : ℝ)))
      = (q : ℂ) * ∑ j ∈ Finset.range (2 * N + 1),
          if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then e (((j : ℤ) - (N : ℤ) : ℝ) * α) else 0 := by
  have hqne : (q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hq)
  -- expand each shifted Dirichlet kernel and combine the two exponentials
  have hD : ∀ b : ℕ,
      e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) * dirichletKernel N (α + (b : ℝ) / (q : ℝ))
        = ∑ j ∈ Finset.range (2 * N + 1),
            e (((j : ℤ) - (N : ℤ) : ℝ) * α) *
              e (((((j : ℤ) - (N : ℤ)) - a : ℤ) : ℝ) * ((b : ℝ) / (q : ℝ))) := by
    intro b
    unfold dirichletKernel
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hL : e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
          e (((j : ℤ) - (N : ℤ) : ℝ) * (α + (b : ℝ) / (q : ℝ)))
        = e (-((a : ℝ) * (b : ℝ) / (q : ℝ)) +
              ((j : ℤ) - (N : ℤ) : ℝ) * (α + (b : ℝ) / (q : ℝ))) := by
      rw [e_add]
    have hR : e (((j : ℤ) - (N : ℤ) : ℝ) * α) *
          e (((((j : ℤ) - (N : ℤ)) - a : ℤ) : ℝ) * ((b : ℝ) / (q : ℝ)))
        = e (((j : ℤ) - (N : ℤ) : ℝ) * α +
              (((((j : ℤ) - (N : ℤ)) - a : ℤ) : ℝ) * ((b : ℝ) / (q : ℝ)))) := by
      rw [e_add]
    rw [hL, hR]
    congr 1
    push_cast
    ring
  calc (∑ b ∈ Finset.range q,
        e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) * dirichletKernel N (α + (b : ℝ) / (q : ℝ)))
      = ∑ b ∈ Finset.range q, ∑ j ∈ Finset.range (2 * N + 1),
          e (((j : ℤ) - (N : ℤ) : ℝ) * α) *
            e (((((j : ℤ) - (N : ℤ)) - a : ℤ) : ℝ) * ((b : ℝ) / (q : ℝ))) :=
        Finset.sum_congr rfl (fun b _ => hD b)
    _ = ∑ j ∈ Finset.range (2 * N + 1), ∑ b ∈ Finset.range q,
          e (((j : ℤ) - (N : ℤ) : ℝ) * α) *
            e (((((j : ℤ) - (N : ℤ)) - a : ℤ) : ℝ) * ((b : ℝ) / (q : ℝ))) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range (2 * N + 1),
          e (((j : ℤ) - (N : ℤ) : ℝ) * α) *
            (if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a) then (q : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum]
        congr 1
        calc (∑ b ∈ Finset.range q,
                e (((((j : ℤ) - (N : ℤ)) - a : ℤ) : ℝ) * ((b : ℝ) / (q : ℝ))))
            = ∑ b ∈ Finset.range q,
                e ((((((j : ℤ) - (N : ℤ)) - a : ℤ) : ℝ)) * (b : ℝ) / (q : ℝ)) := by
              apply Finset.sum_congr rfl
              intro b _
              congr 1
              ring
          _ = if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a) then (q : ℂ) else 0 :=
              sum_range_e_div_eq q hq (((j : ℤ) - (N : ℤ)) - a)
    _ = (q : ℂ) * ∑ j ∈ Finset.range (2 * N + 1),
          if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then e (((j : ℤ) - (N : ℤ) : ℝ) * α) else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
        · simp [h, mul_comm]
        · simp [h]

/-- **Class sums as shifted Dirichlet kernels** (finite form of paper (2251)):
`Σ_{|k|≤N, k≡a (q)} e(kα) = (1/q)·Σ_{b<q} e(−ab/q)·D_N(α + b/q)`. -/
lemma class_sum_cexp_eq_shifted_kernel (N q : ℕ) (hq : 0 < q) (a : ℤ) (α : ℝ) :
    (∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then e (((j : ℤ) - (N : ℤ) : ℝ) * α) else 0)
      = (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) * dirichletKernel N (α + (b : ℝ) / (q : ℝ)) := by
  have hqne : (q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hq)
  rw [shift_kernel_class_sum N q hq a α, one_div, inv_mul_cancel_left₀ hqne]

/-! ## Step 4h: a uniform pointwise bound on `κ` from the major-arc volume

For `k ≠ 0` the full-circle integral of `cos(2πkα)` vanishes, so `κ(k) = −∫_𝔐 cos(2πkα)`; bounding
the integrand by `1` and using the major-arc measure bound of Chapter 16 gives the uniform estimate
`|κ(k)| ≤ |𝔐| ≤ 2(P+1)/Q`, which is sharper than the Ramanujan pointwise bound for `|k| ≳ N/P`. -/

/-- `|κ(k)|` is bounded by the (`toReal`) volume of the major arcs, for `k ≠ 0`. -/
lemma abs_kappa_le_majorArc_volume (N : ℕ) (k : ℤ) (hk : k ≠ 0) :
    |kappa N k| ≤ (MeasureTheory.volume (majorArcs N)).toReal := by
  have hκ : kappa N k = ∫ α in minorArcs N, Real.cos (2 * Real.pi * (k : ℝ) * α) := by
    unfold kappa
    apply MeasureTheory.setIntegral_congr_fun
    · unfold minorArcs
      exact measurableSet_Icc.diff (majorArcs_measurable N)
    · intro α _
      change (e ((k : ℝ) * α)).re = Real.cos (2 * Real.pi * (k : ℝ) * α)
      rw [e_re]
      congr 1
      ring
  rw [hκ, integral_minorArcs_eq_neg_majorArcs N k hk, abs_neg]
  have hmaj : MeasurableSet (majorArcs N) := majorArcs_measurable N
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := majorArcs_subset_Icc N
  have hcont : Continuous (fun α : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * α)) := by fun_prop
  have hint_abs : MeasureTheory.IntegrableOn
      (fun α : ℝ => |Real.cos (2 * Real.pi * (k : ℝ) * α)|) (majorArcs N) :=
    (hcont.abs.integrableOn_Icc).mono_set hsub
  have hint_one : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (majorArcs N) :=
    (continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).mono_set hsub
  calc |∫ α in majorArcs N, Real.cos (2 * Real.pi * (k : ℝ) * α)|
      ≤ ∫ α in majorArcs N, |Real.cos (2 * Real.pi * (k : ℝ) * α)| := by
        simpa using MeasureTheory.norm_integral_le_integral_norm
          (fun α : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * α))
    _ ≤ ∫ _α in majorArcs N, (1 : ℝ) := by
        apply MeasureTheory.setIntegral_mono_on hint_abs hint_one hmaj
        intro α _
        simpa using Real.abs_cos_le_one (2 * Real.pi * (k : ℝ) * α)
    _ = (MeasureTheory.volume (majorArcs N)).toReal := by
        rw [MeasureTheory.setIntegral_const]
        simp [MeasureTheory.measureReal_def]

/-- Uniform pointwise bound `|κ(k)| ≤ 2(P+1)/Q` for `k ≠ 0`. -/
lemma abs_kappa_le_two_P_div_Q (N : ℕ) (k : ℤ) (hk : k ≠ 0)
    (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    |kappa N k| ≤ 2 / paramQ N * (paramP N + 1) := by
  refine (abs_kappa_le_majorArc_volume N k hk).trans ?_
  calc (MeasureTheory.volume (majorArcs N)).toReal
      ≤ (ENNReal.ofReal (2 / paramQ N * (paramP N + 1))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_majorArcs_le N hstrict)
    _ = 2 / paramQ N * (paramP N + 1) := ENNReal.toReal_ofReal (by
        have hQ1 : (1 : ℝ) < paramQ N := paramQ_gt_one N (le_of_lt hstrict)
        have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
        positivity)

/-! ## Step 4i: the integrated form of (2251)

Integrating the class-sum identity of Step 4g over the minor arcs gives the exact `U`-quantity of
Lemma 17.9a: `Σ_{|k|≤N, k≡a(q)} ∫_𝔪 e(kα)dα = (1/q)Σ_{b<q} e(−ab/q)∫_𝔪 D_N(α+b/q)dα`. -/

/-- Integrated form of paper (2251): the minor-arc integral of the class exponential sum equals the
`b`-average of the minor-arc integrals of the shifted Dirichlet kernels. -/
lemma integral_minorArcs_class_cexp_eq (N q : ℕ) (hq : 0 < q) (a : ℤ) :
    (∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then ∫ α in minorArcs N, e (((j : ℤ) - (N : ℤ) : ℝ) * α) else 0)
      = (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            ∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (q : ℝ)) := by
  have hmeas : MeasurableSet (minorArcs N) := by
    unfold minorArcs
    exact measurableSet_Icc.diff (majorArcs_measurable N)
  have hsub : minorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => hx.1
  -- integrability of the class summands
  have hintL : ∀ j ∈ Finset.range (2 * N + 1), MeasureTheory.IntegrableOn
      (fun α : ℝ => if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
        then e (((j : ℤ) - (N : ℤ) : ℝ) * α) else 0) (minorArcs N) := by
    intro j _
    by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
    · simp only [h, if_true]
      have hcont : Continuous (fun α : ℝ => e (((j : ℤ) - (N : ℤ) : ℝ) * α)) := by
        unfold e
        fun_prop
      exact (hcont.integrableOn_Icc).mono_set hsub
    · simp only [h, if_false]
      exact MeasureTheory.integrableOn_zero
  -- integrability of the shifted Dirichlet kernels
  have hintR : ∀ b ∈ Finset.range q, MeasureTheory.IntegrableOn
      (fun α : ℝ => e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
        dirichletKernel N (α + (b : ℝ) / (q : ℝ))) (minorArcs N) := by
    intro b _
    have hcont : Continuous
        (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (q : ℝ))) := by
      exact (dirichletKernel_continuous N).comp (by fun_prop)
    have hint : MeasureTheory.IntegrableOn
        (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (q : ℝ))) (minorArcs N) :=
      (hcont.integrableOn_Icc).mono_set hsub
    exact hint.const_mul _
  calc (∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then ∫ α in minorArcs N, e (((j : ℤ) - (N : ℤ) : ℝ) * α) else 0)
      = ∫ α in minorArcs N, ∑ j ∈ Finset.range (2 * N + 1),
          if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then e (((j : ℤ) - (N : ℤ) : ℝ) * α) else 0 := by
        rw [MeasureTheory.integral_finsetSum (Finset.range (2 * N + 1)) hintL]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
        · simp [h]
        · simp [h]
    _ = ∫ α in minorArcs N, (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            dirichletKernel N (α + (b : ℝ) / (q : ℝ)) := by
        apply MeasureTheory.setIntegral_congr_fun hmeas
        intro α _
        exact class_sum_cexp_eq_shifted_kernel N q hq a α
    _ = (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            ∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (q : ℝ)) := by
        rw [MeasureTheory.integral_const_mul]
        congr 1
        rw [MeasureTheory.integral_finsetSum (Finset.range q) hintR]
        apply Finset.sum_congr rfl
        intro b _
        rw [MeasureTheory.integral_const_mul]

/-! ## Step 4j: the sine-quotient form of the Dirichlet kernel

The paper's class-sum estimate integrates `D_N` by parts, which requires the closed form
`D_N(α) = sin((2N+1)πα)/sin(πα)`.  The two half-angle identities below convert the geometric
form `e(−Nα)(1−e((2N+1)α))/(1−e α)` of `dirichletKernel_eq` into that sine quotient. -/

/-- Half-angle factorization: `1 − e(x) = −e(x/2)·2i·sin(πx)`. -/
lemma one_sub_cexp_eq (x : ℝ) :
    (1 : ℂ) - e x = (-(e (x / 2)) * (2 * Complex.I)) * ((Real.sin (Real.pi * x) : ℝ) : ℂ) := by
  have h2 : e (x / 2) * e (-(x / 2)) = 1 := by
    rw [e_add]
    have harg : x / 2 + -(x / 2) = 0 := by ring
    rw [harg]
    simp [e]
  have h1 : e (x / 2) * e (x / 2) = e x := by
    rw [e_add]
    congr 1
    ring
  have hsub : e (x / 2) - e (-(x / 2)) = (2 * Complex.I) * ((Real.sin (Real.pi * x) : ℝ) : ℂ) := by
    have h := e_sub_e_neg (x / 2)
    have harg : 2 * Real.pi * (x / 2) = Real.pi * x := by ring
    rwa [harg] at h
  calc (1 : ℂ) - e x = -(e x - 1) := by ring
    _ = -(e (x / 2) * e (x / 2) - 1) := by rw [← h1]
    _ = -(e (x / 2) * (e (x / 2) - e (-(x / 2)))) := by rw [mul_sub, h2]
    _ = -(e (x / 2) * ((2 * Complex.I) * ((Real.sin (Real.pi * x) : ℝ) : ℂ))) := by rw [hsub]
    _ = (-(e (x / 2)) * (2 * Complex.I)) * ((Real.sin (Real.pi * x) : ℝ) : ℂ) := by ring

/-- `e(y/2) − e(−y/2) = 2i·sin(πy)`. -/
lemma cexp_sub_cexp_neg_eq (y : ℝ) :
    e (y / 2) - e (-(y / 2)) = (2 * Complex.I) * ((Real.sin (Real.pi * y) : ℝ) : ℂ) := by
  have h := e_sub_e_neg (y / 2)
  have harg : 2 * Real.pi * (y / 2) = Real.pi * y := by ring
  rwa [harg] at h

/-- The Dirichlet kernel is the sine quotient `D_J(α) = sin((2J+1)πα)/sin(πα)`. -/
lemma dirichletKernel_eq_sin (J : ℕ) (α : ℝ) (hα : Real.sin (Real.pi * α) ≠ 0) :
    dirichletKernel J α =
      ((Real.sin (Real.pi * (((2 * J + 1 : ℕ) : ℝ) * α)) / Real.sin (Real.pi * α) : ℝ) : ℂ) := by
  have he : e α ≠ 1 := by
    intro h
    have h2 : Complex.exp (2 * Real.pi * Complex.I * α) = 1 := by simpa [e] using h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h2
    have h2pi : (2 * Real.pi * Complex.I) ≠ 0 := by
      norm_num [Complex.I_ne_zero, Real.pi_ne_zero]
    have hn' : (2 * Real.pi * Complex.I) * (α : ℂ) = (2 * Real.pi * Complex.I) * (n : ℂ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hn
    have hαn : α = (n : ℝ) := by
      field_simp [h2pi] at hn'
      exact_mod_cast hn'
    apply hα
    rw [hαn, show Real.pi * (n : ℝ) = (n : ℝ) * Real.pi by ring]
    exact Real.sin_int_mul_pi n
  have hsinα : ((Real.sin (Real.pi * α) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hα
  have hfac : e (-(J : ℝ) * α) *
      (e ((((2 * J + 1 : ℕ) : ℝ) * α) / 2) / e (α / 2)) = 1 := by
    rw [← e_sub, e_add]
    have harg : -(J : ℝ) * α + ((((2 * J + 1 : ℕ) : ℝ) * α) / 2 - α / 2) = 0 := by
      push_cast
      ring
    rw [harg]
    simp [e]
  have hcast : ((Real.sin (Real.pi * (((2 * J + 1 : ℕ) : ℝ) * α)) / Real.sin (Real.pi * α) : ℝ) : ℂ)
      = ((Real.sin (Real.pi * (((2 * J + 1 : ℕ) : ℝ) * α)) : ℝ) : ℂ) /
        ((Real.sin (Real.pi * α) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [dirichletKernel_eq J α he, hcast,
    one_sub_cexp_eq (((2 * J + 1 : ℕ) : ℝ) * α), one_sub_cexp_eq α]
  have hI : (2 * Complex.I) ≠ 0 := by
    simp [Complex.I_ne_zero]
  have heY : e (α / 2) ≠ 0 := by
    unfold e
    exact Complex.exp_ne_zero _
  have heY2 : e ((((2 * J + 1 : ℕ) : ℝ) * α) / 2) ≠ 0 := by
    unfold e
    exact Complex.exp_ne_zero _
  calc e (-(J : ℝ) * α) *
        ((-(e ((((2 * J + 1 : ℕ) : ℝ) * α) / 2)) * (2 * Complex.I)) *
          ((Real.sin (Real.pi * (((2 * J + 1 : ℕ) : ℝ) * α)) : ℝ) : ℂ)) /
        ((-(e (α / 2)) * (2 * Complex.I)) * ((Real.sin (Real.pi * α) : ℝ) : ℂ))
      = e (-(J : ℝ) * α) *
          (e ((((2 * J + 1 : ℕ) : ℝ) * α) / 2) / e (α / 2)) *
          ((((Real.sin (Real.pi * (((2 * J + 1 : ℕ) : ℝ) * α)) : ℝ) : ℂ)) /
            ((Real.sin (Real.pi * α) : ℝ) : ℂ)) := by
        field_simp [hI, heY, heY2, hsinα]
    _ = (((Real.sin (Real.pi * (((2 * J + 1 : ℕ) : ℝ) * α)) : ℝ) : ℂ)) /
          ((Real.sin (Real.pi * α) : ℝ) : ℂ) := by
        rw [hfac, one_mul]

/-! ## Step 4k: the Dirichlet-kernel IBP bound on intervals away from the integers

This is Chapter 18's `dirichlet_kernel_integral_subinterval_le`, transported to the closed form
`D_J(x) = sin(π(2J+1)x)/sin(πx)`, together with an additive shift `x + c` (used when integrating
`D_N(α + b/m)` over intervals of `𝔪`). -/

/-- On `[a,b] ⊆ [1/Q, 1−1/Q]`: `‖∫_a^b D_J‖ ≤ 2Q/(2J+1)`. -/
lemma norm_intervalIntegral_dirichletKernel_le (Q : ℝ) (hQ2 : 2 < Q) (J : ℕ) {a b : ℝ}
    (ha : 1 / Q ≤ a) (hab : a ≤ b) (hb : b ≤ 1 - 1 / Q) :
    ‖∫ x in a..b, dirichletKernel J x‖ ≤ 2 * Q / ((2 * J + 1 : ℕ) : ℝ) := by
  have hQpos : 0 < Q := by linarith
  have h1Q : 0 < 1 / Q := one_div_pos.mpr hQpos
  have hsin_ne : ∀ x ∈ Set.Icc a b, Real.sin (Real.pi * x) ≠ 0 := by
    intro x hx
    have hx1 : 0 < x := lt_of_lt_of_le h1Q (le_trans ha hx.1)
    have hx2 : x < 1 := lt_of_le_of_lt (le_trans hx.2 hb) (by linarith)
    have hpos : 0 < Real.sin (Real.pi * x) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · nlinarith [Real.pi_pos]
    exact ne_of_gt hpos
  have hpt : Set.EqOn (fun x : ℝ => dirichletKernel J x)
      (fun x : ℝ =>
        (((Real.sin (Real.pi * (((2 * J + 1 : ℕ) : ℝ) * x)) / Real.sin (Real.pi * x)) : ℝ) : ℂ))
      (Set.uIcc a b) := by
    intro x hx
    have hxI : x ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hx
    exact dirichletKernel_eq_sin J x (hsin_ne x hxI)
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal, Complex.norm_real]
  have harg : ∀ x : ℝ,
      Real.sin (Real.pi * (((2 * J + 1 : ℕ) : ℝ) * x)) / Real.sin (Real.pi * x)
        = Real.sin (Real.pi * ((2 * J + 1 : ℕ) : ℝ) * x) / Real.sin (Real.pi * x) := by
    intro x
    rw [show Real.pi * (((2 * J + 1 : ℕ) : ℝ) * x) = Real.pi * ((2 * J + 1 : ℕ) : ℝ) * x by ring]
  simp only [harg]
  have hM : (0 : ℝ) < ((2 * J + 1 : ℕ) : ℝ) := by positivity
  exact dirichlet_kernel_integral_subinterval_le Q ((2 * J + 1 : ℕ) : ℝ) hQ2 hM ha hab hb

/-- Shifted form: if `[a+c, b+c] ⊆ [1/Q, 1−1/Q]`, then `‖∫_a^b D_J(x+c)‖ ≤ 2Q/(2J+1)`. -/
lemma norm_intervalIntegral_dirichletKernel_shift_le (Q : ℝ) (hQ2 : 2 < Q) (J : ℕ) {a b c : ℝ}
    (ha : 1 / Q ≤ a + c) (hab : a ≤ b) (hb : b + c ≤ 1 - 1 / Q) :
    ‖∫ x in a..b, dirichletKernel J (x + c)‖ ≤ 2 * Q / ((2 * J + 1 : ℕ) : ℝ) := by
  have hcomp : (∫ x in a..b, dirichletKernel J (x + c))
      = ∫ y in a + c..b + c, dirichletKernel J y :=
    intervalIntegral.integral_comp_add_right (fun y : ℝ => dirichletKernel J y) c
  rw [hcomp]
  exact norm_intervalIntegral_dirichletKernel_le Q hQ2 J ha (by linarith) hb

/-! ## Step 4l: the geometry of the minor arcs

`𝔪` is contained in the inner interval `[1/Q, 1−1/Q]` (the strips next to `0` and `1` are covered
by the arcs of denominator `1`), and for `m ≤ P` it contains no pole of `α ↦ D_N(α + b/m)`.  These
facts are needed to integrate the shifted kernel over `𝔪` by parts. -/

/-- The minor arcs are contained in `[1/Q, 1−1/Q]`. -/
lemma minorArcs_subset_Icc_inv_paramQ (N : ℕ) (hQ2 : 2 < paramQ N) :
    minorArcs N ⊆ Set.Icc (1 / paramQ N) (1 - 1 / paramQ N) := by
  have hQpos : 0 < paramQ N := by linarith
  have h1Q : 0 < 1 / paramQ N := one_div_pos.mpr hQpos
  have hP1 : ((1 : ℕ) : ℝ) ≤ paramP N := by
    norm_num
    exact paramP_ge_one N
  have hΔ : paramDelta N 1 = 1 / paramQ N := by
    unfold paramDelta
    rw [Nat.cast_one, one_mul]
  have hsub : ∀ x : ℝ, x - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = x := by
    intro x
    norm_num
  intro x hx
  obtain ⟨⟨hx0, hx1⟩, hxnot⟩ := hx
  have hmem : ¬ x ∈ majorArc N 1 0 := fun hxm =>
    hxnot (majorArc_subset_majorArcs N 1 0 (by norm_num) hP1 (by norm_num) (by simp) hxm)
  constructor
  · by_contra h
    rw [not_le] at h
    apply hmem
    unfold majorArc
    refine ⟨hx0, hx1, ?_⟩
    rw [hΔ, hsub]
    exact le_trans (distToInteger_le_abs x) (by rw [abs_of_nonneg hx0]; exact le_of_lt h)
  · by_contra h
    rw [not_le] at h
    apply hmem
    unfold majorArc
    refine ⟨hx0, hx1, ?_⟩
    rw [hΔ, hsub]
    have hper : distToInteger x = distToInteger (x - 1) := by
      have h1 := distToInteger_add_one (x - 1)
      rwa [show x - 1 + 1 = x by ring] at h1
    have hneg : distToInteger (x - 1) = distToInteger (1 - x) := by
      rw [show x - 1 = -(1 - x) by ring, distToInteger_neg]
    have hpos : (0 : ℝ) ≤ 1 - x := by linarith
    calc distToInteger x = distToInteger (1 - x) := by rw [hper, hneg]
      _ ≤ |1 - x| := distToInteger_le_abs _
      _ = 1 - x := abs_of_nonneg hpos
      _ ≤ 1 / paramQ N := by linarith

/-- The minor arcs are `[1/Q, 1−1/Q]` minus the major arcs. -/
lemma minorArcs_eq_Icc_sdiff (N : ℕ) (hQ2 : 2 < paramQ N) :
    minorArcs N = Set.Icc (1 / paramQ N) (1 - 1 / paramQ N) \ majorArcs N := by
  have hQpos : 0 < paramQ N := by linarith
  have h1Q : 0 < 1 / paramQ N := one_div_pos.mpr hQpos
  ext x
  constructor
  · intro hx
    exact ⟨minorArcs_subset_Icc_inv_paramQ N hQ2 hx, hx.2⟩
  · rintro ⟨hxI, hxnot⟩
    refine ⟨⟨?_, ?_⟩, hxnot⟩
    · linarith [hxI.1]
    · linarith [hxI.2]

/-- For `m ≤ P`, no pole of `α ↦ D_N(α + b/m)` lies in the minor arcs: `x + b/m` is never an
integer for `x ∈ 𝔪`, `b < m ≤ P`. -/
lemma minorArcs_add_rat_ne_int (N : ℕ) (hN : 0 < N) {m : ℕ} (hm : 1 ≤ m)
    (hmP : (m : ℝ) ≤ arcCutoff N) (hP1 : 1 ≤ arcCutoff N) {x : ℝ} (hx : x ∈ minorArcs N)
    {b : ℕ} (hb : b < m) : ¬ ∃ n : ℤ, x + (b : ℝ) / (m : ℝ) = (n : ℝ) := by
  intro h
  obtain ⟨n, hn⟩ := h
  have hdist := inv_mul_paramQ_le_distToInteger_shift N hN hm hmP hP1 hx hb
  have hzero : distToInteger (x + (b : ℝ) / (m : ℝ)) = 0 := by
    rw [hn, distToInteger_intCast]
  rw [hzero] at hdist
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hQpos : 0 < paramQ N := by
    unfold paramQ arcScale
    positivity
  have hpos : 0 < 1 / ((m : ℝ) * paramQ N) := one_div_pos.mpr (by positivity)
  linarith

/-! ## Step 4m: 1-periodicity of `D_N` and the major-arc decomposition for continuous functions -/

/-- `D_N` is `1`-periodic. -/
lemma dirichletKernel_add_one (J : ℕ) (x : ℝ) : dirichletKernel J (x + 1) = dirichletKernel J x := by
  unfold dirichletKernel
  apply Finset.sum_congr rfl
  intro k _
  have harg : (((k : ℤ) - (J : ℤ) : ℝ)) * (x + 1)
      = (((k : ℤ) - (J : ℤ) : ℝ)) * x + (((k : ℤ) - (J : ℤ) : ℝ)) * 1 := by ring
  rw [harg, ← e_add, mul_one, ← Int.cast_sub, e_int, mul_one]

/-- Major-arc decomposition for a continuous function: `∫_𝔐 f = Σ_{q,a} ∫_{M(q,a)} f`. -/
lemma integral_majorArcs_eq_sum_of_continuous (N : ℕ) {f : ℝ → ℂ} (hf : Continuous f)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ∫ α in majorArcs N, f α =
      ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ α in majorArc N q a, f α := by
  let Qf := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)
  let Af := fun q => (Finset.range q).filter (fun a => Nat.Coprime a q)
  let t : Finset (ℕ × ℕ) :=
    Qf.biUnion (fun q => (Af q).map ⟨fun a => (q, a), by intro a b h; exact congrArg Prod.snd h⟩)
  let s : ℕ × ℕ → Set ℝ := fun p => majorArc N p.1 p.2
  have hs : ∀ p ∈ t, MeasurableSet (s p) := fun p _ => majorArc_measurable N p.1 p.2
  have h's : Set.Pairwise (↑t) (fun p p' => Disjoint (s p) (s p')) := by
    intro p hp p' hp' hne
    unfold t at hp hp'
    rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hp⟩
    rcases Finset.mem_map.mp hp with ⟨a, ha, hp_eq⟩
    rcases Finset.mem_biUnion.mp hp' with ⟨q', hq', hp'⟩
    rcases Finset.mem_map.mp hp' with ⟨a', ha', hp'_eq⟩
    have hp_eq' : p = (q, a) := hp_eq.symm
    have hp'_eq' : p' = (q', a') := hp'_eq.symm
    subst p
    subst p'
    dsimp [Qf] at hq hq'
    dsimp [Af] at ha ha'
    have hP_nonneg : 0 ≤ paramP N := by unfold paramP arcCutoff; positivity
    have hqP : (q : ℝ) ≤ paramP N := by
      have hqle : q ≤ Nat.floor (paramP N) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
      exact le_trans (by exact_mod_cast hqle) (Nat.floor_le hP_nonneg)
    have hq'P : (q' : ℝ) ≤ paramP N := by
      have hqle : q' ≤ Nat.floor (paramP N) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq').1)
      exact le_trans (by exact_mod_cast hqle) (Nat.floor_le hP_nonneg)
    exact major_arcs_mutually_disjoint N hN q q' a a' hqP hq'P
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp ha').1)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp ha').2 hne
  have hfi : ∀ p ∈ t, MeasureTheory.IntegrableOn f (s p) := by
    intro p _
    have h1 : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1) := hf.integrableOn_Icc
    refine h1.mono_set ?_
    intro x hx
    dsimp [s] at hx
    exact ⟨hx.1, hx.2.1⟩
  rw [show majorArcs N = ⋃ p ∈ t, s p from by
    ext x
    rw [mem_majorArcs_iff N x]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨q, a, hq1, hqP, haq, hcop, hx⟩
      refine ⟨(q, a), ?_, hx⟩
      unfold t
      rw [Finset.mem_biUnion]
      refine ⟨q, ?_, ?_⟩
      · unfold Qf
        simp [Nat.lt_succ_iff]
        have hP_nonneg : 0 ≤ paramP N := by unfold paramP arcCutoff; positivity
        exact ⟨(Nat.le_floor_iff hP_nonneg).mpr hqP, Nat.lt_of_succ_le hq1⟩
      · rw [Finset.mem_map]
        refine ⟨a, ?_, rfl⟩
        unfold Af
        simp
        exact ⟨haq, hcop⟩
    · rintro ⟨p, hp, hx⟩
      unfold t at hp
      rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hp⟩
      rcases Finset.mem_map.mp hp with ⟨a, ha, hp_eq⟩
      subst hp_eq
      dsimp [Qf] at hq
      dsimp [Af] at ha
      refine ⟨q, a, ?_, ?_, ?_, ?_, hx⟩
      · exact Nat.succ_le_of_lt (Finset.mem_filter.mp hq).2
      · have hqle : q ≤ Nat.floor (paramP N) :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
        have hP_nonneg : 0 ≤ paramP N := by unfold paramP arcCutoff; positivity
        exact le_trans (by exact_mod_cast hqle) (Nat.floor_le hP_nonneg)
      · exact Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp ha).2]
  rw [MeasureTheory.integral_biUnion_finset t hs h's hfi]
  dsimp [s]
  unfold t
  have hdisj : (Qf : Set ℕ).PairwiseDisjoint
      (fun q => (Af q).map ⟨fun a => (q, a), by intro a b h; simpa using h⟩) := by
    intro q hq q' hq' hne
    change Disjoint ((Af q).map ⟨fun a => (q, a), by intro a b h; simpa using h⟩)
      ((Af q').map ⟨fun a => (q', a), by intro a b h; simpa using h⟩)
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [Finset.mem_map] at hp hp'
    rcases hp with ⟨a, ha, hp_eq⟩
    rcases hp' with ⟨a', ha', hp'_eq⟩
    change (q, a) = p at hp_eq
    change (q', a') = p at hp'_eq
    exact hne (by
      have hpair : (q, a) = (q', a') := hp_eq.trans hp'_eq.symm
      exact congrArg (fun p : ℕ × ℕ => p.1) hpair)
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  rfl

/-- Combined pointwise bound for the Dirichlet kernel: `‖D_J(x)‖ ≤ min (2J+1) (1/|sin πx|)`.
This is the pointwise input for the near-pole estimates (case `P < m ≤ 2P`, where
`α ↦ D_N(α+b/m)` can have poles inside `𝔪`). -/
lemma dirichletKernel_norm_le_min (J : ℕ) (x : ℝ) (hx : e x ≠ 1) :
    ‖dirichletKernel J x‖ ≤
      min (((2 * J + 1 : ℕ)) : ℝ) (1 / |Real.sin (Real.pi * x)|) := by
  refine le_min ?_ (dirichletKernel_abs_le J x hx)
  unfold dirichletKernel
  calc ‖∑ k ∈ Finset.range (2 * J + 1), e ((((k : ℤ) : ℝ) - ((J : ℤ) : ℝ)) * x)‖
      ≤ ∑ k ∈ Finset.range (2 * J + 1), ‖e ((((k : ℤ) : ℝ) - ((J : ℤ) : ℝ)) * x)‖ :=
        norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (2 * J + 1), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k _
        exact norm_e_eq_one _
    _ = (((2 * J + 1 : ℕ)) : ℝ) := by simp

/-- Minor-arc decomposition for a continuous function:
`∫_𝔪 f = ∫_{[0,1]} f - Σ_{q,a} ∫_{M(q,a)} f`. -/
lemma integral_minorArcs_eq_Icc_sub_sum (N : ℕ) {f : ℝ → ℂ} (hf : Continuous f)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ∫ α in minorArcs N, f α =
      (∫ α in Set.Icc (0 : ℝ) 1, f α) -
        ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ α in majorArc N q a, f α := by
  have hmaj : MeasurableSet (majorArcs N) := majorArcs_measurable N
  have hfull : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1) := hf.integrableOn_Icc
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := majorArcs_subset_Icc N
  have hsplit : (∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N, f α)
      = (∫ α in Set.Icc (0 : ℝ) 1, f α) - ∫ α in majorArcs N, f α :=
    MeasureTheory.setIntegral_sdiff hmaj hfull hsub
  have hminor : minorArcs N = Set.Icc (0 : ℝ) 1 \ majorArcs N := rfl
  rw [hminor, hsplit, integral_majorArcs_eq_sum_of_continuous N hf hN]

/-! ## Step 4n: IBP bound on intervals at distance `≥ 1/Q` from the integers -/

/-- **Generalized IBP estimate for the Dirichlet kernel's sine form.**

If an interval `[a,b]` stays at distance `≥ 1/Q` (`Q > 2`) from the integers, then
`|∫_a^b sin(π(2N+1)x)/sin(πx) dx| ≤ 2Q/(2N+1)`.

This generalizes Chapter 18's `dirichlet_kernel_integral_subinterval_le` (formulated for the
fixed window `[1/Q, 1−1/Q]`) to arbitrary intervals, by transporting the interval into the
window with the integer shift `⌊a⌋`; this uses the `1`-periodicity of the quotient
`sin(π(2N+1)x)/sin(πx)` (`2N+1` is odd). -/
lemma intervalIntegral_dirichletKernel_sin_dist_le (N : ℕ) (Q : ℝ) (hQ2 : 2 < Q)
    {a b : ℝ} (hab : a ≤ b)
    (hdist : ∀ x ∈ Set.Icc a b, 1 / Q ≤ distToInteger x) :
    |∫ x in a..b,
        Real.sin (Real.pi * (((2 * N + 1 : ℕ) : ℝ)) * x) / Real.sin (Real.pi * x)|
      ≤ 2 * Q / ((2 * N + 1 : ℕ) : ℝ) := by
  have hQpos : 0 < Q := by linarith
  set M : ℝ := ((2 * N + 1 : ℕ) : ℝ) with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  -- periodicity under integer shifts
  have hper_int : ∀ (x : ℝ) (t : ℤ),
      Real.sin (Real.pi * M * (x + (t : ℝ))) / Real.sin (Real.pi * (x + (t : ℝ)))
        = Real.sin (Real.pi * M * x) / Real.sin (Real.pi * x) := by
    intro x t
    have hnum : Real.sin (Real.pi * M * (x + (t : ℝ)))
        = ((-1 : ℝ) ^ (t * (((2 * N + 1 : ℕ)) : ℤ))) * Real.sin (Real.pi * M * x) := by
      have harg : Real.pi * M * (x + (t : ℝ))
          = Real.pi * M * x + ((t * (((2 * N + 1 : ℕ)) : ℤ) : ℤ) : ℝ) * Real.pi := by
        rw [hMdef]; push_cast; ring
      rw [harg, Real.sin_add_int_mul_pi]
    have hden : Real.sin (Real.pi * (x + (t : ℝ)))
        = ((-1 : ℝ) ^ t) * Real.sin (Real.pi * x) := by
      have harg : Real.pi * (x + (t : ℝ)) = Real.pi * x + (t : ℝ) * Real.pi := by ring
      rw [harg, Real.sin_add_int_mul_pi]
    have hpar : ((-1 : ℝ) ^ (t * (((2 * N + 1 : ℕ)) : ℤ))) = ((-1 : ℝ) ^ t) := by
      have heven : Even (t * (((2 * N + 1 : ℕ)) : ℤ) - t) := by
        have h2 : t * (((2 * N + 1 : ℕ)) : ℤ) - t = 2 * (t * (N : ℤ)) := by
          push_cast; ring
        rw [h2]; exact ⟨t * (N : ℤ), by ring⟩
      have hunit : (t * (((2 * N + 1 : ℕ)) : ℤ)).negOnePow = t.negOnePow :=
        (Int.negOnePow_eq_iff _ _).mpr heven
      have hcast := congrArg (fun u : ℤˣ => (u : ℝ)) hunit
      rwa [Int.cast_negOnePow, Int.cast_negOnePow] at hcast
    rw [hnum, hden, hpar]
    rw [mul_div_mul_left _ _ (zpow_ne_zero t (by norm_num : (-1 : ℝ) ≠ 0))]
  -- shift the interval into the window `[1/Q, 1−1/Q]` by `⌊a⌋`
  set f : ℝ := ((⌊a⌋ : ℤ) : ℝ) with hfdef
  have hf_le : f ≤ a := by rw [hfdef]; exact Int.floor_le a
  have hf_lt : a < f + 1 := by rw [hfdef]; exact Int.lt_floor_add_one a
  have ha_nonneg : 0 ≤ a - f := by linarith
  have ha_le_one : a - f ≤ 1 := by linarith
  have hdist_a : 1 / Q ≤ distToInteger (a - f) := by
    have h1 : distToInteger (a - f) = distToInteger a := by
      rw [hfdef]
      have h := distToInteger_add_int a (-(⌊a⌋))
      simpa only [sub_eq_add_neg, Int.cast_neg] using h
    rw [h1]; exact hdist a ⟨le_rfl, hab⟩
  have hmin_a : distToInteger (a - f) = min (a - f) (1 - (a - f)) :=
    distToInteger_eq_min_sub _ ha_nonneg ha_le_one
  have ha_ge : 1 / Q ≤ a - f := by
    calc 1 / Q ≤ distToInteger (a - f) := hdist_a
      _ = min (a - f) (1 - (a - f)) := hmin_a
      _ ≤ a - f := min_le_left _ _
  have ha_1 : 1 / Q ≤ 1 - (a - f) := by
    calc 1 / Q ≤ distToInteger (a - f) := hdist_a
      _ = min (a - f) (1 - (a - f)) := hmin_a
      _ ≤ 1 - (a - f) := min_le_right _ _
  have ha_le : a - f ≤ 1 - 1 / Q := by linarith
  have hb_le : b - f ≤ 1 - 1 / Q := by
    by_contra hcon
    rw [not_le] at hcon
    rcases lt_or_ge (b - f) 1 with hlt | hge1
    · have hb_nonneg : 0 ≤ b - f := by linarith
      have hmin_b : distToInteger (b - f) = min (b - f) (1 - (b - f)) :=
        distToInteger_eq_min_sub _ hb_nonneg (le_of_lt hlt)
      have hdist_b : 1 / Q ≤ distToInteger (b - f) := by
        have h1 : distToInteger (b - f) = distToInteger b := by
          rw [hfdef]
          have h := distToInteger_add_int b (-(⌊a⌋))
          simpa only [sub_eq_add_neg, Int.cast_neg] using h
        rw [h1]; exact hdist b ⟨hab, le_rfl⟩
      have hbad : 1 / Q ≤ 1 - (b - f) := by
        calc 1 / Q ≤ distToInteger (b - f) := hdist_b
          _ = min (b - f) (1 - (b - f)) := hmin_b
          _ ≤ 1 - (b - f) := min_le_right _ _
      linarith
    · have h2Q_pos : (0 : ℝ) < 1 / (2 * Q) := by positivity
      have h2Q_lt : 1 / (2 * Q) < 1 / Q := by
        rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Q) hQpos]
        nlinarith
      have hx_left : a ≤ f + 1 - 1 / (2 * Q) := by linarith
      have hx_right : f + 1 - 1 / (2 * Q) ≤ b := by linarith
      have hx_mem : f + 1 - 1 / (2 * Q) ∈ Set.Icc a b := ⟨hx_left, hx_right⟩
      have hdist_x : 1 / Q ≤ distToInteger (f + 1 - 1 / (2 * Q)) := hdist _ hx_mem
      have hx_eq : f + 1 - 1 / (2 * Q)
          = (-(1 / (2 * Q))) + (((⌊a⌋ : ℤ) + 1 : ℤ) : ℝ) := by
        rw [hfdef]; push_cast; ring
      have hdist_eq : distToInteger (f + 1 - 1 / (2 * Q)) = 1 / (2 * Q) := by
        rw [hx_eq, distToInteger_add_int, distToInteger_neg]
        apply distToInteger_eq_self
        · positivity
        · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Q)]
          nlinarith [hQ2]
      linarith [hdist_x, hdist_eq, h2Q_lt]
  have hcore : |∫ x in a - f..b - f,
      Real.sin (Real.pi * M * x) / Real.sin (Real.pi * x)| ≤ 2 * Q / M :=
    dirichlet_kernel_integral_subinterval_le Q M hQ2 hMpos ha_ge (by linarith) hb_le
  have htrans : (∫ x in a..b, Real.sin (Real.pi * M * x) / Real.sin (Real.pi * x))
      = ∫ x in a - f..b - f, Real.sin (Real.pi * M * x) / Real.sin (Real.pi * x) := by
    have hshift : (∫ x in a - f..b - f, Real.sin (Real.pi * M * x) / Real.sin (Real.pi * x))
        = ∫ x in a - f..b - f,
            Real.sin (Real.pi * M * (x + f)) / Real.sin (Real.pi * (x + f)) := by
      apply intervalIntegral.integral_congr
      intro x _
      rw [hfdef]
      exact (hper_int x ⌊a⌋).symm
    rw [hshift, intervalIntegral.integral_comp_add_right
      (fun y => Real.sin (Real.pi * M * y) / Real.sin (Real.pi * y)) f]
    simp only [sub_add_cancel]
  have hfinal : |∫ x in a..b, Real.sin (Real.pi * M * x) / Real.sin (Real.pi * x)| ≤ 2 * Q / M := by
    rw [htrans]; exact hcore
  simpa [hMdef, hfdef] using hfinal

/-- Shifted complex form: if `[a+c, b+c]` stays at distance `≥ 1/Q` from the integers, then
`‖∫_a^b D_N(x+c) dx‖ ≤ 2Q/(2N+1)`.  This is the interval estimate used for the minor-arc
integrals of `D_N(α + b/m)` in the `U`-term of Lemma 17.9a. -/
lemma norm_intervalIntegral_dirichletKernel_shift_dist_le (N : ℕ) (Q : ℝ) (hQ2 : 2 < Q)
    {a b c : ℝ} (hab : a ≤ b)
    (hdist : ∀ x ∈ Set.Icc (a + c) (b + c), 1 / Q ≤ distToInteger x) :
    ‖∫ x in a..b, dirichletKernel N (x + c)‖ ≤ 2 * Q / ((2 * N + 1 : ℕ) : ℝ) := by
  have hcomp : (∫ x in a..b, dirichletKernel N (x + c))
      = ∫ y in a + c..b + c, dirichletKernel N y :=
    intervalIntegral.integral_comp_add_right (fun y => dirichletKernel N y) c
  rw [hcomp]
  have habc : a + c ≤ b + c := by linarith
  have hsin_ne : ∀ y ∈ Set.Icc (a + c) (b + c), Real.sin (Real.pi * y) ≠ 0 := by
    intro y hy
    have hpos : 0 < distToInteger y :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / Q) (hdist y hy)
    have hsin : 0 < |Real.sin (Real.pi * y)| := by
      have h2 := abs_sin_ge_two_mul_distToInteger y
      nlinarith
    exact (abs_pos.mp hsin)
  have hpt : Set.EqOn (fun y : ℝ => dirichletKernel N y)
      (fun y : ℝ =>
        ((Real.sin (Real.pi * (((2 * N + 1 : ℕ) : ℝ) * y)) / Real.sin (Real.pi * y) : ℝ) : ℂ))
      (Set.uIcc (a + c) (b + c)) := by
    intro y hy
    have hyI : y ∈ Set.Icc (a + c) (b + c) := by
      simpa [Set.uIcc_of_le habc] using hy
    exact dirichletKernel_eq_sin N y (hsin_ne y hyI)
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal, Complex.norm_real]
  simpa only [mul_assoc, Real.norm_eq_abs] using
    intervalIntegral_dirichletKernel_sin_dist_le N Q hQ2 habc hdist

/-! ## Step 4o: geometry of individual major arcs inside the window `[1/Q, 1−1/Q]` -/

/-- For `q ≥ 2` and `1 ≤ a < q`, a major arc of denominator `q` lies entirely inside
`[1/Q, 1−1/Q]`: the strips near `0` and `1` are covered only by the denominator-`1` arc.
Uses `Q ≥ q + 1`, which follows from `2P² ≤ N` and `q ≤ P`. -/
lemma majorArc_subset_Icc_inv_paramQ (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hq : 2 ≤ q) (hqP : (q : ℝ) ≤ paramP N) (ha1 : 1 ≤ a) (haq : a < q) :
    majorArc N q a ⊆ Set.Icc (1 / paramQ N) (1 - 1 / paramQ N) := by
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : 0 < paramP N := by linarith
  have hPgt : 1 < paramP N := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := le_trans (by nlinarith) hN
    exact paramP_gt_one N (by exact_mod_cast h2)
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast h2
  have hQpos : 0 < paramQ N := arcScale_pos N hNpos
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQgt2 : 2 < paramQ N := by linarith
  have hQ_ge : (q : ℝ) + 1 ≤ paramQ N := by linarith
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hQpos1 : (0 : ℝ) < 1 / paramQ N := one_div_pos.mpr hQpos
  have hΔpos : 0 < paramDelta N q := paramDelta_pos N q hNpos hqpos
  have hΔ_lt : paramDelta N q < 1 / (q : ℝ) := by
    rw [paramDelta, div_lt_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) * paramQ N) hqR]
    have hQ1 : (1 : ℝ) < paramQ N := by linarith
    nlinarith
  intro x hx
  obtain ⟨hx0, hx1, hdist⟩ := hx
  obtain ⟨n, hn⟩ :=
    (distToInteger_le_iff_exists (x - (a : ℝ) / (q : ℝ)) (paramDelta N q)).mp hdist
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
  have haqR : (a : ℝ) < (q : ℝ) := by exact_mod_cast haq
  have haq_low : 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ hqR hqR]
    simpa using mul_le_mul_of_nonneg_right haR hqR.le
  have haq_up : (a : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    rw [div_le_iff₀ hqR]
    have haq1 : (a : ℝ) ≤ (q : ℝ) - 1 := by
      have : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ q)
      linarith
    have hmul : (1 - 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) - 1 := by
      field_simp
    rw [hmul]
    linarith
  set y : ℝ := x - (a : ℝ) / (q : ℝ) with hydef
  have hy_low : -(1 - 1 / (q : ℝ)) ≤ y := by
    rw [hydef]; linarith
  have hy_up : y ≤ 1 - 1 / (q : ℝ) := by
    rw [hydef]; linarith
  have hn_zero : n = 0 := by
    rcases lt_trichotomy n 0 with hneg | hzero | hpos
    · -- `n ≤ -1` would force `|y - n| ≥ 1/q > Δ`
      have hnle : n ≤ -1 := by omega
      have hnR : (n : ℝ) ≤ -1 := by exact_mod_cast hnle
      have hbig : 1 / (q : ℝ) ≤ |y - n| := by
        rw [abs_of_nonneg (by linarith : 0 ≤ y - (n : ℝ))]
        linarith
      have hsmall : |y - n| < 1 / (q : ℝ) := lt_of_le_of_lt hn hΔ_lt
      linarith
    · exact hzero
    · -- `n ≥ 1` would force `|y - n| ≥ 1/q > Δ`
      have hnge : 1 ≤ n := by omega
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnge
      have hbig : 1 / (q : ℝ) ≤ |y - n| := by
        rw [abs_of_nonpos (by linarith : y - (n : ℝ) ≤ 0)]
        linarith
      have hsmall : |y - n| < 1 / (q : ℝ) := lt_of_le_of_lt hn hΔ_lt
      linarith
  have hy_abs : |y| ≤ paramDelta N q := by
    have := hn
    rw [hn_zero, Int.cast_zero, sub_zero] at this
    exact this
  constructor
  · -- lower bound `x ≥ 1/Q`
    have hx_ge : (1 : ℝ) / (q : ℝ) - paramDelta N q ≤ x := by
      rw [hydef] at hy_abs
      linarith [abs_le.mp hy_abs]
    have hstep : (1 : ℝ) / paramQ N ≤ 1 / (q : ℝ) - paramDelta N q := by
      rw [paramDelta]
      have h1 : 1 / paramQ N = (q : ℝ) / ((q : ℝ) * paramQ N) := by
        field_simp
      have h2 : 1 / (q : ℝ) - 1 / ((q : ℝ) * paramQ N)
          = (paramQ N - 1) / ((q : ℝ) * paramQ N) := by
        field_simp
      rw [h1, h2]
      exact div_le_div_of_nonneg_right (by linarith : (q : ℝ) ≤ paramQ N - 1)
        (by positivity : (0 : ℝ) ≤ (q : ℝ) * paramQ N)
    linarith
  · -- upper bound `x ≤ 1 − 1/Q`
    have hx_le : x ≤ ((a : ℝ) / (q : ℝ)) + paramDelta N q := by
      rw [hydef] at hy_abs
      linarith [abs_le.mp hy_abs]
    have hstep : ((a : ℝ) / (q : ℝ)) + paramDelta N q ≤ 1 - 1 / paramQ N := by
      have h1 : ((a : ℝ) / (q : ℝ)) + paramDelta N q ≤ (1 - 1 / (q : ℝ)) + 1 / ((q : ℝ) * paramQ N) := by
        have hΔ : paramDelta N q = 1 / ((q : ℝ) * paramQ N) := rfl
        rw [hΔ]; linarith
      have h2 : (1 - 1 / (q : ℝ)) + 1 / ((q : ℝ) * paramQ N) ≤ 1 - 1 / paramQ N := by
        have hkey : 1 / paramQ N ≤ 1 / (q : ℝ) - 1 / ((q : ℝ) * paramQ N) := by
          have h1 : 1 / paramQ N = (q : ℝ) / ((q : ℝ) * paramQ N) := by
            field_simp
          have h2 : 1 / (q : ℝ) - 1 / ((q : ℝ) * paramQ N)
              = (paramQ N - 1) / ((q : ℝ) * paramQ N) := by
            field_simp
          rw [h1, h2]
          exact div_le_div_of_nonneg_right (by linarith : (q : ℝ) ≤ paramQ N - 1)
            (by positivity : (0 : ℝ) ≤ (q : ℝ) * paramQ N)
        linarith
      linarith
    linarith

/-! ## Step 4p: distance of the rational points `a/q + b/m` from the integers -/

/-- If `a/q + b/m` is not an integer (`q, m ≥ 1`), then it is at distance at least `1/(qm)`
from the integers.  This is the arithmetic input for the per-arc estimates of the `U`-term of
Lemma 17.9a: a non-pole arc `a/q` keeps `α + b/m` at distance `≥ 1/(qm) - Δ_q ≥ 1/(2qm)`. -/
lemma inv_mul_le_distToInteger_add_rat (q m a b : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ)) :
    1 / ((q : ℝ) * (m : ℝ)) ≤ distToInteger ((a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hqm : (0 : ℝ) < (q : ℝ) * (m : ℝ) := mul_pos hqR hmR
  set y : ℝ := (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) with hydef
  have hyint : ∀ n : ℤ, y ≠ (n : ℝ) := by
    intro n h
    exact hint n (by rw [hydef]; exact h)
  have hK : ((a : ℤ) * (m : ℤ) + (b : ℤ) * (q : ℤ) : ℝ) = (q : ℝ) * (m : ℝ) * y := by
    rw [hydef]; push_cast; field_simp; try ring
  by_contra hcon
  rw [not_le] at hcon
  -- find an integer `n` with `|y - n| < 1/(qm)`
  have hmin : min (y - (Int.floor y : ℝ)) ((Int.ceil y : ℝ) - y) < 1 / ((q : ℝ) * (m : ℝ)) := by
    have h := hcon
    unfold distToInteger at h
    exact h
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |y - (n : ℝ)| < 1 / ((q : ℝ) * (m : ℝ)) := by
    rcases min_lt_iff.mp hmin with hfl | hce
    · refine ⟨Int.floor y, ?_⟩
      rw [abs_of_nonneg (by linarith [Int.floor_le y])]
      exact hfl
    · refine ⟨Int.ceil y, ?_⟩
      rw [abs_of_nonpos (by linarith [Int.le_ceil y])]
      linarith [hce]
  -- integrality: `qm·y = a m + b q` and `qm·n` are integers, and they differ by `< 1`
  have habs : |(q : ℝ) * (m : ℝ) * y - (q : ℝ) * (m : ℝ) * (n : ℝ)| < 1 := by
    calc |(q : ℝ) * (m : ℝ) * y - (q : ℝ) * (m : ℝ) * (n : ℝ)|
        = |(q : ℝ) * (m : ℝ) * (y - (n : ℝ))| := by rw [mul_sub]
      _ = |(q : ℝ) * (m : ℝ)| * |y - (n : ℝ)| := abs_mul _ _
      _ = (q : ℝ) * (m : ℝ) * |y - (n : ℝ)| := by rw [abs_of_pos hqm]
      _ < (q : ℝ) * (m : ℝ) * (1 / ((q : ℝ) * (m : ℝ))) := by gcongr
      _ = 1 := by field_simp
  have hcast2 :
      ((((a : ℤ) * (m : ℤ) + (b : ℤ) * (q : ℤ)) - ((q : ℤ) * (m : ℤ)) * n : ℤ) : ℝ)
        = (q : ℝ) * (m : ℝ) * y - (q : ℝ) * (m : ℝ) * (n : ℝ) := by
    rw [hydef]; push_cast; field_simp; try ring
  have hM : (((a : ℤ) * (m : ℤ) + (b : ℤ) * (q : ℤ)) - ((q : ℤ) * (m : ℤ)) * n : ℤ) = 0 := by
    have h1 : |((((a : ℤ) * (m : ℤ) + (b : ℤ) * (q : ℤ)) - ((q : ℤ) * (m : ℤ)) * n : ℤ) : ℝ)| < 1 := by
      rw [hcast2]; exact habs
    have h2 : |(((a : ℤ) * (m : ℤ) + (b : ℤ) * (q : ℤ)) - ((q : ℤ) * (m : ℤ)) * n)| < (1 : ℤ) := by
      rw [← Int.cast_abs, ← Int.cast_one] at h1
      exact_mod_cast h1
    have h3 := (abs_lt.mp h2).1
    have h4 := (abs_lt.mp h2).2
    omega
  have hKmul : (q : ℝ) * (m : ℝ) * y = (q : ℝ) * (m : ℝ) * (n : ℝ) := by
    have hz : ((((a : ℤ) * (m : ℤ) + (b : ℤ) * (q : ℤ)) - ((q : ℤ) * (m : ℤ)) * n : ℤ) : ℝ) = 0 := by
      rw [hM]; simp
    rw [hcast2] at hz
    linarith
  have hy : y = (n : ℝ) := mul_left_cancel₀ (ne_of_gt hqm) hKmul
  exact hyint n hy

/-- **Non-pole arcs keep the shifted point away from the integers.**  If the arc centre
`a/q + b/m` is not an integer and `m ≤ P`, then for every `α` in the major arc `M(q,a)`,
`α + b/m` is at distance `≥ 1/(2qm)` from the integers.  Together with the shifted IBP
estimate this bounds `∫_{M(q,a)} D_N(α+b/m) dα` by `4qm/(2N+1)`. -/
lemma inv_mul_le_distToInteger_majorArc_shift (N q a m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q)
    (hm : 1 ≤ m) (hmP : (m : ℝ) ≤ paramP N)
    (hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ)) :
    ∀ x ∈ majorArc N q a,
      1 / (2 * ((q : ℝ) * (m : ℝ))) ≤ distToInteger (x + (b : ℝ) / (m : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : 0 < paramP N := by linarith
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast h2
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQ2m : 2 * (m : ℝ) ≤ paramQ N := by linarith
  have hcenter : 1 / ((q : ℝ) * (m : ℝ)) ≤
      distToInteger ((a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ)) :=
    inv_mul_le_distToInteger_add_rat q m a b (by omega) hm hint
  have hQpos : 0 < paramQ N := by linarith [hQ2P, hPpos]
  have hqm_pos : (0 : ℝ) < (q : ℝ) * (m : ℝ) := mul_pos hqR hmR
  have hΔle : paramDelta N q ≤ 1 / (2 * ((q : ℝ) * (m : ℝ))) := by
    rw [paramDelta]
    rw [div_le_div_iff₀ (mul_pos hqR hQpos) (by linarith : (0 : ℝ) < 2 * ((q : ℝ) * (m : ℝ)))]
    have hmul := mul_le_mul_of_nonneg_left hQ2m hqR.le
    nlinarith [hmul]
  intro x hx
  obtain ⟨hx0, hx1, hxarc⟩ := hx
  have hsum := distToInteger_add_le (x + (b : ℝ) / (m : ℝ))
    ((a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) - (x + (b : ℝ) / (m : ℝ)))
  have hx_eq : x + (b : ℝ) / (m : ℝ)
      + ((a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) - (x + (b : ℝ) / (m : ℝ)))
      = (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) := by ring
  have hx_eq2 : (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) - (x + (b : ℝ) / (m : ℝ))
      = -(x - (a : ℝ) / (q : ℝ)) := by ring
  rw [hx_eq, hx_eq2, distToInteger_neg] at hsum
  have hsplit : 1 / (2 * ((q : ℝ) * (m : ℝ)))
      = 1 / ((q : ℝ) * (m : ℝ)) - 1 / (2 * ((q : ℝ) * (m : ℝ))) := by
    field_simp
    ring
  set A : ℝ := 1 / ((q : ℝ) * (m : ℝ)) with hA
  set B : ℝ := 1 / (2 * ((q : ℝ) * (m : ℝ))) with hB
  have hc : A ≤ distToInteger ((a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ)) := by
    rw [hA]; exact hcenter
  have hΔ' : paramDelta N q ≤ B := by rw [hB]; exact hΔle
  have hsp : B = A - B := by rw [hA, hB]; exact hsplit
  linarith [hc, hΔ', hxarc, hsum, hsp]

/-! ## Step 4q: uniqueness of the pole arc -/


lemma inv_mul_le_distToInteger_majorArc_shift_of_Q2 (N q a m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q)
    (hm : 1 ≤ m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N)
    (hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ)) :
    ∀ x ∈ majorArc N q a,
      1 / (2 * ((q : ℝ) * (m : ℝ))) ≤ distToInteger (x + (b : ℝ) / (m : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : 0 < paramP N := by linarith
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast h2
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hcenter : 1 / ((q : ℝ) * (m : ℝ)) ≤
      distToInteger ((a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ)) :=
    inv_mul_le_distToInteger_add_rat q m a b (by omega) hm hint
  have hQpos : 0 < paramQ N := by linarith [hQ2P, hPpos]
  have hqm_pos : (0 : ℝ) < (q : ℝ) * (m : ℝ) := mul_pos hqR hmR
  have hΔle : paramDelta N q ≤ 1 / (2 * ((q : ℝ) * (m : ℝ))) := by
    rw [paramDelta]
    rw [div_le_div_iff₀ (mul_pos hqR hQpos) (by linarith : (0 : ℝ) < 2 * ((q : ℝ) * (m : ℝ)))]
    have hmul := mul_le_mul_of_nonneg_left hQ2m hqR.le
    nlinarith [hmul]
  intro x hx
  obtain ⟨hx0, hx1, hxarc⟩ := hx
  have hsum := distToInteger_add_le (x + (b : ℝ) / (m : ℝ))
    ((a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) - (x + (b : ℝ) / (m : ℝ)))
  have hx_eq : x + (b : ℝ) / (m : ℝ)
      + ((a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) - (x + (b : ℝ) / (m : ℝ)))
      = (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) := by ring
  have hx_eq2 : (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) - (x + (b : ℝ) / (m : ℝ))
      = -(x - (a : ℝ) / (q : ℝ)) := by ring
  rw [hx_eq, hx_eq2, distToInteger_neg] at hsum
  have hsplit : 1 / (2 * ((q : ℝ) * (m : ℝ)))
      = 1 / ((q : ℝ) * (m : ℝ)) - 1 / (2 * ((q : ℝ) * (m : ℝ))) := by
    field_simp
    ring
  set A : ℝ := 1 / ((q : ℝ) * (m : ℝ)) with hA
  set B : ℝ := 1 / (2 * ((q : ℝ) * (m : ℝ))) with hB
  have hc : A ≤ distToInteger ((a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ)) := by
    rw [hA]; exact hcenter
  have hΔ' : paramDelta N q ≤ B := by rw [hB]; exact hΔle
  have hsp : B = A - B := by rw [hA, hB]; exact hsplit
  linarith [hc, hΔ', hxarc, hsum, hsp]

/-! ## Step 4q: uniqueness of the pole arc -/


/-- **Uniqueness of the integer representation.**  If two reduced fractions `a/q`, `a'/q'`
(with `0 ≤ a < q`, `0 ≤ a' < q'`) shifted by the same rational `b/m` are both integers, then
they are equal: `q = q'` and `a = a'`.  (In particular at most one major arc centre of the form
`a/q + b/m` can be an integer, i.e. there is at most one *pole arc*.) -/
lemma add_rat_int_unique (m b : ℕ) (hm : 1 ≤ m) {q a q' a' : ℕ} {n n' : ℤ}
    (hq : 1 ≤ q) (hq' : 1 ≤ q') (haq : a < q) (ha'q' : a' < q')
    (hcop : Nat.Coprime a q) (hcop' : Nat.Coprime a' q')
    (h : (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) = (n : ℝ))
    (h' : (a' : ℝ) / (q' : ℝ) + (b : ℝ) / (m : ℝ) = (n' : ℝ)) :
    q = q' ∧ a = a' := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'
  have haq0 : 0 ≤ (a : ℝ) / (q : ℝ) := by positivity
  have haq1 : (a : ℝ) / (q : ℝ) < 1 := by
    rw [div_lt_one hqR]; exact_mod_cast haq
  have ha'q'0 : 0 ≤ (a' : ℝ) / (q' : ℝ) := by positivity
  have ha'q'1 : (a' : ℝ) / (q' : ℝ) < 1 := by
    rw [div_lt_one hq'R]; exact_mod_cast ha'q'
  -- `n - n' = a/q - a'/q'` lies in `(-1,1)`
  have hnsub : (n : ℝ) - (n' : ℝ) = (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) := by
    linarith [h, h']
  have hbound : |(n : ℝ) - (n' : ℝ)| < 1 := by
    rw [hnsub, abs_lt]
    constructor <;> linarith
  have hnn : n = n' := by
    have h1 : |((n - n' : ℤ) : ℝ)| < 1 := by
      push_cast
      simpa using hbound
    have h2 : |(n - n' : ℤ)| < (1 : ℤ) := by
      rw [← Int.cast_abs, ← Int.cast_one] at h1
      exact_mod_cast h1
    have h3 := (abs_lt.mp h2).1
    have h4 := (abs_lt.mp h2).2
    omega
  -- equal fractions, hence cross-multiplication
  have haq_eq : (a : ℝ) / (q : ℝ) = (a' : ℝ) / (q' : ℝ) := by
    have h0 : (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) = 0 := by
      rw [← hnsub, hnn]; simp
    linarith
  have hcrossR : (a : ℝ) * (q' : ℝ) = (a' : ℝ) * (q : ℝ) := by
    rw [div_eq_div_iff (ne_of_gt hqR) (ne_of_gt hq'R)] at haq_eq
    exact haq_eq
  have hcross : a * q' = a' * q := by exact_mod_cast hcrossR
  -- coprimality forces `q ∣ q'` and `q' ∣ q`
  have hdvd : q ∣ q' := by
    have hmul : q ∣ a * q' := by
      rw [hcross]; exact dvd_mul_left q a'
    exact (hcop.symm).dvd_of_dvd_mul_left hmul
  have hdvd' : q' ∣ q := by
    have hmul : q' ∣ a' * q := by
      rw [← hcross]; exact dvd_mul_left q' a
    exact (hcop'.symm).dvd_of_dvd_mul_left hmul
  have hqq' : q = q' := Nat.dvd_antisymm hdvd hdvd'
  refine ⟨hqq', ?_⟩
  rw [hqq'] at hcross
  exact Nat.mul_right_cancel (by omega : 0 < q') hcross


/-! ## Step 4r: the pole `p = 1 - b/m` in gcd form -/

/-- Reduced denominator of the pole `p = 1 - b/m`: `m / gcd(b,m)`. -/
noncomputable def poleDen (m b : ℕ) : ℕ := m / Nat.gcd b m

/-- Reduced numerator of the pole `p = 1 - b/m`: `m / gcd(b,m) - b / gcd(b,m)`. -/
noncomputable def poleNum (m b : ℕ) : ℕ := m / Nat.gcd b m - b / Nat.gcd b m

/-- The pole denominator is positive (for `m ≥ 1`). -/
lemma poleDen_pos (m b : ℕ) (hm : 0 < m) : 0 < poleDen m b := by
  unfold poleDen
  set g := Nat.gcd b m with hgdef
  have hgM : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right b m)
  rcases Nat.eq_zero_or_pos (m / g) with h | h
  · rw [h, mul_zero] at hgM; omega
  · exact h

/-- Position of the pole: for `1 ≤ b < m` the reduced fraction `poleNum/poleDen` is a
proper fraction in `(0,1)`. -/
lemma poleNum_pos_lt (m b : ℕ) (hb : 1 ≤ b) (hbm : b < m) :
    0 < poleNum m b ∧ poleNum m b < poleDen m b := by
  set g := Nat.gcd b m with hgdef
  have hm0 : 0 < m := by omega
  have hgB : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b m)
  have hgM : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right b m)
  have hBpos : 0 < b / g := by
    rcases Nat.eq_zero_or_pos (b / g) with h | h
    · rw [h, mul_zero] at hgB; omega
    · exact h
  have hMpos : 0 < m / g := by
    rcases Nat.eq_zero_or_pos (m / g) with h | h
    · rw [h, mul_zero] at hgM; omega
    · exact h
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, zero_mul] at hgM; omega
    · exact h
  have hBM : b / g < m / g := by
    have h2 : g * (b / g) < g * (m / g) := by rw [hgB, hgM]; exact hbm
    exact (Nat.mul_lt_mul_left hgpos).mp h2
  constructor
  · unfold poleNum
    exact Nat.sub_pos_of_lt hBM
  · unfold poleNum poleDen
    exact Nat.sub_lt hMpos hBpos

/-- The reduced fraction `poleNum/poleDen` together with `b/m` makes one:
`poleNum/poleDen + b/m = 1`. -/
lemma poleNum_div_poleDen_add (m b : ℕ) (hb : 1 ≤ b) (hbm : b < m) :
    (poleNum m b : ℝ) / (poleDen m b : ℝ) + (b : ℝ) / (m : ℝ) = 1 := by
  set g := Nat.gcd b m with hgdef
  have hm0 : 0 < m := by omega
  have hgB : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b m)
  have hgM : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right b m)
  have hBpos : 0 < b / g := by
    rcases Nat.eq_zero_or_pos (b / g) with h | h
    · rw [h, mul_zero] at hgB; omega
    · exact h
  have hMpos : 0 < m / g := by
    rcases Nat.eq_zero_or_pos (m / g) with h | h
    · rw [h, mul_zero] at hgM; omega
    · exact h
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, zero_mul] at hgM; omega
    · exact h
  have hBM : b / g < m / g := by
    have h2 : g * (b / g) < g * (m / g) := by rw [hgB, hgM]; exact hbm
    exact (Nat.mul_lt_mul_left hgpos).mp h2
  have hle : b / g ≤ m / g := le_of_lt hBM
  have hnum : (poleNum m b : ℝ) = ((m / g : ℕ) : ℝ) - ((b / g : ℕ) : ℝ) := by
    unfold poleNum
    rw [← hgdef, Nat.cast_sub hle]
  have hden : (poleDen m b : ℝ) = ((m / g : ℕ) : ℝ) := by
    unfold poleDen
    rw [← hgdef]
  have hbeq : (b : ℝ) = (g : ℝ) * ((b / g : ℕ) : ℝ) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hgB
    rw [Nat.cast_mul] at h
    exact h.symm
  have hmeq : (m : ℝ) = (g : ℝ) * ((m / g : ℕ) : ℝ) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hgM
    rw [Nat.cast_mul] at h
    exact h.symm
  rw [hnum, hden, hbeq, hmeq]
  have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hgpos)
  have hMne : ((m / g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hMpos)
  field_simp
  ring

/-- `poleNum` and `poleDen` are coprime. -/
lemma poleDen_coprime (m b : ℕ) (hb : 1 ≤ b) (hbm : b < m) :
    Nat.Coprime (poleNum m b) (poleDen m b) := by
  set g := Nat.gcd b m with hgdef
  have hm0 : 0 < m := by omega
  have hgM : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right b m)
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, zero_mul] at hgM; omega
    · exact h
  have hBM : b / g ≤ m / g := Nat.div_le_div_right (le_of_lt hbm)
  have hcop0 : Nat.Coprime (b / g) (m / g) := by
    have h := Nat.coprime_div_gcd_div_gcd (m := b) (n := m) hgpos
    simpa [hgdef] using h
  unfold poleNum poleDen
  exact (Nat.coprime_self_sub_left hBM).mpr hcop0

/-- **The pole arc.**  For `1 ≤ b < m`, a major-arc centre `a/q + b/m` (with `a/q` reduced,
`0 ≤ a < q`) is an integer **iff** `(q, a) = (poleDen m b, poleNum m b)`; in other words the
unique pole arc is `M(poleDen m b, poleNum m b)`, whose centre is `1 - b/m`. -/
lemma majorArc_center_int_iff_pole (m b : ℕ) (hb : 1 ≤ b) (hbm : b < m)
    {q a : ℕ} (hq : 1 ≤ q) (haq : a < q) (hcop : Nat.Coprime a q) :
    (∃ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) = (n : ℝ)) ↔
      (q = poleDen m b ∧ a = poleNum m b) := by
  have hm0 : 0 < m := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hp := poleNum_pos_lt m b hb hbm
  have hcop' := poleDen_coprime m b hb hbm
  have hid : (poleNum m b : ℝ) / (poleDen m b : ℝ) + (b : ℝ) / (m : ℝ) = 1 :=
    poleNum_div_poleDen_add m b hb hbm
  constructor
  · rintro ⟨n, hn⟩
    exact add_rat_int_unique m b (by omega) hq (poleDen_pos m b hm0) haq hp.2 hcop hcop'
      (n := n) (n' := 1) hn (by push_cast; exact hid)
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, by simpa using hid⟩

/-- **Left pole-free piece.**  On `[1/Q, p - Δ_{q₀}]` (where `p = 1 - b/m` is the pole and
`q₀ = poleDen m b`), the shifted point `α + b/m` stays at distance `≥ Δ_{q₀} = 1/(q₀Q)`
from the integers.  This is one of the two pieces whose integral is estimated by the shifted
IBP bound. -/
lemma pole_left_distToInteger_ge (N m b : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hmP : (m : ℝ) ≤ paramP N) {x : ℝ}
    (hx : x ∈ Set.Icc (1 / paramQ N)
      (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))) :
    1 / ((poleDen m b : ℝ) * paramQ N) ≤ distToInteger (x + (b : ℝ) / (m : ℝ)) := by
  have hm0 : 0 < m := by omega
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hPpos : 0 < paramP N := by linarith [paramP_ge_one N]
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hQ2m : 2 * (m : ℝ) ≤ paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq0R : (0 : ℝ) < (poleDen m b : ℝ) := by exact_mod_cast hq0
  have hq0_one : (1 : ℝ) ≤ (poleDen m b : ℝ) := by exact_mod_cast hq0
  set Δ : ℝ := 1 / ((poleDen m b : ℝ) * paramQ N) with hΔdef
  have hΔparam : paramDelta N (poleDen m b) = Δ := rfl
  -- pole identities
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_pos : 0 < (b : ℝ) / (m : ℝ) :=
    div_pos (by exact_mod_cast (by omega : 0 < b)) hmR
  have hbm_le : (b : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [div_le_iff₀ hmR]
    have hb1 : (b : ℝ) ≤ (m : ℝ) - 1 := by
      have h2 : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m)
      linarith
    have hmul : (1 - 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) - 1 := by field_simp
    rw [hmul]; linarith
  have hp_ge : 1 / (m : ℝ) ≤ poleNum m b / (poleDen m b : ℝ) := by
    rw [hp_eq]; linarith
  -- Δ is tiny
  have hΔleQ : Δ ≤ 1 / paramQ N := by
    rw [hΔdef]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N) hQpos]
    nlinarith [hq0_one, hQpos]
  have hΔle2m : Δ ≤ 1 / (2 * (m : ℝ)) := by
    rw [hΔdef]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith [hQ2m, hq0R, hmR]
  have hΔhalf : Δ ≤ 1 / 2 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have h2m : (2 : ℝ) ≤ 2 * (m : ℝ) := by linarith
    calc Δ ≤ 1 / (2 * (m : ℝ)) := hΔle2m
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ)) (by norm_num : (0 : ℝ) < 2)]
          linarith
  -- `1/m - 1/Q ≥ Δ`
  have hkey : Δ ≤ 1 / (m : ℝ) - 1 / paramQ N := by
    rw [hΔdef]
    have hone : 1 / (m : ℝ) - 1 / paramQ N = (paramQ N - (m : ℝ)) / ((m : ℝ) * paramQ N) := by
      field_simp
    rw [hone]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < (m : ℝ) * paramQ N)]
    have hQm : (m : ℝ) ≤ paramQ N - (m : ℝ) := by linarith [hQ2m]
    have h1 : (m : ℝ) ≤ (paramQ N - (m : ℝ)) * (poleDen m b : ℝ) := by
      have h2 : (paramQ N - (m : ℝ)) * 1 ≤ (paramQ N - (m : ℝ)) * (poleDen m b : ℝ) :=
        mul_le_mul_of_nonneg_left hq0_one (by linarith)
      linarith
    nlinarith [h1, hQpos, hmR]
  have hQm_le : (1 : ℝ) / paramQ N ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ hQpos hmR]
    linarith
  -- the endpoints
  have hy1_0 : 0 ≤ 1 / paramQ N + (b : ℝ) / (m : ℝ) := by positivity
  have hy1_1 : 1 / paramQ N + (b : ℝ) / (m : ℝ) ≤ 1 := by nlinarith [hQm_le, hbm_le]
  have hy2_0 : 0 ≤ 1 - Δ := by linarith [hΔhalf]
  have hy2_1 : 1 - Δ ≤ 1 := by
    have hΔ0 : 0 ≤ Δ := by rw [hΔdef]; positivity
    linarith
  -- `x + b/m` sits between the two endpoints and inside `[0,1]`
  have hx0 : 0 ≤ x + (b : ℝ) / (m : ℝ) := by
    have h1 : (0 : ℝ) < 1 / paramQ N := by positivity
    linarith [hx.1, hbm_pos]
  have hx1 : x + (b : ℝ) / (m : ℝ) ≤ 1 := by
    have h1 : x ≤ (1 - (b : ℝ) / (m : ℝ)) - Δ := by
      rw [hΔparam, hp_eq] at hx
      exact hx.2
    linarith
  rw [distToInteger_eq_min_sub _ hx0 hx1]
  apply le_min
  · -- `Δ ≤ x + b/m`
    linarith [hx.1, hΔleQ]
  · -- `Δ ≤ 1 - (x + b/m)`
    have h1 : x ≤ (1 - (b : ℝ) / (m : ℝ)) - Δ := by
      rw [hΔparam, hp_eq] at hx
      exact hx.2
    linarith

lemma pole_left_distToInteger_ge_of_Q2 (N m b : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) {x : ℝ}
    (hx : x ∈ Set.Icc (1 / paramQ N)
      (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))) :
    1 / ((poleDen m b : ℝ) * paramQ N) ≤ distToInteger (x + (b : ℝ) / (m : ℝ)) := by
  have hm0 : 0 < m := by omega
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hPpos : 0 < paramP N := by linarith [paramP_ge_one N]
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq0R : (0 : ℝ) < (poleDen m b : ℝ) := by exact_mod_cast hq0
  have hq0_one : (1 : ℝ) ≤ (poleDen m b : ℝ) := by exact_mod_cast hq0
  set Δ : ℝ := 1 / ((poleDen m b : ℝ) * paramQ N) with hΔdef
  have hΔparam : paramDelta N (poleDen m b) = Δ := rfl
  -- pole identities
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_pos : 0 < (b : ℝ) / (m : ℝ) :=
    div_pos (by exact_mod_cast (by omega : 0 < b)) hmR
  have hbm_le : (b : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [div_le_iff₀ hmR]
    have hb1 : (b : ℝ) ≤ (m : ℝ) - 1 := by
      have h2 : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m)
      linarith
    have hmul : (1 - 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) - 1 := by field_simp
    rw [hmul]; linarith
  have hp_ge : 1 / (m : ℝ) ≤ poleNum m b / (poleDen m b : ℝ) := by
    rw [hp_eq]; linarith
  -- Δ is tiny
  have hΔleQ : Δ ≤ 1 / paramQ N := by
    rw [hΔdef]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N) hQpos]
    nlinarith [hq0_one, hQpos]
  have hΔle2m : Δ ≤ 1 / (2 * (m : ℝ)) := by
    rw [hΔdef]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith [hQ2m, hq0R, hmR]
  have hΔhalf : Δ ≤ 1 / 2 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have h2m : (2 : ℝ) ≤ 2 * (m : ℝ) := by linarith
    calc Δ ≤ 1 / (2 * (m : ℝ)) := hΔle2m
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ)) (by norm_num : (0 : ℝ) < 2)]
          linarith
  -- `1/m - 1/Q ≥ Δ`
  have hkey : Δ ≤ 1 / (m : ℝ) - 1 / paramQ N := by
    rw [hΔdef]
    have hone : 1 / (m : ℝ) - 1 / paramQ N = (paramQ N - (m : ℝ)) / ((m : ℝ) * paramQ N) := by
      field_simp
    rw [hone]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < (m : ℝ) * paramQ N)]
    have hQm : (m : ℝ) ≤ paramQ N - (m : ℝ) := by linarith [hQ2m]
    have h1 : (m : ℝ) ≤ (paramQ N - (m : ℝ)) * (poleDen m b : ℝ) := by
      have h2 : (paramQ N - (m : ℝ)) * 1 ≤ (paramQ N - (m : ℝ)) * (poleDen m b : ℝ) :=
        mul_le_mul_of_nonneg_left hq0_one (by linarith)
      linarith
    nlinarith [h1, hQpos, hmR]
  have hQm_le : (1 : ℝ) / paramQ N ≤ 1 / (m : ℝ) := by
    rw [div_le_div_iff₀ hQpos hmR]
    linarith
  -- the endpoints
  have hy1_0 : 0 ≤ 1 / paramQ N + (b : ℝ) / (m : ℝ) := by positivity
  have hy1_1 : 1 / paramQ N + (b : ℝ) / (m : ℝ) ≤ 1 := by nlinarith [hQm_le, hbm_le]
  have hy2_0 : 0 ≤ 1 - Δ := by linarith [hΔhalf]
  have hy2_1 : 1 - Δ ≤ 1 := by
    have hΔ0 : 0 ≤ Δ := by rw [hΔdef]; positivity
    linarith
  -- `x + b/m` sits between the two endpoints and inside `[0,1]`
  have hx0 : 0 ≤ x + (b : ℝ) / (m : ℝ) := by
    have h1 : (0 : ℝ) < 1 / paramQ N := by positivity
    linarith [hx.1, hbm_pos]
  have hx1 : x + (b : ℝ) / (m : ℝ) ≤ 1 := by
    have h1 : x ≤ (1 - (b : ℝ) / (m : ℝ)) - Δ := by
      rw [hΔparam, hp_eq] at hx
      exact hx.2
    linarith
  rw [distToInteger_eq_min_sub _ hx0 hx1]
  apply le_min
  · -- `Δ ≤ x + b/m`
    linarith [hx.1, hΔleQ]
  · -- `Δ ≤ 1 - (x + b/m)`
    have h1 : x ≤ (1 - (b : ℝ) / (m : ℝ)) - Δ := by
      rw [hΔparam, hp_eq] at hx
      exact hx.2
    linarith

/-- **Right pole-free piece.**  On `[p + Δ_{q₀}, 1 − 1/Q]` (where `p = 1 − b/m` is the pole and
`q₀ = poleDen m b`), the shifted point `α + b/m` stays at distance `≥ Δ_{q₀} = 1/(q₀Q)`
from the integers.  Together with `pole_left_distToInteger_ge` this covers the two pole-free
pieces of the `U`-term decomposition of Lemma 17.9a (the pole arc itself cancels against the
`∫_{[1/Q,1−1/Q]}` term). -/
lemma pole_right_distToInteger_ge (N m b : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hmP : (m : ℝ) ≤ paramP N) {x : ℝ}
    (hx : x ∈ Set.Icc (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))
      (1 - 1 / paramQ N)) :
    1 / ((poleDen m b : ℝ) * paramQ N) ≤ distToInteger (x + (b : ℝ) / (m : ℝ)) := by
  have hm0 : 0 < m := by omega
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hPpos : 0 < paramP N := by linarith [paramP_ge_one N]
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hQ2m : 2 * (m : ℝ) ≤ paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq0R : (0 : ℝ) < (poleDen m b : ℝ) := by exact_mod_cast hq0
  have hq0_one : (1 : ℝ) ≤ (poleDen m b : ℝ) := by exact_mod_cast hq0
  set Δ : ℝ := 1 / ((poleDen m b : ℝ) * paramQ N) with hΔdef
  have hΔparam : paramDelta N (poleDen m b) = Δ := rfl
  have hΔ0 : 0 ≤ Δ := by rw [hΔdef]; positivity
  have hΔ2m : Δ ≤ 1 / (2 * (m : ℝ)) := by
    rw [hΔdef]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith [hQ2m, hq0R, hmR]
  have hΔ1m : Δ ≤ 1 / (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have h2m : (2 : ℝ) ≤ 2 * (m : ℝ) := by linarith
    calc Δ ≤ 1 / (2 * (m : ℝ)) := hΔ2m
      _ ≤ 1 / (m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ)) hmR]
          linarith
  -- pole identities
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_le : (b : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [div_le_iff₀ hmR]
    have hb1 : (b : ℝ) ≤ (m : ℝ) - 1 := by
      have h2 : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m)
      linarith
    have hmul : (1 - 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) - 1 := by field_simp
    rw [hmul]; linarith
  have hp_ge : 1 / (m : ℝ) ≤ poleNum m b / (poleDen m b : ℝ) := by
    rw [hp_eq]; linarith [hbm_le]
  -- transform the hypothesis once
  rw [hΔparam, hp_eq] at hx
  -- the shifted point minus one
  have hz_ge : Δ ≤ x + (b : ℝ) / (m : ℝ) - 1 := by linarith [hx.1]
  have hz_le1 : x + (b : ℝ) / (m : ℝ) - 1 ≤ 1 := by
    have hm_inv_pos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    have hQinv_pos : (0 : ℝ) < 1 / paramQ N := by positivity
    linarith [hx.2, hbm_le, hm_inv_pos, hQinv_pos]
  have hz_0 : 0 ≤ x + (b : ℝ) / (m : ℝ) - 1 := le_trans hΔ0 hz_ge
  -- `1`-periodicity reduces the window to `(0,1)`
  have hdist_eq : distToInteger (x + (b : ℝ) / (m : ℝ))
      = distToInteger (x + (b : ℝ) / (m : ℝ) - 1) := by
    have h := distToInteger_add_int (x + (b : ℝ) / (m : ℝ) - 1) 1
    rw [show x + (b : ℝ) / (m : ℝ) - 1 + ((1 : ℤ) : ℝ) = x + (b : ℝ) / (m : ℝ) from by
      push_cast; ring] at h
    exact h
  rw [hdist_eq, distToInteger_eq_min_sub _ hz_0 hz_le1]
  apply le_min
  · exact hz_ge
  · -- `Δ ≤ 1 − (x + b/m − 1)`: here `1/Q + 1/m ≥ Δ`
    have hQpos1 : (0 : ℝ) < 1 / paramQ N := by positivity
    linarith [hx.2, hbm_le, hΔ1m, hQpos1]

lemma pole_right_distToInteger_ge_of_Q2 (N m b : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) {x : ℝ}
    (hx : x ∈ Set.Icc (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))
      (1 - 1 / paramQ N)) :
    1 / ((poleDen m b : ℝ) * paramQ N) ≤ distToInteger (x + (b : ℝ) / (m : ℝ)) := by
  have hm0 : 0 < m := by omega
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hPpos : 0 < paramP N := by linarith [paramP_ge_one N]
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq0R : (0 : ℝ) < (poleDen m b : ℝ) := by exact_mod_cast hq0
  have hq0_one : (1 : ℝ) ≤ (poleDen m b : ℝ) := by exact_mod_cast hq0
  set Δ : ℝ := 1 / ((poleDen m b : ℝ) * paramQ N) with hΔdef
  have hΔparam : paramDelta N (poleDen m b) = Δ := rfl
  have hΔ0 : 0 ≤ Δ := by rw [hΔdef]; positivity
  have hΔ2m : Δ ≤ 1 / (2 * (m : ℝ)) := by
    rw [hΔdef]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith [hQ2m, hq0R, hmR]
  have hΔ1m : Δ ≤ 1 / (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
    have h2m : (2 : ℝ) ≤ 2 * (m : ℝ) := by linarith
    calc Δ ≤ 1 / (2 * (m : ℝ)) := hΔ2m
      _ ≤ 1 / (m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ)) hmR]
          linarith
  -- pole identities
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_le : (b : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [div_le_iff₀ hmR]
    have hb1 : (b : ℝ) ≤ (m : ℝ) - 1 := by
      have h2 : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m)
      linarith
    have hmul : (1 - 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) - 1 := by field_simp
    rw [hmul]; linarith
  have hp_ge : 1 / (m : ℝ) ≤ poleNum m b / (poleDen m b : ℝ) := by
    rw [hp_eq]; linarith [hbm_le]
  -- transform the hypothesis once
  rw [hΔparam, hp_eq] at hx
  -- the shifted point minus one
  have hz_ge : Δ ≤ x + (b : ℝ) / (m : ℝ) - 1 := by linarith [hx.1]
  have hz_le1 : x + (b : ℝ) / (m : ℝ) - 1 ≤ 1 := by
    have hm_inv_pos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    have hQinv_pos : (0 : ℝ) < 1 / paramQ N := by positivity
    linarith [hx.2, hbm_le, hm_inv_pos, hQinv_pos]
  have hz_0 : 0 ≤ x + (b : ℝ) / (m : ℝ) - 1 := le_trans hΔ0 hz_ge
  -- `1`-periodicity reduces the window to `(0,1)`
  have hdist_eq : distToInteger (x + (b : ℝ) / (m : ℝ))
      = distToInteger (x + (b : ℝ) / (m : ℝ) - 1) := by
    have h := distToInteger_add_int (x + (b : ℝ) / (m : ℝ) - 1) 1
    rw [show x + (b : ℝ) / (m : ℝ) - 1 + ((1 : ℤ) : ℝ) = x + (b : ℝ) / (m : ℝ) from by
      push_cast; ring] at h
    exact h
  rw [hdist_eq, distToInteger_eq_min_sub _ hz_0 hz_le1]
  apply le_min
  · exact hz_ge
  · -- `Δ ≤ 1 − (x + b/m − 1)`: here `1/Q + 1/m ≥ Δ`
    have hQpos1 : (0 : ℝ) < 1 / paramQ N := by positivity
    linarith [hx.2, hbm_le, hΔ1m, hQpos1]
/-- The shifted Dirichlet kernel has total integral `1` over any interval of length `1`:
`∫_0^1 D_N(α + c) dα = 1`.  This is the `k = 0` Fourier coefficient and the source of the
constant `1` that the pole arc cancels in the `U`-term decomposition of Lemma 17.9a. -/
lemma intervalIntegral_dirichletKernel_shift_one (N : ℕ) (c : ℝ) :
    ∫ α in (0 : ℝ)..1, dirichletKernel N (α + c) = 1 := by
  have hper : Function.Periodic (fun u : ℝ => dirichletKernel N u) 1 :=
    dirichletKernel_add_one N
  have hshift : (∫ α in (0 : ℝ)..1, dirichletKernel N (α + c))
      = ∫ u in c..c + 1, dirichletKernel N u := by
    have h := intervalIntegral.integral_comp_add_right
      (f := fun u : ℝ => dirichletKernel N u) (a := (0 : ℝ)) (b := 1) c
    rw [show (0 : ℝ) + c = c from zero_add c,
      show (1 : ℝ) + c = c + 1 from by ring] at h
    exact h
  rw [hshift, hper.intervalIntegral_add_eq c 0, zero_add]
  exact dirichletKernel_integral N
/-- **Minor-arc decomposition with the denominator-`1` arc absorbed.**
For a continuous `1`-periodic `f`:
`∫_𝔪 f = ∫_{1/Q}^{1−1/Q} f − Σ_{q≤P, q≥2} Σ_{(a,q)=1} ∫_{M(q,a)} f`.

The denominator-`1` arc is `M(1,0) = [0,1/Q] ∪ [1−1/Q,1]`, the complement of the window
`[1/Q,1−1/Q]` inside `[0,1]`, so its integral cancels against the full-window integral.  This is
the first step of the arc-by-arc `U`-term decomposition of Lemma 17.9a. -/
lemma integral_minorArcs_eq_Icc_inv_paramQ_sub_sum (N : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hP2 : 2 ≤ paramP N) (hP4 : (paramP N) ^ 4 ≤ (N : ℝ))
    {f : ℝ → ℂ} (hf : Continuous f) (hper : ∀ x : ℝ, f (x + 1) = f x) :
    ∫ α in minorArcs N, f α =
      (∫ α in (1 / paramQ N)..(1 - 1 / paramQ N), f α) -
        ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ∫ α in majorArc N q a, f α := by
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0 : ℝ) < paramP N := by linarith
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast h2
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQ2 : 2 < paramQ N := by linarith
  have hQpos : 0 < paramQ N := by linarith
  have hstrict : 2 * paramP N * paramP N < (N : ℝ) := by
    have hP2sq : (2 : ℝ) < paramP N * paramP N := by nlinarith [hP2, hPpos]
    have hsq : 2 * paramP N * paramP N < (paramP N) ^ 4 := by
      have h1 : 2 * paramP N * paramP N = 2 * (paramP N * paramP N) := by ring
      have h2 : (paramP N) ^ 4 = (paramP N * paramP N) * (paramP N * paramP N) := by ring
      have h3 : 2 * (paramP N * paramP N) < (paramP N * paramP N) * (paramP N * paramP N) := by
        have hpos : (0 : ℝ) < paramP N * paramP N := by positivity
        nlinarith [hP2sq, hpos]
      rw [h1, h2]
      exact h3
    exact lt_of_lt_of_le hsq hP4
  have hΔpos : 0 < paramDelta N 1 := paramDelta_one_pos N hN
  have hΔhalf : paramDelta N 1 < 1 / 2 := paramDelta_one_lt_half N hN hstrict
  have hΔeq : paramDelta N 1 = 1 / paramQ N := paramDelta_one_eq N
  have hInt : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hf.intervalIntegrable a b
  let Qf : Finset ℕ := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)
  let Af : ℕ → Finset ℕ := fun q => (Finset.range q).filter (fun a => Nat.Coprime a q)
  -- the denominator-`1` entry belongs to the sum
  have hQ1 : 1 ∈ Qf := by
    have hfloor : 1 ≤ Nat.floor (paramP N) := by
      apply Nat.le_floor
      simpa using hP1
    simp only [Qf, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hfloor, by norm_num⟩
  -- Step 1: the general minor-arc decomposition
  have h1 : ∫ α in minorArcs N, f α =
      (∫ α in Set.Icc (0 : ℝ) 1, f α) - ∑ q ∈ Qf, ∑ a ∈ Af q, ∫ α in majorArc N q a, f α :=
    integral_minorArcs_eq_Icc_sub_sum N hf hN
  have hIcc01 : (∫ α in Set.Icc (0 : ℝ) 1, f α) = ∫ α in (0 : ℝ)..1, f α :=
    (interval_integral_eq_setIntegral_Icc' 0 1 (by norm_num) f).symm
  -- Step 2: split the `q = 1` term off
  have hsum_split : (∑ q ∈ Qf, ∑ a ∈ Af q, ∫ α in majorArc N q a, f α)
      = (∫ α in majorArc N 1 0, f α)
        + ∑ q ∈ Qf.filter (fun q => 2 ≤ q), ∑ a ∈ Af q, ∫ α in majorArc N q a, f α := by
    rw [← Finset.add_sum_erase Qf (fun q => ∑ a ∈ Af q, ∫ α in majorArc N q a, f α) hQ1]
    congr 1
    · have hA1 : Af 1 = {0} := by
        ext a
        simp only [Af, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨ha, -⟩
          omega
        · intro h
          rw [h]
          exact ⟨by norm_num, Nat.coprime_one_right 0⟩
      rw [hA1, Finset.sum_singleton]
    · congr 1
      ext q
      simp only [Qf, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      omega
  -- Step 3: the integral over the denominator-`1` arc
  have hmaj1 : (∫ α in majorArc N 1 0, f α)
      = (∫ α in (1 - paramDelta N 1)..1, f α) + ∫ α in (0 : ℝ)..(paramDelta N 1), f α := by
    rw [integral_majorArc_one_zero_general N hN hstrict f hf hper]
    rw [← interval_integral_eq_setIntegral_Icc' (-(paramDelta N 1)) (paramDelta N 1)
      (by linarith) f]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hInt (-(paramDelta N 1)) 0) (hInt 0 (paramDelta N 1))]
    congr 1
    have h := (integral_translate_periodic f hper (-(paramDelta N 1)) 0).symm
    simpa only [sub_eq_add_neg, add_comm, zero_add] using h
  -- Step 4: split `∫_0^1` at the window boundary
  have hAdj1 : (∫ α in (0 : ℝ)..1, f α)
      = (∫ α in (0 : ℝ)..(1 - paramDelta N 1), f α)
        + ∫ α in (1 - paramDelta N 1)..1, f α :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hInt 0 (1 - paramDelta N 1)) (hInt (1 - paramDelta N 1) 1)).symm
  have hAdj2 : (∫ α in (0 : ℝ)..(1 - paramDelta N 1), f α)
      = (∫ α in (0 : ℝ)..(paramDelta N 1), f α)
        + ∫ α in (paramDelta N 1)..(1 - paramDelta N 1), f α :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hInt 0 (paramDelta N 1)) (hInt (paramDelta N 1) (1 - paramDelta N 1))).symm
  show (∫ α in minorArcs N, f α) =
      (∫ α in (1 / paramQ N)..(1 - 1 / paramQ N), f α) -
        ∑ q ∈ Qf.filter (fun q => 2 ≤ q), ∑ a ∈ Af q, ∫ α in majorArc N q a, f α
  rw [h1, hIcc01, hsum_split, hmaj1, ← hΔeq, hAdj1, hAdj2]
  ring
/-- **Left pole-free piece, integral form.**  `‖∫_{1/Q}^{p−Δ_{q₀}} D_N(α+b/m) dα‖ ≤ 2q₀Q/(2N+1)`
(the shifted IBP bound with effective denominator `q₀Q`). -/
lemma norm_intervalIntegral_dirichletKernel_pole_left_le (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hb : 1 ≤ b) (hbm : b < m) (hmP : (m : ℝ) ≤ paramP N) :
    ‖∫ α in (1 / paramQ N)..(poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
        dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ) := by
  have hm0 : 0 < m := by omega
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hPpos : (0 : ℝ) < paramP N := by linarith
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast h2
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hQ2m : 2 * (m : ℝ) ≤ paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq0R : (0 : ℝ) < (poleDen m b : ℝ) := by exact_mod_cast hq0
  have hq0_one : (1 : ℝ) ≤ (poleDen m b : ℝ) := by exact_mod_cast hq0
  have hQgt2 : 2 < (poleDen m b : ℝ) * paramQ N := by
    have h1 : (1 : ℝ) * paramQ N ≤ (poleDen m b : ℝ) * paramQ N :=
      mul_le_mul_of_nonneg_right hq0_one hQpos.le
    have h2 : (2 : ℝ) < paramQ N := by linarith
    linarith
  -- pole identities
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_le : (b : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [div_le_iff₀ hmR]
    have hb1 : (b : ℝ) ≤ (m : ℝ) - 1 := by
      have h2 : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m)
      linarith
    have hmul : (1 - 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) - 1 := by field_simp
    rw [hmul]; linarith
  have hp_ge : 1 / (m : ℝ) ≤ poleNum m b / (poleDen m b : ℝ) := by
    rw [hp_eq]; linarith [hbm_le]
  -- `Δ_{q₀} ≤ 1/(2m)`
  have hΔle : paramDelta N (poleDen m b) ≤ 1 / (2 * (m : ℝ)) := by
    rw [show paramDelta N (poleDen m b) = 1 / ((poleDen m b : ℝ) * paramQ N) from rfl]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith [hQ2m, hq0R, hmR]
  have hΔle' : paramDelta N (poleDen m b) ≤ 1 / (2 * (m : ℝ)) := hΔle
  -- endpoint order `1/Q ≤ p − Δ_{q₀}`
  have hQinv_le : 1 / paramQ N ≤ 1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ hQpos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    linarith [hQ2m]
  have heq : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
    field_simp
    ring
  have hab : 1 / paramQ N
      ≤ poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b) := by
    linarith [hQinv_le, hp_ge, hΔle', heq]
  refine norm_intervalIntegral_dirichletKernel_shift_dist_le N
    ((poleDen m b : ℝ) * paramQ N) hQgt2 hab ?_
  intro x hx
  have hx' : x - (b : ℝ) / (m : ℝ) ∈ Set.Icc (1 / paramQ N)
      (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)) := by
    constructor <;> linarith [hx.1, hx.2]
  have h := pole_left_distToInteger_ge N m b hN hb hbm hmP hx'
  simpa only [sub_add_cancel] using h


lemma norm_intervalIntegral_dirichletKernel_pole_left_le_of_Q2 (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    ‖∫ α in (1 / paramQ N)..(poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
        dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ) := by
  have hm0 : 0 < m := by omega
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hPpos : (0 : ℝ) < paramP N := by linarith
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast h2
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq0R : (0 : ℝ) < (poleDen m b : ℝ) := by exact_mod_cast hq0
  have hq0_one : (1 : ℝ) ≤ (poleDen m b : ℝ) := by exact_mod_cast hq0
  have hQgt2 : 2 < (poleDen m b : ℝ) * paramQ N := by
    have h1 : (1 : ℝ) * paramQ N ≤ (poleDen m b : ℝ) * paramQ N :=
      mul_le_mul_of_nonneg_right hq0_one hQpos.le
    have h2 : (2 : ℝ) < paramQ N := by linarith
    linarith
  -- pole identities
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_le : (b : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [div_le_iff₀ hmR]
    have hb1 : (b : ℝ) ≤ (m : ℝ) - 1 := by
      have h2 : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m)
      linarith
    have hmul : (1 - 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) - 1 := by field_simp
    rw [hmul]; linarith
  have hp_ge : 1 / (m : ℝ) ≤ poleNum m b / (poleDen m b : ℝ) := by
    rw [hp_eq]; linarith [hbm_le]
  -- `Δ_{q₀} ≤ 1/(2m)`
  have hΔle : paramDelta N (poleDen m b) ≤ 1 / (2 * (m : ℝ)) := by
    rw [show paramDelta N (poleDen m b) = 1 / ((poleDen m b : ℝ) * paramQ N) from rfl]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith [hQ2m, hq0R, hmR]
  have hΔle' : paramDelta N (poleDen m b) ≤ 1 / (2 * (m : ℝ)) := hΔle
  -- endpoint order `1/Q ≤ p − Δ_{q₀}`
  have hQinv_le : 1 / paramQ N ≤ 1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ hQpos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    linarith [hQ2m]
  have heq : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
    field_simp
    ring
  have hab : 1 / paramQ N
      ≤ poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b) := by
    linarith [hQinv_le, hp_ge, hΔle', heq]
  refine norm_intervalIntegral_dirichletKernel_shift_dist_le N
    ((poleDen m b : ℝ) * paramQ N) hQgt2 hab ?_
  intro x hx
  have hx' : x - (b : ℝ) / (m : ℝ) ∈ Set.Icc (1 / paramQ N)
      (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)) := by
    constructor <;> linarith [hx.1, hx.2]
  have h := pole_left_distToInteger_ge_of_Q2 N m b hN hb hbm hQ2m hx'
  simpa only [sub_add_cancel] using h


/-- **Right pole-free piece, integral form.**  `‖∫_{p+Δ_{q₀}}^{1−1/Q} D_N(α+b/m) dα‖ ≤ 2q₀Q/(2N+1)`. -/
lemma norm_intervalIntegral_dirichletKernel_pole_right_le (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hb : 1 ≤ b) (hbm : b < m) (hmP : (m : ℝ) ≤ paramP N) :
    ‖∫ α in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..(1 - 1 / paramQ N),
        dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ) := by
  have hm0 : 0 < m := by omega
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hPpos : (0 : ℝ) < paramP N := by linarith
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast h2
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hQ2m : 2 * (m : ℝ) ≤ paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq0_one : (1 : ℝ) ≤ (poleDen m b : ℝ) := by exact_mod_cast hq0
  have hQgt2 : 2 < (poleDen m b : ℝ) * paramQ N := by
    have h1 : (1 : ℝ) * paramQ N ≤ (poleDen m b : ℝ) * paramQ N :=
      mul_le_mul_of_nonneg_right hq0_one hQpos.le
    have h2 : (2 : ℝ) < paramQ N := by linarith
    linarith
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_ge : 1 / (m : ℝ) ≤ (b : ℝ) / (m : ℝ) := by
    apply div_le_div_of_nonneg_right _ hmR.le
    exact_mod_cast hb
  have hp_le : poleNum m b / (poleDen m b : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [hp_eq]; linarith
  have hΔle : paramDelta N (poleDen m b) ≤ 1 / (2 * (m : ℝ)) := by
    rw [show paramDelta N (poleDen m b) = 1 / ((poleDen m b : ℝ) * paramQ N) from rfl]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith [hQ2m, hq0_one, hmR]
  have hQinv_le : 1 / paramQ N ≤ 1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ hQpos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    linarith [hQ2m]
  have heq : 1 - 1 / (m : ℝ) + 1 / (2 * (m : ℝ)) = 1 - 1 / (2 * (m : ℝ)) := by
    field_simp
    ring
  have hab : poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)
      ≤ 1 - 1 / paramQ N := by
    linarith [hp_le, hΔle, hQinv_le, heq]
  refine norm_intervalIntegral_dirichletKernel_shift_dist_le N
    ((poleDen m b : ℝ) * paramQ N) hQgt2 hab ?_
  intro x hx
  have hx' : x - (b : ℝ) / (m : ℝ) ∈ Set.Icc
      (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)) (1 - 1 / paramQ N) := by
    constructor <;> linarith [hx.1, hx.2]
  have h := pole_right_distToInteger_ge N m b hN hb hbm hmP hx'
  simpa only [sub_add_cancel] using h


lemma norm_intervalIntegral_dirichletKernel_pole_right_le_of_Q2 (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    ‖∫ α in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..(1 - 1 / paramQ N),
        dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ) := by
  have hm0 : 0 < m := by omega
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hPpos : (0 : ℝ) < paramP N := by linarith
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast h2
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq0_one : (1 : ℝ) ≤ (poleDen m b : ℝ) := by exact_mod_cast hq0
  have hQgt2 : 2 < (poleDen m b : ℝ) * paramQ N := by
    have h1 : (1 : ℝ) * paramQ N ≤ (poleDen m b : ℝ) * paramQ N :=
      mul_le_mul_of_nonneg_right hq0_one hQpos.le
    have h2 : (2 : ℝ) < paramQ N := by linarith
    linarith
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_ge : 1 / (m : ℝ) ≤ (b : ℝ) / (m : ℝ) := by
    apply div_le_div_of_nonneg_right _ hmR.le
    exact_mod_cast hb
  have hp_le : poleNum m b / (poleDen m b : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [hp_eq]; linarith
  have hΔle : paramDelta N (poleDen m b) ≤ 1 / (2 * (m : ℝ)) := by
    rw [show paramDelta N (poleDen m b) = 1 / ((poleDen m b : ℝ) * paramQ N) from rfl]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith [hQ2m, hq0_one, hmR]
  have hQinv_le : 1 / paramQ N ≤ 1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ hQpos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    linarith [hQ2m]
  have heq : 1 - 1 / (m : ℝ) + 1 / (2 * (m : ℝ)) = 1 - 1 / (2 * (m : ℝ)) := by
    field_simp
    ring
  have hab : poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)
      ≤ 1 - 1 / paramQ N := by
    linarith [hp_le, hΔle, hQinv_le, heq]
  refine norm_intervalIntegral_dirichletKernel_shift_dist_le N
    ((poleDen m b : ℝ) * paramQ N) hQgt2 hab ?_
  intro x hx
  have hx' : x - (b : ℝ) / (m : ℝ) ∈ Set.Icc
      (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)) (1 - 1 / paramQ N) := by
    constructor <;> linarith [hx.1, hx.2]
  have h := pole_right_distToInteger_ge_of_Q2 N m b hN hb hbm hQ2m hx'
  simpa only [sub_add_cancel] using h


/-- **Non-pole arc, integral form.**  If the arc centre `a/q + b/m` (`2 ≤ q`, `(a,q) = 1`,
`a < q`) is not an integer, then `‖∫_{M(q,a)} D_N(α+b/m) dα‖ ≤ 4qm/(2N+1)`. -/
lemma norm_intervalIntegral_dirichletKernel_majorArc_shift_le (N q a m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q)
    (hm : 1 ≤ m) (hmP : (m : ℝ) ≤ paramP N) (ha1 : 1 ≤ a) (haq : a < q)
    (hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ)) :
    ‖∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 2 * (2 * ((q : ℝ) * (m : ℝ))) / ((2 * N + 1 : ℕ) : ℝ) := by
  have hqpos : 0 < q := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hΔpos : 0 < paramDelta N q := paramDelta_pos N q hNpos hqpos
  have hQgt2 : 2 < 2 * ((q : ℝ) * (m : ℝ)) := by
    have h1 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [h1, hm1]
  have hmaj := majorArc_eq_Icc N q a hN (by omega : 1 ≤ q) ha1 haq
  rw [hmaj]
  rw [← interval_integral_eq_setIntegral_Icc'
    ((a : ℝ) / (q : ℝ) - paramDelta N q) ((a : ℝ) / (q : ℝ) + paramDelta N q)
    (by linarith) (fun α => dirichletKernel N (α + (b : ℝ) / (m : ℝ)))]
  refine norm_intervalIntegral_dirichletKernel_shift_dist_le N
    (2 * ((q : ℝ) * (m : ℝ))) hQgt2 (by linarith) ?_
  intro x hx
  have hx' : x - (b : ℝ) / (m : ℝ) ∈ majorArc N q a := by
    rw [hmaj]
    constructor <;> linarith [hx.1, hx.2]
  have h := inv_mul_le_distToInteger_majorArc_shift N q a m b hN hq hm hmP hint
    (x - (b : ℝ) / (m : ℝ)) hx'
  simpa only [sub_add_cancel] using h

lemma norm_intervalIntegral_dirichletKernel_majorArc_shift_le_of_Q2 (N q a m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q)
    (hm : 1 ≤ m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) (ha1 : 1 ≤ a) (haq : a < q)
    (hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ)) :
    ‖∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 2 * (2 * ((q : ℝ) * (m : ℝ))) / ((2 * N + 1 : ℕ) : ℝ) := by
  have hqpos : 0 < q := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hΔpos : 0 < paramDelta N q := paramDelta_pos N q hNpos hqpos
  have hQgt2 : 2 < 2 * ((q : ℝ) * (m : ℝ)) := by
    have h1 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [h1, hm1]
  have hmaj := majorArc_eq_Icc N q a hN (by omega : 1 ≤ q) ha1 haq
  rw [hmaj]
  rw [← interval_integral_eq_setIntegral_Icc'
    ((a : ℝ) / (q : ℝ) - paramDelta N q) ((a : ℝ) / (q : ℝ) + paramDelta N q)
    (by linarith) (fun α => dirichletKernel N (α + (b : ℝ) / (m : ℝ)))]
  refine norm_intervalIntegral_dirichletKernel_shift_dist_le N
    (2 * ((q : ℝ) * (m : ℝ))) hQgt2 (by linarith) ?_
  intro x hx
  have hx' : x - (b : ℝ) / (m : ℝ) ∈ majorArc N q a := by
    rw [hmaj]
    constructor <;> linarith [hx.1, hx.2]
  have h := inv_mul_le_distToInteger_majorArc_shift_of_Q2 N q a m b hN hq hm hQ2m hint
    (x - (b : ℝ) / (m : ℝ)) hx'
  simpa only [sub_add_cancel] using h

/-- The pole denominator never exceeds `m`: `poleDen m b = m / gcd(b,m) ≤ m`. -/
lemma poleDen_le (m b : ℕ) : poleDen m b ≤ m := Nat.div_le_self m (Nat.gcd b m)

/-- For `1 ≤ b < m` the pole denominator is at least `2` (the pole `1 − b/m` is a genuine
fraction with reduced denominator `≥ 2`, so the pole arc exists among the `q ≥ 2` arcs). -/
lemma two_le_poleDen (m b : ℕ) (hb : 1 ≤ b) (hbm : b < m) : 2 ≤ poleDen m b := by
  have hm0 : 0 < m := by omega
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hgM : Nat.gcd b m * poleDen m b = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right b m)
  have hbpos : 0 < b := by omega
  have hg_lt : Nat.gcd b m < m := lt_of_le_of_lt (Nat.le_of_dvd hbpos (Nat.gcd_dvd_left b m)) hbm
  by_contra h
  have hle : poleDen m b ≤ 1 := by omega
  have hone : poleDen m b = 1 := le_antisymm hle hq0
  rw [hone, mul_one] at hgM
  omega

/-- `Σ_{q<n} q² ≤ n³`. -/
lemma sum_range_mul_self_le_cube (n : ℕ) :
    (∑ q ∈ Finset.range n, (q : ℝ) * (q : ℝ)) ≤ (n : ℝ) ^ 3 := by
  have hterm : ∀ q ∈ Finset.range n, (q : ℝ) * (q : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    intro q hq
    have hq' : (q : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hq)
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
    nlinarith
  calc (∑ q ∈ Finset.range n, (q : ℝ) * (q : ℝ))
      ≤ ∑ q ∈ Finset.range n, (n : ℝ) * (n : ℝ) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * ((n : ℝ) * (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (n : ℝ) ^ 3 := by ring

/-- `P³ ≤ Q` from `P⁴ ≤ N` (since `Q = N/P`). -/
lemma paramP_cube_le_paramQ (N : ℕ) (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) :
    (paramP N) ^ 3 ≤ paramQ N := by
  have hPpos : (0 : ℝ) < paramP N := by linarith [paramP_ge_one N]
  rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
  nlinarith [hP4, hPpos]

/-- **Summed non-pole arc bound.**  With the pole arc `(q₀, a₀) = (poleDen m b, poleNum m b)`
excluded, the sum of the shifted-kernel arc integrals over all arcs with `q ≥ 2` and `(a,q) = 1`
is `≤ 32·m·P³/(2N+1)` (each arc contributes `≤ 4qm/(2N+1)` and `Σ_{q≤P} q·#(a) ≤ Σ_{q≤P} q²`). -/
lemma sum_norm_intervalIntegral_majorArc_shift_le (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hm : 1 ≤ m) (hmP : (m : ℝ) ≤ paramP N) :
    (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖)
      ≤ 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0 : ℝ) < paramP N := by linarith
  have hDpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  -- per-arc estimate
  have hterm : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
        else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
        ≤ 4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by
    intro q hq a ha
    by_cases hp : q = poleDen m b ∧ a = poleNum m b
    · rw [if_pos hp, norm_zero]
      apply div_nonneg
      · positivity
      · positivity
    · rw [if_neg hp]
      have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2
      have haq : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
      have ha1 : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h
          have hg : Nat.gcd 0 q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
          rw [Nat.gcd_zero_left] at hg
          omega
        · exact h
      have hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ) := by
        intro n hn
        exact hp ((majorArc_center_int_iff_pole m b hb hbm (q := q) (a := a) (by omega) haq
          hcop).mp ⟨n, hn⟩)
      have heq : 2 * (2 * ((q : ℝ) * (m : ℝ))) / ((2 * N + 1 : ℕ) : ℝ)
          = 4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by ring
      rw [← heq]
      exact norm_intervalIntegral_dirichletKernel_majorArc_shift_le N q a m b hN hq2 hm hmP
        ha1 haq hint
  -- inner sum ≤ q · (4qm/(2N+1))
  have hinner : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖)
        ≤ (q : ℝ) * (4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) := by
    intro q hq
    calc (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖)
        ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun a ha => hterm q hq a ha)
      _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
            * (4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
              ≤ ((Finset.range q).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            _ = (q : ℝ) := by simp
  -- summation over `q`
  have hsub : ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q) ⊆ Finset.range (Nat.floor (paramP N) + 1) :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsum2 : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
      ≤ 8 * (paramP N) ^ 3 := by
    have hcard_le : ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ≤ 2 * paramP N := by
      have h1 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (by positivity)
      push_cast
      linarith
    calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
        ≤ ∑ q ∈ Finset.range (Nat.floor (paramP N) + 1), (q : ℝ) * (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ^ 3 := sum_range_mul_self_le_cube _
      _ ≤ (2 * paramP N) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity) hcard_le
      _ = 8 * (paramP N) ^ 3 := by ring
  calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖)
      ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = (4 * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) *
          ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
    _ ≤ (4 * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) * (8 * (paramP N) ^ 3) := by
        apply mul_le_mul_of_nonneg_left hsum2
        positivity
    _ = 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ) := by
        field_simp
        ring


lemma sum_norm_intervalIntegral_majorArc_shift_le_of_Q2 (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hm : 1 ≤ m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖)
      ≤ 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0 : ℝ) < paramP N := by linarith
  have hDpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  -- per-arc estimate
  have hterm : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
        else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
        ≤ 4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by
    intro q hq a ha
    by_cases hp : q = poleDen m b ∧ a = poleNum m b
    · rw [if_pos hp, norm_zero]
      apply div_nonneg
      · positivity
      · positivity
    · rw [if_neg hp]
      have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2
      have haq : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
      have ha1 : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h
          have hg : Nat.gcd 0 q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
          rw [Nat.gcd_zero_left] at hg
          omega
        · exact h
      have hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ) := by
        intro n hn
        exact hp ((majorArc_center_int_iff_pole m b hb hbm (q := q) (a := a) (by omega) haq
          hcop).mp ⟨n, hn⟩)
      have heq : 2 * (2 * ((q : ℝ) * (m : ℝ))) / ((2 * N + 1 : ℕ) : ℝ)
          = 4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by ring
      rw [← heq]
      exact norm_intervalIntegral_dirichletKernel_majorArc_shift_le_of_Q2 N q a m b hN hq2 hm hQ2m
        ha1 haq hint
  -- inner sum ≤ q · (4qm/(2N+1))
  have hinner : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖)
        ≤ (q : ℝ) * (4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) := by
    intro q hq
    calc (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖)
        ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun a ha => hterm q hq a ha)
      _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
            * (4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
              ≤ ((Finset.range q).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            _ = (q : ℝ) := by simp
  -- summation over `q`
  have hsub : ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q) ⊆ Finset.range (Nat.floor (paramP N) + 1) :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsum2 : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
      ≤ 8 * (paramP N) ^ 3 := by
    have hcard_le : ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ≤ 2 * paramP N := by
      have h1 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (by positivity)
      push_cast
      linarith
    calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
        ≤ ∑ q ∈ Finset.range (Nat.floor (paramP N) + 1), (q : ℝ) * (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ^ 3 := sum_range_mul_self_le_cube _
      _ ≤ (2 * paramP N) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity) hcard_le
      _ = 8 * (paramP N) ^ 3 := by ring
  calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖)
      ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (4 * (q : ℝ) * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = (4 * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) *
          ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
    _ ≤ (4 * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) * (8 * (paramP N) ^ 3) := by
        apply mul_le_mul_of_nonneg_left hsum2
        positivity
    _ = 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ) := by
        field_simp
        ring


/-- Endpoint order for the pole-free window split: `1/Q ≤ p − Δ_{q₀}`. -/
lemma pole_left_endpoint_le (N m b : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hmP : (m : ℝ) ≤ paramP N) :
    1 / paramQ N ≤ poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b) := by
  have hm0 : 0 < m := by omega
  have hPpos : (0 : ℝ) < paramP N := by linarith [paramP_ge_one N]
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hQ2m : 2 * (m : ℝ) ≤ paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq0R : (0 : ℝ) < (poleDen m b : ℝ) := by
    exact_mod_cast poleDen_pos m b hm0
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_le : (b : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [div_le_iff₀ hmR]
    have hb1 : (b : ℝ) ≤ (m : ℝ) - 1 := by
      have h2 : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m)
      linarith
    have hmul : (1 - 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) - 1 := by field_simp
    rw [hmul]; linarith
  have hp_ge : 1 / (m : ℝ) ≤ poleNum m b / (poleDen m b : ℝ) := by
    rw [hp_eq]; linarith [hbm_le]
  have hq0_one : (1 : ℝ) ≤ (poleDen m b : ℝ) := by
    exact_mod_cast poleDen_pos m b hm0
  have hΔle : paramDelta N (poleDen m b) ≤ 1 / (2 * (m : ℝ)) := by
    rw [show paramDelta N (poleDen m b) = 1 / ((poleDen m b : ℝ) * paramQ N) from rfl]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith [hQ2m, hq0_one, hmR]
  have hQinv : 1 / paramQ N ≤ 1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ hQpos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    linarith [hQ2m]
  have heq : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
    field_simp
    ring
  linarith [hQinv, hp_ge, hΔle, heq]


lemma pole_left_endpoint_le_of_Q2 (N m b : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    1 / paramQ N ≤ poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b) := by
  have hm0 : 0 < m := by omega
  have hPpos : (0 : ℝ) < paramP N := by linarith [paramP_ge_one N]
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hq0R : (0 : ℝ) < (poleDen m b : ℝ) := by
    exact_mod_cast poleDen_pos m b hm0
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_le : (b : ℝ) / (m : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [div_le_iff₀ hmR]
    have hb1 : (b : ℝ) ≤ (m : ℝ) - 1 := by
      have h2 : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m)
      linarith
    have hmul : (1 - 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) - 1 := by field_simp
    rw [hmul]; linarith
  have hp_ge : 1 / (m : ℝ) ≤ poleNum m b / (poleDen m b : ℝ) := by
    rw [hp_eq]; linarith [hbm_le]
  have hq0_one : (1 : ℝ) ≤ (poleDen m b : ℝ) := by
    exact_mod_cast poleDen_pos m b hm0
  have hΔle : paramDelta N (poleDen m b) ≤ 1 / (2 * (m : ℝ)) := by
    rw [show paramDelta N (poleDen m b) = 1 / ((poleDen m b : ℝ) * paramQ N) from rfl]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    nlinarith [hQ2m, hq0_one, hmR]
  have hQinv : 1 / paramQ N ≤ 1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ hQpos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    linarith [hQ2m]
  have heq : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
    field_simp
    ring
  linarith [hQinv, hp_ge, hΔle, heq]


/-- Endpoint order for the pole-free window split: `p + Δ_{q₀} ≤ 1 − 1/Q`. -/
lemma pole_right_endpoint_le (N m b : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hmP : (m : ℝ) ≤ paramP N) :
    poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b) ≤ 1 - 1 / paramQ N := by
  have hm0 : 0 < m := by omega
  have hPpos : (0 : ℝ) < paramP N := by linarith [paramP_ge_one N]
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hQ2m : 2 * (m : ℝ) ≤ paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_ge : 1 / (m : ℝ) ≤ (b : ℝ) / (m : ℝ) := by
    apply div_le_div_of_nonneg_right _ hmR.le
    exact_mod_cast hb
  have hp_le : poleNum m b / (poleDen m b : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [hp_eq]; linarith
  have hq0R : (0 : ℝ) < (poleDen m b : ℝ) := by
    exact_mod_cast poleDen_pos m b hm0
  have hΔle : paramDelta N (poleDen m b) ≤ 1 / (2 * (m : ℝ)) := by
    rw [show paramDelta N (poleDen m b) = 1 / ((poleDen m b : ℝ) * paramQ N) from rfl]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    have hq0 : (1 : ℝ) ≤ (poleDen m b : ℝ) := by
      exact_mod_cast poleDen_pos m b hm0
    nlinarith [hQ2m, hq0, hmR]
  have hQinv : 1 / paramQ N ≤ 1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ hQpos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    linarith [hQ2m]
  have heq : 1 - 1 / (m : ℝ) + 1 / (2 * (m : ℝ)) = 1 - 1 / (2 * (m : ℝ)) := by
    field_simp
    ring
  linarith [hp_le, hΔle, hQinv, heq]


lemma pole_right_endpoint_le_of_Q2 (N m b : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b) ≤ 1 - 1 / paramQ N := by
  have hm0 : 0 < m := by omega
  have hPpos : (0 : ℝ) < paramP N := by linarith [paramP_ge_one N]
  have hQ2P : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    linarith [hN]
  have hQpos : 0 < paramQ N := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hp_eq : poleNum m b / (poleDen m b : ℝ) = 1 - (b : ℝ) / (m : ℝ) := by linarith
  have hbm_ge : 1 / (m : ℝ) ≤ (b : ℝ) / (m : ℝ) := by
    apply div_le_div_of_nonneg_right _ hmR.le
    exact_mod_cast hb
  have hp_le : poleNum m b / (poleDen m b : ℝ) ≤ 1 - 1 / (m : ℝ) := by
    rw [hp_eq]; linarith
  have hq0R : (0 : ℝ) < (poleDen m b : ℝ) := by
    exact_mod_cast poleDen_pos m b hm0
  have hΔle : paramDelta N (poleDen m b) ≤ 1 / (2 * (m : ℝ)) := by
    rw [show paramDelta N (poleDen m b) = 1 / ((poleDen m b : ℝ) * paramQ N) from rfl]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (poleDen m b : ℝ) * paramQ N)
      (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    have hq0 : (1 : ℝ) ≤ (poleDen m b : ℝ) := by
      exact_mod_cast poleDen_pos m b hm0
    nlinarith [hQ2m, hq0, hmR]
  have hQinv : 1 / paramQ N ≤ 1 / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ hQpos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    linarith [hQ2m]
  have heq : 1 - 1 / (m : ℝ) + 1 / (2 * (m : ℝ)) = 1 - 1 / (2 * (m : ℝ)) := by
    field_simp
    ring
  linarith [hp_le, hΔle, hQinv, heq]


/-- **The pole arc is the interval `[p − Δ_{q₀}, p + Δ_{q₀}]`**: for `1 ≤ b < m`,
`M(poleDen m b, poleNum m b) = [p − Δ_{q₀}, p + Δ_{q₀}]`, so the middle piece of the window split
equals the (subtracted) pole-arc integral. -/
lemma integral_pole_arc_eq_interval (N m b : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) :
    (∫ α in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
        (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)),
        dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
      = ∫ α in majorArc N (poleDen m b) (poleNum m b),
          dirichletKernel N (α + (b : ℝ) / (m : ℝ)) := by
  have hm0 : 0 < m := by omega
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hq0pos : 0 < poleDen m b := poleDen_pos m b hm0
  have hp := poleNum_pos_lt m b hb hbm
  have hmaj := majorArc_eq_Icc N (poleDen m b) (poleNum m b) hN (by omega) hp.1 hp.2
  rw [hmaj, ← interval_integral_eq_setIntegral_Icc'
    ((poleNum m b : ℝ) / (poleDen m b : ℝ) - paramDelta N (poleDen m b))
    ((poleNum m b : ℝ) / (poleDen m b : ℝ) + paramDelta N (poleDen m b))
    (by linarith [paramDelta_pos N (poleDen m b) hNpos hq0pos])
    (fun α => dirichletKernel N (α + (b : ℝ) / (m : ℝ)))]

set_option maxHeartbeats 600000 in
/-- **Window split at the pole.**  The full window integral splits into the two pole-free pieces and
the pole-arc piece:
`∫_{1/Q}^{1−1/Q} = ∫_{1/Q}^{p−Δ} + ∫_{p−Δ}^{p+Δ} + ∫_{p+Δ}^{1−1/Q}`. -/
lemma integral_Icc_inv_paramQ_split_at_pole (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hmP : (m : ℝ) ≤ paramP N) :
    (∫ α in (1 / paramQ N)..(1 - 1 / paramQ N),
        dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
      = (∫ α in (1 / paramQ N)..
            (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
          dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
        + (∫ α in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
            (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)),
          dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
        + ∫ α in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
            (1 - 1 / paramQ N), dirichletKernel N (α + (b : ℝ) / (m : ℝ)) := by
  have hcont : Continuous (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (m : ℝ))) :=
    (dirichletKernel_continuous N).comp (by fun_prop)
  have hInt : ∀ x y : ℝ,
      IntervalIntegrable (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
        MeasureTheory.volume x y := fun x y => hcont.intervalIntegrable x y
  have hleft := pole_left_endpoint_le N m b hN hb hbm hmP
  have hright := pole_right_endpoint_le N m b hN hb hbm hmP
  have hm0 : 0 < m := by omega
  have hΔpos : 0 < paramDelta N (poleDen m b) := by
    have hNpos : 0 < N := by
      have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
      exact_mod_cast h2
    exact paramDelta_pos N (poleDen m b) hNpos (poleDen_pos m b hm0)
  have hmiddle : poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)
      ≤ poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b) := by linarith
  have hsplit1 :
      (∫ x in (1 / paramQ N)..(1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
      = (∫ x in (1 / paramQ N)..
            (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
          dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        + (∫ x in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
            (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hInt (1 / paramQ N) (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)))
      (hInt (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)) (1 - 1 / paramQ N))).symm
  have hsplit2 :
      (∫ x in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
          (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
      = (∫ x in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
            (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)),
          dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        + (∫ x in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
            (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hInt (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))
        (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)))
      (hInt (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)) (1 - 1 / paramQ N))).symm
  rw [hsplit1, hsplit2]
  ring


lemma integral_Icc_inv_paramQ_split_at_pole_of_Q2 (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    (∫ α in (1 / paramQ N)..(1 - 1 / paramQ N),
        dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
      = (∫ α in (1 / paramQ N)..
            (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
          dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
        + (∫ α in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
            (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)),
          dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
        + ∫ α in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
            (1 - 1 / paramQ N), dirichletKernel N (α + (b : ℝ) / (m : ℝ)) := by
  have hcont : Continuous (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (m : ℝ))) :=
    (dirichletKernel_continuous N).comp (by fun_prop)
  have hInt : ∀ x y : ℝ,
      IntervalIntegrable (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
        MeasureTheory.volume x y := fun x y => hcont.intervalIntegrable x y
  have hleft := pole_left_endpoint_le_of_Q2 N m b hN hb hbm hQ2m
  have hright := pole_right_endpoint_le_of_Q2 N m b hN hb hbm hQ2m
  have hm0 : 0 < m := by omega
  have hΔpos : 0 < paramDelta N (poleDen m b) := by
    have hNpos : 0 < N := by
      have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
      exact_mod_cast h2
    exact paramDelta_pos N (poleDen m b) hNpos (poleDen_pos m b hm0)
  have hmiddle : poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)
      ≤ poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b) := by linarith
  have hsplit1 :
      (∫ x in (1 / paramQ N)..(1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
      = (∫ x in (1 / paramQ N)..
            (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
          dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        + (∫ x in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
            (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hInt (1 / paramQ N) (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)))
      (hInt (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)) (1 - 1 / paramQ N))).symm
  have hsplit2 :
      (∫ x in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
          (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
      = (∫ x in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
            (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)),
          dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        + (∫ x in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
            (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hInt (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))
        (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)))
      (hInt (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)) (1 - 1 / paramQ N))).symm
  rw [hsplit1, hsplit2]
  ring


/-- **Pole term extraction from the arc sum.**  The double sum over all arcs with `q ≥ 2` equals the
pole-arc integral plus the same double sum with the pole arc replaced by `0`. -/
lemma sum_majorArc_eq_pole_add (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hmP : (m : ℝ) ≤ paramP N) :
    (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
      = (∫ α in majorArc N (poleDen m b) (poleNum m b),
            dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
        + ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))) := by
  have hm0 : 0 < m := by omega
  have hq0 := two_le_poleDen m b hb hbm
  have hp := poleNum_pos_lt m b hb hbm
  have hcop := poleDen_coprime m b hb hbm
  set g : ℕ → ℕ → ℂ :=
    fun q a => ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ)) with hgdef
  have hq0mem : poleDen m b ∈
      ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q) := by
    have hq0P : (poleDen m b : ℝ) ≤ paramP N :=
      le_trans (by exact_mod_cast poleDen_le m b) hmP
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hq0P), by omega⟩, by omega⟩
  have ha0mem : poleNum m b ∈
      (Finset.range (poleDen m b)).filter (fun a => Nat.Coprime a (poleDen m b)) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.2, hcop⟩
  -- the inner (over `a`) identity
  have hinner : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), g q a)
        = (if q = poleDen m b then g (poleDen m b) (poleNum m b) else 0)
          + ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else g q a) := by
    intro q hq
    by_cases hqq : q = poleDen m b
    · rw [hqq]
      have h1 : (∑ a ∈ (Finset.range (poleDen m b)).filter
            (fun a => Nat.Coprime a (poleDen m b)),
            (if (a = poleNum m b) then (0 : ℂ) else g (poleDen m b) a))
          = (∑ a ∈ (Finset.range (poleDen m b)).filter
              (fun a => Nat.Coprime a (poleDen m b)), g (poleDen m b) a)
            - g (poleDen m b) (poleNum m b) := by
        have hsplit : (∑ a ∈ (Finset.range (poleDen m b)).filter
              (fun a => Nat.Coprime a (poleDen m b)),
              (if (a = poleNum m b) then (0 : ℂ) else g (poleDen m b) a))
            = ∑ a ∈ (Finset.range (poleDen m b)).filter
                (fun a => Nat.Coprime a (poleDen m b)),
                (g (poleDen m b) a - (if (a = poleNum m b) then g (poleDen m b) a else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : a = poleNum m b
          · simp [ha]
          · simp [ha]
        rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp [ha0mem]
      simp only [eq_self_iff_true, true_and, if_true]
      rw [h1]
      ring
    · simp only [hqq, if_false, false_and]
      ring
  have houter : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), (if q = poleDen m b then g (poleDen m b) (poleNum m b) else 0))
      = g (poleDen m b) (poleNum m b) := by
    rw [Finset.sum_ite_eq']
    simp [hq0mem]
  calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), g q a)
      = ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
          ((if q = poleDen m b then g (poleDen m b) (poleNum m b) else 0)
            + ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else g q a)) :=
        Finset.sum_congr rfl hinner
    _ = g (poleDen m b) (poleNum m b)
          + ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
              ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else g q a) := by
        rw [Finset.sum_add_distrib, houter]

set_option maxHeartbeats 800000 in

lemma sum_majorArc_eq_pole_add_of_Q2 (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hqP : (poleDen m b : ℝ) ≤ paramP N) :
    (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
      = (∫ α in majorArc N (poleDen m b) (poleNum m b),
            dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
        + ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))) := by
  have hm0 : 0 < m := by omega
  have hq0 := two_le_poleDen m b hb hbm
  have hp := poleNum_pos_lt m b hb hbm
  have hcop := poleDen_coprime m b hb hbm
  set g : ℕ → ℕ → ℂ :=
    fun q a => ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ)) with hgdef
  have hq0mem : poleDen m b ∈
      ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q) := by
    have hq0P : (poleDen m b : ℝ) ≤ paramP N :=
      hqP
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hq0P), by omega⟩, by omega⟩
  have ha0mem : poleNum m b ∈
      (Finset.range (poleDen m b)).filter (fun a => Nat.Coprime a (poleDen m b)) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.2, hcop⟩
  -- the inner (over `a`) identity
  have hinner : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), g q a)
        = (if q = poleDen m b then g (poleDen m b) (poleNum m b) else 0)
          + ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else g q a) := by
    intro q hq
    by_cases hqq : q = poleDen m b
    · rw [hqq]
      have h1 : (∑ a ∈ (Finset.range (poleDen m b)).filter
            (fun a => Nat.Coprime a (poleDen m b)),
            (if (a = poleNum m b) then (0 : ℂ) else g (poleDen m b) a))
          = (∑ a ∈ (Finset.range (poleDen m b)).filter
              (fun a => Nat.Coprime a (poleDen m b)), g (poleDen m b) a)
            - g (poleDen m b) (poleNum m b) := by
        have hsplit : (∑ a ∈ (Finset.range (poleDen m b)).filter
              (fun a => Nat.Coprime a (poleDen m b)),
              (if (a = poleNum m b) then (0 : ℂ) else g (poleDen m b) a))
            = ∑ a ∈ (Finset.range (poleDen m b)).filter
                (fun a => Nat.Coprime a (poleDen m b)),
                (g (poleDen m b) a - (if (a = poleNum m b) then g (poleDen m b) a else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : a = poleNum m b
          · simp [ha]
          · simp [ha]
        rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp [ha0mem]
      simp only [eq_self_iff_true, true_and, if_true]
      rw [h1]
      ring
    · simp only [hqq, if_false, false_and]
      ring
  have houter : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), (if q = poleDen m b then g (poleDen m b) (poleNum m b) else 0))
      = g (poleDen m b) (poleNum m b) := by
    rw [Finset.sum_ite_eq']
    simp [hq0mem]
  calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), g q a)
      = ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
          ((if q = poleDen m b then g (poleDen m b) (poleNum m b) else 0)
            + ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else g q a)) :=
        Finset.sum_congr rfl hinner
    _ = g (poleDen m b) (poleNum m b)
          + ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
              ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else g q a) := by
        rw [Finset.sum_add_distrib, houter]

set_option maxHeartbeats 800000 in

/-- **The `U`-term bound (case `q₀ ≤ P`, automatic since `q₀ ≤ m ≤ P`).**
`‖∫_𝔪 D_N(α+b/m) dα‖ ≤ 36 mQ/(2N+1)`: the pole arc cancels against the window
middle piece, and the two pole-free pieces plus the summed non-pole arcs give the bound. -/
lemma norm_integral_minorArcs_dirichletKernel_shift_le (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hmP : (m : ℝ) ≤ paramP N) :
    ‖∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 36 * (m : ℝ) * paramQ N / ((2 * N + 1 : ℕ) : ℝ) := by
  have hm0 : 0 < m := by omega
  have hm : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hcont : Continuous (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (m : ℝ))) :=
    (dirichletKernel_continuous N).comp (by fun_prop)
  have hper : ∀ x : ℝ,
      dirichletKernel N (x + 1 + (b : ℝ) / (m : ℝ))
        = dirichletKernel N (x + (b : ℝ) / (m : ℝ)) := by
    intro x
    have h := dirichletKernel_add_one N (x + (b : ℝ) / (m : ℝ))
    simpa only [add_assoc, add_comm, add_left_comm] using h
  have hDpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  have h23 := integral_minorArcs_eq_Icc_inv_paramQ_sub_sum N hN hP2 hP4 hcont hper
  have hwin := integral_Icc_inv_paramQ_split_at_pole N m b hN hb hbm hmP
  have hpole := integral_pole_arc_eq_interval N m b hN hb hbm
  have hsum := sum_majorArc_eq_pole_add N m b hN hb hbm hmP
  have hmain : (∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
      = (∫ x in (1 / paramQ N)..
            (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
          dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        + (∫ x in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
            (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        - (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))) := by
    rw [h23, hwin, hsum, hpole]
    ring
  rw [hmain]
  set I1 : ℂ := ∫ x in (1 / paramQ N)..
        (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
      dirichletKernel N (x + (b : ℝ) / (m : ℝ)) with hI1def
  set I2 : ℂ := ∫ x in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
        (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ)) with hI2def
  set S : ℂ := ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
          else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))) with hSdef
  have hI1b : ‖I1‖ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ) := by
    rw [hI1def]
    exact norm_intervalIntegral_dirichletKernel_pole_left_le N m b hN hP2 hb hbm hmP
  have hI2b : ‖I2‖ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ) := by
    rw [hI2def]
    exact norm_intervalIntegral_dirichletKernel_pole_right_le N m b hN hP2 hb hbm hmP
  have hSb : ‖S‖ ≤ 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ) := by
    rw [hSdef]
    calc ‖∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
              else ∫ α in majorArc N q a,
                dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖
        ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ‖(if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖ :=
          Finset.sum_le_sum (fun q _ => norm_sum_le _ _)
      _ ≤ 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ) :=
          sum_norm_intervalIntegral_majorArc_shift_le N m b hN hb hbm hm hmP
  have htri : ‖I1 + I2 - S‖ ≤ ‖I1‖ + ‖I2‖ + ‖S‖ := by
    have h1 := norm_sub_le (I1 + I2) S
    have h2 := norm_add_le I1 I2
    linarith
  have hq0m : (poleDen m b : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast poleDen_le m b
  have hcube : (paramP N) ^ 3 ≤ paramQ N := paramP_cube_le_paramQ N hP4
  have hQnn : (0 : ℝ) ≤ paramQ N := by
    have h2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
    linarith
  have hcomb : 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
        + 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
        + 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ)
      = (4 * ((poleDen m b : ℝ) * paramQ N) + 32 * (m : ℝ) * (paramP N) ^ 3)
          / ((2 * N + 1 : ℕ) : ℝ) := by
    field_simp
    ring
  have htot : 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
        + 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
        + 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ)
      ≤ 36 * (m : ℝ) * paramQ N / ((2 * N + 1 : ℕ) : ℝ) := by
    rw [hcomb, div_le_div_iff₀ hDpos hDpos]
    have h1 : 4 * ((poleDen m b : ℝ) * paramQ N) ≤ 4 * ((m : ℝ) * paramQ N) := by
      have hmul := mul_le_mul_of_nonneg_right hq0m hQnn
      linarith
    have h2 : 32 * (m : ℝ) * (paramP N) ^ 3 ≤ 32 * (m : ℝ) * paramQ N := by
      have hmul := mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ 32 * (m : ℝ))
      linarith
    have hsum : 4 * ((poleDen m b : ℝ) * paramQ N) + 32 * (m : ℝ) * (paramP N) ^ 3
        ≤ 36 * ((m : ℝ) * paramQ N) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hsum hDpos.le
    have heq : 36 * (m : ℝ) * paramQ N * ((2 * N + 1 : ℕ) : ℝ)
        = 36 * ((m : ℝ) * paramQ N) * ((2 * N + 1 : ℕ) : ℝ) := by ring
    linarith [hmul, heq]
  calc ‖I1 + I2 - S‖ ≤ ‖I1‖ + ‖I2‖ + ‖S‖ := htri
    _ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
          + 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
          + 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ) := by
        linarith [hI1b, hI2b, hSb]
    _ ≤ 36 * (m : ℝ) * paramQ N / ((2 * N + 1 : ℕ) : ℝ) := htot

/-! ## Step 5: the `V`-term — derivative of the Dirichlet kernel

The `V`-term of Lemma 17.9a is `V_m = ∑_{k≡a(m)} kκ(k)`.  In the paper it is a *boundary* term:
`∑_{|k|≤N} k e(kα) = (1/2πi) D_N'(α)`, so the integral over the minor arcs reduces to the boundary
values of `D_N`.  Here we set up the derivative and the fundamental theorem of calculus; the arc sums
and the `≪ mQ` bound follow in the next step. -/


lemma norm_integral_minorArcs_dirichletKernel_shift_le_of_Q2 (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) (hqP : (poleDen m b : ℝ) ≤ paramP N) :
    ‖∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 36 * (m : ℝ) * paramQ N / ((2 * N + 1 : ℕ) : ℝ) := by
  have hm0 : 0 < m := by omega
  have hm : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hcont : Continuous (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (m : ℝ))) :=
    (dirichletKernel_continuous N).comp (by fun_prop)
  have hper : ∀ x : ℝ,
      dirichletKernel N (x + 1 + (b : ℝ) / (m : ℝ))
        = dirichletKernel N (x + (b : ℝ) / (m : ℝ)) := by
    intro x
    have h := dirichletKernel_add_one N (x + (b : ℝ) / (m : ℝ))
    simpa only [add_assoc, add_comm, add_left_comm] using h
  have hDpos : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
  have h23 := integral_minorArcs_eq_Icc_inv_paramQ_sub_sum N hN hP2 hP4 hcont hper
  have hwin := integral_Icc_inv_paramQ_split_at_pole_of_Q2 N m b hN hb hbm hQ2m
  have hpole := integral_pole_arc_eq_interval N m b hN hb hbm
  have hsum := sum_majorArc_eq_pole_add_of_Q2 N m b hN hb hbm hqP
  have hmain : (∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
      = (∫ x in (1 / paramQ N)..
            (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
          dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        + (∫ x in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
            (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        - (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))) := by
    rw [h23, hwin, hsum, hpole]
    ring
  rw [hmain]
  set I1 : ℂ := ∫ x in (1 / paramQ N)..
        (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
      dirichletKernel N (x + (b : ℝ) / (m : ℝ)) with hI1def
  set I2 : ℂ := ∫ x in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
        (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ)) with hI2def
  set S : ℂ := ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
          else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))) with hSdef
  have hI1b : ‖I1‖ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ) := by
    rw [hI1def]
    exact norm_intervalIntegral_dirichletKernel_pole_left_le_of_Q2 N m b hN hP2 hb hbm hQ2m
  have hI2b : ‖I2‖ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ) := by
    rw [hI2def]
    exact norm_intervalIntegral_dirichletKernel_pole_right_le_of_Q2 N m b hN hP2 hb hbm hQ2m
  have hSb : ‖S‖ ≤ 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ) := by
    rw [hSdef]
    calc ‖∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
              else ∫ α in majorArc N q a,
                dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖
        ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ‖(if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖ :=
          Finset.sum_le_sum (fun q _ => norm_sum_le _ _)
      _ ≤ 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ) :=
          sum_norm_intervalIntegral_majorArc_shift_le_of_Q2 N m b hN hb hbm hm hQ2m
  have htri : ‖I1 + I2 - S‖ ≤ ‖I1‖ + ‖I2‖ + ‖S‖ := by
    have h1 := norm_sub_le (I1 + I2) S
    have h2 := norm_add_le I1 I2
    linarith
  have hq0m : (poleDen m b : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast poleDen_le m b
  have hcube : (paramP N) ^ 3 ≤ paramQ N := paramP_cube_le_paramQ N hP4
  have hQnn : (0 : ℝ) ≤ paramQ N := by
    have h2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
    linarith
  have hcomb : 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
        + 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
        + 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ)
      = (4 * ((poleDen m b : ℝ) * paramQ N) + 32 * (m : ℝ) * (paramP N) ^ 3)
          / ((2 * N + 1 : ℕ) : ℝ) := by
    field_simp
    ring
  have htot : 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
        + 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
        + 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ)
      ≤ 36 * (m : ℝ) * paramQ N / ((2 * N + 1 : ℕ) : ℝ) := by
    rw [hcomb, div_le_div_iff₀ hDpos hDpos]
    have h1 : 4 * ((poleDen m b : ℝ) * paramQ N) ≤ 4 * ((m : ℝ) * paramQ N) := by
      have hmul := mul_le_mul_of_nonneg_right hq0m hQnn
      linarith
    have h2 : 32 * (m : ℝ) * (paramP N) ^ 3 ≤ 32 * (m : ℝ) * paramQ N := by
      have hmul := mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ 32 * (m : ℝ))
      linarith
    have hsum : 4 * ((poleDen m b : ℝ) * paramQ N) + 32 * (m : ℝ) * (paramP N) ^ 3
        ≤ 36 * ((m : ℝ) * paramQ N) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hsum hDpos.le
    have heq : 36 * (m : ℝ) * paramQ N * ((2 * N + 1 : ℕ) : ℝ)
        = 36 * ((m : ℝ) * paramQ N) * ((2 * N + 1 : ℕ) : ℝ) := by ring
    linarith [hmul, heq]
  calc ‖I1 + I2 - S‖ ≤ ‖I1‖ + ‖I2‖ + ‖S‖ := htri
    _ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
          + 2 * ((poleDen m b : ℝ) * paramQ N) / ((2 * N + 1 : ℕ) : ℝ)
          + 32 * (m : ℝ) * (paramP N) ^ 3 / ((2 * N + 1 : ℕ) : ℝ) := by
        linarith [hI1b, hI2b, hSb]
    _ ≤ 36 * (m : ℝ) * paramQ N / ((2 * N + 1 : ℕ) : ℝ) := htot

/-! ## Step 5: the `V`-term — derivative of the Dirichlet kernel

The `V`-term of Lemma 17.9a is `V_m = ∑_{k≡a(m)} kκ(k)`.  In the paper it is a *boundary* term:
`∑_{|k|≤N} k e(kα) = (1/2πi) D_N'(α)`, so the integral over the minor arcs reduces to the boundary
values of `D_N`.  Here we set up the derivative and the fundamental theorem of calculus; the arc sums
and the `≪ mQ` bound follow in the next step. -/


/-- Derivative of the basic character `e(x) = exp(2πi x)`. -/
lemma hasDerivAt_e (x : ℝ) : HasDerivAt (fun y : ℝ => e y) (2 * Real.pi * Complex.I * e x) x := by
  have hbase : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    have h := HasDerivAt.ofReal_comp (hasDerivAt_id x)
    simpa using h
  have hf : HasDerivAt (fun y : ℝ => (2 * Real.pi * Complex.I) * (y : ℂ))
      (2 * Real.pi * Complex.I) x := by
    have h := HasDerivAt.const_mul (2 * Real.pi * Complex.I) hbase
    simpa using h
  have hce := hf.cexp
  have hfun : (fun y : ℝ => e y)
      = (fun y : ℝ => Complex.exp ((2 * Real.pi * Complex.I) * (y : ℂ))) := by
    funext y
    unfold e
    rfl
  rw [hfun]
  convert hce using 1
  unfold e
  ring

/-- The derivative of the Dirichlet kernel, `D_N'(θ) = ∑_k 2πi k e(kθ)`. -/
noncomputable def dirichletKernelDeriv (J : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (2 * J + 1),
    (2 * Real.pi * Complex.I * (((k : ℤ) - (J : ℤ) : ℝ)))
      * e ((((k : ℤ) - (J : ℤ) : ℝ)) * θ)

/-- The term-wise derivative: `θ ↦ e(cθ)` has derivative `2πi c e(cθ)`. -/
lemma hasDerivAt_e_mul (c t : ℝ) :
    HasDerivAt (fun u : ℝ => e (c * u)) (2 * Real.pi * Complex.I * c * e (c * t)) t := by
  have hlin : HasDerivAt (fun u : ℝ => c * u) c t := by
    simpa using HasDerivAt.const_mul c (hasDerivAt_id t)
  have hlinC : HasDerivAt (fun u : ℝ => ((c * u : ℝ) : ℂ)) (c : ℂ) t :=
    HasDerivAt.ofReal_comp hlin
  have hg : HasDerivAt (fun u : ℝ => (2 * Real.pi * Complex.I) * ((c * u : ℝ) : ℂ))
      (2 * Real.pi * Complex.I * c) t := by
    have h := HasDerivAt.const_mul (2 * Real.pi * Complex.I) hlinC
    simpa using h
  have hce := hg.cexp
  have hfun : (fun u : ℝ => e (c * u))
      = (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * (((c * x : ℝ) : ℂ)))) := by
    funext u
    rfl
  rw [hfun]
  convert hce using 1
  have he : e (c * t) = Complex.exp (2 * Real.pi * Complex.I * (((c * t : ℝ) : ℂ))) := rfl
  rw [he]
  ring

/-- `dirichletKernelDeriv` is indeed the derivative of the Dirichlet kernel. -/
lemma hasDerivAt_dirichletKernel (J : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => dirichletKernel J t) (dirichletKernelDeriv J θ) θ := by
  unfold dirichletKernel dirichletKernelDeriv
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  exact hasDerivAt_e_mul (((k : ℤ) - (J : ℤ) : ℝ)) θ

/-- The derivative of the Dirichlet kernel is continuous. -/
lemma continuous_dirichletKernelDeriv (J : ℕ) : Continuous (dirichletKernelDeriv J) := by
  unfold dirichletKernelDeriv
  have hce : Continuous (fun x : ℝ => e x) := continuous_e
  fun_prop

/-- `deriv (D_N(· + c)) = D_N'(· + c)`. -/
lemma deriv_dirichletKernel_shift (N : ℕ) (c : ℝ) :
    deriv (fun α : ℝ => dirichletKernel N (α + c))
      = fun α : ℝ => dirichletKernelDeriv N (α + c) := by
  funext α
  exact ((hasDerivAt_dirichletKernel N (α + c)).comp_add_const α c).deriv

/-- **Fundamental theorem of calculus for the shifted kernel derivative.**
`∫_a^b D_N'(α+c) dα = D_N(b+c) − D_N(a+c)`. -/
lemma intervalIntegral_dirichletKernelDeriv_shift (N : ℕ) (c : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ α in a..b, dirichletKernelDeriv N (α + c))
      = dirichletKernel N (b + c) - dirichletKernel N (a + c) := by
  have hcont : ContinuousOn (fun α : ℝ => dirichletKernelDeriv N (α + c)) (Set.uIcc a b) :=
    ((continuous_dirichletKernelDeriv N).comp (by fun_prop)).continuousOn
  have hdiff : ∀ x ∈ Set.uIcc a b,
      DifferentiableAt ℝ (fun α : ℝ => dirichletKernel N (α + c)) x := by
    intro x _
    exact ((hasDerivAt_dirichletKernel N (x + c)).comp_add_const x c).differentiableAt
  have h := intervalIntegral.integral_deriv_eq_sub' (fun α : ℝ => dirichletKernel N (α + c))
    (deriv_dirichletKernel_shift N c) hdiff hcont
  simpa using h

/-- `∫_0^1 D_N'(α+c) dα = 0` (periodicity). -/
lemma integral_dirichletKernelDeriv_one (N : ℕ) (c : ℝ) :
    (∫ α in (0 : ℝ)..1, dirichletKernelDeriv N (α + c)) = 0 := by
  rw [intervalIntegral_dirichletKernelDeriv_shift N c (by norm_num : (0 : ℝ) ≤ 1)]
  have h1 : dirichletKernel N (1 + c) = dirichletKernel N (0 + c) := by
    rw [zero_add, show (1 : ℝ) + c = c + 1 from by ring, dirichletKernel_add_one]
  rw [h1]
  ring

/-- The Dirichlet kernel is bounded by `1/(2·dist(θ,ℤ))` away from the integers. -/
lemma norm_dirichletKernel_le_inv_two_dist (N : ℕ) {θ : ℝ} (hθ : 0 < distToInteger θ) :
    ‖dirichletKernel N θ‖ ≤ 1 / (2 * distToInteger θ) := by
  have hsin : Real.sin (Real.pi * θ) ≠ 0 := by
    have h2 := abs_sin_ge_two_mul_distToInteger θ
    have hpos : 0 < |Real.sin (Real.pi * θ)| := lt_of_lt_of_le (by linarith) h2
    exact abs_pos.mp hpos
  have h1 : ‖dirichletKernel N θ‖ ≤ 1 / |Real.sin (Real.pi * θ)| := by
    rw [dirichletKernel_eq_sin N θ hsin, Complex.norm_real, Real.norm_eq_abs, abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact Real.abs_sin_le_one _
  have h2 := abs_sin_ge_two_mul_distToInteger θ
  have hpos2 : 0 < 2 * distToInteger θ := by linarith
  exact h1.trans (one_div_le_one_div_of_le hpos2 h2)

/-- Boundary bound on a non-pole arc: the two endpoints of `M(q,a)` are at distance `≥ 1/(2qm)`
from the pole, so each boundary value of `D_N` is `≤ qm`. -/
lemma norm_dirichletKernel_majorArc_endpoint_le (N q a m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q)
    (hm : 1 ≤ m) (hmP : (m : ℝ) ≤ paramP N) (ha1 : 1 ≤ a) (haq : a < q)
    (hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ))
    {x : ℝ} (hx : x ∈ majorArc N q a) :
    ‖dirichletKernel N (x + (b : ℝ) / (m : ℝ))‖ ≤ (q : ℝ) * (m : ℝ) := by
  have hqm : (0 : ℝ) < (q : ℝ) * (m : ℝ) := by
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  have hd := inv_mul_le_distToInteger_majorArc_shift N q a m b hN hq hm hmP hint x hx
  have hdpos : 0 < distToInteger (x + (b : ℝ) / (m : ℝ)) := lt_of_lt_of_le (by positivity) hd
  have hb := norm_dirichletKernel_le_inv_two_dist N hdpos
  have hdistpos : (0 : ℝ) < 2 * distToInteger (x + (b : ℝ) / (m : ℝ)) := by linarith
  refine hb.trans ?_
  rw [div_le_iff₀ hdistpos]
  have hmul := mul_le_mul_of_nonneg_left hd (le_of_lt hqm)
  have hhalf : (q : ℝ) * (m : ℝ) * (1 / (2 * ((q : ℝ) * (m : ℝ)))) = 1 / 2 := by
    field_simp
  rw [hhalf] at hmul
  linarith

/-- **`V`-term: arc integral of `D_N'`.**  For a non-pole arc,
`‖∫_{M(q,a)} D_N'(α+b/m) dα‖ ≤ 2qm`. -/
lemma norm_integral_majorArc_dirichletKernelDeriv_le (N q a m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q)
    (hm : 1 ≤ m) (hmP : (m : ℝ) ≤ paramP N) (ha1 : 1 ≤ a) (haq : a < q)
    (hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ)) :
    ‖∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 2 * ((q : ℝ) * (m : ℝ)) := by
  have hqpos : 0 < q := by omega
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hΔpos : 0 < paramDelta N q := paramDelta_pos N q hNpos hqpos
  have hmaj := majorArc_eq_Icc N q a hN (by omega : 1 ≤ q) ha1 haq
  set l : ℝ := (a : ℝ) / (q : ℝ) - paramDelta N q with hldef
  set u : ℝ := (a : ℝ) / (q : ℝ) + paramDelta N q with hudef
  have hlu : l ≤ u := by rw [hldef, hudef]; linarith
  have hlu_mem : ∀ x ∈ Set.Icc l u, x ∈ majorArc N q a := by
    intro x hx
    rw [hmaj]
    exact hx
  have hu_mem : u ∈ majorArc N q a := by rw [hmaj]; exact Set.right_mem_Icc.mpr hlu
  have hl_mem : l ∈ majorArc N q a := by rw [hmaj]; exact Set.left_mem_Icc.mpr hlu
  have hftc : (∫ α in l..u, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
      = dirichletKernel N (u + (b : ℝ) / (m : ℝ))
        - dirichletKernel N (l + (b : ℝ) / (m : ℝ)) :=
    intervalIntegral_dirichletKernelDeriv_shift N ((b : ℝ) / (m : ℝ)) hlu
  have hset : (∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
      = ∫ α in l..u, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)) := by
    rw [hmaj]
    exact (interval_integral_eq_setIntegral_Icc' l u hlu
      (fun α => dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))).symm
  rw [hset, hftc]
  have hb_u := norm_dirichletKernel_majorArc_endpoint_le N q a m b hN hq hm hmP ha1 haq hint hu_mem
  have hb_l := norm_dirichletKernel_majorArc_endpoint_le N q a m b hN hq hm hmP ha1 haq hint hl_mem
  calc ‖dirichletKernel N (u + (b : ℝ) / (m : ℝ))
        - dirichletKernel N (l + (b : ℝ) / (m : ℝ))‖
      ≤ ‖dirichletKernel N (u + (b : ℝ) / (m : ℝ))‖
        + ‖dirichletKernel N (l + (b : ℝ) / (m : ℝ))‖ := norm_sub_le _ _
    _ ≤ (q : ℝ) * (m : ℝ) + (q : ℝ) * (m : ℝ) := by linarith
    _ = 2 * ((q : ℝ) * (m : ℝ)) := by ring

/-- The arc half-width is `≤ 1/2` for `q ≥ 2`. -/
lemma paramDelta_le_half (N q : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q) :
    paramDelta N q ≤ 1 / 2 := by
  have hQ2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [show paramDelta N q = 1 / ((q : ℝ) * paramQ N) from rfl]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) * paramQ N) (by norm_num : (0 : ℝ) < 2)]
  nlinarith

/-- `distToInteger (Δ_q) = Δ_q` for `q ≥ 2`. -/
lemma distToInteger_paramDelta_eq (N q : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hq : 2 ≤ q) :
    distToInteger (paramDelta N q) = paramDelta N q := by
  have hqpos : 0 < q := by omega
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hpos : 0 < paramDelta N q := paramDelta_pos N q hNpos hqpos
  have hhalf : paramDelta N q ≤ 1 / 2 := paramDelta_le_half N q hN hq
  exact distToInteger_eq_self (paramDelta N q) hpos.le hhalf

/-- `‖D_N(Δ_q)‖ ≤ qQ/2` for `q ≥ 2`. -/
lemma norm_dirichletKernel_paramDelta_le (N q : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hq : 2 ≤ q) :
    ‖dirichletKernel N (paramDelta N q)‖ ≤ (q : ℝ) * paramQ N / 2 := by
  have hqpos : 0 < q := by omega
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hpos : 0 < paramDelta N q := paramDelta_pos N q hNpos hqpos
  have hdist : distToInteger (paramDelta N q) = paramDelta N q := distToInteger_paramDelta_eq N q hN hq
  have hdpos : 0 < distToInteger (paramDelta N q) := by rw [hdist]; exact hpos
  have hb := norm_dirichletKernel_le_inv_two_dist N hdpos
  rw [hdist] at hb
  refine hb.trans ?_
  have hQ2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hQpos : (0 : ℝ) < paramQ N := by linarith
  rw [show paramDelta N q = 1 / ((q : ℝ) * paramQ N) from rfl]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 / ((q : ℝ) * paramQ N)))
    (by norm_num : (0 : ℝ) < 2)]
  field_simp
  ring_nf
  nlinarith

/-- `D_N` is even in the sense needed at the pole arc: `D_N(1 − Δ) = D_N(Δ)`. -/
lemma dirichletKernel_one_sub_paramDelta (N q : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hq : 2 ≤ q) :
    dirichletKernel N (1 - paramDelta N q) = dirichletKernel N (paramDelta N q) := by
  have hqpos : 0 < q := by omega
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hpos : 0 < paramDelta N q := paramDelta_pos N q hNpos hqpos
  have hhalf : paramDelta N q ≤ 1 / 2 := paramDelta_le_half N q hN hq
  -- `1 − Δ = (-Δ) + 1`
  rw [show (1 : ℝ) - paramDelta N q = (-(paramDelta N q)) + 1 from by ring,
    dirichletKernel_add_one]
  -- `D_N(-Δ) = D_N(Δ)` via the sine form
  have hsin : Real.sin (Real.pi * (-(paramDelta N q))) ≠ 0 := by
    have hd : distToInteger (-(paramDelta N q)) = paramDelta N q := by
      rw [distToInteger_neg, distToInteger_paramDelta_eq N q hN hq]
    have h2 := abs_sin_ge_two_mul_distToInteger (-(paramDelta N q))
    have hpos2 : 0 < |Real.sin (Real.pi * (-(paramDelta N q)))| := by
      rw [hd] at h2
      exact lt_of_lt_of_le (by linarith) h2
    exact abs_pos.mp hpos2
  have hsin2 : Real.sin (Real.pi * paramDelta N q) ≠ 0 := by
    have hd := distToInteger_paramDelta_eq N q hN hq
    have h2 := abs_sin_ge_two_mul_distToInteger (paramDelta N q)
    rw [hd] at h2
    have hpos2 : 0 < |Real.sin (Real.pi * paramDelta N q)| := lt_of_lt_of_le (by linarith) h2
    exact abs_pos.mp hpos2
  rw [dirichletKernel_eq_sin N (-(paramDelta N q)) hsin,
    dirichletKernel_eq_sin N (paramDelta N q) hsin2]
  have hnum : Real.sin (Real.pi * (((2 * N + 1 : ℕ) : ℝ) * (-(paramDelta N q))))
      = - Real.sin (Real.pi * (((2 * N + 1 : ℕ) : ℝ) * (paramDelta N q))) := by
    rw [show Real.pi * (((2 * N + 1 : ℕ) : ℝ) * (-(paramDelta N q)))
        = -(Real.pi * (((2 * N + 1 : ℕ) : ℝ) * (paramDelta N q))) from by ring, Real.sin_neg]
  have hden : Real.sin (Real.pi * (-(paramDelta N q)))
      = - Real.sin (Real.pi * (paramDelta N q)) := by
    rw [show Real.pi * (-(paramDelta N q)) = -(Real.pi * (paramDelta N q)) from by ring, Real.sin_neg]
  rw [hnum, hden, neg_div_neg_eq]

/-- **`V`-term: the pole-arc integral of `D_N'` is `≤ q₀Q`.** -/
lemma norm_integral_poleArc_dirichletKernelDeriv_le (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) :
    ‖∫ α in majorArc N (poleDen m b) (poleNum m b),
        dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
      ≤ (poleDen m b : ℝ) * paramQ N := by
  have hm0 : 0 < m := by omega
  have hp := poleNum_pos_lt m b hb hbm
  have hq0 : 2 ≤ poleDen m b := two_le_poleDen m b hb hbm
  have hpadd := poleNum_div_poleDen_add m b hb hbm
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hq0pos : 0 < poleDen m b := by omega
  have hΔpos : 0 < paramDelta N (poleDen m b) := paramDelta_pos N (poleDen m b) hNpos hq0pos
  set p : ℝ := (poleNum m b : ℝ) / (poleDen m b : ℝ) with hpdef
  set Δ : ℝ := paramDelta N (poleDen m b) with hΔdef
  have hpadd' : p + (b : ℝ) / (m : ℝ) = 1 := by rw [hpdef]; exact hpadd
  have hmaj := majorArc_eq_Icc N (poleDen m b) (poleNum m b) hN (by omega : 1 ≤ poleDen m b)
    hp.1 hp.2
  have hlu : p - Δ ≤ p + Δ := by linarith
  have hftc : (∫ α in (p - Δ)..(p + Δ),
      dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
      = dirichletKernel N (p + Δ + (b : ℝ) / (m : ℝ))
        - dirichletKernel N (p - Δ + (b : ℝ) / (m : ℝ)) :=
    intervalIntegral_dirichletKernelDeriv_shift N ((b : ℝ) / (m : ℝ)) hlu
  have hset : (∫ α in majorArc N (poleDen m b) (poleNum m b),
        dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
      = ∫ α in (p - Δ)..(p + Δ), dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)) := by
    rw [hmaj]
    exact (interval_integral_eq_setIntegral_Icc' (p - Δ) (p + Δ) hlu
      (fun α => dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))).symm
  -- rewrite the two boundary values as `1 + Δ` and `1 - Δ`
  have hu : p + Δ + (b : ℝ) / (m : ℝ) = 1 + Δ := by linarith
  have hl : p - Δ + (b : ℝ) / (m : ℝ) = 1 - Δ := by linarith
  rw [hset, hftc, hu, hl]
  -- `‖D_N(1+Δ)‖ = ‖D_N(Δ)‖` and `‖D_N(1−Δ)‖ = ‖D_N(Δ)‖`
  have h1 : dirichletKernel N (1 + Δ) = dirichletKernel N Δ := by
    rw [show (1 : ℝ) + Δ = Δ + 1 from by ring, dirichletKernel_add_one]
  have h2 : dirichletKernel N (1 - Δ) = dirichletKernel N Δ := by
    rw [hΔdef]
    exact dirichletKernel_one_sub_paramDelta N (poleDen m b) hN hq0
  rw [h1, h2]
  have hb1 := norm_dirichletKernel_paramDelta_le N (poleDen m b) hN hq0
  rw [← hΔdef] at hb1
  calc ‖dirichletKernel N Δ - dirichletKernel N Δ‖ = 0 := by simp
    _ ≤ (poleDen m b : ℝ) * paramQ N := by
        have hq0R : (0 : ℝ) < (poleDen m b : ℝ) := by exact_mod_cast hq0pos
        have hQpos : (0 : ℝ) < paramQ N := by
          have := paramQ_ge_two N hN
          linarith
        positivity

/-- `distToInteger (b/m) ≥ 1/m` for `1 ≤ b < m`. -/
lemma one_div_le_distToInteger_div (m b : ℕ) (hb : 1 ≤ b) (hbm : b < m) :
    1 / (m : ℝ) ≤ distToInteger ((b : ℝ) / (m : ℝ)) := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hc0 : 0 ≤ (b : ℝ) / (m : ℝ) := by positivity
  have hc1 : (b : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hmR]; exact_mod_cast (by omega : b ≤ m)
  rw [distToInteger_eq_min_sub _ hc0 hc1]
  apply le_min
  · have h1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    exact div_le_div_of_nonneg_right h1 hmR.le
  · have h2 : (b : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m)
    have heq : (1 : ℝ) / (m : ℝ) + (b : ℝ) / (m : ℝ) = ((b : ℝ) + 1) / (m : ℝ) := by
      field_simp
      ring
    have hle : ((b : ℝ) + 1) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr h2
    linarith [heq, hle]

/-- **`V`-term: the `q = 1` arc contribution.**  `M(1,0)` splits into two pieces; by periodicity
the integral equals `D_N(Δ₁+c) − D_N(1−Δ₁+c)`, and both boundary values are `≤ m`. -/
lemma norm_integral_oneArc_dirichletKernelDeriv_le (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hmP : (m : ℝ) ≤ paramP N) :
    ‖∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 2 * (m : ℝ) := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hQ2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
  have hQpos : (0 : ℝ) < paramQ N := by linarith
  have hQ2m : 2 * (m : ℝ) ≤ paramQ N := by
    have h2 : 2 * paramP N ≤ paramQ N := by
      rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ (by linarith [paramP_ge_one N])]
      linarith [hN]
    linarith
  set Δ₁ : ℝ := paramDelta N 1 with hΔ₁def
  have hΔ₁pos : 0 < Δ₁ := by
    rw [hΔ₁def, paramDelta_one_eq]; positivity
  have hΔ₁half : Δ₁ ≤ 1 / 2 := by
    rw [hΔ₁def, paramDelta_one_eq, div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hΔ₁le1 : Δ₁ ≤ 1 := by linarith
  have hQgt2 : 2 < paramQ N := by
    have hP1' : (1 : ℝ) ≤ paramP N := paramP_ge_one N
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by nlinarith [hN, hP1']
    have hPgt : 1 < paramP N := paramP_gt_one N (by exact_mod_cast hN2)
    have h2P : 2 * paramP N ≤ paramQ N := by
      rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ (by linarith)]
      linarith [hN]
    linarith
  have hΔ₁half_lt : Δ₁ < 1 / 2 := by
    rw [hΔ₁def, paramDelta_one_eq, div_lt_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hQinv_le : Δ₁ ≤ 1 / (2 * (m : ℝ)) := by
    rw [hΔ₁def, paramDelta_one_eq, div_le_div_iff₀ hQpos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    linarith [hQ2m]
  -- distance lower bound `dist(c) ≥ 1/m`
  have hdc : 1 / (m : ℝ) ≤ distToInteger ((b : ℝ) / (m : ℝ)) :=
    one_div_le_distToInteger_div m b hb hbm
  -- boundary value bounds
  have hbound : ∀ y : ℝ, 1 / (2 * (m : ℝ)) ≤ distToInteger y →
      ‖dirichletKernel N y‖ ≤ (m : ℝ) := by
    intro y hy
    have hypos : 0 < distToInteger y := by linarith
    have hb1 := norm_dirichletKernel_le_inv_two_dist N hypos
    refine hb1.trans ?_
    have hpos : (0 : ℝ) < 2 * distToInteger y := by linarith
    rw [div_le_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_left hy (le_of_lt hmR)
    have hhalf : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp
    rw [hhalf] at hmul
    linarith
  -- the two shifted boundary points
  set c : ℝ := (b : ℝ) / (m : ℝ) with hcdef
  have hd1 : 1 / (2 * (m : ℝ)) ≤ distToInteger (c + Δ₁) := by
    have hle : distToInteger c ≤ distToInteger (c + Δ₁) + distToInteger Δ₁ := by
      have h := distToInteger_add_le (c + Δ₁) (-Δ₁)
      rw [show (c + Δ₁) + (-Δ₁) = c by ring, distToInteger_neg] at h
      exact h
    have hdΔ : distToInteger Δ₁ = Δ₁ := distToInteger_eq_self Δ₁ hΔ₁pos.le hΔ₁half
    rw [hdΔ] at hle
    have heq : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
      field_simp
      ring
    linarith [hdc, hle, hQinv_le, heq]
  have hd2 : 1 / (2 * (m : ℝ)) ≤ distToInteger (c - Δ₁) := by
    have hle : distToInteger c ≤ distToInteger (c - Δ₁) + distToInteger Δ₁ := by
      have h := distToInteger_add_le (c - Δ₁) Δ₁
      rwa [sub_add_cancel] at h
    have hdΔ : distToInteger Δ₁ = Δ₁ := distToInteger_eq_self Δ₁ hΔ₁pos.le hΔ₁half
    rw [hdΔ] at hle
    have heq : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
      field_simp
      ring
    linarith [hdc, hle, hQinv_le, heq]
  -- set-integral decomposition of the `q = 1` arc
  have hmaj : majorArc N 1 0 = Set.Icc (0 : ℝ) Δ₁ ∪ Set.Icc (1 - Δ₁) 1 := by
    rw [hΔ₁def]; exact majorArc_one_zero_eq N hΔ₁pos hΔ₁le1
  have hcont : Continuous (fun α : ℝ => dirichletKernelDeriv N (α + c)) :=
    (continuous_dirichletKernelDeriv N).comp (by fun_prop)
  have hdisj : Disjoint (Set.Icc (0 : ℝ) Δ₁) (Set.Icc (1 - Δ₁) 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    rcases hx0 with ⟨_, hx0hi⟩
    rcases hx1 with ⟨hx1lo, _⟩
    have h1 : x < 1 / 2 := lt_of_le_of_lt hx0hi hΔ₁half_lt
    linarith
  have hsplit : (∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + c))
      = (∫ α in Set.Icc (0 : ℝ) Δ₁, dirichletKernelDeriv N (α + c))
        + ∫ α in Set.Icc (1 - Δ₁) 1, dirichletKernelDeriv N (α + c) := by
    rw [hmaj, MeasureTheory.setIntegral_union hdisj isClosed_Icc.measurableSet
      (hcont.integrableOn_Icc) (hcont.integrableOn_Icc)]
  have hI1 : (∫ α in Set.Icc (0 : ℝ) Δ₁, dirichletKernelDeriv N (α + c))
      = dirichletKernel N (Δ₁ + c) - dirichletKernel N c := by
    rw [← interval_integral_eq_setIntegral_Icc' 0 Δ₁ hΔ₁pos.le
      (fun α => dirichletKernelDeriv N (α + c))]
    have h := intervalIntegral_dirichletKernelDeriv_shift N c hΔ₁pos.le
    rw [h]; congr 2 <;> ring
  have hI2 : (∫ α in Set.Icc (1 - Δ₁) 1, dirichletKernelDeriv N (α + c))
      = dirichletKernel N c - dirichletKernel N (1 - Δ₁ + c) := by
    rw [← interval_integral_eq_setIntegral_Icc' (1 - Δ₁) 1 (by linarith)
      (fun α => dirichletKernelDeriv N (α + c))]
    have h := intervalIntegral_dirichletKernelDeriv_shift N c (by linarith : (1 - Δ₁) ≤ 1)
    rw [h]
    have hp1 : dirichletKernel N (1 + c) = dirichletKernel N c := by
      rw [show (1 : ℝ) + c = c + 1 from by ring, dirichletKernel_add_one]
    rw [hp1]
  -- the total is `D(Δ₁+c) − D(1−Δ₁+c)`, and `1−Δ₁+c = c−Δ₁` up to an integer
  have hper : dirichletKernel N (1 - Δ₁ + c) = dirichletKernel N (c - Δ₁) := by
    rw [show (1 : ℝ) - Δ₁ + c = (c - Δ₁) + 1 from by ring, dirichletKernel_add_one]
  rw [hsplit, hI1, hI2, hper]
  have hb1 : ‖dirichletKernel N (Δ₁ + c)‖ ≤ (m : ℝ) := by
    apply hbound
    rw [show Δ₁ + c = c + Δ₁ from by ring]
    exact hd1
  have hb2 : ‖dirichletKernel N (c - Δ₁)‖ ≤ (m : ℝ) := hbound _ hd2
  have hstep : (dirichletKernel N (Δ₁ + c) - dirichletKernel N c)
      + (dirichletKernel N c - dirichletKernel N (c - Δ₁))
      = dirichletKernel N (Δ₁ + c) - dirichletKernel N (c - Δ₁) := by ring
  rw [hstep]
  calc ‖dirichletKernel N (Δ₁ + c) - dirichletKernel N (c - Δ₁)‖
      ≤ ‖dirichletKernel N (Δ₁ + c)‖ + ‖dirichletKernel N (c - Δ₁)‖ := norm_sub_le _ _
    _ ≤ (m : ℝ) + (m : ℝ) := by linarith
    _ = 2 * (m : ℝ) := by ring

/-- Generic pole-term extraction: for any family `F q a`, the arc double sum equals the pole term
plus the same sum with the pole arc replaced by `0`. -/
lemma sum_majorArc_eq_pole_add_of (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hmP : (m : ℝ) ≤ paramP N)
    (F : ℕ → ℕ → ℂ) :
    (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), F q a)
      = F (poleDen m b) (poleNum m b)
        + ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else F q a) := by
  have hq0 := two_le_poleDen m b hb hbm
  have hp := poleNum_pos_lt m b hb hbm
  have hcop := poleDen_coprime m b hb hbm
  have hq0mem : poleDen m b ∈
      ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q) := by
    have hq0P : (poleDen m b : ℝ) ≤ paramP N :=
      le_trans (by exact_mod_cast poleDen_le m b) hmP
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hq0P), by omega⟩, by omega⟩
  have ha0mem : poleNum m b ∈
      (Finset.range (poleDen m b)).filter (fun a => Nat.Coprime a (poleDen m b)) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.2, hcop⟩
  have hinner : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), F q a)
        = (if q = poleDen m b then F (poleDen m b) (poleNum m b) else 0)
          + ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else F q a) := by
    intro q hq
    by_cases hqq : q = poleDen m b
    · rw [hqq]
      have h1 : (∑ a ∈ (Finset.range (poleDen m b)).filter
            (fun a => Nat.Coprime a (poleDen m b)),
            (if (a = poleNum m b) then (0 : ℂ) else F (poleDen m b) a))
          = (∑ a ∈ (Finset.range (poleDen m b)).filter
              (fun a => Nat.Coprime a (poleDen m b)), F (poleDen m b) a)
            - F (poleDen m b) (poleNum m b) := by
        have hsplit : (∑ a ∈ (Finset.range (poleDen m b)).filter
              (fun a => Nat.Coprime a (poleDen m b)),
              (if (a = poleNum m b) then (0 : ℂ) else F (poleDen m b) a))
            = ∑ a ∈ (Finset.range (poleDen m b)).filter
                (fun a => Nat.Coprime a (poleDen m b)),
                (F (poleDen m b) a - (if (a = poleNum m b) then F (poleDen m b) a else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : a = poleNum m b
          · simp [ha]
          · simp [ha]
        rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp [ha0mem]
      simp only [eq_self_iff_true, true_and, if_true]
      rw [h1]
      ring
    · simp only [hqq, if_false, false_and]
      ring
  have houter : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), (if q = poleDen m b then F (poleDen m b) (poleNum m b) else 0))
      = F (poleDen m b) (poleNum m b) := by
    rw [Finset.sum_ite_eq']
    simp [hq0mem]
  calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), F q a)
      = ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
          ((if q = poleDen m b then F (poleDen m b) (poleNum m b) else 0)
            + ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else F q a)) :=
        Finset.sum_congr rfl hinner
    _ = F (poleDen m b) (poleNum m b)
          + ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
              ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else F q a) := by
        rw [Finset.sum_add_distrib, houter]

/-- `D_N'` is `1`-periodic. -/
lemma dirichletKernelDeriv_add_one (J : ℕ) (x : ℝ) :
    dirichletKernelDeriv J (x + 1) = dirichletKernelDeriv J x := by
  unfold dirichletKernelDeriv
  apply Finset.sum_congr rfl
  intro k _
  rw [show ((((k : ℤ) - (J : ℤ) : ℝ))) * (x + 1)
      = ((((k : ℤ) - (J : ℤ) : ℝ))) * x + ((((k : ℤ) - (J : ℤ) : ℝ))) * 1 from by ring,
    ← e_add]
  have hInt : e ((((k : ℤ) - (J : ℤ) : ℝ)) * 1) = 1 := by
    rw [mul_one]
    simpa using e_int ((k : ℤ) - (J : ℤ))
  rw [hInt, mul_one]

/-- **Per-arc `V`-term bound.**  Every arc with `q ≥ 2` contributes at most `2qm`, except the pole
arc which contributes at most `q₀Q` (in fact `0`). -/
lemma norm_integral_majorArc_dirichletKernelDeriv_le_pole (N q a m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q)
    (hm : 1 ≤ m) (hmP : (m : ℝ) ≤ paramP N)
    (hb : 1 ≤ b) (hbm : b < m) (ha1 : 1 ≤ a) (haq : a < q)
    (hcop : Nat.Coprime a q) :
    ‖∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
      ≤ (if (q = poleDen m b ∧ a = poleNum m b) then (poleDen m b : ℝ) * paramQ N
          else 2 * ((q : ℝ) * (m : ℝ))) := by
  by_cases hp : q = poleDen m b ∧ a = poleNum m b
  · rw [if_pos hp]
    rw [hp.1, hp.2]
    exact norm_integral_poleArc_dirichletKernelDeriv_le N m b hN hb hbm
  · rw [if_neg hp]
    have hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ) := by
      intro n hn
      exact hp ((majorArc_center_int_iff_pole m b hb hbm (q := q) (a := a) (by omega) haq
        hcop).mp ⟨n, hn⟩)
    exact norm_integral_majorArc_dirichletKernelDeriv_le N q a m b hN hq hm hmP ha1 haq hint

/-- **Window integral of `D_N'` is the negative of the denominator-`1` arc integral.**
`∫_{1/Q}^{1−1/Q} D_N'(·+c) = −∫_{M(1,0)} D_N'(·+c)`, because the full-circle integral vanishes
and `M(1,0)` covers the two boundary strips. -/
lemma integral_Icc_inv_paramQ_dirichletKernelDeriv_eq_neg_oneArc (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) (hb : 1 ≤ b) (hbm : b < m)
    (hmP : (m : ℝ) ≤ paramP N) :
    (∫ α in (1 / paramQ N)..(1 - 1 / paramQ N),
        dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
      = - ∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)) := by
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hQ2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
  have hQpos : (0 : ℝ) < paramQ N := by linarith
  have hQ2m : 2 * (m : ℝ) ≤ paramQ N := by
    have h2 : 2 * paramP N ≤ paramQ N := by
      rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ (by linarith [paramP_ge_one N])]
      linarith [hN]
    linarith
  have hΔ₁eq : paramDelta N 1 = 1 / paramQ N := paramDelta_one_eq N
  have hΔ₁pos : 0 < paramDelta N 1 := paramDelta_one_pos N hN
  have hΔ₁half : paramDelta N 1 < 1 / 2 := by
    rw [hΔ₁eq, div_lt_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 2)]
    have hP1' : (1 : ℝ) ≤ paramP N := paramP_ge_one N
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by nlinarith [hN, hP1']
    have hPgt : 1 < paramP N := paramP_gt_one N (by exact_mod_cast hN2)
    have h2P : 2 * paramP N ≤ paramQ N := by
      rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ (by linarith)]
      linarith [hN]
    linarith
  have hΔ₁le1 : paramDelta N 1 ≤ 1 := by linarith
  set c : ℝ := (b : ℝ) / (m : ℝ) with hcdef
  have hcont : Continuous (fun α : ℝ => dirichletKernelDeriv N (α + c)) :=
    (continuous_dirichletKernelDeriv N).comp (by fun_prop)
  have hper : ∀ x : ℝ, dirichletKernelDeriv N (x + 1 + c) = dirichletKernelDeriv N (x + c) := by
    intro x
    have h := dirichletKernelDeriv_add_one N (x + c)
    simpa only [add_assoc, add_comm, add_left_comm] using h
  -- full-circle integral vanishes
  have hzero : (∫ α in (0 : ℝ)..1, dirichletKernelDeriv N (α + c)) = 0 :=
    integral_dirichletKernelDeriv_one N c
  -- the `q = 1` arc is the two boundary strips
  have hmaj : majorArc N 1 0 = Set.Icc (0 : ℝ) (paramDelta N 1) ∪ Set.Icc (1 - paramDelta N 1) 1 :=
    majorArc_one_zero_eq N hΔ₁pos hΔ₁le1
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (paramDelta N 1)) (Set.Icc (1 - paramDelta N 1) 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    rcases hx0 with ⟨_, hx0hi⟩
    rcases hx1 with ⟨hx1lo, _⟩
    linarith
  have hone : (∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + c))
      = (∫ α in (0 : ℝ)..(paramDelta N 1), dirichletKernelDeriv N (α + c))
        + ∫ α in (1 - paramDelta N 1)..1, dirichletKernelDeriv N (α + c) := by
    rw [hmaj, MeasureTheory.setIntegral_union hdisj isClosed_Icc.measurableSet
      (hcont.integrableOn_Icc) (hcont.integrableOn_Icc)]
    congr 1
    · exact (interval_integral_eq_setIntegral_Icc' 0 (paramDelta N 1) hΔ₁pos.le _).symm
    · exact (interval_integral_eq_setIntegral_Icc' (1 - paramDelta N 1) 1 (by linarith) _).symm
  -- split the full-circle integral
  have hAdj1 : (∫ α in (0 : ℝ)..1, dirichletKernelDeriv N (α + c))
      = (∫ α in (0 : ℝ)..(1 - paramDelta N 1), dirichletKernelDeriv N (α + c))
        + ∫ α in (1 - paramDelta N 1)..1, dirichletKernelDeriv N (α + c) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hAdj2 : (∫ α in (0 : ℝ)..(1 - paramDelta N 1), dirichletKernelDeriv N (α + c))
      = (∫ α in (0 : ℝ)..(paramDelta N 1), dirichletKernelDeriv N (α + c))
        + ∫ α in (paramDelta N 1)..(1 - paramDelta N 1), dirichletKernelDeriv N (α + c) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  -- conclude
  have hmain : (∫ α in (paramDelta N 1)..(1 - paramDelta N 1), dirichletKernelDeriv N (α + c))
      = - ((∫ α in (0 : ℝ)..(paramDelta N 1), dirichletKernelDeriv N (α + c))
        + ∫ α in (1 - paramDelta N 1)..1, dirichletKernelDeriv N (α + c)) := by
    have hsum : (∫ α in (0 : ℝ)..(paramDelta N 1), dirichletKernelDeriv N (α + c))
        + (∫ α in (paramDelta N 1)..(1 - paramDelta N 1), dirichletKernelDeriv N (α + c))
        + (∫ α in (1 - paramDelta N 1)..1, dirichletKernelDeriv N (α + c)) = 0 := by
      rw [← hAdj2, ← hAdj1]
      exact hzero
    linear_combination hsum
  rw [hone, show (1 : ℝ) / paramQ N = paramDelta N 1 from hΔ₁eq.symm]
  exact hmain

/-- **Decomposition of `∫_𝔪 D_N'`.**  The minor-arc integral of `D_N'(·+c)` equals minus the sum
of the denominator-`1` arc, the pole arc and the non-pole `q ≥ 2` arcs. -/
lemma integral_minorArcs_dirichletKernelDeriv_eq (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) (hb : 1 ≤ b) (hbm : b < m)
    (hmP : (m : ℝ) ≤ paramP N) :
    (∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
      = - ((∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
        + (∫ α in majorArc N (poleDen m b) (poleNum m b),
              dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
        + ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))) := by
  set c : ℝ := (b : ℝ) / (m : ℝ) with hcdef
  have hcont : Continuous (fun α : ℝ => dirichletKernelDeriv N (α + c)) :=
    (continuous_dirichletKernelDeriv N).comp (by fun_prop)
  have hper : ∀ x : ℝ, dirichletKernelDeriv N (x + 1 + c) = dirichletKernelDeriv N (x + c) := by
    intro x
    have h := dirichletKernelDeriv_add_one N (x + c)
    simpa only [add_assoc, add_comm, add_left_comm] using h
  have hIcc : (∫ α in Set.Icc (0 : ℝ) 1, dirichletKernelDeriv N (α + c)) = 0 := by
    rw [← interval_integral_eq_setIntegral_Icc' 0 1 (by norm_num)
      (fun α => dirichletKernelDeriv N (α + c))]
    exact integral_dirichletKernelDeriv_one N c
  have hdec := integral_minorArcs_eq_Icc_inv_paramQ_sub_sum N hN hP2 hP4 hcont hper
  have hwin := integral_Icc_inv_paramQ_dirichletKernelDeriv_eq_neg_oneArc N m b hN hP2 hP4 hb hbm hmP
  have hsplit := sum_majorArc_eq_pole_add_of N m b hN hb hbm hmP
    (fun q a => ∫ α in majorArc N q a, dirichletKernelDeriv N (α + c))
  rw [hdec, hwin, hsplit]
  ring

/-- **Summed `V`-term arc bound**: the non-pole `q ≥ 2` arcs contribute at most `16mP³` in total. -/
lemma sum_norm_intervalIntegral_majorArc_deriv_le (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hm : 1 ≤ m) (hmP : (m : ℝ) ≤ paramP N) :
    (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖)
      ≤ 16 * (m : ℝ) * (paramP N) ^ 3 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0 : ℝ) < paramP N := by linarith
  have hterm : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
        else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
        ≤ 2 * ((q : ℝ) * (m : ℝ)) := by
    intro q hq a ha
    by_cases hp : q = poleDen m b ∧ a = poleNum m b
    · rw [if_pos hp, norm_zero]
      positivity
    · rw [if_neg hp]
      have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2
      have haq : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
      have ha1 : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h
          have hg : Nat.gcd 0 q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
          rw [Nat.gcd_zero_left] at hg
          omega
        · exact h
      have h := norm_integral_majorArc_dirichletKernelDeriv_le_pole N q a m b hN hq2 hm hmP hb hbm
        ha1 haq hcop
      rwa [if_neg hp] at h
  have hinner : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖)
        ≤ 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) := by
    intro q hq
    calc (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖)
        ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), 2 * ((q : ℝ) * (m : ℝ)) :=
          Finset.sum_le_sum (fun a ha => hterm q hq a ha)
      _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
            * (2 * ((q : ℝ) * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (2 * ((q : ℝ) * (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
              ≤ ((Finset.range q).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            _ = (q : ℝ) := by simp
      _ = 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) := by ring
  have hsub : ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q) ⊆ Finset.range (Nat.floor (paramP N) + 1) :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsum2 : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
      ≤ 8 * (paramP N) ^ 3 := by
    have hcard_le : ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ≤ 2 * paramP N := by
      have h1 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (by positivity)
      push_cast
      linarith
    calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
        ≤ ∑ q ∈ Finset.range (Nat.floor (paramP N) + 1), (q : ℝ) * (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ^ 3 := sum_range_mul_self_le_cube _
      _ ≤ (2 * paramP N) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity) hcard_le
      _ = 8 * (paramP N) ^ 3 := by ring
  calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖)
      ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = 2 * (m : ℝ) * (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (m : ℝ) * (8 * (paramP N) ^ 3) := by
        apply mul_le_mul_of_nonneg_left hsum2
        positivity
    _ = 16 * (m : ℝ) * (paramP N) ^ 3 := by ring

/-- **`V`-term: the minor-arc integral of `D_N'` is `≪ mQ`.**  Concretely
`‖∫_𝔪 D_N'(α+b/m) dα‖ ≤ 19 mQ` (for `2P² ≤ N`, `P⁴ ≤ N`, `1 ≤ b < m ≤ P`). -/
lemma norm_integral_minorArcs_dirichletKernelDeriv_le (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) (hb : 1 ≤ b) (hbm : b < m)
    (hmP : (m : ℝ) ≤ paramP N) :
    ‖∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 19 * (m : ℝ) * paramQ N := by
  have hm0 : 0 < m := by omega
  have hm : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hQpos : (0 : ℝ) < paramQ N := by
    have := paramQ_ge_two N hN
    linarith
  have hQ2m : 2 * (m : ℝ) ≤ paramQ N := by
    have h2 : 2 * paramP N ≤ paramQ N := by
      rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ (by linarith [paramP_ge_one N])]
      linarith [hN]
    linarith
  set c : ℝ := (b : ℝ) / (m : ℝ) with hcdef
  have hdecomp := integral_minorArcs_dirichletKernelDeriv_eq N m b hN hP2 hP4 hb hbm hmP
  rw [hdecomp]
  set I1 : ℂ := ∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + c) with hI1def
  set I2 : ℂ := ∫ α in majorArc N (poleDen m b) (poleNum m b),
      dirichletKernelDeriv N (α + c) with hI2def
  set S : ℂ := ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
          else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + c)) with hSdef
  have hI1b : ‖I1‖ ≤ 2 * (m : ℝ) := by
    rw [hI1def]
    exact norm_integral_oneArc_dirichletKernelDeriv_le N m b hN hb hbm hmP
  have hI2b : ‖I2‖ ≤ (poleDen m b : ℝ) * paramQ N := by
    rw [hI2def]
    exact norm_integral_poleArc_dirichletKernelDeriv_le N m b hN hb hbm
  have hSb : ‖S‖ ≤ 16 * (m : ℝ) * (paramP N) ^ 3 := by
    rw [hSdef]
    calc ‖∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
              else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + c))‖
        ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + c))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ‖(if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + c))‖ :=
          Finset.sum_le_sum (fun q _ => norm_sum_le _ _)
      _ ≤ 16 * (m : ℝ) * (paramP N) ^ 3 :=
          sum_norm_intervalIntegral_majorArc_deriv_le N m b hN hb hbm hm hmP
  have htri : ‖-(I1 + I2 + S)‖ ≤ ‖I1‖ + ‖I2‖ + ‖S‖ := by
    have h1 : ‖-(I1 + I2 + S)‖ = ‖I1 + I2 + S‖ := norm_neg _
    rw [h1]
    have h2 := norm_add_le (I1 + I2) S
    have h3 := norm_add_le I1 I2
    linarith
  have hq0m : (poleDen m b : ℝ) ≤ (m : ℝ) := by exact_mod_cast poleDen_le m b
  have hcube : (paramP N) ^ 3 ≤ paramQ N := paramP_cube_le_paramQ N hP4
  have hstep : ‖I1‖ + ‖I2‖ + ‖S‖ ≤ 19 * (m : ℝ) * paramQ N := by
    have hq0Q : (poleDen m b : ℝ) * paramQ N ≤ (m : ℝ) * paramQ N :=
      mul_le_mul_of_nonneg_right hq0m hQpos.le
    have h16 : 16 * (m : ℝ) * (paramP N) ^ 3 ≤ 16 * (m : ℝ) * paramQ N := by
      have := mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ 16 * (m : ℝ))
      linarith
    have hQ1 : (1 : ℝ) ≤ paramQ N := by
      have h2 := paramQ_ge_two N hN
      linarith
    have h2m : 2 * (m : ℝ) ≤ 2 * (m : ℝ) * paramQ N := by
      have := mul_le_mul_of_nonneg_left hQ1 (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ))
      linarith
    linarith
  calc ‖-(I1 + I2 + S)‖ ≤ ‖I1‖ + ‖I2‖ + ‖S‖ := htri
    _ ≤ 19 * (m : ℝ) * paramQ N := hstep

/-- **Weighted class-sum identity** (derivative of the pointwise class-sum identity):
`Σ_{|k|≤N, k≡a(q)} 2πi·k·e(kα) = (1/q)Σ_{b<q} e(−ab/q)·D_N'(α+b/q)`. -/
lemma class_sum_weighted_cexp_eq_shifted_kernel (N q : ℕ) (hq : 0 < q) (a : ℤ) (α : ℝ) :
    (∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then (2 * Real.pi * Complex.I * (((j : ℤ) - (N : ℤ) : ℝ)))
            * e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0)
      = (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) * dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ)) := by
  have hfun : (fun α : ℝ => ∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0)
      = (fun α : ℝ => (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) * dirichletKernel N (α + (b : ℝ) / (q : ℝ))) := by
    funext α
    exact class_sum_cexp_eq_shifted_kernel N q hq a α
  have hL : HasDerivAt (fun α : ℝ => ∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0)
      (∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then (2 * Real.pi * Complex.I * (((j : ℤ) - (N : ℤ) : ℝ)))
            * e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0) α := by
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
    · simp only [if_pos h]
      exact hasDerivAt_e_mul ((((j : ℤ) - (N : ℤ) : ℝ))) α
    · simp only [if_neg h]
      exact hasDerivAt_const (c := (0 : ℂ)) α
  have hR : HasDerivAt (fun α : ℝ => (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
        e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) * dirichletKernel N (α + (b : ℝ) / (q : ℝ)))
      ((1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
        e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) * dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))) α := by
    have hsum : HasDerivAt (fun α : ℝ => ∑ b ∈ Finset.range q,
        e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) * dirichletKernel N (α + (b : ℝ) / (q : ℝ)))
        (∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) * dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))) α := by
      refine HasDerivAt.fun_sum (fun b _ => ?_)
      have hb := (hasDerivAt_dirichletKernel N (α + (b : ℝ) / (q : ℝ))).comp_add_const α
        ((b : ℝ) / (q : ℝ))
      exact hb.const_mul (e (-((a : ℝ) * (b : ℝ) / (q : ℝ))))
    exact hsum.const_mul (1 / (q : ℂ))
  rw [hfun] at hL
  exact hL.unique hR

/-- **Integrated weighted class-sum identity** (the `V`-term of Lemma 17.9a):
`Σ_j [q ∣ (j−N−a)] 2πi·k·∫_𝔪 e(kα) = (1/q)Σ_{b<q} e(−ab/q)·∫_𝔪 D_N'(α+b/q)`, `k = j−N`. -/
lemma integral_minorArcs_class_weighted_cexp_eq (N q : ℕ) (hq : 0 < q) (a : ℤ) :
    (∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then (2 * Real.pi * Complex.I * (((j : ℤ) - (N : ℤ) : ℝ))) *
            ∫ α in minorArcs N, e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0)
      = (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            ∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ)) := by
  have hmeas : MeasurableSet (minorArcs N) := by
    unfold minorArcs
    exact measurableSet_Icc.diff (majorArcs_measurable N)
  have hsub : minorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => hx.1
  -- integrability of the weighted class summands
  have hintL : ∀ j ∈ Finset.range (2 * N + 1), MeasureTheory.IntegrableOn
      (fun α : ℝ => if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
        then (2 * Real.pi * Complex.I * (((j : ℤ) - (N : ℤ) : ℝ))) *
          e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0) (minorArcs N) := by
    intro j _
    by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
    · simp only [h, if_true]
      have hcont : Continuous (fun α : ℝ =>
          (2 * Real.pi * Complex.I * (((j : ℤ) - (N : ℤ) : ℝ))) *
            e ((((j : ℤ) - (N : ℤ) : ℝ)) * α)) := by
        unfold e
        fun_prop
      exact (hcont.integrableOn_Icc).mono_set hsub
    · simp only [h, if_false]
      exact MeasureTheory.integrableOn_zero
  -- integrability of the shifted derivative kernels
  have hintR : ∀ b ∈ Finset.range q, MeasureTheory.IntegrableOn
      (fun α : ℝ => e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
        dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))) (minorArcs N) := by
    intro b _
    have hcont : Continuous
        (fun α : ℝ => dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))) :=
      (continuous_dirichletKernelDeriv N).comp (by fun_prop)
    have hint : MeasureTheory.IntegrableOn
        (fun α : ℝ => dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))) (minorArcs N) :=
      (hcont.integrableOn_Icc).mono_set hsub
    exact hint.const_mul _
  calc (∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then (2 * Real.pi * Complex.I * (((j : ℤ) - (N : ℤ) : ℝ))) *
            ∫ α in minorArcs N, e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0)
      = ∫ α in minorArcs N, ∑ j ∈ Finset.range (2 * N + 1),
          if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then (2 * Real.pi * Complex.I * (((j : ℤ) - (N : ℤ) : ℝ))) *
              e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0 := by
        rw [MeasureTheory.integral_finsetSum (Finset.range (2 * N + 1)) hintL]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
        · simp only [h, if_true]
          rw [MeasureTheory.integral_const_mul]
        · simp only [h, if_false]
          simp
    _ = ∫ α in minorArcs N, (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ)) := by
        apply MeasureTheory.setIntegral_congr_fun hmeas
        intro α _
        exact class_sum_weighted_cexp_eq_shifted_kernel N q hq a α
    _ = (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            ∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ)) := by
        rw [MeasureTheory.integral_const_mul]
        congr 1
        rw [MeasureTheory.integral_finsetSum (Finset.range q) hintR]
        apply Finset.sum_congr rfl
        intro b _
        rw [MeasureTheory.integral_const_mul]

/-- Weighted class sum against the complex minor-arc integrals of `e(kα)`. -/
noncomputable def classWeightedIntegral (N q : ℕ) (a : ℤ) : ℂ :=
  ∑ j ∈ Finset.range (2 * N + 1),
    if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
      then ((((j : ℤ) - (N : ℤ) : ℝ)) : ℂ) *
        (∫ α in minorArcs N, e ((((j : ℤ) - (N : ℤ) : ℝ)) * α)) else 0

/-- **Norm bound for the weighted class integral**: if every shifted `D_N'` minor-arc integral is
`≤ C`, then `‖classWeightedIntegral‖ ≤ C/(2π)`. -/
lemma norm_classWeightedIntegral_le (N q : ℕ) (hq : 0 < q) (a : ℤ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ b ∈ Finset.range q,
      ‖∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))‖ ≤ C) :
    ‖classWeightedIntegral N q a‖ ≤ C / (2 * Real.pi) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hId := integral_minorArcs_class_weighted_cexp_eq N q hq a
  have hL : (∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then (2 * Real.pi * Complex.I * (((j : ℤ) - (N : ℤ) : ℝ))) *
            ∫ α in minorArcs N, e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0)
      = (2 * Real.pi * Complex.I) * classWeightedIntegral N q a := by
    rw [classWeightedIntegral, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
    · simp only [h, if_true]
      ring
    · simp only [h, if_false]
      ring
  rw [hL] at hId
  -- bound the right-hand side
  have hRpos : (0 : ℝ) < (q : ℝ) := hqR
  have hRbound : ‖(1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
        e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
          ∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))‖ ≤ C := by
    rw [norm_mul, norm_div]
    have hqnorm : ‖(q : ℂ)‖ = (q : ℝ) := by
      rw [Complex.norm_natCast]
    rw [hqnorm]
    have hsum : ‖∑ b ∈ Finset.range q,
        e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
          ∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))‖
        ≤ (q : ℝ) * C := by
      calc ‖∑ b ∈ Finset.range q,
            e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
              ∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))‖
          ≤ ∑ b ∈ Finset.range q,
              ‖e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
                ∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))‖ :=
            norm_sum_le _ _
        _ = ∑ b ∈ Finset.range q,
              ‖∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))‖ := by
            apply Finset.sum_congr rfl
            intro b _
            rw [norm_mul, norm_e_eq_one, one_mul]
        _ ≤ ∑ _b ∈ Finset.range q, C := Finset.sum_le_sum hbound
        _ = (q : ℝ) * C := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [norm_one]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    have heq : 1 / (q : ℝ) * ((q : ℝ) * C) = C := by field_simp
    linarith
  -- `‖(2πi) * W‖ = 2π * ‖W‖`
  have hnorm2 : ‖(2 * Real.pi * Complex.I) * classWeightedIntegral N q a‖
      = 2 * Real.pi * ‖classWeightedIntegral N q a‖ := by
    rw [norm_mul]
    congr 1
    rw [show (2 * Real.pi * Complex.I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I from by
      push_cast; ring, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hle : 2 * Real.pi * ‖classWeightedIntegral N q a‖ ≤ C := by
    rw [← hnorm2, hId]
    exact hRbound
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hcomm : ‖classWeightedIntegral N q a‖ * (2 * Real.pi)
      = 2 * Real.pi * ‖classWeightedIntegral N q a‖ := by ring
  rw [hcomm]
  exact hle


/-- `distToInteger (1 - x) = distToInteger x` (symmetry input for minor arcs). -/
lemma distToInteger_one_sub (x : ℝ) : distToInteger (1 - x) = distToInteger x := by
  have h : distToInteger (1 - x) = distToInteger (-x) := by
    rw [show (1 : ℝ) - x = (-x) + ((1 : ℤ) : ℝ) by push_cast; ring]
    exact distToInteger_add_int (-x) 1
  rw [h, distToInteger_neg]

/-- `sin (2π k (1 - x)) = - sin (2π k x)` for integral `k`. -/
lemma sin_two_pi_int_one_sub (k : ℤ) (x : ℝ) :
    Real.sin (2 * Real.pi * ((k : ℝ) * (1 - x)))
      = - Real.sin (2 * Real.pi * ((k : ℝ) * x)) := by
  have h : 2 * Real.pi * ((k : ℝ) * (1 - x))
      = -(2 * Real.pi * ((k : ℝ) * x)) + (k : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h, Real.sin_add_int_mul_two_pi, Real.sin_neg]
/-- `sin (-(2πkx)) = - sin (2πkx)` (negation symmetry for the `κ`-bridge). -/
lemma sin_two_pi_int_neg (k : ℤ) (x : ℝ) :
    Real.sin (-(2 * Real.pi * ((k : ℝ) * x))) = - Real.sin (2 * Real.pi * ((k : ℝ) * x)) :=
  Real.sin_neg _
/-- `distToInteger (x - 1) = distToInteger x` (periodicity of the distance, integer shift form). -/
lemma distToInteger_sub_one (x : ℝ) : distToInteger (x - 1) = distToInteger x := by
  rw [show x - (1 : ℝ) = x + ((-1 : ℤ) : ℝ) by push_cast; ring]
  exact distToInteger_add_int x (-1)

/-- `distToInteger (x + 1) = distToInteger x`. -/
lemma distToInteger_add_one (x : ℝ) : distToInteger (x + 1) = distToInteger x := by
  simpa using distToInteger_add_int x 1

/-- The denominator-`1` arc is symmetric under `x ↦ 1 - x` (first step towards the
`minorArcs` reflection invariance used in the `κ`-bridge). -/
lemma majorArc_one_zero_reflect (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ∀ x : ℝ, x ∈ majorArc N 1 0 ↔ 1 - x ∈ majorArc N 1 0 := by
  have hQ2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
  have hΔpos : 0 < paramDelta N 1 := paramDelta_one_pos N hN
  have hΔle : paramDelta N 1 ≤ 1 / 2 := by
    rw [paramDelta_one_eq, div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hΔle1 : paramDelta N 1 ≤ 1 := by linarith
  intro x
  rw [majorArc_one_zero_eq N hΔpos hΔle1]
  constructor
  · rintro (⟨h0, hle⟩ | ⟨hle, h1⟩)
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  · rintro (⟨h0, hle⟩ | ⟨hle, h1⟩)
    · right; constructor <;> linarith
    · left; constructor <;> linarith

/-- Reflection of a `q ≥ 2` arc: `x ∈ M(q,a) ↔ 1 − x ∈ M(q,q−a)`. -/
lemma majorArc_reflect (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hq : 2 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) :
    ∀ x : ℝ, x ∈ majorArc N q a ↔ 1 - x ∈ majorArc N q (q - a) := by
  have hqa1 : 1 ≤ q - a := by omega
  have hqaq : q - a < q := by omega
  have hcast : (((q - a : ℕ)) : ℝ) = (q : ℝ) - (a : ℝ) := by
    rw [Nat.cast_sub (le_of_lt haq)]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hcenter : ((q - a : ℕ) : ℝ) / (q : ℝ) = 1 - (a : ℝ) / (q : ℝ) := by
    rw [hcast]
    field_simp
  intro x
  rw [majorArc_eq_Icc N q a hN (by omega : 1 ≤ q) ha1 haq,
    majorArc_eq_Icc N q (q - a) hN (by omega : 1 ≤ q) hqa1 hqaq, hcenter]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- If `a < q` and `a` is coprime to `q`, then so is `q - a` (reflection of arc denominators). -/
lemma coprime_sub_left_of_lt {q a : ℕ} (haq : a < q) (hcop : Nat.Coprime a q) :
    Nat.Coprime (q - a) q :=
  (Nat.coprime_self_sub_left (le_of_lt haq)).mpr hcop

/-- `majorArcs N` is invariant under `x ↦ 1 - x` (reflection symmetry of the arc family). -/
lemma majorArcs_reflect (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ∀ x : ℝ, x ∈ majorArcs N ↔ 1 - x ∈ majorArcs N := by
  intro x
  constructor
  · rintro ⟨hx0, hx1, q, hq1, hqP, a, haq, hcop, hdist⟩
    by_cases hq : q = 1
    · subst hq
      have ha0 : a = 0 := by omega
      subst ha0
      have hy0 : (0 : ℝ) ≤ 1 - x := by linarith
      have hy1 : 1 - x ≤ 1 := by linarith
      refine ⟨hy0, hy1, 1, le_rfl, hqP, 0, by norm_num, Nat.coprime_one_left 0, ?_⟩
      simpa [sub_zero, distToInteger_one_sub] using hdist
    · have hq2 : 2 ≤ q := by omega
      have hapos : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h
          have hg : Nat.gcd 0 q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
          rw [Nat.gcd_zero_left] at hg
          omega
        · exact h
      have haq' : q - a < q := by omega
      have hcop' : Nat.Coprime (q - a) q := coprime_sub_left_of_lt haq hcop
      refine ⟨by linarith, by linarith, q, hq1, hqP, q - a, haq', hcop', ?_⟩
      have hcast : (((q - a : ℕ)) : ℝ) = (q : ℝ) - (a : ℝ) := by
        rw [Nat.cast_sub (le_of_lt haq)]
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have harg : (1 - x) - ((q - a : ℕ) : ℝ) / (q : ℝ)
          = -(x - (a : ℝ) / (q : ℝ)) := by
        rw [hcast]
        field_simp
        ring
      rw [harg, distToInteger_neg]
      exact hdist
  · rintro ⟨hy0, hy1, q, hq1, hqP, a, haq, hcop, hdist⟩
    by_cases hq : q = 1
    · subst hq
      have ha0 : a = 0 := by omega
      subst ha0
      refine ⟨by linarith, by linarith, 1, le_rfl, hqP, 0, by norm_num, Nat.coprime_one_left 0, ?_⟩
      simpa [sub_zero, distToInteger_one_sub] using hdist
    · have hq2 : 2 ≤ q := by omega
      have hapos : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h
          have hg : Nat.gcd 0 q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
          rw [Nat.gcd_zero_left] at hg
          omega
        · exact h
      have haq' : q - a < q := by omega
      have hcop' : Nat.Coprime (q - a) q := coprime_sub_left_of_lt haq hcop
      refine ⟨by linarith, by linarith, q, hq1, hqP, q - a, haq', hcop', ?_⟩
      have hcast : (((q - a : ℕ)) : ℝ) = (q : ℝ) - (a : ℝ) := by
        rw [Nat.cast_sub (le_of_lt haq)]
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have harg : x - ((q - a : ℕ) : ℝ) / (q : ℝ)
          = -((1 - x) - (a : ℝ) / (q : ℝ)) := by
        rw [hcast]
        field_simp
        ring
      rw [harg, distToInteger_neg]
      exact hdist

/-- `minorArcs N` is invariant under `x ↦ 1 - x`. -/
lemma minorArcs_reflect (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ∀ x : ℝ, x ∈ minorArcs N ↔ 1 - x ∈ minorArcs N := by
  intro x
  have hiff := majorArcs_reflect N hN x
  unfold minorArcs
  simp only [Set.mem_sdiff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨h0, h1⟩, hnm⟩
    exact ⟨⟨by linarith, by linarith⟩, fun hmem => hnm (hiff.mpr hmem)⟩
  · rintro ⟨⟨h0, h1⟩, hnm⟩
    exact ⟨⟨by linarith, by linarith⟩, fun hmem => hnm (hiff.mp hmem)⟩

/-- `kappa N k` is the real part of the complex minor-arc integral of `e(kα)`. -/
lemma kappa_eq_re_integral (N : ℕ) (k : ℤ) :
    kappa N k = (∫ α in minorArcs N, e ((k : ℝ) * α)).re := by
  have hsub : minorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1.1, hx.1.2⟩
  have hcont : Continuous (fun α : ℝ => e ((k : ℝ) * α)) := by
    unfold e
    fun_prop
  have hint : MeasureTheory.IntegrableOn (fun α : ℝ => e ((k : ℝ) * α)) (minorArcs N) :=
    (hcont.integrableOn_Icc).mono_set hsub
  unfold kappa
  simpa using Complex.reCLM.integral_comp_comm hint

/-- The `V`-term of Lemma 17.9a: `V_m(a) = Σ_{|k|≤N, k≡a(q)} k·κ(k)`. -/
noncomputable def Vterm (N q : ℕ) (a : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (2 * N + 1),
    if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
      then ((((j : ℤ) - (N : ℤ) : ℝ))) * kappa N ((j : ℤ) - (N : ℤ)) else 0

/-- `V_m(a)` is the real part of the weighted class integral (so no `κ`-bridge is needed). -/
lemma Vterm_eq_re_classWeightedIntegral (N q : ℕ) (a : ℤ) :
    Vterm N q a = (classWeightedIntegral N q a).re := by
  unfold Vterm classWeightedIntegral
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
  · simp only [h, if_true]
    rw [kappa_eq_re_integral, Complex.mul_re]
    simp
  · simp only [h, if_false]
    simp

/-- `D_N(1 - Δ₁) = D_N(Δ₁)` (evenness at the denominator-1 half width; used for the `b = 0` term). -/
lemma dirichletKernel_one_sub_paramDelta_one (N : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    dirichletKernel N (1 - paramDelta N 1) = dirichletKernel N (paramDelta N 1) := by
  have hQ2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
  have hΔpos : 0 < paramDelta N 1 := paramDelta_one_pos N hN
  have hΔhalf : paramDelta N 1 ≤ 1 / 2 := by
    rw [paramDelta_one_eq, div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hd : distToInteger (paramDelta N 1) = paramDelta N 1 :=
    distToInteger_eq_self (paramDelta N 1) hΔpos.le hΔhalf
  have hd' : distToInteger (-(paramDelta N 1)) = paramDelta N 1 := by
    rw [distToInteger_neg, hd]
  have hsin1 : Real.sin (Real.pi * (-(paramDelta N 1))) ≠ 0 := by
    have h2 := abs_sin_ge_two_mul_distToInteger (-(paramDelta N 1))
    rw [hd'] at h2
    have hpos : 0 < |Real.sin (Real.pi * (-(paramDelta N 1)))| := lt_of_lt_of_le (by linarith) h2
    exact abs_pos.mp hpos
  have hsin2 : Real.sin (Real.pi * (paramDelta N 1)) ≠ 0 := by
    have h2 := abs_sin_ge_two_mul_distToInteger (paramDelta N 1)
    rw [hd] at h2
    have hpos : 0 < |Real.sin (Real.pi * (paramDelta N 1))| := lt_of_lt_of_le (by linarith) h2
    exact abs_pos.mp hpos
  rw [show (1 : ℝ) - paramDelta N 1 = (-(paramDelta N 1)) + 1 from by ring, dirichletKernel_add_one]
  rw [dirichletKernel_eq_sin N (-(paramDelta N 1)) hsin1,
    dirichletKernel_eq_sin N (paramDelta N 1) hsin2]
  have hnum : Real.sin (Real.pi * (((2 * N + 1 : ℕ) : ℝ) * (-(paramDelta N 1))))
      = - Real.sin (Real.pi * (((2 * N + 1 : ℕ) : ℝ) * (paramDelta N 1))) := by
    rw [show Real.pi * (((2 * N + 1 : ℕ) : ℝ) * (-(paramDelta N 1)))
        = -(Real.pi * (((2 * N + 1 : ℕ) : ℝ) * (paramDelta N 1))) from by ring, Real.sin_neg]
  have hden : Real.sin (Real.pi * (-(paramDelta N 1)))
      = - Real.sin (Real.pi * (paramDelta N 1)) := by
    rw [show Real.pi * (-(paramDelta N 1)) = -(Real.pi * (paramDelta N 1)) from by ring, Real.sin_neg]
  rw [hnum, hden, neg_div_neg_eq]

/-- **Window integral of `D_N'` vanishes**: `∫_{1/Q}^{1−1/Q} D_N' = 0` (for the `b = 0` term). -/
lemma integral_Icc_inv_paramQ_dirichletKernelDeriv_zero (N : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∫ α in (1 / paramQ N)..(1 - 1 / paramQ N), dirichletKernelDeriv N α) = 0 := by
  have hΔeq : paramDelta N 1 = 1 / paramQ N := paramDelta_one_eq N
  have hΔpos : 0 < paramDelta N 1 := paramDelta_one_pos N hN
  have hcont : Continuous (fun α : ℝ => dirichletKernelDeriv N α) :=
    continuous_dirichletKernelDeriv N
  have hzero : (∫ α in (0 : ℝ)..1, dirichletKernelDeriv N α) = 0 := by
    simpa using integral_dirichletKernelDeriv_one N 0
  have hAdj1 : (∫ α in (0 : ℝ)..1, dirichletKernelDeriv N α)
      = (∫ α in (0 : ℝ)..(1 - paramDelta N 1), dirichletKernelDeriv N α)
        + ∫ α in (1 - paramDelta N 1)..1, dirichletKernelDeriv N α :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hAdj2 : (∫ α in (0 : ℝ)..(1 - paramDelta N 1), dirichletKernelDeriv N α)
      = (∫ α in (0 : ℝ)..(paramDelta N 1), dirichletKernelDeriv N α)
        + ∫ α in (paramDelta N 1)..(1 - paramDelta N 1), dirichletKernelDeriv N α :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hI1 : (∫ α in (0 : ℝ)..(paramDelta N 1), dirichletKernelDeriv N α)
      = dirichletKernel N (paramDelta N 1) - dirichletKernel N 0 := by
    simpa using intervalIntegral_dirichletKernelDeriv_shift N 0 hΔpos.le
  have hI2 : (∫ α in (1 - paramDelta N 1)..1, dirichletKernelDeriv N α)
      = dirichletKernel N 1 - dirichletKernel N (1 - paramDelta N 1) := by
    simpa using intervalIntegral_dirichletKernelDeriv_shift N 0 (by linarith : (1 - paramDelta N 1) ≤ 1)
  have hper : dirichletKernel N 1 = dirichletKernel N 0 := by
    have h := dirichletKernel_add_one N 0
    simpa using h
  have heven : dirichletKernel N (1 - paramDelta N 1) = dirichletKernel N (paramDelta N 1) :=
    dirichletKernel_one_sub_paramDelta_one N hN
  have hmid : (∫ α in (paramDelta N 1)..(1 - paramDelta N 1), dirichletKernelDeriv N α) = 0 := by
    have hsum : (∫ α in (0 : ℝ)..(paramDelta N 1), dirichletKernelDeriv N α)
        + (∫ α in (paramDelta N 1)..(1 - paramDelta N 1), dirichletKernelDeriv N α)
        + (∫ α in (1 - paramDelta N 1)..1, dirichletKernelDeriv N α) = 0 := by
      rw [← hAdj2, ← hAdj1]
      exact hzero
    rw [hI1, hI2, hper, heven] at hsum
    have hcalc : (dirichletKernel N (paramDelta N 1) - dirichletKernel N 0)
        + (∫ α in (paramDelta N 1)..(1 - paramDelta N 1), dirichletKernelDeriv N α)
        + (dirichletKernel N 0 - dirichletKernel N (paramDelta N 1)) = 0 := hsum
    rw [← hcalc]
    ring
  rw [show (1 : ℝ) / paramQ N = paramDelta N 1 from hΔeq.symm]
  exact hmid

/-- Sum of the `D_N'` minor-arc integrals over all `q ≥ 2` arcs (the `b = 0` case, where every
`q ≥ 2` arc is pole-free): `≤ 16mP³`. -/
lemma sum_norm_intervalIntegral_majorArc_deriv_le_zero (N m : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hm : 1 ≤ m) (hmP : (m : ℝ) ≤ paramP N) :
    (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖)
      ≤ 16 * (m : ℝ) * (paramP N) ^ 3 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hterm : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖ ≤ 2 * ((q : ℝ) * (m : ℝ)) := by
    intro q hq a ha
    have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2
    have haq : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        have hg : Nat.gcd 0 q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
        rw [Nat.gcd_zero_left] at hg
        omega
      · exact h
    have hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (↑(0 : ℕ) : ℝ) / (m : ℝ) ≠ (n : ℝ) := by
      intro n hn
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hn' : (a : ℝ) / (q : ℝ) = (n : ℝ) := by
        simpa using hn
      have hmul : (a : ℝ) = (n : ℝ) * (q : ℝ) := by
        rw [div_eq_iff (ne_of_gt hqR)] at hn'
        linarith [hn']
      have hmulZ : (a : ℤ) = n * (q : ℤ) := by
        have hcast := hmul
        push_cast at hcast
        exact_mod_cast hcast
      have hdvd : (q : ℤ) ∣ (a : ℤ) := ⟨n, by rw [hmulZ]; ring⟩
      have hdvdN : q ∣ a := by exact_mod_cast hdvd
      have hgcd1 : Nat.gcd a q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
      have hgcd2 : Nat.gcd a q = q := Nat.gcd_eq_right hdvdN
      omega
    have hle := norm_integral_majorArc_dirichletKernelDeriv_le N q a m 0 hN hq2 hm hmP ha1 haq hint
    simpa using hle
  have hinner : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖)
        ≤ 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) := by
    intro q hq
    have hqR : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hfac : (0 : ℝ) ≤ 2 * ((q : ℝ) * (m : ℝ)) := by positivity
    calc (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖)
        ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), 2 * ((q : ℝ) * (m : ℝ)) :=
          Finset.sum_le_sum (fun a ha => hterm q hq a ha)
      _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
            * (2 * ((q : ℝ) * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (2 * ((q : ℝ) * (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ hfac
          have hcard : (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ (q : ℝ) := by
            have h1 : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card ≤ (Finset.range q).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            have h2 : (Finset.range q).card = q := Finset.card_range q
            calc (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
                ≤ ((Finset.range q).card : ℝ) := by exact_mod_cast h1
              _ = (q : ℝ) := by rw [h2]
          exact hcard
      _ = 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) := by ring
  have hsub : ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q) ⊆ Finset.range (Nat.floor (paramP N) + 1) :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsum2 : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
      ≤ 8 * (paramP N) ^ 3 := by
    have hcard_le : ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ≤ 2 * paramP N := by
      have hPpos : (0 : ℝ) < paramP N := by
        have hh := paramP_ge_one N
        linarith
      have h1 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le hPpos.le
      push_cast
      linarith [paramP_ge_one N]
    calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
        ≤ ∑ q ∈ Finset.range (Nat.floor (paramP N) + 1), (q : ℝ) * (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ^ 3 := sum_range_mul_self_le_cube _
      _ ≤ (2 * paramP N) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity) hcard_le
      _ = 8 * (paramP N) ^ 3 := by ring
  calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖)
      ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = 2 * (m : ℝ) * (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (m : ℝ) * (8 * (paramP N) ^ 3) := by
        apply mul_le_mul_of_nonneg_left hsum2
        positivity
    _ = 16 * (m : ℝ) * (paramP N) ^ 3 := by ring

/-- **`b = 0` minor-arc bound for `D_N'`**: `‖∫_\U0001d52a D_N'‖ ≤ 16mP³ ≤ 19mQ`. -/
lemma norm_integral_minorArcs_dirichletKernelDeriv_le_zero (N m : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) (hm : 1 ≤ m) (hmP : (m : ℝ) ≤ paramP N) :
    ‖∫ α in minorArcs N, dirichletKernelDeriv N α‖ ≤ 19 * (m : ℝ) * paramQ N := by
  have hcont : Continuous (fun α : ℝ => dirichletKernelDeriv N α) :=
    continuous_dirichletKernelDeriv N
  have hper : ∀ x : ℝ, dirichletKernelDeriv N (x + 1) = dirichletKernelDeriv N x :=
    fun x => dirichletKernelDeriv_add_one N x
  have hdec := integral_minorArcs_eq_Icc_inv_paramQ_sub_sum N hN hP2 hP4 hcont hper
  have hwin := integral_Icc_inv_paramQ_dirichletKernelDeriv_zero N hN
  have hsum := sum_norm_intervalIntegral_majorArc_deriv_le_zero N m hN hm hmP
  have hnorm : ‖∫ α in minorArcs N, dirichletKernelDeriv N α‖
      ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖ := by
    rw [hdec, hwin, zero_sub]
    exact le_trans (norm_neg _ |>.le) (le_trans (norm_sum_le _ _)
      (Finset.sum_le_sum (fun q _ => norm_sum_le _ _)))
  have hmQ : (0 : ℝ) < (m : ℝ) * paramQ N := by
    have h1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h2 : (0 : ℝ) < paramQ N := by
      have := paramQ_ge_two N hN
      linarith
    positivity
  have hcube : (paramP N) ^ 3 ≤ paramQ N := paramP_cube_le_paramQ N hP4
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have h16 : 16 * (m : ℝ) * (paramP N) ^ 3 ≤ 16 * (m : ℝ) * paramQ N := by
    have := mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ 16 * (m : ℝ))
    linarith
  have h19 : 16 * (m : ℝ) * paramQ N ≤ 19 * (m : ℝ) * paramQ N := by
    have h1 : (0 : ℝ) ≤ (m : ℝ) * paramQ N := le_of_lt hmQ
    nlinarith
  calc ‖∫ α in minorArcs N, dirichletKernelDeriv N α‖
      ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖ := hnorm
    _ ≤ 16 * (m : ℝ) * (paramP N) ^ 3 := hsum
    _ ≤ 16 * (m : ℝ) * paramQ N := h16
    _ ≤ 19 * (m : ℝ) * paramQ N := h19

/-- **`V`-term bound**: `|V_m(a)| ≤ 19mQ/(2π)` for `1 ≤ m ≤ P`. -/
lemma abs_Vterm_le (N m : ℕ) (a : ℤ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) (hm : 1 ≤ m) (hmP : (m : ℝ) ≤ paramP N) :
    |Vterm N m a| ≤ 19 * (m : ℝ) * paramQ N / (2 * Real.pi) := by
  rw [Vterm_eq_re_classWeightedIntegral]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hQpos : (0 : ℝ) < paramQ N := by
    have := paramQ_ge_two N hN
    linarith
  have hC : (0 : ℝ) ≤ 19 * (m : ℝ) * paramQ N := by positivity
  have hbound : ∀ b ∈ Finset.range m,
      ‖∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
        ≤ 19 * (m : ℝ) * paramQ N := by
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0
      simpa using norm_integral_minorArcs_dirichletKernelDeriv_le_zero N m hN hP2 hP4 hm hmP
    · have hb1 : 1 ≤ b := by omega
      have hbm : b < m := Finset.mem_range.mp hb
      exact norm_integral_minorArcs_dirichletKernelDeriv_le N m b hN hP2 hP4 hb1 hbm hmP
  have hbound2 := norm_classWeightedIntegral_le N m (by omega : 0 < m) a hC hbound
  have hre : |(classWeightedIntegral N m a).re| ≤ ‖classWeightedIntegral N m a‖ :=
    Complex.abs_re_le_norm _
  exact le_trans hre hbound2

/-- The unweighted class sum of `κ`: `U_m(a) = Σ_{k≡a(m)} κ(k)` (symmetric range, `k = j−N`). -/
noncomputable def Uterm (N q : ℕ) (a : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (2 * N + 1),
    if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
      then kappa N ((j : ℤ) - (N : ℤ)) else 0

/-- The full weighted class sum of Lemma 17.9a: `T_m(a) = Σ_{k≡a(m)} (N+k)κ(k)`. -/
noncomputable def Tterm (N q : ℕ) (a : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (2 * N + 1),
    if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
      then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ)))
        * kappa N ((j : ℤ) - (N : ℤ)) else 0

/-- Algebraic decomposition `T_m = N·U_m + V_m` (Lemma 17.9a notation). -/
lemma Tterm_eq (N q : ℕ) (a : ℤ) :
    Tterm N q a = (N : ℝ) * Uterm N q a + Vterm N q a := by
  unfold Tterm Uterm Vterm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
  · simp only [h, if_true]
    ring
  · simp only [h, if_false]
    ring

/-- **`U`-term identity**: `U_m(a) = Re((1/m)Σ_b e(−ab/m)∫_\U0001d52a D_N(α+b/m)dα)`
(the `N`-weighted part of Lemma 17.9a). -/
lemma Uterm_eq_re_classIntegral (N q : ℕ) (hq : 0 < q) (a : ℤ) :
    Uterm N q a
      = ((1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            ∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (q : ℝ))).re := by
  have hU : Uterm N q a
      = (∑ j ∈ Finset.range (2 * N + 1),
          if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then ∫ α in minorArcs N, e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0).re := by
    unfold Uterm
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
    · simp only [h, if_true]
      simpa using kappa_eq_re_integral N ((j : ℤ) - (N : ℤ))
    · simp only [h, if_false]
      simp
  rw [hU]
  rw [integral_minorArcs_class_cexp_eq N q hq a]

/-- On the minor arcs the Dirichlet kernel is real: its imaginary part vanishes. -/
lemma dirichletKernel_im_zero_of_mem_minorArcs (N J : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) {α : ℝ}
    (hα : α ∈ minorArcs N) : (dirichletKernel J α).im = 0 := by
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hΔpos : 0 < paramDelta N 1 := paramDelta_one_pos N hN
  have hΔle1 : paramDelta N 1 ≤ 1 := by
    have hQ2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
    rw [paramDelta_one_eq, div_le_one (by linarith)]
    linarith
  have hmem1 : α ∉ majorArc N 1 0 := by
    intro hc
    exact hα.2 (majorArc_subset_majorArcs N 1 0 (by norm_num) (by simpa using hP1) (by norm_num) (by norm_num) hc)
  have hdist : paramDelta N 1 < distToInteger α := by
    by_contra hcon
    rw [not_lt] at hcon
    have hle : distToInteger α ≤ paramDelta N 1 := hcon
    have hmem : α ∈ majorArc N 1 0 := by
      rw [majorArc_one_zero_eq N hΔpos hΔle1]
      rcases hα.1 with ⟨h0, h1⟩
      by_cases hhalf : α ≤ 1 / 2
      · left
        rw [distToInteger_eq_self α h0 hhalf] at hle
        exact ⟨h0, hle⟩
      · right
        push_neg at hhalf
        have hdist : distToInteger α = min α (1 - α) :=
          distToInteger_eq_min_sub α h0 (by linarith)
        rw [hdist, min_eq_right (by linarith)] at hle
        constructor
        · linarith
        · exact h1
    exact hmem1 hmem
  have hsin : Real.sin (Real.pi * α) ≠ 0 := by
    have hle := abs_sin_ge_two_mul_distToInteger α
    have hpos : 0 < |Real.sin (Real.pi * α)| := lt_of_lt_of_le (by linarith) hle
    exact abs_pos.mp hpos
  rw [dirichletKernel_eq_sin J α hsin]
  exact Complex.ofReal_im _

/-- `|∫_𝔪 D_N| ≤ C/P` (the `b = 0` input, from `kappa_total_sum_bound`). -/
lemma norm_integral_minorArcs_dirichletKernel_bound : ∃ C : ℝ, ∀ N : ℕ,
    2 * paramP N * paramP N ≤ (N : ℝ) →
    ‖∫ α in minorArcs N, dirichletKernel N α‖ ≤ C / paramP N := by
  obtain ⟨C, hC⟩ := kappa_total_sum_bound
  refine ⟨C, fun N hN => ?_⟩
  have hmeas : MeasurableSet (minorArcs N) := by
    unfold minorArcs
    exact measurableSet_Icc.diff (majorArcs_measurable N)
  have hreal : ∀ α ∈ minorArcs N, dirichletKernel N α = ((dirichletKernel N α).re : ℂ) := by
    intro α hα
    apply Complex.ext
    · simp
    · simp [dirichletKernel_im_zero_of_mem_minorArcs N N hN hα]
  have hInt : (∫ α in minorArcs N, dirichletKernel N α)
      = (((∫ α in minorArcs N, (dirichletKernel N α).re) : ℝ) : ℂ) := by
    rw [MeasureTheory.setIntegral_congr_fun hmeas (fun α hα => hreal α hα)]
    exact integral_complex_ofReal
  rw [hInt, Complex.norm_real, Real.norm_eq_abs,
    ← symPartialSum_kappa_eq_dirichlet_integral N N]
  exact hC N

/-- Sum bound for the `b`-sum of the `U`-term: the `b = 0` term is `≤ C0/P` and each `b ≥ 1`
term is `≤ 36 m Q/(2N+1)`. -/
lemma sum_shift_dirichletKernel_bound (C0 : ℝ) (N m' : ℕ) (a : ℤ)
    (hC0 : ∀ N : ℕ, 2 * paramP N * paramP N ≤ (N : ℝ) →
      ‖∫ α in minorArcs N, dirichletKernel N α‖ ≤ C0 / paramP N)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ))
    (hmP : ((m' + 1 : ℕ) : ℝ) ≤ paramP N) :
    (∑ b ∈ Finset.range (m' + 1),
        ‖e (-((a : ℝ) * (b : ℝ) / ((m' + 1 : ℕ) : ℝ))) *
          ∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / ((m' + 1 : ℕ) : ℝ))‖)
      ≤ C0 / paramP N
        + (m' : ℝ) * (36 * ((m' + 1 : ℕ) : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
  rw [Finset.sum_range_succ']
  have h0 : ‖e (-((a : ℝ) * ((0 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) *
      ∫ α in minorArcs N, dirichletKernel N (α + ((0 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))‖
      ≤ C0 / paramP N := by
    have h1 : e (-((a : ℝ) * ((0 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) = 1 := by
      unfold e
      simp
    rw [h1, one_mul]
    have h2 : ((0 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ) = 0 := by simp
    rw [h2]
    simpa using hC0 N hN
  have hrest : (∑ b ∈ Finset.range m',
      ‖e (-((a : ℝ) * ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) *
        ∫ α in minorArcs N, dirichletKernel N (α + ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))‖)
      ≤ (m' : ℝ) * (36 * ((m' + 1 : ℕ) : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
    have hterm : ∀ b ∈ Finset.range m',
        ‖e (-((a : ℝ) * ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) *
          ∫ α in minorArcs N, dirichletKernel N (α + ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))‖
        ≤ 36 * ((m' + 1 : ℕ) : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ)) := by
      intro b hb
      have hb1 : 1 ≤ b + 1 := by omega
      have hbm : b + 1 < m' + 1 := by
        have := Finset.mem_range.mp hb
        omega
      have hs := norm_integral_minorArcs_dirichletKernel_shift_le N (m' + 1) (b + 1) hN hP2 hP4
        hb1 hbm hmP
      rw [norm_mul, norm_e_eq_one, one_mul]
      exact hs
    calc (∑ b ∈ Finset.range m',
          ‖e (-((a : ℝ) * ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) *
            ∫ α in minorArcs N, dirichletKernel N (α + ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))‖)
        ≤ ∑ _b ∈ Finset.range m', 36 * ((m' + 1 : ℕ) : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (m' : ℝ) * (36 * ((m' + 1 : ℕ) : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- **`U`-term bound**: `|U_m(a)| ≤ C·m/P` for `1 ≤ m ≤ P`. -/
lemma abs_Uterm_le : ∃ C : ℝ, ∀ (N m : ℕ) (a : ℤ),
    2 * paramP N * paramP N ≤ (N : ℝ) → 2 ≤ paramP N →
    (paramP N) ^ 4 ≤ (N : ℝ) → 1 ≤ m → (m : ℝ) ≤ paramP N →
    |Uterm N m a| ≤ C * (m : ℝ) / paramP N := by
  obtain ⟨C1, hC1⟩ := norm_integral_minorArcs_dirichletKernel_bound
  refine ⟨C1 + 18, fun N m a hN hP2 hP4 hm hmP => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set M : ℝ := ((m' + 1 : ℕ) : ℝ) with hM
  have hMpos : (0 : ℝ) < M := by
    rw [hM]; exact_mod_cast (by omega : 0 < m' + 1)
  have hM1 : (1 : ℝ) ≤ M := by
    rw [hM]; exact_mod_cast Nat.le_add_left 1 m'
  have hPpos : (0 : ℝ) < paramP N := lt_of_lt_of_le zero_lt_one (paramP_ge_one N)
  have hQpos : (0 : ℝ) < paramQ N := by
    have := paramQ_ge_two N hN
    linarith
  have hmP' : M ≤ paramP N := by rw [hM]; exact hmP
  set S : ℂ := ∑ b ∈ Finset.range (m' + 1),
      e (-((a : ℝ) * (b : ℝ) / M)) *
        ∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / M) with hS
  have hU : Uterm N (m' + 1) a = ((1 / (M : ℂ)) * S).re := by
    have := Uterm_eq_re_classIntegral N (m' + 1) (by omega : 0 < m' + 1) a
    simpa [M, S] using this
  have hSbound : ‖S‖ ≤ C1 / paramP N + (m' : ℝ) * (36 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
    have h := sum_shift_dirichletKernel_bound C1 N m' a hC1 hN hP2 hP4 hmP'
    have h2 : ‖S‖ ≤ ∑ b ∈ Finset.range (m' + 1),
        ‖e (-((a : ℝ) * (b : ℝ) / M)) *
          ∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / M)‖ := by
      rw [hS]
      exact norm_sum_le _ _
    refine le_trans h2 ?_
    simpa [M] using h
  have hC1nonneg : (0 : ℝ) ≤ C1 / paramP N := by
    have h := sum_shift_dirichletKernel_bound C1 N 0 a hC1 hN hP2 hP4 (by
      have h1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
      simpa using h1)
    have hterm : (0 : ℝ) ≤ ∑ b ∈ Finset.range (0 + 1),
        ‖e (-((a : ℝ) * (b : ℝ) / (((0 + 1 : ℕ)) : ℝ))) *
          ∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (((0 + 1 : ℕ)) : ℝ))‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h0b : ((0 : ℝ)) * (36 * (((0 + 1 : ℕ)) : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) = 0 := by norm_num
    have h' : (∑ b ∈ Finset.range (0 + 1),
        ‖e (-((a : ℝ) * (b : ℝ) / (((0 + 1 : ℕ)) : ℝ))) *
          ∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (((0 + 1 : ℕ)) : ℝ))‖)
        ≤ C1 / paramP N := by
      simpa using h
    linarith
  have hcast : ‖(M : ℂ)‖ = M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
  have hnorm : |Uterm N (m' + 1) a| ≤ (1 / M) * ‖S‖ := by
    rw [hU]
    calc |((1 / (M : ℂ)) * S).re| ≤ ‖(1 / (M : ℂ)) * S‖ := Complex_abs_re_le_abs _
      _ = (1 / M) * ‖S‖ := by
          rw [norm_mul, norm_div, norm_one, hcast]
  have hA : (1 / M) * (C1 / paramP N) ≤ C1 * M / paramP N := by
    have h1 : (1 / M) ≤ M := by
      rw [div_le_iff₀ hMpos]
      nlinarith [hM1]
    calc (1 / M) * (C1 / paramP N) ≤ M * (C1 / paramP N) :=
          mul_le_mul_of_nonneg_right h1 hC1nonneg
      _ = C1 * M / paramP N := by
          have hPne : paramP N ≠ 0 := ne_of_gt hPpos
          field_simp
  have hB : (1 / M) * ((m' : ℝ) * (36 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ)))) ≤ 18 * M / paramP N := by
    have hmfrac : (m' : ℝ) / M ≤ 1 := by
      rw [div_le_one hMpos]
      have : ((m' : ℕ) : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ m'
      simpa [hM] using this
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by nlinarith [hN, paramP_ge_one N]
      linarith
    have hDpos : (0 : ℝ) < (((2 * N + 1 : ℕ) : ℝ)) := by
      exact_mod_cast (by omega : 0 < 2 * N + 1)
    have hQnonneg : (0 : ℝ) ≤ 36 * paramQ N / (((2 * N + 1 : ℕ) : ℝ)) :=
      div_nonneg (by positivity) (le_of_lt hDpos)
    have hDval : (((2 * N + 1 : ℕ) : ℝ)) = 2 * (N : ℝ) + 1 := by push_cast; ring
    have hQN : paramQ N = (N : ℝ) / paramP N := by
      rw [show paramQ N = (N : ℝ) / paramP N from rfl]
    have hQbound : 36 * paramQ N / (((2 * N + 1 : ℕ) : ℝ)) ≤ 18 / paramP N := by
      rw [hDval, hQN]
      have hPne : paramP N ≠ 0 := ne_of_gt hPpos
      have hDne : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      nlinarith [hNpos, hPpos]
    have hmle : (m' : ℝ) ≤ M := by
      have : ((m' : ℕ) : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ m'
      simpa [hM] using this
    have heq : (1 / M) * ((m' : ℝ) * (36 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ))))
        = (m' : ℝ) * (36 * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
      have hMne : M ≠ 0 := ne_of_gt hMpos
      field_simp
    rw [heq]
    calc (m' : ℝ) * (36 * paramQ N / (((2 * N + 1 : ℕ) : ℝ)))
        ≤ M * (18 / paramP N) :=
          mul_le_mul hmle hQbound hQnonneg (by positivity)
      _ = 18 * M / paramP N := by
          field_simp
  have hsplit : (1 / M) * (C1 / paramP N + (m' : ℝ) * (36 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ))))
      = (1 / M) * (C1 / paramP N) + (1 / M) * ((m' : ℝ) * (36 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ)))) := by
    ring_nf
  calc |Uterm N (m' + 1) a|
      ≤ (1 / M) * ‖S‖ := hnorm
    _ ≤ (1 / M) * (C1 / paramP N + (m' : ℝ) * (36 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hSbound (div_nonneg (by norm_num) (le_of_lt hMpos))
    _ = (1 / M) * (C1 / paramP N) + (1 / M) * ((m' : ℝ) * (36 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ)))) := hsplit
    _ ≤ C1 * M / paramP N + 18 * M / paramP N := by linarith [hA, hB]
    _ = (C1 + 18) * M / paramP N := by
        have hPne : paramP N ≠ 0 := ne_of_gt hPpos
        field_simp

/-- **Lemma 17.9a (weighted class finite-truncation bound)**: `|T_m(a)| ≤ C·mQ`
for `1 ≤ m ≤ P`. -/
lemma abs_Tterm_le : ∃ C : ℝ, ∀ (N m : ℕ) (a : ℤ),
    2 * paramP N * paramP N ≤ (N : ℝ) → 2 ≤ paramP N →
    (paramP N) ^ 4 ≤ (N : ℝ) → 1 ≤ m → (m : ℝ) ≤ paramP N →
    |Tterm N m a| ≤ C * (m : ℝ) * paramQ N := by
  obtain ⟨CU, hU⟩ := abs_Uterm_le
  refine ⟨CU + 19 / (2 * Real.pi), fun N m a hN hP2 hP4 hm hmP => ?_⟩
  rw [Tterm_eq]
  have hQN : paramQ N = (N : ℝ) / paramP N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl]
  have hPpos : (0 : ℝ) < paramP N := lt_of_lt_of_le zero_lt_one (paramP_ge_one N)
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  calc |(N : ℝ) * Uterm N m a + Vterm N m a|
      ≤ |(N : ℝ) * Uterm N m a| + |Vterm N m a| := abs_add_le _ _
    _ = (N : ℝ) * |Uterm N m a| + |Vterm N m a| := by
        rw [abs_mul, abs_of_nonneg hNnonneg]
    _ ≤ (N : ℝ) * (CU * (m : ℝ) / paramP N)
          + 19 * (m : ℝ) * paramQ N / (2 * Real.pi) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (hU N m a hN hP2 hP4 hm hmP) hNnonneg
        · exact abs_Vterm_le N m a hN hP2 hP4 hm hmP
    _ = (CU + 19 / (2 * Real.pi)) * (m : ℝ) * paramQ N := by
        rw [hQN]
        field_simp

/-- Corollary of Lemma 17.9a at `m = 2d`: `|T_{2d}(a)| ≤ C·d·Q` (for `2d ≤ P`). -/
lemma abs_Tterm_two_mul_le : ∃ C : ℝ, ∀ (N d : ℕ) (a : ℤ),
    2 * paramP N * paramP N ≤ (N : ℝ) → 2 ≤ paramP N →
    (paramP N) ^ 4 ≤ (N : ℝ) → 1 ≤ 2 * d → ((2 * d : ℕ) : ℝ) ≤ paramP N →
    |Tterm N (2 * d) a| ≤ C * (d : ℝ) * paramQ N := by
  obtain ⟨C, hC⟩ := abs_Tterm_le
  refine ⟨2 * C, fun N d a hN hP2 hP4 hm hmP => ?_⟩
  have h := hC N (2 * d) a hN hP2 hP4 hm hmP
  calc |Tterm N (2 * d) a| ≤ C * ((2 * d : ℕ) : ℝ) * paramQ N := h
    _ = 2 * C * (d : ℝ) * paramQ N := by push_cast; ring

/-- The inner sum of `Sw_eq_double_sum` is `T_{2d}(-N)`. -/
lemma sum_filter_dvd_eq_Tterm (N d : ℕ) :
    (∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => (2 * d) ∣ m),
        kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ))
      = Tterm N (2 * d) (-(N : ℤ)) := by
  unfold Tterm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  have hcond : ((2 * d : ℕ) : ℤ) ∣ ((j : ℤ) - (N : ℤ) - (-(N : ℤ)))
      ↔ (2 * d) ∣ j := by
    have harg : (j : ℤ) - (N : ℤ) - (-(N : ℤ)) = (j : ℤ) := by ring
    rw [harg]
    constructor
    · intro hh
      exact_mod_cast hh
    · intro hh
      exact_mod_cast hh
  by_cases h : (2 * d) ∣ j
  · rw [if_pos (hcond.mpr h), if_pos h]
    have hjr : ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) = (j : ℝ) := by
      push_cast
      ring
    rw [hjr]
    ring
  · rw [if_neg (fun hc => h (hcond.mp hc)), if_neg h]

/-- For odd `d`, `phi2 d ≥ 1`. -/
lemma one_le_phi2 {d : ℕ} (hd : Odd d) : 1 ≤ phi2 d := by
  unfold phi2
  apply Finset.one_le_prod
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpdvd := Nat.dvd_of_mem_primeFactors hp
  have hpne : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hd
    obtain ⟨m, hm⟩ := hpdvd
    omega
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hprime.two_le
    omega
  have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  linarith

/-- **Main-term bound (`2d ≤ P`)**: the `d`-part of the double sum with `2d ≤ P` is `≤ C·N·P`. -/
lemma sw_main_d_le : ∃ C : ℝ, ∀ N : ℕ,
    2 * paramP N * paramP N ≤ (N : ℝ) → 2 ≤ paramP N →
    (paramP N) ^ 4 ≤ (N : ℝ) →
    ‖∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
          (fun d => ((2 * d : ℕ) : ℝ) ≤ paramP N),
        (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ C * (N : ℝ) * paramP N := by
  obtain ⟨C0, hC0⟩ := abs_Tterm_two_mul_le
  refine ⟨2 * C0, fun N hN hP2 hP4 => ?_⟩
  classical
  set Cs : Finset ℕ := ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
      (fun d => ((2 * d : ℕ) : ℝ) ≤ paramP N) with hCs
  have hPpos : (0 : ℝ) < paramP N := lt_of_lt_of_le zero_lt_one (paramP_ge_one N)
  have hPone : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hQpos : (0 : ℝ) < paramQ N := by
    have := paramQ_ge_two N hN
    linarith
  have hQN : paramQ N = (N : ℝ) / paramP N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl]
  have hC0nonneg : (0 : ℝ) ≤ C0 := by
    have h := hC0 N 1 (-(N : ℤ)) hN hP2 hP4 (by norm_num : 1 ≤ 2 * 1) (by
      have h2 : ((2 * 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2]; exact hP2)
    have habs : (0 : ℝ) ≤ ‖Tterm N (2 * 1) (-(N : ℤ))‖ := norm_nonneg _
    have h' : ‖Tterm N (2 * 1) (-(N : ℤ))‖ ≤ C0 * paramQ N := by
      simpa using h
    have hle : (0 : ℝ) ≤ C0 * paramQ N := le_trans habs h'
    exact (mul_nonneg_iff_of_pos_right hQpos).mp hle
  -- each term
  have hterm : ∀ d ∈ Cs,
      ‖(1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖ ≤ C0 * (d : ℝ) * paramQ N := by
    intro d hd
    have hmem1 := Finset.mem_filter.mp hd
    have h2dP : ((2 * d : ℕ) : ℝ) ≤ paramP N := hmem1.2
    have hodd : Odd d := (Finset.mem_filter.mp hmem1.1).2.1
    have hdpos : 0 < d := by
      rcases hodd with ⟨k, hk⟩
      omega
    have h2d1 : 1 ≤ 2 * d := by omega
    have hT := hC0 N d (-(N : ℤ)) hN hP2 hP4 h2d1 h2dP
    have hinv : ‖(1 / (phi2 d : ℝ))‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (lt_of_lt_of_le zero_lt_one (one_le_phi2 hodd)))]
      rw [div_le_one (phi2_pos hodd)]
      exact one_le_phi2 hodd
    calc ‖(1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        = ‖(1 / (phi2 d : ℝ))‖ * ‖Tterm N (2 * d) (-(N : ℤ))‖ := norm_mul _ _
      _ ≤ 1 * (C0 * (d : ℝ) * paramQ N) := mul_le_mul hinv hT (norm_nonneg _) (by norm_num)
      _ = C0 * (d : ℝ) * paramQ N := by ring
  have hsum : ‖∑ d ∈ Cs, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ C0 * paramQ N * (∑ d ∈ Cs, (d : ℝ)) := by
    calc ‖∑ d ∈ Cs, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        ≤ ∑ d ∈ Cs, ‖(1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ Cs, C0 * (d : ℝ) * paramQ N := Finset.sum_le_sum hterm
      _ = C0 * paramQ N * (∑ d ∈ Cs, (d : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          ring
  -- bound the `d`-sum: each `d ≤ P` and there are `≤ P+1` terms
  have hdP : ∀ d ∈ Cs, (d : ℝ) ≤ paramP N := by
    intro d hd
    have h2dP : ((2 * d : ℕ) : ℝ) ≤ paramP N := (Finset.mem_filter.mp hd).2
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have h2 : (d : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by push_cast; linarith
    linarith
  have hsumd : (∑ d ∈ Cs, (d : ℝ)) ≤ ((Cs.card : ℝ)) * paramP N := by
    calc (∑ d ∈ Cs, (d : ℝ)) ≤ ∑ _d ∈ Cs, paramP N := Finset.sum_le_sum hdP
      _ = ((Cs.card : ℝ)) * paramP N := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Cs.card : ℝ)) ≤ paramP N + 1 := by
    have hsub : Cs ⊆ Finset.range (N + 1) := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hcardN : Cs.card ≤ N + 1 := by
      have := Finset.card_le_card hsub
      simpa using this
    -- also `d ≤ P` for all `d \in Cs`, so `card ≤ floor P + 1`
    have hsub2 : Cs ⊆ Finset.range (Nat.floor (paramP N) + 1) := by
      intro d hd
      rw [Finset.mem_range]
      have h2dP : ((2 * d : ℕ) : ℝ) ≤ paramP N := (Finset.mem_filter.mp hd).2
      have hdP' : (d : ℝ) ≤ paramP N := by
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
        have h2 : (d : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by push_cast; linarith
        linarith
      have hfloor : d ≤ Nat.floor (paramP N) := Nat.le_floor hdP'
      omega
    have hcardP : Cs.card ≤ Nat.floor (paramP N) + 1 := by
      have := Finset.card_le_card hsub2
      simpa using this
    have hfloorR : ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ≤ paramP N + 1 := by
      have h1 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le hPpos.le
      push_cast
      linarith
    calc ((Cs.card : ℝ)) ≤ ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hcardP
      _ ≤ paramP N + 1 := hfloorR
  have hP2 : paramP N + 1 ≤ 2 * paramP N := by linarith
  have hbound : C0 * paramQ N * (∑ d ∈ Cs, (d : ℝ)) ≤ 2 * C0 * (N : ℝ) * paramP N := by
    have h1 : (∑ d ∈ Cs, (d : ℝ)) ≤ (paramP N + 1) * paramP N := by
      calc (∑ d ∈ Cs, (d : ℝ)) ≤ ((Cs.card : ℝ)) * paramP N := hsumd
        _ ≤ (paramP N + 1) * paramP N := by
            apply mul_le_mul_of_nonneg_right hcard hPpos.le
    have h2 : (paramP N + 1) * paramP N ≤ 2 * paramP N * paramP N := by
      apply mul_le_mul_of_nonneg_right hP2 hPpos.le
    have h3 : paramQ N * paramP N = (N : ℝ) := by
      rw [hQN]; field_simp
    have h4 : C0 * paramQ N * ((paramP N + 1) * paramP N) ≤ C0 * paramQ N * (2 * paramP N * paramP N) := by
      apply mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : C0 * paramQ N * (2 * paramP N * paramP N) = 2 * C0 * (N : ℝ) * paramP N := by
      rw [show C0 * paramQ N * (2 * paramP N * paramP N) = 2 * C0 * (paramQ N * paramP N) * paramP N by ring]
      rw [h3]
    calc C0 * paramQ N * (∑ d ∈ Cs, (d : ℝ))
        ≤ C0 * paramQ N * ((paramP N + 1) * paramP N) := by
          apply mul_le_mul_of_nonneg_left h1
          positivity
      _ ≤ C0 * paramQ N * (2 * paramP N * paramP N) := h4
      _ = 2 * C0 * (N : ℝ) * paramP N := h5
  calc ‖∑ d ∈ Cs, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ C0 * paramQ N * (∑ d ∈ Cs, (d : ℝ)) := hsum
    _ ≤ 2 * C0 * (N : ℝ) * paramP N := hbound

/-- Split the `k = 0` term (i.e. `j = N`) out of `Tterm`. -/
lemma Tterm_zero_split (N m : ℕ) (a : ℤ) :
    Tterm N m a =
      (if (m : ℤ) ∣ ((N : ℤ) - (N : ℤ) - a)
        then (((N : ℝ) + (((N : ℤ) - (N : ℤ) : ℝ))) *
          kappa N ((N : ℤ) - (N : ℤ))) else 0)
      + ∑ j ∈ (Finset.range (2 * N + 1)).erase N,
          (if (m : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
              kappa N ((j : ℤ) - (N : ℤ)) else 0) := by
  unfold Tterm
  have hmem : N ∈ Finset.range (2 * N + 1) := by
    rw [Finset.mem_range]; omega
  rw [← Finset.add_sum_erase (Finset.range (2 * N + 1))
    (fun j => (if (m : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
      then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
        kappa N ((j : ℤ) - (N : ℤ)) else 0)) hmem]

/-- **Reduction of Prop 17.9 to the weighted `T`-sum**:
`Sw_N = (2C₂/L²)·Σ_{d odd sqfree ≤N} (1/φ₂(d))·T_{2d}(−N)`. -/
theorem sw_eq_Tterm_sum (N : ℕ) :
    symPartialSum N (fun k => SwTerm N k) =
      (2 * twinPrimeConst / (logN N) ^ 2) *
        ∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d),
          (1 / phi2 d) * Tterm N (2 * d) (-(N : ℤ)) := by
  rw [Sw_eq_double_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [sum_filter_dvd_eq_Tterm]

/-- `paramP N < paramQ N` (used to locate the tail ranges in Prop 17.9). -/
lemma paramP_lt_paramQ (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    paramP N < paramQ N := by
  have h1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0 : ℝ) < paramP N := lt_of_lt_of_le zero_lt_one h1
  have h2 : 2 * paramP N ≤ paramQ N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ hPpos]
    nlinarith [hN]
  nlinarith

/-- Number of multiples of `2d` in `[0, 2N]` is at most `N/d + 1` (`d ≥ 1`). -/
lemma card_multiples_two_mul_le (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.range (2 * N + 1)).filter (fun j => (2 * d) ∣ j)).card ≤ N / d + 1 := by
  classical
  have h2d : 0 < 2 * d := by omega
  set s := (Finset.range (2 * N + 1)).filter (fun j => (2 * d) ∣ j) with hs
  have hsub : s ⊆ (Finset.range (N / d + 1)).image (fun t => 2 * d * t) := by
    intro j hj
    obtain ⟨hjrange, hdvd⟩ := Finset.mem_filter.mp hj
    obtain ⟨t, ht⟩ := hdvd
    rw [Finset.mem_image]
    refine ⟨t, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hjle : j ≤ 2 * N := by have := Finset.mem_range.mp hjrange; omega
      rw [ht] at hjle
      have htle : t ≤ N / d := by
        rw [Nat.le_div_iff_mul_le (show 0 < d by omega)]
        nlinarith
      omega
    · exact ht.symm
  calc s.card ≤ ((Finset.range (N / d + 1)).image (fun t => 2 * d * t)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (N / d + 1)).card := Finset.card_image_le
    _ = N / d + 1 := Finset.card_range _

/-- Crude bound for `T_{2d}(-N)` (`d ≥ 1`): `N` for the `k = 0` term plus
`4(P+1)P·(N/d+1)` for the remaining terms, from `|κ(k)| ≤ 2(P+1)/Q`. -/
lemma Tterm_two_mul_crude_le (N d : ℕ) (hd : 1 ≤ d) (hP2 : 2 ≤ paramP N)
    (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    |Tterm N (2 * d) (-(N : ℤ))|
      ≤ (N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1) := by
  have hPpos : (0 : ℝ) < paramP N := lt_of_lt_of_le zero_lt_one (paramP_ge_one N)
  have hQpos : (0 : ℝ) < paramQ N := by
    have := paramQ_gt_one N (le_of_lt hstrict)
    linarith
  have hQN : paramQ N = (N : ℝ) / paramP N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h2 : (0 : ℝ) < 2 * paramP N * paramP N := by positivity
    linarith
  -- rewrite the class condition in `ℕ` form
  have hiff : ∀ j : ℕ, (((2 * d : ℕ) : ℤ) ∣ ((j : ℤ) - (N : ℤ) - (-(N : ℤ)))) ↔ (2 * d) ∣ j := by
    intro j
    have hz : ((j : ℤ) - (N : ℤ) - (-(N : ℤ))) = (j : ℤ) := by ring
    rw [hz]
    constructor
    · intro hh
      exact_mod_cast hh
    · intro hh
      exact_mod_cast hh
  have hT : Tterm N (2 * d) (-(N : ℤ))
      = ∑ j ∈ Finset.range (2 * N + 1),
          (if (2 * d) ∣ j
            then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
              kappa N ((j : ℤ) - (N : ℤ)) else 0) := by
    unfold Tterm
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (2 * d) ∣ j
    · rw [if_pos (hiff j |>.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (hiff j |>.mp hc)), if_neg h]
  rw [hT]
  -- split off `j = N` (the `k = 0` term)
  have hNmem : N ∈ Finset.range (2 * N + 1) := by rw [Finset.mem_range]; omega
  rw [← Finset.add_sum_erase (Finset.range (2 * N + 1))
    (fun j => (if (2 * d) ∣ j
      then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
        kappa N ((j : ℤ) - (N : ℤ)) else 0)) hNmem]
  -- the `j = N` term
  have h0 : |(if (2 * d) ∣ N
      then ((N : ℝ) + (((N : ℤ) - (N : ℤ) : ℝ))) *
        kappa N ((N : ℤ) - (N : ℤ)) else 0)| ≤ (N : ℝ) := by
    by_cases hc : (2 * d) ∣ N
    · rw [if_pos hc]
      have hk : |kappa N ((N : ℤ) - (N : ℤ))| ≤ 1 := abs_kappa_le_one' N _
      have hN0 : ((N : ℝ) + (((N : ℤ) - (N : ℤ) : ℝ))) = (N : ℝ) := by
        push_cast
        ring
      rw [hN0, abs_mul, abs_of_nonneg (le_of_lt hNpos)]
      nlinarith [hk]
    · rw [if_neg hc, abs_zero]
      exact le_of_lt hNpos
  -- bound the erased sum
  have hM : (0 : ℝ) ≤ 2 * (N : ℝ) * (2 / paramQ N * (paramP N + 1)) := by positivity
  have hterm : ∀ j ∈ (Finset.range (2 * N + 1)).erase N,
      ‖(if (2 * d) ∣ j
        then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
          kappa N ((j : ℤ) - (N : ℤ)) else 0)‖
        ≤ (if (2 * d) ∣ j then 2 * (N : ℝ) * (2 / paramQ N * (paramP N + 1)) else 0) := by
    intro j hj
    rw [Finset.mem_erase] at hj
    by_cases hc : (2 * d) ∣ j
    · rw [if_pos hc, if_pos hc, norm_mul]
      have hkz : ((j : ℤ) - (N : ℤ)) ≠ 0 := by
        intro h
        apply hj.1
        have : (j : ℤ) = (N : ℤ) := by linarith [h]
        exact_mod_cast this
      have hkap := abs_kappa_le_two_P_div_Q N ((j : ℤ) - (N : ℤ)) hkz hstrict
      have hjk : ‖(((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))))‖ ≤ 2 * (N : ℝ) := by
        rw [Real.norm_eq_abs]
        have hjle : j ≤ 2 * N := by have := Finset.mem_range.mp hj.2; omega
        have hkR : (((j : ℤ) - (N : ℤ) : ℝ)) = (j : ℝ) - (N : ℝ) := by
          push_cast
          ring
        rw [hkR, abs_le]
        constructor
        · have : (0 : ℝ) ≤ (j : ℝ) := by positivity
          linarith
        · have : (j : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hjle
          linarith
      exact mul_le_mul hjk hkap (norm_nonneg _) (by positivity)
    · rw [if_neg hc, if_neg hc, norm_zero]
  have hcard : ((((Finset.range (2 * N + 1)).erase N).filter (fun j => (2 * d) ∣ j)).card : ℝ)
      ≤ (N : ℝ) / (d : ℝ) + 1 := by
    have hA : (((Finset.range (2 * N + 1)).erase N).filter (fun j => (2 * d) ∣ j)).card
        ≤ ((Finset.range (2 * N + 1)).filter (fun j => (2 * d) ∣ j)).card := by
      apply Finset.card_le_card
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_filter]
      exact ⟨(Finset.mem_erase.mp hj.1).2, hj.2⟩
    have hB : ((Finset.range (N / d + 1)).card) = N / d + 1 := Finset.card_range _
    have hcast : ((N / d + 1 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) + 1 := by
      have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
      push_cast
      linarith
    exact le_trans (by exact_mod_cast le_trans hA (card_multiples_two_mul_le N d hd)) hcast
  have hsumfin : |∑ j ∈ (Finset.range (2 * N + 1)).erase N,
      (if (2 * d) ∣ j
        then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
          kappa N ((j : ℤ) - (N : ℤ)) else 0)|
      ≤ 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1) := by
    calc ‖∑ j ∈ (Finset.range (2 * N + 1)).erase N,
          (if (2 * d) ∣ j
            then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
              kappa N ((j : ℤ) - (N : ℤ)) else 0)‖
        ≤ ∑ j ∈ (Finset.range (2 * N + 1)).erase N,
            (if (2 * d) ∣ j then 2 * (N : ℝ) * (2 / paramQ N * (paramP N + 1)) else 0) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
      _ = ((((Finset.range (2 * N + 1)).erase N).filter (fun j => (2 * d) ∣ j)).card : ℝ)
            * (2 * (N : ℝ) * (2 / paramQ N * (paramP N + 1))) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) / (d : ℝ) + 1) * (2 * (N : ℝ) * (2 / paramQ N * (paramP N + 1))) := by
          apply mul_le_mul_of_nonneg_right hcard hM
      _ = 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1) := by
          rw [hQN]
          field_simp
          ring
  calc |(if (2 * d) ∣ N
        then ((N : ℝ) + (((N : ℤ) - (N : ℤ) : ℝ))) *
          kappa N ((N : ℤ) - (N : ℤ)) else 0)
        + ∑ j ∈ (Finset.range (2 * N + 1)).erase N,
          (if (2 * d) ∣ j
            then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
              kappa N ((j : ℤ) - (N : ℤ)) else 0)|
      ≤ |(if (2 * d) ∣ N
        then ((N : ℝ) + (((N : ℤ) - (N : ℤ) : ℝ))) *
          kappa N ((N : ℤ) - (N : ℤ)) else 0)|
        + |∑ j ∈ (Finset.range (2 * N + 1)).erase N,
          (if (2 * d) ∣ j
            then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
              kappa N ((j : ℤ) - (N : ℤ)) else 0)| := abs_add_le _ _
    _ ≤ (N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1) := by
        linarith [h0, hsumfin]

/-- Mid-range main term: `P/2 < d ≤ P` contributes at most `C·N·P²` (crude `T`-bound). -/
lemma sw_mid_d_le : ∃ C : ℝ, ∀ N : ℕ,
    2 * paramP N * paramP N < (N : ℝ) → 2 ≤ paramP N →
    ‖∑ d ∈ ((((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
          (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N)).filter
          (fun d => paramP N < ((2 * d : ℕ) : ℝ))),
        (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ C * (N : ℝ) * (paramP N) ^ 2 := by
  refine ⟨100, fun N hstrict hP2 => ?_⟩
  classical
  set Cs : Finset ℕ := ((((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
          (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N)).filter
          (fun d => paramP N < ((2 * d : ℕ) : ℝ))) with hCs
  have hPpos : (0 : ℝ) < paramP N := lt_of_lt_of_le zero_lt_one (paramP_ge_one N)
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h2 : (0 : ℝ) < 2 * paramP N * paramP N := by positivity
    linarith
  have hPN : paramP N ≤ (N : ℝ) := by nlinarith [hstrict, hPpos]
  have hterm : ∀ d ∈ Cs,
      ‖(1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        ≤ (N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1) := by
    intro d hd
    have hd1 := Finset.mem_filter.mp hd
    have hd2 := Finset.mem_filter.mp hd1.1
    have hodd : Odd d := (Finset.mem_filter.mp hd2.1).2.1
    have hdpos : 1 ≤ d := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hinv : ‖(1 / (phi2 d : ℝ))‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (lt_of_lt_of_le zero_lt_one (one_le_phi2 hodd)))]
      rw [div_le_one (phi2_pos hodd)]
      exact one_le_phi2 hodd
    have hT := Tterm_two_mul_crude_le N d hdpos hP2 hstrict
    calc ‖(1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        = ‖(1 / (phi2 d : ℝ))‖ * ‖Tterm N (2 * d) (-(N : ℤ))‖ := norm_mul _ _
      _ ≤ 1 * ((N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1)) :=
          mul_le_mul hinv hT (norm_nonneg _) (by norm_num)
      _ = (N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1) := by ring
  have hsum : ‖∑ d ∈ Cs, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ ∑ d ∈ Cs,
          ((N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1)) :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
  have hdle : ∀ d ∈ Cs, (d : ℝ) ≤ paramP N := by
    intro d hd
    have h2d : ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have h2 : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
    rw [h2] at h2d
    linarith
  have hdgt : ∀ d ∈ Cs, paramP N < 2 * (d : ℝ) := by
    intro d hd
    have h := (Finset.mem_filter.mp hd).2
    have h2 : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
    rw [h2] at h
    exact h
  have hcardle : ((Cs.card : ℝ)) ≤ 2 * paramP N := by
    have hsub : Cs ⊆ Finset.range (Nat.floor (paramP N) + 1) := by
      intro d hd
      rw [Finset.mem_range]
      have hfloor : d ≤ Nat.floor (paramP N) := Nat.le_floor (hdle d hd)
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    have hfl : ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ≤ paramP N + 1 := by
      have h1 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le hPpos.le
      push_cast
      linarith
    calc ((Cs.card : ℝ)) ≤ ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      _ ≤ paramP N + 1 := hfl
      _ ≤ 2 * paramP N := by linarith
  have hsumN : (∑ d ∈ Cs, (N : ℝ) / (d : ℝ)) ≤ 4 * (N : ℝ) := by
    have hb : ∀ d ∈ Cs, (N : ℝ) / (d : ℝ) ≤ 2 * (N : ℝ) / paramP N := by
      intro d hd
      have h1 : paramP N < 2 * (d : ℝ) := hdgt d hd
      have hdpos : (0 : ℝ) < (d : ℝ) := by nlinarith [h1, hPpos]
      rw [div_le_div_iff₀ hdpos hPpos]
      nlinarith [hNpos]
    calc (∑ d ∈ Cs, (N : ℝ) / (d : ℝ)) ≤ ∑ _d ∈ Cs, 2 * (N : ℝ) / paramP N :=
          Finset.sum_le_sum hb
      _ = ((Cs.card : ℝ)) * (2 * (N : ℝ) / paramP N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * paramP N) * (2 * (N : ℝ) / paramP N) := by
          apply mul_le_mul_of_nonneg_right hcardle (by positivity)
      _ = 4 * (N : ℝ) := by
          field_simp
          ring
  have hsplit : (∑ d ∈ Cs,
      ((N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1)))
      = (N : ℝ) * ((Cs.card : ℝ))
        + 4 * (paramP N + 1) * paramP N
          * ((∑ d ∈ Cs, (N : ℝ) / (d : ℝ)) + ((Cs.card : ℝ))) := by
    have hterm2 : ∀ d ∈ Cs,
        ((N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1))
          = (N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ))
            + 4 * (paramP N + 1) * paramP N := by
      intro d _
      ring
    calc (∑ d ∈ Cs,
          ((N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1)))
        = ∑ d ∈ Cs,
            ((N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ))
              + 4 * (paramP N + 1) * paramP N) := Finset.sum_congr rfl hterm2
      _ = (∑ _d ∈ Cs, (N : ℝ))
            + (∑ d ∈ Cs, 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ)))
            + (∑ _d ∈ Cs, 4 * (paramP N + 1) * paramP N) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (N : ℝ) * ((Cs.card : ℝ))
            + 4 * (paramP N + 1) * paramP N * (∑ d ∈ Cs, (N : ℝ) / (d : ℝ))
            + 4 * (paramP N + 1) * paramP N * ((Cs.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ = (N : ℝ) * ((Cs.card : ℝ))
            + 4 * (paramP N + 1) * paramP N
              * ((∑ d ∈ Cs, (N : ℝ) / (d : ℝ)) + ((Cs.card : ℝ))) := by
          ring
  have hbound : (∑ d ∈ Cs,
      ((N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1)))
      ≤ 100 * (N : ℝ) * (paramP N) ^ 2 := by
    rw [hsplit]
    have h1 : (N : ℝ) * ((Cs.card : ℝ)) ≤ (N : ℝ) * (2 * paramP N) :=
      mul_le_mul_of_nonneg_left hcardle (le_of_lt hNpos)
    have h2 : (∑ d ∈ Cs, (N : ℝ) / (d : ℝ)) + ((Cs.card : ℝ))
        ≤ 4 * (N : ℝ) + 2 * paramP N := by linarith [hsumN, hcardle]
    have h3 : 4 * (paramP N + 1) * paramP N
        * ((∑ d ∈ Cs, (N : ℝ) / (d : ℝ)) + ((Cs.card : ℝ)))
        ≤ 4 * (paramP N + 1) * paramP N * (4 * (N : ℝ) + 2 * paramP N) := by
      apply mul_le_mul_of_nonneg_left h2
      positivity
    have hPleN : paramP N ≤ (N : ℝ) := hPN
    have hP2' : (2 : ℝ) ≤ paramP N := hP2
    have hPp1 : paramP N + 1 ≤ 2 * paramP N := by linarith
    have hP3 : (paramP N) ^ 3 ≤ (N : ℝ) * (paramP N) ^ 2 := by nlinarith [hPleN, hPpos]
    have hNP : (N : ℝ) * paramP N ≤ (N : ℝ) * (paramP N) ^ 2 := by nlinarith [hP1, hNpos, hPpos]
    have hPP : (4 : ℝ) * (paramP N + 1) * paramP N * (4 * (N : ℝ) + 2 * paramP N)
        ≤ 4 * (2 * paramP N) * paramP N * (4 * (N : ℝ) + 2 * paramP N) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [hPp1, hPpos]
    nlinarith [h1, h3, hPp1, hP3, hNP, hPpos, hP1, hNpos, hPleN, hP2']
  calc ‖∑ d ∈ Cs, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ ∑ d ∈ Cs,
          ((N : ℝ) + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1)) := hsum
    _ ≤ 100 * (N : ℝ) * (paramP N) ^ 2 := hbound

/-- **Full main-term bound** (`d ≤ P`): at most `C·N·P²`. -/
lemma sw_main_complete_le : ∃ C : ℝ, ∀ N : ℕ,
    2 * paramP N * paramP N < (N : ℝ) → 2 ≤ paramP N →
    (paramP N) ^ 4 ≤ (N : ℝ) →
    ‖∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
          (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N),
        (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ C * (N : ℝ) * (paramP N) ^ 2 := by
  obtain ⟨C0, hC0⟩ := sw_main_d_le
  obtain ⟨C1, hC1⟩ := sw_mid_d_le
  refine ⟨(C0 + C1 + 100), fun N hstrict hP2 hP4 => ?_⟩
  classical
  have hNle : 2 * paramP N * paramP N ≤ (N : ℝ) := le_of_lt hstrict
  have hPpos : (0 : ℝ) < paramP N := lt_of_lt_of_le zero_lt_one (paramP_ge_one N)
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  set F : Finset ℕ := ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
      (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N) with hF
  set Cmain : Finset ℕ := ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
      (fun d => ((2 * d : ℕ) : ℝ) ≤ paramP N) with hCmain
  set Cmid : Finset ℕ := (((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
      (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N)).filter
      (fun d => paramP N < ((2 * d : ℕ) : ℝ)) with hCmid
  have hF1 : F.filter (fun d => ((2 * d : ℕ) : ℝ) ≤ paramP N) = Cmain := by
    ext d
    simp only [hF, hCmain, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, le_trans h.2 (by linarith) ⟩, h.2⟩
  have hF2 : F.filter (fun d => ¬ ((2 * d : ℕ) : ℝ) ≤ paramP N) = Cmid := by
    ext d
    simp only [hF, hCmid, Finset.mem_filter, not_le]
  have hsplit : (∑ d ∈ F, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ)))
      = (∑ d ∈ Cmain, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ)))
        + ∑ d ∈ Cmid, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not F
      (fun d => ((2 * d : ℕ) : ℝ) ≤ paramP N)]
    rw [hF1, hF2]
  have hA := hC0 N hNle hP2 hP4
  have hB := hC1 N hstrict hP2
  have hC0nonneg : (0 : ℝ) ≤ C0 := by
    have habs : (0 : ℝ) ≤ ‖∑ d ∈ Cmain,
        (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖ := norm_nonneg _
    have hle : (0 : ℝ) ≤ C0 * (N : ℝ) * paramP N := le_trans habs hA
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have h2 : (0 : ℝ) < 2 * paramP N * paramP N := by positivity
      linarith
    have hNP : (0 : ℝ) < (N : ℝ) * paramP N := by positivity
    nlinarith [hle, hNP]
  have hC1nonneg : (0 : ℝ) ≤ C1 := by
    have habs : (0 : ℝ) ≤ ‖∑ d ∈ Cmid,
        (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖ := norm_nonneg _
    have hle : (0 : ℝ) ≤ C1 * (N : ℝ) * (paramP N) ^ 2 := le_trans habs hB
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have h2 : (0 : ℝ) < 2 * paramP N * paramP N := by positivity
      linarith
    have hNP : (0 : ℝ) < (paramP N) ^ 2 := by positivity
    have hN2 : (0 : ℝ) < (N : ℝ) * (paramP N) ^ 2 := by positivity
    nlinarith [hle, hN2]
  rw [hsplit]
  calc ‖(∑ d ∈ Cmain, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ)))
        + ∑ d ∈ Cmid, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ ‖∑ d ∈ Cmain, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        + ‖∑ d ∈ Cmid, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖ :=
        norm_add_le _ _
    _ ≤ C0 * (N : ℝ) * paramP N + C1 * (N : ℝ) * (paramP N) ^ 2 := by linarith [hA, hB]
    _ ≤ (C0 + C1 + 100) * (N : ℝ) * (paramP N) ^ 2 := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by
          have h2 : (0 : ℝ) < 2 * paramP N * paramP N := by positivity
          linarith
        have hPN2 : paramP N ≤ (paramP N) ^ 2 := by nlinarith [hP1, hPpos]
        have hnonneg : (0 : ℝ) ≤ C0 * (N : ℝ) := by nlinarith [hC0nonneg, hNpos]
        have h1 : C0 * (N : ℝ) * paramP N ≤ C0 * (N : ℝ) * (paramP N) ^ 2 :=
          mul_le_mul_of_nonneg_left hPN2 hnonneg
        nlinarith [h1, hNpos, hPpos, hC1nonneg]

/-- Ramanujan expansion of the tail class sum: `T_{2d}(-N)` split into the `k = 0` term plus a
`q`-sum of sine sums over the class `k ≡ -N (2d)` (the first step of the manuscript's Step 2). -/
lemma Tterm_ramanujan_expand (N d : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    Tterm N (2 * d) (-(N : ℤ))
      = (if (2 * d) ∣ N then (N : ℝ) * kappa N 0 else 0)
        - ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
            ∑ j ∈ ((Finset.range (2 * N + 1)).erase N).filter (fun j => (2 * d) ∣ j),
              (((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ)))
                  / (Real.pi * (((j : ℤ) - (N : ℤ) : ℝ)))) *
                ramanujanSum q (Int.natAbs ((j : ℤ) - (N : ℤ))) *
                  Real.sin (2 * Real.pi * (((j : ℤ) - (N : ℤ) : ℝ)) * paramP N
                    / ((q : ℝ) * (N : ℝ))) := by
  -- Step A: rewrite the class condition to `ℕ` divisibility
  have hA : Tterm N (2 * d) (-(N : ℤ))
      = ∑ j ∈ Finset.range (2 * N + 1),
          (if (2 * d) ∣ j
            then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
              kappa N ((j : ℤ) - (N : ℤ)) else 0) := by
    unfold Tterm
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (2 * d) ∣ j
    · have hc : ((2 * d : ℕ) : ℤ) ∣ ((j : ℤ) - (N : ℤ) - (-(N : ℤ))) := by
        have hz : ((j : ℤ) - (N : ℤ) - (-(N : ℤ))) = (j : ℤ) := by ring
        rw [hz]
        exact_mod_cast h
      rw [if_pos hc, if_pos h]
    · have hc : ¬ (((2 * d : ℕ) : ℤ) ∣ ((j : ℤ) - (N : ℤ) - (-(N : ℤ)))) := by
        intro hh
        apply h
        have hz : ((j : ℤ) - (N : ℤ) - (-(N : ℤ))) = (j : ℤ) := by ring
        rw [hz] at hh
        exact_mod_cast hh
      rw [if_neg hc, if_neg h]
  rw [hA]
  -- Step B: separate the `k = 0` term (i.e. `j = N`)
  rw [← Finset.add_sum_erase (Finset.range (2 * N + 1))
    (fun j => (if (2 * d) ∣ j
      then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
        kappa N ((j : ℤ) - (N : ℤ)) else 0))
    (Finset.mem_range.mpr (by omega : N < 2 * N + 1))]
  have h0 : (if (2 * d) ∣ N
      then ((N : ℝ) + (((N : ℤ) - (N : ℤ) : ℝ))) *
        kappa N ((N : ℤ) - (N : ℤ)) else 0)
      = (if (2 * d) ∣ N then (N : ℝ) * kappa N 0 else 0) := by
    by_cases hc : (2 * d) ∣ N
    · rw [if_pos hc, if_pos hc]
      push_cast
      ring_nf
    · rw [if_neg hc, if_neg hc]
  rw [h0]
  -- Step C: turn the erased `if`-sum into a sum over the filter
  have hfilter : (∑ j ∈ (Finset.range (2 * N + 1)).erase N,
        (if (2 * d) ∣ j
          then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
            kappa N ((j : ℤ) - (N : ℤ)) else 0))
      = ∑ j ∈ ((Finset.range (2 * N + 1)).erase N).filter (fun j => (2 * d) ∣ j),
          ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
            kappa N ((j : ℤ) - (N : ℤ)) :=
    (Finset.sum_filter (fun j : ℕ => (2 * d) ∣ j)
      (fun j => ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
        kappa N ((j : ℤ) - (N : ℤ)))).symm
  rw [hfilter]
  suffices h : (∑ j ∈ ((Finset.range (2 * N + 1)).erase N).filter (fun j => (2 * d) ∣ j),
        ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) * kappa N ((j : ℤ) - (N : ℤ)))
      = -∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ j ∈ ((Finset.range (2 * N + 1)).erase N).filter (fun j => (2 * d) ∣ j),
            (((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ)))
                / (Real.pi * (((j : ℤ) - (N : ℤ) : ℝ)))) *
              ramanujanSum q (Int.natAbs ((j : ℤ) - (N : ℤ))) *
                Real.sin (2 * Real.pi * (((j : ℤ) - (N : ℤ) : ℝ)) * paramP N
                  / ((q : ℝ) * (N : ℝ))) by
    rw [h]
    ring
  have hterm : ∀ j ∈ ((Finset.range (2 * N + 1)).erase N).filter (fun j => (2 * d) ∣ j),
      ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
        kappa N ((j : ℤ) - (N : ℤ))
        = -∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
            (((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ)))
                / (Real.pi * (((j : ℤ) - (N : ℤ) : ℝ)))) *
              ramanujanSum q (Int.natAbs ((j : ℤ) - (N : ℤ))) *
                Real.sin (2 * Real.pi * (((j : ℤ) - (N : ℤ) : ℝ)) * paramP N
                  / ((q : ℝ) * (N : ℝ))) := by
    intro j hj
    have hj1 := Finset.mem_filter.mp hj
    have hkerase := Finset.mem_erase.mp hj1.1
    have hk : ((j : ℤ) - (N : ℤ)) ≠ 0 := by
      intro h
      apply hkerase.1
      have : (j : ℤ) = (N : ℤ) := by linarith [h]
      exact_mod_cast this
    have hexp := kappa_ramanujan_expansion N ((j : ℤ) - (N : ℤ)) hk hN
    have hkR : (((j : ℤ) - (N : ℤ) : ℝ)) ≠ 0 := by
      exact_mod_cast hk
    rw [hexp]
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro q _
    have hne : Real.pi * (((j : ℤ) - (N : ℤ) : ℝ)) ≠ 0 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      exact mul_ne_zero hpi hkR
    field_simp [hne]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]

/-- Multiples of `2d` in `[0, 2N]` are exactly `{2dt : t ≤ N/d}`. -/
lemma filter_multiples_two_mul_eq_image (N d : ℕ) (hd : 1 ≤ d) :
    (Finset.range (2 * N + 1)).filter (fun j => (2 * d) ∣ j)
      = (Finset.range (N / d + 1)).image (fun t => 2 * d * t) := by
  have hd0 : 0 < d := hd
  ext j
  constructor
  · intro hj
    obtain ⟨hjr, t, ht⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_image.mpr ⟨t, ?_, ht.symm⟩
    rw [Finset.mem_range]
    have hjle : j < 2 * N + 1 := Finset.mem_range.mp hjr
    rw [ht] at hjle
    have htle : t ≤ N / d := by
      rw [Nat.le_div_iff_mul_le hd0]
      nlinarith
    omega
  · intro hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, t, rfl⟩
    have htle : t ≤ N / d := by
      have := Finset.mem_range.mp ht
      omega
    have h1 : d * (N / d) ≤ N := Nat.mul_div_le N d
    have h2 : d * t ≤ d * (N / d) := Nat.mul_le_mul_left d htle
    nlinarith

/-- Membership in `singularPrimes`. -/
lemma mem_singularPrimes {M p : Nat} :
    p ∈ singularPrimes M ↔ p < M + 1 ∧ p.Prime ∧ 2 < p ∧ p ∣ M := by
  rw [singularPrimes]
  simp only [Finset.mem_filter, Finset.mem_range]

/-- Factor bound: for a prime `p ≥ 3`, `1 + 1/(p-2) ≤ (p/(p-1))^2`. -/
lemma one_add_inv_p_sub_two_le (p : Nat) (hp3 : 3 ≤ p) :
    (1 : Real) + 1 / ((p : Real) - 2) ≤ ((p : Real) / ((p : Real) - 1)) ^ 2 := by
  have hp3R : (3 : Real) ≤ (p : Real) := by exact_mod_cast hp3
  have h2 : (0 : Real) < (p : Real) - 2 := by linarith
  have h1 : (0 : Real) < (p : Real) - 1 := by linarith
  have hkey : (0 : Real) ≤ (p : Real) ^ 2 - 3 * (p : Real) + 1 := by nlinarith
  field_simp
  nlinarith [hkey]

/-- `1 ≤ p/(p-1)` for primes `p`. -/
lemma one_le_p_div_pred (p : Nat) (hp : p.Prime) :
    (1 : Real) ≤ (p : Real) / ((p : Real) - 1) := by
  have hp2 : (2 : Real) ≤ (p : Real) := by exact_mod_cast hp.two_le
  have h1 : (0 : Real) < (p : Real) - 1 := by linarith
  rw [le_div_iff₀ h1]
  linarith

/-- The `phi2`-Euler product is `O((log M)^2)` (Mertens' third theorem). -/
lemma prod_one_add_inv_two_le_log_sq (M : Nat) :
    ∃ C : Real, 0 < C ∧
      (∏ p ∈ singularPrimes M, (1 + 1 / ((p : Real) - 2)))
        ≤ C * (Real.log ((M : Real) + 2)) ^ 2 := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := mertens_third_theorem
  by_cases hM0 : M = 0
  · -- `M = 0`: the product is empty; the constant `C₀^2 + 3` is large enough
    subst hM0
    refine ⟨C₀ ^ 2 + 4, by positivity, ?_⟩
    have hprod_one : (∏ p ∈ singularPrimes 0, (1 + 1 / ((p : Real) - 2))) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      rw [mem_singularPrimes] at hp
      have hp0 : p = 0 := by omega
      subst hp0
      exact absurd hp.2.1 Nat.not_prime_zero
    rw [hprod_one]
    have hlog2 : (1/2 : Real) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hlogsq : (1/4 : Real) < (Real.log 2) ^ 2 := by nlinarith
    have hCge : (4 : Real) ≤ C₀ ^ 2 + 4 := by nlinarith [sq_nonneg C₀]
    rw [show (↑(0 : Nat) : Real) + 2 = 2 by norm_num]
    nlinarith
  · -- `M ≥ 1`
    refine ⟨C₀ ^ 2 + 4, by positivity, ?_⟩
    have hfac : ∀ p ∈ singularPrimes M,
        (1 : Real) + 1 / ((p : Real) - 2) ≤ ((p : Real) / ((p : Real) - 1)) ^ 2 := by
      intro p hp
      rw [mem_singularPrimes] at hp
      obtain ⟨-, hpprime, hp2, -⟩ := hp
      have hp3 : 3 ≤ p := by
        have := hpprime.two_le
        omega
      exact one_add_inv_p_sub_two_le p hp3
    have hnonneg : ∀ p ∈ singularPrimes M, (0 : Real) ≤ 1 + 1 / ((p : Real) - 2) := by
      intro p hp
      rw [mem_singularPrimes] at hp
      obtain ⟨-, hpprime, hp2, -⟩ := hp
      have hp3 : 3 ≤ p := by
        have := hpprime.two_le
        omega
      have hp3R : (3 : Real) ≤ (p : Real) := by exact_mod_cast hp3
      have h2 : (0 : Real) < (p : Real) - 2 := by linarith
      positivity
    have hprod : (∏ p ∈ singularPrimes M, (1 + 1 / ((p : Real) - 2)))
        ≤ (∏ p ∈ singularPrimes M, ((p : Real) / ((p : Real) - 1))) ^ 2 := by
      calc (∏ p ∈ singularPrimes M, (1 + 1 / ((p : Real) - 2)))
          ≤ ∏ p ∈ singularPrimes M, ((p : Real) / ((p : Real) - 1)) ^ 2 :=
            Finset.prod_le_prod hnonneg hfac
        _ = (∏ p ∈ singularPrimes M, ((p : Real) / ((p : Real) - 1))) ^ 2 := by
            rw [Finset.prod_pow]
    have hsub : singularPrimes M ⊆ (Finset.range (M + 2)).filter Nat.Prime := by
      intro p hp
      rw [mem_singularPrimes] at hp
      obtain ⟨hpr, hpprime, -, -⟩ := hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpprime⟩
    have hfac1 : ∀ p ∈ (Finset.range (M + 2)).filter Nat.Prime,
        (1 : Real) ≤ (p : Real) / ((p : Real) - 1) := by
      intro p hp
      obtain ⟨-, hpprime⟩ := Finset.mem_filter.mp hp
      exact one_le_p_div_pred p hpprime
    have hnonnegS : ∀ p ∈ singularPrimes M,
        (0 : Real) ≤ (p : Real) / ((p : Real) - 1) := by
      intro p hp
      rw [mem_singularPrimes] at hp
      obtain ⟨-, hpprime, -, -⟩ := hp
      have hp2 : (2 : Real) ≤ (p : Real) := by exact_mod_cast hpprime.two_le
      have h1 : (0 : Real) < (p : Real) - 1 := by linarith
      positivity
    have hmono : (∏ p ∈ singularPrimes M, ((p : Real) / ((p : Real) - 1)))
        ≤ ∏ p ∈ (Finset.range (M + 2)).filter Nat.Prime,
            ((p : Real) / ((p : Real) - 1)) :=
      Finset.prod_le_prod_of_subset_of_one_le hsub hnonnegS
        (fun p hpT _ => hfac1 p hpT)
    have hMge : 2 ≤ M + 1 := by omega
    have hMert : (∏ p ∈ (Finset.range (M + 2)).filter Nat.Prime,
          ((p : Real) / ((p : Real) - 1))) ≤ C₀ * Real.log (((M + 1 : Nat) : Real)) := by
      have h := hC₀ (M + 1) hMge
      have hrewrite : (∏ p ∈ (Finset.range (M + 2)).filter Nat.Prime,
            ((p : Real) / ((p : Real) - 1)))
          = (∏ p ∈ (Finset.range (M + 2)).filter Nat.Prime,
              ((1 : Real) - 1 / (p : Real))⁻¹) := by
        apply Finset.prod_congr rfl
        intro p hp
        obtain ⟨-, hpprime⟩ := Finset.mem_filter.mp hp
        have hp2 : (2 : Real) ≤ (p : Real) := by exact_mod_cast hpprime.two_le
        have hp0 : (0 : Real) < (p : Real) := by linarith
        have hpne : (1 : Real) - 1 / (p : Real) = ((p : Real) - 1) / (p : Real) := by
          field_simp
        rw [hpne, inv_div]
      rw [hrewrite]
      exact h
    have hlog1 : Real.log (((M + 1 : Nat) : Real)) ≤ Real.log ((M : Real) + 2) := by
      rw [show (((M + 1 : Nat) : Real)) = (M : Real) + 1 from by push_cast; ring]
      apply Real.log_le_log (by positivity)
      linarith
    have hlogpos : (0 : Real) ≤ Real.log ((M : Real) + 2) := Real.log_nonneg (by linarith)
    have hC₀nn : (0 : Real) ≤ C₀ := le_of_lt hC₀pos
    have hmain : (∏ p ∈ singularPrimes M, ((p : Real) / ((p : Real) - 1)))
        ≤ C₀ * Real.log ((M : Real) + 2) :=
      le_trans (le_trans hmono hMert)
        (mul_le_mul_of_nonneg_left hlog1 hC₀nn)
    have hprodnn : (0 : Real) ≤ ∏ p ∈ singularPrimes M, ((p : Real) / ((p : Real) - 1)) :=
      Finset.prod_nonneg (fun p hp => hnonnegS p hp)
    have hClog : (0 : Real) ≤ C₀ * Real.log ((M : Real) + 2) := mul_nonneg hC₀nn hlogpos
    have hsq : (∏ p ∈ singularPrimes M, ((p : Real) / ((p : Real) - 1))) ^ 2
        ≤ (C₀ * Real.log ((M : Real) + 2)) ^ 2 := by nlinarith
    have hgoal : (C₀ * Real.log ((M : Real) + 2)) ^ 2
        ≤ (C₀ ^ 2 + 4) * (Real.log ((M : Real) + 2)) ^ 2 := by
      have hlogsq : (0 : Real) ≤ (Real.log ((M : Real) + 2)) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg C₀]
    exact le_trans hprod (le_trans hsq hgoal)


/-- For `M ≥ 1`, the `φ₂`-weighted squarefree odd divisor sum equals the Euler product
over the primes `> 2` dividing `M`. -/
lemma sum_divisors_phi2_eq_powerset (M : Nat) (hM : 1 ≤ M) :
    (∑ d ∈ (Finset.range (M + 1)).filter (fun d => Odd d ∧ Squarefree d ∧ d ∣ M),
        1 / phi2 d)
      = ∑ t ∈ (singularPrimes M).powerset, (∏ p ∈ t, (1 / ((p : Real) - 2))) := by
  classical
  have hMpos : 0 < M := hM
  have hsubS : ∀ t ∈ (singularPrimes M).powerset, t ⊆ M.primeFactors := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    intro p hp
    have hpS := ht hp
    rw [mem_singularPrimes] at hpS
    obtain ⟨-, hpprime, hp2, hpdvd⟩ := hpS
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hpdvd, hMpos.ne'⟩
  refine Finset.sum_bij'
    (fun d _ => d.primeFactors) (fun t ht => ∏ p ∈ t, p) ?_ ?_ ?_ ?_ ?_
  · -- image in the powerset
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨-, hdOdd, hdSq, hdvd⟩ := hd
    rw [Finset.mem_powerset]
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpprime, hpdvd, hdne⟩ := hp
    rw [mem_singularPrimes]
    have hpM : p ∣ M := dvd_trans hpdvd hdvd
    have hpMle : p ≤ M := Nat.le_of_dvd hMpos hpM
    have hp2 : 2 < p := by
      have hne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpdvd
        exact hdOdd.not_two_dvd_nat hpdvd
      have := hpprime.two_le
      omega
    exact ⟨by omega, hpprime, hp2, hpM⟩
  · -- image in the divisor set
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hprime : ∀ p ∈ t, p.Prime := by
      intro p hp
      have := ht hp
      rw [mem_singularPrimes] at this
      exact this.2.1
    have hgt2 : ∀ p ∈ t, 2 < p := by
      intro p hp
      have := ht hp
      rw [mem_singularPrimes] at this
      exact this.2.2.1
    have htdvd : (∏ p ∈ t, p) ∣ M := by
      have h1 : (∏ p ∈ t, p) ∣ ∏ p ∈ M.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset t M.primeFactors (fun p => p) (hsubS t (by
          rw [Finset.mem_powerset]; exact ht))
      exact h1.trans (Nat.prod_primeFactors_dvd M)
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, odd_prod_primes hprime hgt2, squarefree_prod_primes hprime, htdvd⟩
    have hle : (∏ p ∈ t, p) ≤ M := Nat.le_of_dvd hMpos htdvd
    omega
  · -- left inverse
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨-, hdOdd, hdSq, hdvd⟩ := hd
    exact Nat.prod_primeFactors_of_squarefree hdSq
  · -- right inverse
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hprime : ∀ p ∈ t, p.Prime := by
      intro p hp
      have := ht hp
      rw [mem_singularPrimes] at this
      exact this.2.1
    exact Nat.primeFactors_prod hprime
  · -- summands agree
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨-, hdOdd, hdSq, hdvd⟩ := hd
    rw [one_div, phi2, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [one_div]

/-- The `φ₂`-weighted squarefree odd divisor sum is `O((log M)^2)`. -/
lemma sum_divisors_phi2_le (M : Nat) (hM : 1 ≤ M) :
    ∃ C : Real, 0 < C ∧
      (∑ d ∈ (Finset.range (M + 1)).filter (fun d => Odd d ∧ Squarefree d ∧ d ∣ M),
          1 / phi2 d)
        ≤ C * (Real.log ((M : Real) + 2)) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := prod_one_add_inv_two_le_log_sq M
  refine ⟨C, hCpos, ?_⟩
  rw [sum_divisors_phi2_eq_powerset M hM, ← Finset.prod_one_add]
  exact hC


/-- Pointwise bound for the tail weight: for odd squarefree `d`,
`1/(d*phi_2(d)) <= C*(log(d+2))^6/d^2`. -/
lemma phi2_inv_pointwise_le (d : Nat) (hdOdd : Odd d) (hdSq : Squarefree d) :
    ∃ C : Real, 0 < C ∧
      1 / ((d : Real) * phi2 d)
        ≤ C * (Real.log ((d : Real) + 2)) ^ 6 / (d : Real) ^ 2 := by
  obtain ⟨C₀, hC₀pos, N₀, hC₀⟩ := mertens_second_nat
  set N : Nat := max N₀ 3 with hNdef
  have hN₀ : N₀ ≤ N := le_max_left _ _
  have hN3 : 3 ≤ N := le_max_right _ _
  -- `d >= 1`
  have hd1 : 1 ≤ d := by
    rcases hdOdd with ⟨k, hk⟩
    omega
  have hdpos : (0 : Real) < (d : Real) := by exact_mod_cast (by omega : 0 < d)
  have hdpos' : 0 < d := by omega
  have hlog3 : (1 : Real) ≤ Real.log 3 := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
    rwa [Real.log_exp] at h
  have hlog3pos : (0 : Real) < Real.log 3 := by linarith
  have hlog3pow : (1 : Real) ≤ (Real.log 3) ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:Real) ≤ 1) hlog3 6
    simpa using h
  -- primes in `d.primeFactors` are at least 3
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := by
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1
  have hpge3 : ∀ p ∈ d.primeFactors, 3 ≤ p := by
    intro p hp
    obtain ⟨hpprime, hpdvd, - ⟩ := Nat.mem_primeFactors.mp hp
    have hne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpdvd
      exact hdOdd.not_two_dvd_nat hpdvd
    have := hpprime.two_le
    omega
  -- product of the map `p -> p/(p-2)`
  have hd_prod : (d : Real) = ∏ p ∈ d.primeFactors, (p : Real) := by
    have h := Nat.prod_primeFactors_of_squarefree hdSq
    conv_lhs => rw [← h]
    push_cast
    rfl
  have hphi_prod : phi2 d = ∏ p ∈ d.primeFactors, ((p : Real) - 2) := rfl
  have hfac_pos : ∀ p ∈ d.primeFactors, (0 : Real) < (p : Real) - 2 := by
    intro p hp
    have hp3 : (3 : Real) ≤ (p : Real) := by exact_mod_cast hpge3 p hp
    linarith
  have hd_ratio : (d : Real) / phi2 d = ∏ p ∈ d.primeFactors, ((p : Real) / ((p : Real) - 2)) := by
    rw [hd_prod, hphi_prod]
    rw [Finset.prod_div_distrib]
  -- each factor is at most `exp (2/(p-2))`
  have hfac : ∀ p ∈ d.primeFactors,
      (p : Real) / ((p : Real) - 2) ≤ Real.exp (2 / ((p : Real) - 2)) := by
    intro p hp
    have h2 : (0 : Real) < (p : Real) - 2 := hfac_pos p hp
    have heq : (p : Real) / ((p : Real) - 2) = 1 + 2 / ((p : Real) - 2) := by
      field_simp
      ring
    rw [heq]
    have := Real.add_one_le_exp (2 / ((p : Real) - 2))
    linarith
  have hprod_exp : ∏ p ∈ d.primeFactors, ((p : Real) / ((p : Real) - 2))
      ≤ Real.exp (∑ p ∈ d.primeFactors, 2 / ((p : Real) - 2)) := by
    calc ∏ p ∈ d.primeFactors, ((p : Real) / ((p : Real) - 2))
        ≤ ∏ p ∈ d.primeFactors, Real.exp (2 / ((p : Real) - 2)) :=
          Finset.prod_le_prod (fun p hp => by
            have h2 : (0 : Real) < (p : Real) - 2 := hfac_pos p hp
            positivity) hfac
      _ = Real.exp (∑ p ∈ d.primeFactors, 2 / ((p : Real) - 2)) := by
          rw [Real.exp_sum]
  -- the exponent is at most `6 * sum_{p|d} 1/p`
  have hexp_le : (∑ p ∈ d.primeFactors, 2 / ((p : Real) - 2))
      ≤ 6 * ∑ p ∈ d.primeFactors, (1 : Real) / (p : Real) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp3 : (3 : Real) ≤ (p : Real) := by exact_mod_cast hpge3 p hp
    have h1 : (0 : Real) < (p : Real) := by linarith
    have h2 : (0 : Real) < (p : Real) - 2 := hfac_pos p hp
    rw [show (6 : Real) * (1 / (p : Real)) = 6 / (p : Real) from by ring]
    rw [div_le_div_iff₀ h2 h1]
    nlinarith
  -- the prime sum up to `d`
  have hsub_range : d.primeFactors ⊆ (Finset.range (d + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpprime, hpdvd, - ⟩ := Nat.mem_primeFactors.mp hp
    have hp_d : p ≤ d := Nat.le_of_dvd hdpos' hpdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpprime⟩
  have hsum_le : (∑ p ∈ d.primeFactors, (1 : Real) / (p : Real))
      ≤ ∑ p ∈ (Finset.range (d + 1)).filter Nat.Prime, (1 : Real) / (p : Real) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub_range
    intro p hp _
    obtain ⟨-, hpprime⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : Real) < (p : Real) := by exact_mod_cast hpprime.pos
    positivity
  by_cases hbig : N ≤ d
  · -- large `d`: Mertens second
    have hMert := hC₀ d (le_trans hN₀ hbig)
    have hdle : (3 : Real) ≤ (d : Real) := by exact_mod_cast (le_trans hN3 hbig)
    have hlogd_gt : (1 : Real) < Real.log ((d : Real)) := by
      have h3gt : (1 : Real) < Real.log 3 := by
        have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
        rwa [Real.log_exp] at h
      have h1 : Real.log 3 ≤ Real.log ((d : Real)) :=
        Real.log_le_log (by norm_num) hdle
      linarith
    have hloglogd_pos : (0 : Real) < Real.log (Real.log ((d : Real))) :=
      Real.log_pos hlogd_gt
    have hlogd_pos : (0 : Real) < Real.log ((d : Real)) := by linarith
    -- exponent bound and exponentiation
    have hexp_le2 : Real.exp (∑ p ∈ d.primeFactors, 2 / ((p : Real) - 2))
        ≤ Real.exp (6 * (C₀ + Real.log (Real.log ((d : Real))))) := by
      apply Real.exp_le_exp.mpr
      have h6 : 6 * (∑ p ∈ d.primeFactors, (1 : Real) / (p : Real)) ≤ 6 * (C₀ + Real.log (Real.log ((d : Real)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact le_trans hsum_le hMert
      linarith
    have hexp_split : Real.exp (6 * (C₀ + Real.log (Real.log ((d : Real)))))
        = Real.exp (6 * C₀) * ((Real.log ((d : Real))) ^ 6) := by
      rw [show (6 : Real) * (C₀ + Real.log (Real.log ((d : Real))))
          = 6 * C₀ + 6 * Real.log (Real.log ((d : Real))) from by ring]
      rw [Real.exp_add]
      congr 1
      rw [show (6 : Real) * Real.log (Real.log ((d : Real)))
          = Real.log ((Real.log ((d : Real))) ^ 6) from by
        rw [Real.log_pow]
        push_cast
        ring]
      exact Real.exp_log (pow_pos hlogd_pos 6)
    have hlog_mono : Real.log ((d : Real)) ≤ Real.log ((d : Real) + 2) := by
      apply Real.log_le_log hdpos
      linarith
    have hlog_mono' : (Real.log ((d : Real))) ^ 6 ≤ (Real.log ((d : Real) + 2)) ^ 6 :=
      pow_le_pow_left₀ (le_of_lt hlogd_pos) hlog_mono 6
    -- assemble
    have hmain : (d : Real) / phi2 d ≤ Real.exp (6 * C₀) * (Real.log ((d : Real) + 2)) ^ 6 := by
      calc (d : Real) / phi2 d
          = ∏ p ∈ d.primeFactors, ((p : Real) / ((p : Real) - 2)) := hd_ratio
        _ ≤ Real.exp (∑ p ∈ d.primeFactors, 2 / ((p : Real) - 2)) := hprod_exp
        _ ≤ Real.exp (6 * (C₀ + Real.log (Real.log ((d : Real))))) := hexp_le2
        _ = Real.exp (6 * C₀) * ((Real.log ((d : Real))) ^ 6) := hexp_split
        _ ≤ Real.exp (6 * C₀) * ((Real.log ((d : Real) + 2)) ^ 6) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
            exact hlog_mono'
    have hphi_pos : (0 : Real) < phi2 d := phi2_pos hdOdd
    have hkey : 1 / ((d : Real) * phi2 d) = ((d : Real) / phi2 d) / (d : Real) ^ 2 := by
      field_simp
    refine ⟨Real.exp (6 * C₀) + 1, by positivity, ?_⟩
    rw [hkey]
    have h1 : ((d : Real) / phi2 d) / (d : Real) ^ 2
        ≤ (Real.exp (6 * C₀) * (Real.log ((d : Real) + 2)) ^ 6) / (d : Real) ^ 2 := by
      apply div_le_div_of_nonneg_right hmain (by positivity)
    refine h1.trans ?_
    have hd2pos : (0 : Real) < (d : Real) ^ 2 := by positivity
    have hlog6nn : (0 : Real) ≤ (Real.log ((d : Real) + 2)) ^ 6 := by positivity
    apply div_le_div_of_nonneg_right _ (le_of_lt hd2pos)
    nlinarith [Real.exp_pos (6 * C₀), hlog6nn]
  · -- small `d`
    have hdN : d < N := Nat.lt_of_not_le hbig
    have hd_le : (d : Real) ≤ (N : Real) := by exact_mod_cast Nat.le_of_lt hdN
    -- `1/(d*phi_2 d) <= 1`
    have hphi_ge1 : (1 : Real) ≤ phi2 d := one_le_phi2 hdOdd
    have hsmall : 1 / ((d : Real) * phi2 d) ≤ 1 := by
      have hden : (1 : Real) ≤ (d : Real) * phi2 d := by
        have hd1R : (1 : Real) ≤ (d : Real) := by exact_mod_cast hd1
        nlinarith [hd1R, hphi_ge1]
      rw [div_le_one (by linarith)]
      exact hden
    -- the right-hand side is at least 1
    have hlog_ge : (Real.log 3) ^ 6 ≤ (Real.log ((d : Real) + 2)) ^ 6 := by
      have hd1R : (1 : Real) ≤ (d : Real) := by exact_mod_cast hd1
      have h3 : (3 : Real) ≤ (d : Real) + 2 := by linarith
      have hlogd : Real.log 3 ≤ Real.log ((d : Real) + 2) := Real.log_le_log (by norm_num) h3
      exact pow_le_pow_left₀ (le_of_lt hlog3pos) hlogd 6
    set C : Real := max (N : Real) 1 ^ 2 + 2 with hCdef
    have hCpos : (0 : Real) < C := by
      rw [hCdef]; positivity
    refine ⟨C, hCpos, ?_⟩
    refine hsmall.trans ?_
    have hNpos : (0 : Real) < (N : Real) := by
      have : (1 : Nat) ≤ N := le_trans (by norm_num : (1:Nat) ≤ 3) hN3
      exact_mod_cast this
    have hd2 : (d : Real) ^ 2 ≤ (N : Real) ^ 2 := by
      have hmax : (N : Real) ≤ max (N : Real) 1 := le_max_left _ _
      have hsqN : (d : Real) ^ 2 ≤ (N : Real) ^ 2 := by
        have h0 : (0 : Real) ≤ (d : Real) := by positivity
        nlinarith [hd_le]
      have hsqmax : (N : Real) ^ 2 ≤ (max (N : Real) 1) ^ 2 := by
        have h0 : (0 : Real) ≤ (N : Real) := le_of_lt hNpos
        nlinarith [hmax]
      linarith
    have hClarge : (d : Real) ^ 2 ≤ C := by
      rw [hCdef]
      have hmax : (N : Real) ≤ max (N : Real) 1 := le_max_left _ _
      have hNnn : (0 : Real) ≤ (N : Real) := le_of_lt hNpos
      have hmaxnn : (0 : Real) ≤ max (N : Real) 1 := le_trans hNnn hmax
      nlinarith [hd2, hmax, hmaxnn]
    rw [div_eq_mul_inv]
    have hstep : 1 ≤ C * (Real.log ((d : Real) + 2)) ^ 6 / (d : Real) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0:Real) < (d:Real)^2)]
      have h1 : (1:Real) ≤ (Real.log ((d : Real) + 2)) ^ 6 := le_trans hlog3pow hlog_ge
      have h2 : (d : Real) ^ 2 ≤ C := hClarge
      nlinarith [h1, h2, hCpos]
    exact hstep


/-- Pointwise bound for the tail weight: for odd squarefree `d`,
`1/(d*phi_2(d)) <= C*(log(d+2))^6/d^2`. -/
lemma phi2_inv_pointwise_le_uniform :
    ∃ C : Real, 0 < C ∧ ∀ d : Nat, Odd d → Squarefree d →
      1 / ((d : Real) * phi2 d)
        ≤ C * (Real.log ((d : Real) + 2)) ^ 6 / (d : Real) ^ 2 := by
  obtain ⟨C₀, hC₀pos, N₀, hC₀⟩ := mertens_second_nat
  set N : Nat := max N₀ 3 with hNdef
  set Cbig : Real := max (Real.exp (6 * C₀) + 1) (max (N : Real) 1 ^ 2 + 2) with hCbigdef
  have hCbigpos : (0 : Real) < Cbig := by rw [hCbigdef]; positivity
  refine ⟨Cbig, hCbigpos, ?_⟩
  intro d hdOdd hdSq
  have hN₀ : N₀ ≤ N := le_max_left _ _
  have hN3 : 3 ≤ N := le_max_right _ _
  -- `d >= 1`
  have hd1 : 1 ≤ d := by
    rcases hdOdd with ⟨k, hk⟩
    omega
  have hdpos : (0 : Real) < (d : Real) := by exact_mod_cast (by omega : 0 < d)
  have hdpos' : 0 < d := by omega
  have hlog3 : (1 : Real) ≤ Real.log 3 := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
    rwa [Real.log_exp] at h
  have hlog3pos : (0 : Real) < Real.log 3 := by linarith
  have hlog3pow : (1 : Real) ≤ (Real.log 3) ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:Real) ≤ 1) hlog3 6
    simpa using h
  -- primes in `d.primeFactors` are at least 3
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := by
    intro p hp
    exact (Nat.mem_primeFactors.mp hp).1
  have hpge3 : ∀ p ∈ d.primeFactors, 3 ≤ p := by
    intro p hp
    obtain ⟨hpprime, hpdvd, - ⟩ := Nat.mem_primeFactors.mp hp
    have hne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpdvd
      exact hdOdd.not_two_dvd_nat hpdvd
    have := hpprime.two_le
    omega
  -- product of the map `p -> p/(p-2)`
  have hd_prod : (d : Real) = ∏ p ∈ d.primeFactors, (p : Real) := by
    have h := Nat.prod_primeFactors_of_squarefree hdSq
    conv_lhs => rw [← h]
    push_cast
    rfl
  have hphi_prod : phi2 d = ∏ p ∈ d.primeFactors, ((p : Real) - 2) := rfl
  have hfac_pos : ∀ p ∈ d.primeFactors, (0 : Real) < (p : Real) - 2 := by
    intro p hp
    have hp3 : (3 : Real) ≤ (p : Real) := by exact_mod_cast hpge3 p hp
    linarith
  have hd_ratio : (d : Real) / phi2 d = ∏ p ∈ d.primeFactors, ((p : Real) / ((p : Real) - 2)) := by
    rw [hd_prod, hphi_prod]
    rw [Finset.prod_div_distrib]
  -- each factor is at most `exp (2/(p-2))`
  have hfac : ∀ p ∈ d.primeFactors,
      (p : Real) / ((p : Real) - 2) ≤ Real.exp (2 / ((p : Real) - 2)) := by
    intro p hp
    have h2 : (0 : Real) < (p : Real) - 2 := hfac_pos p hp
    have heq : (p : Real) / ((p : Real) - 2) = 1 + 2 / ((p : Real) - 2) := by
      field_simp
      ring
    rw [heq]
    have := Real.add_one_le_exp (2 / ((p : Real) - 2))
    linarith
  have hprod_exp : ∏ p ∈ d.primeFactors, ((p : Real) / ((p : Real) - 2))
      ≤ Real.exp (∑ p ∈ d.primeFactors, 2 / ((p : Real) - 2)) := by
    calc ∏ p ∈ d.primeFactors, ((p : Real) / ((p : Real) - 2))
        ≤ ∏ p ∈ d.primeFactors, Real.exp (2 / ((p : Real) - 2)) :=
          Finset.prod_le_prod (fun p hp => by
            have h2 : (0 : Real) < (p : Real) - 2 := hfac_pos p hp
            positivity) hfac
      _ = Real.exp (∑ p ∈ d.primeFactors, 2 / ((p : Real) - 2)) := by
          rw [Real.exp_sum]
  -- the exponent is at most `6 * sum_{p|d} 1/p`
  have hexp_le : (∑ p ∈ d.primeFactors, 2 / ((p : Real) - 2))
      ≤ 6 * ∑ p ∈ d.primeFactors, (1 : Real) / (p : Real) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp3 : (3 : Real) ≤ (p : Real) := by exact_mod_cast hpge3 p hp
    have h1 : (0 : Real) < (p : Real) := by linarith
    have h2 : (0 : Real) < (p : Real) - 2 := hfac_pos p hp
    rw [show (6 : Real) * (1 / (p : Real)) = 6 / (p : Real) from by ring]
    rw [div_le_div_iff₀ h2 h1]
    nlinarith
  -- the prime sum up to `d`
  have hsub_range : d.primeFactors ⊆ (Finset.range (d + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpprime, hpdvd, - ⟩ := Nat.mem_primeFactors.mp hp
    have hp_d : p ≤ d := Nat.le_of_dvd hdpos' hpdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpprime⟩
  have hsum_le : (∑ p ∈ d.primeFactors, (1 : Real) / (p : Real))
      ≤ ∑ p ∈ (Finset.range (d + 1)).filter Nat.Prime, (1 : Real) / (p : Real) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub_range
    intro p hp _
    obtain ⟨-, hpprime⟩ := Finset.mem_filter.mp hp
    have hp0 : (0 : Real) < (p : Real) := by exact_mod_cast hpprime.pos
    positivity
  by_cases hbig : N ≤ d
  · -- large `d`: Mertens second
    have hMert := hC₀ d (le_trans hN₀ hbig)
    have hdle : (3 : Real) ≤ (d : Real) := by exact_mod_cast (le_trans hN3 hbig)
    have hlogd_gt : (1 : Real) < Real.log ((d : Real)) := by
      have h3gt : (1 : Real) < Real.log 3 := by
        have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
        rwa [Real.log_exp] at h
      have h1 : Real.log 3 ≤ Real.log ((d : Real)) :=
        Real.log_le_log (by norm_num) hdle
      linarith
    have hloglogd_pos : (0 : Real) < Real.log (Real.log ((d : Real))) :=
      Real.log_pos hlogd_gt
    have hlogd_pos : (0 : Real) < Real.log ((d : Real)) := by linarith
    -- exponent bound and exponentiation
    have hexp_le2 : Real.exp (∑ p ∈ d.primeFactors, 2 / ((p : Real) - 2))
        ≤ Real.exp (6 * (C₀ + Real.log (Real.log ((d : Real))))) := by
      apply Real.exp_le_exp.mpr
      have h6 : 6 * (∑ p ∈ d.primeFactors, (1 : Real) / (p : Real)) ≤ 6 * (C₀ + Real.log (Real.log ((d : Real)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact le_trans hsum_le hMert
      linarith
    have hexp_split : Real.exp (6 * (C₀ + Real.log (Real.log ((d : Real)))))
        = Real.exp (6 * C₀) * ((Real.log ((d : Real))) ^ 6) := by
      rw [show (6 : Real) * (C₀ + Real.log (Real.log ((d : Real))))
          = 6 * C₀ + 6 * Real.log (Real.log ((d : Real))) from by ring]
      rw [Real.exp_add]
      congr 1
      rw [show (6 : Real) * Real.log (Real.log ((d : Real)))
          = Real.log ((Real.log ((d : Real))) ^ 6) from by
        rw [Real.log_pow]
        push_cast
        ring]
      exact Real.exp_log (pow_pos hlogd_pos 6)
    have hlog_mono : Real.log ((d : Real)) ≤ Real.log ((d : Real) + 2) := by
      apply Real.log_le_log hdpos
      linarith
    have hlog_mono' : (Real.log ((d : Real))) ^ 6 ≤ (Real.log ((d : Real) + 2)) ^ 6 :=
      pow_le_pow_left₀ (le_of_lt hlogd_pos) hlog_mono 6
    -- assemble
    have hmain : (d : Real) / phi2 d ≤ Real.exp (6 * C₀) * (Real.log ((d : Real) + 2)) ^ 6 := by
      calc (d : Real) / phi2 d
          = ∏ p ∈ d.primeFactors, ((p : Real) / ((p : Real) - 2)) := hd_ratio
        _ ≤ Real.exp (∑ p ∈ d.primeFactors, 2 / ((p : Real) - 2)) := hprod_exp
        _ ≤ Real.exp (6 * (C₀ + Real.log (Real.log ((d : Real))))) := hexp_le2
        _ = Real.exp (6 * C₀) * ((Real.log ((d : Real))) ^ 6) := hexp_split
        _ ≤ Real.exp (6 * C₀) * ((Real.log ((d : Real) + 2)) ^ 6) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
            exact hlog_mono'
    have hphi_pos : (0 : Real) < phi2 d := phi2_pos hdOdd
    have hkey : 1 / ((d : Real) * phi2 d) = ((d : Real) / phi2 d) / (d : Real) ^ 2 := by
      field_simp
    rw [hkey]
    have h1 : ((d : Real) / phi2 d) / (d : Real) ^ 2
        ≤ (Real.exp (6 * C₀) * (Real.log ((d : Real) + 2)) ^ 6) / (d : Real) ^ 2 := by
      apply div_le_div_of_nonneg_right hmain (by positivity)
    refine h1.trans ?_
    have hlog6nn : (0 : Real) ≤ (Real.log ((d : Real) + 2)) ^ 6 := by positivity
    have hCbig_ge : Real.exp (6 * C₀) ≤ Cbig := by
      rw [hCbigdef]
      exact le_trans (le_add_of_nonneg_right (by norm_num : (0:Real) ≤ 1)) (le_max_left _ _)
    apply div_le_div_of_nonneg_right _ (by positivity : (0:Real) ≤ (d:Real)^2)
    nlinarith [hCbig_ge, hlog6nn]
  · -- small `d`
    have hdN : d < N := Nat.lt_of_not_le hbig
    have hd_le : (d : Real) ≤ (N : Real) := by exact_mod_cast Nat.le_of_lt hdN
    -- `1/(d*phi_2 d) <= 1`
    have hphi_ge1 : (1 : Real) ≤ phi2 d := one_le_phi2 hdOdd
    have hsmall : 1 / ((d : Real) * phi2 d) ≤ 1 := by
      have hden : (1 : Real) ≤ (d : Real) * phi2 d := by
        have hd1R : (1 : Real) ≤ (d : Real) := by exact_mod_cast hd1
        nlinarith [hd1R, hphi_ge1]
      rw [div_le_one (by linarith)]
      exact hden
    -- the right-hand side is at least 1
    have hlog_ge : (Real.log 3) ^ 6 ≤ (Real.log ((d : Real) + 2)) ^ 6 := by
      have hd1R : (1 : Real) ≤ (d : Real) := by exact_mod_cast hd1
      have h3 : (3 : Real) ≤ (d : Real) + 2 := by linarith
      have hlogd : Real.log 3 ≤ Real.log ((d : Real) + 2) := Real.log_le_log (by norm_num) h3
      exact pow_le_pow_left₀ (le_of_lt hlog3pos) hlogd 6
    have hCbig_ge : max (N : Real) 1 ^ 2 + 2 ≤ Cbig := by
      rw [hCbigdef]; exact le_max_right _ _
    refine hsmall.trans ?_
    have hNpos : (0 : Real) < (N : Real) := by
      have : (1 : Nat) ≤ N := le_trans (by norm_num : (1:Nat) ≤ 3) hN3
      exact_mod_cast this
    have hd2 : (d : Real) ^ 2 ≤ (N : Real) ^ 2 := by
      have hmax : (N : Real) ≤ max (N : Real) 1 := le_max_left _ _
      have hsqN : (d : Real) ^ 2 ≤ (N : Real) ^ 2 := by
        have h0 : (0 : Real) ≤ (d : Real) := by positivity
        nlinarith [hd_le]
      have hsqmax : (N : Real) ^ 2 ≤ (max (N : Real) 1) ^ 2 := by
        have h0 : (0 : Real) ≤ (N : Real) := le_of_lt hNpos
        nlinarith [hmax]
      linarith
    have hClarge : (d : Real) ^ 2 ≤ Cbig := by
      have hmax : (N : Real) ≤ max (N : Real) 1 := le_max_left _ _
      have hNnn : (0 : Real) ≤ (N : Real) := le_of_lt hNpos
      have hmaxnn : (0 : Real) ≤ max (N : Real) 1 := le_trans hNnn hmax
      nlinarith [hd2, hmax, hmaxnn, hCbig_ge]
    rw [div_eq_mul_inv]
    have hstep : 1 ≤ Cbig * (Real.log ((d : Real) + 2)) ^ 6 / (d : Real) ^ 2 := by
      rw [le_div_iff₀ (by positivity : (0:Real) < (d:Real)^2)]
      have h1 : (1:Real) ≤ (Real.log ((d : Real) + 2)) ^ 6 := le_trans hlog3pow hlog_ge
      have h2 : (d : Real) ^ 2 ≤ Cbig := hClarge
      nlinarith [h1, h2, hCbigpos]
    exact hstep


/-- Telescoping tail bound: `sum_{P < d <= N} 1/d^2 <= 1/P`. -/
lemma sum_inv_sq_tail_le (N P : Nat) (hPN : P ≤ N) (hP : 1 ≤ P) :
    (∑ d ∈ (Finset.range (N + 1)).filter (fun d => P < d), (1 : Real) / (d : Real) ^ 2)
      ≤ 1 / (P : Real) := by
  -- rewrite the filter as an interval
  have hfilter : (Finset.range (N + 1)).filter (fun d => P < d) = Finset.Ico (P + 1) (N + 1) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilter]
  -- pointwise comparison with the telescoping kernel
  have hbase : ∀ d ∈ Finset.Ico (P + 1) (N + 1),
      (1 : Real) / (d : Real) ^ 2 ≤ 1 / (((d : Real) - 1) * (d : Real)) := by
    intro d hd
    simp only [Finset.mem_Ico] at hd
    obtain ⟨hd1, - ⟩ := hd
    have hd2 : (2 : Nat) ≤ d := by omega
    have hd2R : (2 : Real) ≤ (d : Real) := by exact_mod_cast hd2
    have hdpos : (0 : Real) < (d : Real) := by linarith
    have hdm : (0 : Real) < (d : Real) - 1 := by linarith
    rw [div_le_div_iff₀ (by positivity : (0:Real) < (d:Real)^2)
      (by positivity : (0:Real) < ((d:Real)-1)*(d:Real))]
    nlinarith
  refine (Finset.sum_le_sum hbase).trans ?_
  -- telescoping identity
  have hmle : P + 1 ≤ N + 1 := by omega
  have htel : (∑ d ∈ Finset.Ico (P + 1) (N + 1), (1 : Real) / (((d : Real) - 1) * (d : Real)))
      = 1 / (P : Real) - 1 / (N : Real) := by
    have hcongr : (∑ d ∈ Finset.Ico (P + 1) (N + 1), (1 : Real) / (((d : Real) - 1) * (d : Real)))
        = ∑ d ∈ Finset.Ico (P + 1) (N + 1),
            ((fun k : Nat => -(1 / (((k : Real)) - 1))) (d + 1)
              - (fun k : Nat => -(1 / (((k : Real)) - 1))) d) := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ico] at hd
      obtain ⟨hd1, - ⟩ := hd
      have hd2 : (2 : Nat) ≤ d := by omega
      have hdR : (2 : Real) ≤ (d : Real) := by exact_mod_cast hd2
      have hdpos : (0 : Real) < (d : Real) := by linarith
      have hdm : (0 : Real) < (d : Real) - 1 := by linarith
      have hdm2 : (0 : Real) < ((d : Real) + 1) - 1 := by linarith
      push_cast
      field_simp
      ring
    rw [hcongr, Finset.sum_Ico_sub (fun k : Nat => -(1 / (((k : Real)) - 1))) hmle]
    have hN1 : (0 : Real) < (N : Real) := by
      have : (0 : Nat) < N := by omega
      exact_mod_cast this
    have hP1 : (0 : Real) < (P : Real) := by
      have : (0 : Nat) < P := by omega
      exact_mod_cast this
    push_cast
    ring_nf
  rw [htel]
  have hNpos : (0 : Real) < (N : Real) := by
    have : (0 : Nat) < N := by omega
    exact_mod_cast this
  have hPpos : (0 : Real) < (P : Real) := by
    have : (0 : Nat) < P := by omega
    exact_mod_cast this
  have hNinv : (0 : Real) ≤ 1 / (N : Real) := by positivity
  linarith

/-- A7 tail sum: `sum_{P < d <= N, odd squarefree} 1/(d*phi_2(d)) <= C*(log(N+2))^6/P`. -/
lemma phi2_inv_tail_le (N P : Nat) (hPN : P ≤ N) (hP : 1 ≤ P) :
    ∃ C : Real, 0 < C ∧
      (∑ d ∈ (Finset.range (N + 1)).filter (fun d => P < d ∧ Odd d ∧ Squarefree d),
          1 / ((d : Real) * phi2 d))
        ≤ C * (Real.log ((N : Real) + 2)) ^ 6 / (P : Real) := by
  obtain ⟨C₀, hC₀pos, hunif⟩ := phi2_inv_pointwise_le_uniform
  refine ⟨C₀, hC₀pos, ?_⟩
  set L : Real := Real.log ((N : Real) + 2) with hLdef
  have hLnn : 0 ≤ L := by
    rw [hLdef]
    have hN1 : (1 : Nat) ≤ N := le_trans hP hPN
    have hN1R : (1 : Real) ≤ (N : Real) := by exact_mod_cast hN1
    exact Real.log_nonneg (by linarith)
  -- pointwise bound by the uniform estimate, replacing `log(d+2)` by `L`
  have hterm : ∀ d ∈ (Finset.range (N + 1)).filter (fun d => P < d ∧ Odd d ∧ Squarefree d),
      1 / ((d : Real) * phi2 d) ≤ C₀ * L ^ 6 / (d : Real) ^ 2 := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdR, hdP, hdOdd, hdSq⟩ := hd
    have hpoint := hunif d hdOdd hdSq
    have hdle : (d : Real) ≤ (N : Real) := by
      have : d ≤ N := by omega
      exact_mod_cast this
    have hlogle : Real.log ((d : Real) + 2) ≤ L := by
      rw [hLdef]
      apply Real.log_le_log (by positivity)
      linarith
    have hd1 : (1 : Nat) ≤ d := by
      rcases hdOdd with ⟨k, hk⟩
      omega
    have hlogpos : (0 : Real) ≤ Real.log ((d : Real) + 2) := by
      apply Real.log_nonneg
      have : (1 : Real) ≤ (d : Real) + 2 := by
        have : (1 : Real) ≤ (d : Real) := by exact_mod_cast hd1
        linarith
      linarith
    have hpow : (Real.log ((d : Real) + 2)) ^ 6 ≤ L ^ 6 :=
      pow_le_pow_left₀ hlogpos hlogle 6
    have hd2pos : (0 : Real) < (d : Real) ^ 2 := by positivity
    calc 1 / ((d : Real) * phi2 d)
        ≤ C₀ * (Real.log ((d : Real) + 2)) ^ 6 / (d : Real) ^ 2 := hpoint
      _ ≤ C₀ * L ^ 6 / (d : Real) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hd2pos)
          exact mul_le_mul_of_nonneg_left hpow (le_of_lt hC₀pos)
  refine (Finset.sum_le_sum hterm).trans ?_
  have hfactor : (∑ d ∈ (Finset.range (N + 1)).filter (fun d => P < d ∧ Odd d ∧ Squarefree d),
        C₀ * L ^ 6 / (d : Real) ^ 2)
      = C₀ * L ^ 6 * ∑ d ∈ (Finset.range (N + 1)).filter (fun d => P < d ∧ Odd d ∧ Squarefree d),
          (1 : Real) / (d : Real) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [hfactor]
  -- reduce to the full `1/d^2` tail
  have hsub : (Finset.range (N + 1)).filter (fun d => P < d ∧ Odd d ∧ Squarefree d)
      ⊆ (Finset.range (N + 1)).filter (fun d => P < d) := by
    intro d hd
    simp only [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, hd.2.1⟩
  have hnonneg : ∀ d ∈ (Finset.range (N + 1)).filter (fun d => P < d),
      (0 : Real) ≤ 1 / (d : Real) ^ 2 := by
    intro d hd
    positivity
  have hle_tail : (∑ d ∈ (Finset.range (N + 1)).filter (fun d => P < d ∧ Odd d ∧ Squarefree d),
        (1 : Real) / (d : Real) ^ 2)
      ≤ 1 / (P : Real) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ => hnonneg d hd)).trans
      (sum_inv_sq_tail_le N P hPN hP)
  have hC₀L : 0 ≤ C₀ * L ^ 6 := mul_nonneg (le_of_lt hC₀pos) (by positivity)
  have hPpos : (0 : Real) < (P : Real) := by
    have : (0 : Nat) < P := by omega
    exact_mod_cast this
  have hfinal : C₀ * L ^ 6 * (∑ d ∈ (Finset.range (N + 1)).filter (fun d => P < d ∧ Odd d ∧ Squarefree d),
        (1 : Real) / (d : Real) ^ 2)
      ≤ C₀ * L ^ 6 * (1 / (P : Real)) := by
    apply mul_le_mul_of_nonneg_left hle_tail hC₀L
  refine hfinal.trans ?_
  rw [mul_one_div]


/-- Pointwise `d/φ₂(d) ≪ (log(d+2))^6` for odd squarefree `d`, from the uniform
reciprocal bound `phi2_inv_pointwise_le_uniform`. -/
lemma div_phi2_le_log_pow_six (d : Nat) (hodd : Odd d) (hsq : Squarefree d) :
    ∃ C : Real, 0 < C ∧ (d : Real) / (phi2 d) ≤ C * (Real.log ((d : Real) + 2)) ^ 6 := by
  obtain ⟨C, hCpos, hunif⟩ := phi2_inv_pointwise_le_uniform
  refine ⟨C, hCpos, ?_⟩
  have hdle : 1 ≤ d := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hdpos : (0 : Real) < (d : Real) := by exact_mod_cast (by omega : 0 < d)
  have hphi : 0 < phi2 d := phi2_pos hodd
  have h := hunif d hodd hsq
  calc (d : Real) / (phi2 d) = (d : Real) ^ 2 * (1 / ((d : Real) * phi2 d)) := by
        field_simp
    _ ≤ (d : Real) ^ 2 * (C * (Real.log ((d : Real) + 2)) ^ 6 / (d : Real) ^ 2) := by
        apply mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * (Real.log ((d : Real) + 2)) ^ 6 := by
        field_simp

/-- Bounded mean for `d/φ₂(d)` over odd squarefree `d ≤ X`. -/
lemma sum_div_phi2_le (X : Nat) :
    ∃ C : Real, 0 < C ∧
      (∑ d ∈ (Finset.range (X + 1)).filter (fun d => Odd d ∧ Squarefree d),
          (d : Real) / (phi2 d))
        ≤ C * ((X : Real) + 1) * (Real.log ((X : Real) + 2)) ^ 6 := by
  obtain ⟨C, hCpos, hunif⟩ := phi2_inv_pointwise_le_uniform
  refine ⟨C, hCpos, ?_⟩
  set S : Finset Nat := (Finset.range (X + 1)).filter (fun d => Odd d ∧ Squarefree d) with hS
  have hXR : (0 : Real) ≤ (X : Real) := Nat.cast_nonneg X
  have hL : (0 : Real) ≤ Real.log ((X : Real) + 2) := Real.log_nonneg (by linarith)
  have hterm : ∀ d ∈ S, (d : Real) / (phi2 d) ≤ C * (Real.log ((X : Real) + 2)) ^ 6 := by
    intro d hd
    rw [hS, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdX, hodd, hsq⟩ := hd
    have h := hunif d hodd hsq
    have hd1 : 1 ≤ d := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hdpos : (0 : Real) < (d : Real) := by exact_mod_cast (by omega : 0 < d)
    have hphi : 0 < phi2 d := phi2_pos hodd
    have hdle : (d : Real) + 2 ≤ (X : Real) + 2 := by
      have : (d : Real) ≤ (X : Real) := by exact_mod_cast (Nat.le_of_lt_succ hdX)
      linarith
    have hpos1 : (0 : Real) < (d : Real) + 2 := by positivity
    have hlogle : Real.log ((d : Real) + 2) ≤ Real.log ((X : Real) + 2) :=
      Real.log_le_log hpos1 hdle
    have hpowle : (Real.log ((d : Real) + 2)) ^ 6 ≤ (Real.log ((X : Real) + 2)) ^ 6 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogle 6
    calc (d : Real) / (phi2 d)
        = (d : Real) ^ 2 * (1 / ((d : Real) * phi2 d)) := by field_simp
      _ ≤ (d : Real) ^ 2 * (C * (Real.log ((d : Real) + 2)) ^ 6 / (d : Real) ^ 2) := by
          apply mul_le_mul_of_nonneg_left h (by positivity)
      _ = C * (Real.log ((d : Real) + 2)) ^ 6 := by field_simp
      _ ≤ C * (Real.log ((X : Real) + 2)) ^ 6 := by
          apply mul_le_mul_of_nonneg_left hpowle (le_of_lt hCpos)
  calc (∑ d ∈ S, (d : Real) / (phi2 d))
      ≤ ∑ d ∈ S, (C * (Real.log ((X : Real) + 2)) ^ 6) := Finset.sum_le_sum hterm
    _ = (S.card : Real) * (C * (Real.log ((X : Real) + 2)) ^ 6) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((X : Real) + 1) * (C * (Real.log ((X : Real) + 2)) ^ 6) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard : S.card ≤ X + 1 := by
          rw [hS]
          exact le_trans (Finset.card_filter_le _ _) (by simp)
        exact_mod_cast hcard
    _ = C * ((X : Real) + 1) * (Real.log ((X : Real) + 2)) ^ 6 := by ring


lemma norm_dirichletKernel_majorArc_endpoint_le_of_Q2 (N q a m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q)
    (hm : 1 ≤ m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) (ha1 : 1 ≤ a) (haq : a < q)
    (hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ))
    {x : ℝ} (hx : x ∈ majorArc N q a) :
    ‖dirichletKernel N (x + (b : ℝ) / (m : ℝ))‖ ≤ (q : ℝ) * (m : ℝ) := by
  have hqm : (0 : ℝ) < (q : ℝ) * (m : ℝ) := by
    have hqR : (0 : ℝ) < (q : ℝ) := by positivity
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  have hd := inv_mul_le_distToInteger_majorArc_shift_of_Q2 N q a m b hN hq hm hQ2m hint x hx
  have hdpos : 0 < distToInteger (x + (b : ℝ) / (m : ℝ)) := lt_of_lt_of_le (by positivity) hd
  have hb := norm_dirichletKernel_le_inv_two_dist N hdpos
  have hdistpos : (0 : ℝ) < 2 * distToInteger (x + (b : ℝ) / (m : ℝ)) := by linarith
  refine hb.trans ?_
  rw [div_le_iff₀ hdistpos]
  have hmul := mul_le_mul_of_nonneg_left hd (le_of_lt hqm)
  have hhalf : (q : ℝ) * (m : ℝ) * (1 / (2 * ((q : ℝ) * (m : ℝ)))) = 1 / 2 := by
    field_simp
  rw [hhalf] at hmul
  linarith

lemma norm_integral_majorArc_dirichletKernelDeriv_le_of_Q2 (N q a m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q)
    (hm : 1 ≤ m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) (ha1 : 1 ≤ a) (haq : a < q)
    (hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ)) :
    ‖∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 2 * ((q : ℝ) * (m : ℝ)) := by
  have hqpos : 0 < q := by omega
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hΔpos : 0 < paramDelta N q := paramDelta_pos N q hNpos hqpos
  have hmaj := majorArc_eq_Icc N q a hN (by omega : 1 ≤ q) ha1 haq
  set l : ℝ := (a : ℝ) / (q : ℝ) - paramDelta N q with hldef
  set u : ℝ := (a : ℝ) / (q : ℝ) + paramDelta N q with hudef
  have hlu : l ≤ u := by rw [hldef, hudef]; linarith
  have hlu_mem : ∀ x ∈ Set.Icc l u, x ∈ majorArc N q a := by
    intro x hx
    rw [hmaj]
    exact hx
  have hu_mem : u ∈ majorArc N q a := by rw [hmaj]; exact Set.right_mem_Icc.mpr hlu
  have hl_mem : l ∈ majorArc N q a := by rw [hmaj]; exact Set.left_mem_Icc.mpr hlu
  have hftc : (∫ α in l..u, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
      = dirichletKernel N (u + (b : ℝ) / (m : ℝ))
        - dirichletKernel N (l + (b : ℝ) / (m : ℝ)) :=
    intervalIntegral_dirichletKernelDeriv_shift N ((b : ℝ) / (m : ℝ)) hlu
  have hset : (∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
      = ∫ α in l..u, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)) := by
    rw [hmaj]
    exact (interval_integral_eq_setIntegral_Icc' l u hlu
      (fun α => dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))).symm
  rw [hset, hftc]
  have hb_u := norm_dirichletKernel_majorArc_endpoint_le_of_Q2 N q a m b hN hq hm hQ2m ha1 haq hint hu_mem
  have hb_l := norm_dirichletKernel_majorArc_endpoint_le_of_Q2 N q a m b hN hq hm hQ2m ha1 haq hint hl_mem
  calc ‖dirichletKernel N (u + (b : ℝ) / (m : ℝ))
        - dirichletKernel N (l + (b : ℝ) / (m : ℝ))‖
      ≤ ‖dirichletKernel N (u + (b : ℝ) / (m : ℝ))‖
        + ‖dirichletKernel N (l + (b : ℝ) / (m : ℝ))‖ := norm_sub_le _ _
    _ ≤ (q : ℝ) * (m : ℝ) + (q : ℝ) * (m : ℝ) := by linarith
    _ = 2 * ((q : ℝ) * (m : ℝ)) := by ring

lemma norm_integral_oneArc_dirichletKernelDeriv_le_of_Q2 (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    ‖∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 2 * (m : ℝ) := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hQ2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
  have hQpos : (0 : ℝ) < paramQ N := by linarith
  set Δ₁ : ℝ := paramDelta N 1 with hΔ₁def
  have hΔ₁pos : 0 < Δ₁ := by
    rw [hΔ₁def, paramDelta_one_eq]; positivity
  have hΔ₁half : Δ₁ ≤ 1 / 2 := by
    rw [hΔ₁def, paramDelta_one_eq, div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hΔ₁le1 : Δ₁ ≤ 1 := by linarith
  have hQgt2 : 2 < paramQ N := by
    have hP1' : (1 : ℝ) ≤ paramP N := paramP_ge_one N
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by nlinarith [hN, hP1']
    have hPgt : 1 < paramP N := paramP_gt_one N (by exact_mod_cast hN2)
    have h2P : 2 * paramP N ≤ paramQ N := by
      rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ (by linarith)]
      linarith [hN]
    linarith
  have hΔ₁half_lt : Δ₁ < 1 / 2 := by
    rw [hΔ₁def, paramDelta_one_eq, div_lt_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hQinv_le : Δ₁ ≤ 1 / (2 * (m : ℝ)) := by
    rw [hΔ₁def, paramDelta_one_eq, div_le_div_iff₀ hQpos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    linarith [hQ2m]
  -- distance lower bound `dist(c) ≥ 1/m`
  have hdc : 1 / (m : ℝ) ≤ distToInteger ((b : ℝ) / (m : ℝ)) :=
    one_div_le_distToInteger_div m b hb hbm
  -- boundary value bounds
  have hbound : ∀ y : ℝ, 1 / (2 * (m : ℝ)) ≤ distToInteger y →
      ‖dirichletKernel N y‖ ≤ (m : ℝ) := by
    intro y hy
    have hypos : 0 < distToInteger y := by linarith
    have hb1 := norm_dirichletKernel_le_inv_two_dist N hypos
    refine hb1.trans ?_
    have hpos : (0 : ℝ) < 2 * distToInteger y := by linarith
    rw [div_le_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_left hy (le_of_lt hmR)
    have hhalf : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp
    rw [hhalf] at hmul
    linarith
  -- the two shifted boundary points
  set c : ℝ := (b : ℝ) / (m : ℝ) with hcdef
  have hd1 : 1 / (2 * (m : ℝ)) ≤ distToInteger (c + Δ₁) := by
    have hle : distToInteger c ≤ distToInteger (c + Δ₁) + distToInteger Δ₁ := by
      have h := distToInteger_add_le (c + Δ₁) (-Δ₁)
      rw [show (c + Δ₁) + (-Δ₁) = c by ring, distToInteger_neg] at h
      exact h
    have hdΔ : distToInteger Δ₁ = Δ₁ := distToInteger_eq_self Δ₁ hΔ₁pos.le hΔ₁half
    rw [hdΔ] at hle
    have heq : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
      field_simp
      ring
    linarith [hdc, hle, hQinv_le, heq]
  have hd2 : 1 / (2 * (m : ℝ)) ≤ distToInteger (c - Δ₁) := by
    have hle : distToInteger c ≤ distToInteger (c - Δ₁) + distToInteger Δ₁ := by
      have h := distToInteger_add_le (c - Δ₁) Δ₁
      rwa [sub_add_cancel] at h
    have hdΔ : distToInteger Δ₁ = Δ₁ := distToInteger_eq_self Δ₁ hΔ₁pos.le hΔ₁half
    rw [hdΔ] at hle
    have heq : 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by
      field_simp
      ring
    linarith [hdc, hle, hQinv_le, heq]
  -- set-integral decomposition of the `q = 1` arc
  have hmaj : majorArc N 1 0 = Set.Icc (0 : ℝ) Δ₁ ∪ Set.Icc (1 - Δ₁) 1 := by
    rw [hΔ₁def]; exact majorArc_one_zero_eq N hΔ₁pos hΔ₁le1
  have hcont : Continuous (fun α : ℝ => dirichletKernelDeriv N (α + c)) :=
    (continuous_dirichletKernelDeriv N).comp (by fun_prop)
  have hdisj : Disjoint (Set.Icc (0 : ℝ) Δ₁) (Set.Icc (1 - Δ₁) 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    rcases hx0 with ⟨_, hx0hi⟩
    rcases hx1 with ⟨hx1lo, _⟩
    have h1 : x < 1 / 2 := lt_of_le_of_lt hx0hi hΔ₁half_lt
    linarith
  have hsplit : (∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + c))
      = (∫ α in Set.Icc (0 : ℝ) Δ₁, dirichletKernelDeriv N (α + c))
        + ∫ α in Set.Icc (1 - Δ₁) 1, dirichletKernelDeriv N (α + c) := by
    rw [hmaj, MeasureTheory.setIntegral_union hdisj isClosed_Icc.measurableSet
      (hcont.integrableOn_Icc) (hcont.integrableOn_Icc)]
  have hI1 : (∫ α in Set.Icc (0 : ℝ) Δ₁, dirichletKernelDeriv N (α + c))
      = dirichletKernel N (Δ₁ + c) - dirichletKernel N c := by
    rw [← interval_integral_eq_setIntegral_Icc' 0 Δ₁ hΔ₁pos.le
      (fun α => dirichletKernelDeriv N (α + c))]
    have h := intervalIntegral_dirichletKernelDeriv_shift N c hΔ₁pos.le
    rw [h]; congr 2 <;> ring
  have hI2 : (∫ α in Set.Icc (1 - Δ₁) 1, dirichletKernelDeriv N (α + c))
      = dirichletKernel N c - dirichletKernel N (1 - Δ₁ + c) := by
    rw [← interval_integral_eq_setIntegral_Icc' (1 - Δ₁) 1 (by linarith)
      (fun α => dirichletKernelDeriv N (α + c))]
    have h := intervalIntegral_dirichletKernelDeriv_shift N c (by linarith : (1 - Δ₁) ≤ 1)
    rw [h]
    have hp1 : dirichletKernel N (1 + c) = dirichletKernel N c := by
      rw [show (1 : ℝ) + c = c + 1 from by ring, dirichletKernel_add_one]
    rw [hp1]
  -- the total is `D(Δ₁+c) − D(1−Δ₁+c)`, and `1−Δ₁+c = c−Δ₁` up to an integer
  have hper : dirichletKernel N (1 - Δ₁ + c) = dirichletKernel N (c - Δ₁) := by
    rw [show (1 : ℝ) - Δ₁ + c = (c - Δ₁) + 1 from by ring, dirichletKernel_add_one]
  rw [hsplit, hI1, hI2, hper]
  have hb1 : ‖dirichletKernel N (Δ₁ + c)‖ ≤ (m : ℝ) := by
    apply hbound
    rw [show Δ₁ + c = c + Δ₁ from by ring]
    exact hd1
  have hb2 : ‖dirichletKernel N (c - Δ₁)‖ ≤ (m : ℝ) := hbound _ hd2
  have hstep : (dirichletKernel N (Δ₁ + c) - dirichletKernel N c)
      + (dirichletKernel N c - dirichletKernel N (c - Δ₁))
      = dirichletKernel N (Δ₁ + c) - dirichletKernel N (c - Δ₁) := by ring
  rw [hstep]
  calc ‖dirichletKernel N (Δ₁ + c) - dirichletKernel N (c - Δ₁)‖
      ≤ ‖dirichletKernel N (Δ₁ + c)‖ + ‖dirichletKernel N (c - Δ₁)‖ := norm_sub_le _ _
    _ ≤ (m : ℝ) + (m : ℝ) := by linarith
    _ = 2 * (m : ℝ) := by ring

lemma integral_Icc_inv_paramQ_dirichletKernelDeriv_eq_neg_oneArc_of_Q2 (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) (hb : 1 ≤ b) (hbm : b < m)
    (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    (∫ α in (1 / paramQ N)..(1 - 1 / paramQ N),
        dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
      = - ∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)) := by
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hQ2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
  have hQpos : (0 : ℝ) < paramQ N := by linarith
  have hΔ₁eq : paramDelta N 1 = 1 / paramQ N := paramDelta_one_eq N
  have hΔ₁pos : 0 < paramDelta N 1 := paramDelta_one_pos N hN
  have hΔ₁half : paramDelta N 1 < 1 / 2 := by
    rw [hΔ₁eq, div_lt_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 2)]
    have hP1' : (1 : ℝ) ≤ paramP N := paramP_ge_one N
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by nlinarith [hN, hP1']
    have hPgt : 1 < paramP N := paramP_gt_one N (by exact_mod_cast hN2)
    have h2P : 2 * paramP N ≤ paramQ N := by
      rw [show paramQ N = (N : ℝ) / paramP N from rfl, le_div_iff₀ (by linarith)]
      linarith [hN]
    linarith
  have hΔ₁le1 : paramDelta N 1 ≤ 1 := by linarith
  set c : ℝ := (b : ℝ) / (m : ℝ) with hcdef
  have hcont : Continuous (fun α : ℝ => dirichletKernelDeriv N (α + c)) :=
    (continuous_dirichletKernelDeriv N).comp (by fun_prop)
  have hper : ∀ x : ℝ, dirichletKernelDeriv N (x + 1 + c) = dirichletKernelDeriv N (x + c) := by
    intro x
    have h := dirichletKernelDeriv_add_one N (x + c)
    simpa only [add_assoc, add_comm, add_left_comm] using h
  -- full-circle integral vanishes
  have hzero : (∫ α in (0 : ℝ)..1, dirichletKernelDeriv N (α + c)) = 0 :=
    integral_dirichletKernelDeriv_one N c
  -- the `q = 1` arc is the two boundary strips
  have hmaj : majorArc N 1 0 = Set.Icc (0 : ℝ) (paramDelta N 1) ∪ Set.Icc (1 - paramDelta N 1) 1 :=
    majorArc_one_zero_eq N hΔ₁pos hΔ₁le1
  have hdisj : Disjoint (Set.Icc (0 : ℝ) (paramDelta N 1)) (Set.Icc (1 - paramDelta N 1) 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    rcases hx0 with ⟨_, hx0hi⟩
    rcases hx1 with ⟨hx1lo, _⟩
    linarith
  have hone : (∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + c))
      = (∫ α in (0 : ℝ)..(paramDelta N 1), dirichletKernelDeriv N (α + c))
        + ∫ α in (1 - paramDelta N 1)..1, dirichletKernelDeriv N (α + c) := by
    rw [hmaj, MeasureTheory.setIntegral_union hdisj isClosed_Icc.measurableSet
      (hcont.integrableOn_Icc) (hcont.integrableOn_Icc)]
    congr 1
    · exact (interval_integral_eq_setIntegral_Icc' 0 (paramDelta N 1) hΔ₁pos.le _).symm
    · exact (interval_integral_eq_setIntegral_Icc' (1 - paramDelta N 1) 1 (by linarith) _).symm
  -- split the full-circle integral
  have hAdj1 : (∫ α in (0 : ℝ)..1, dirichletKernelDeriv N (α + c))
      = (∫ α in (0 : ℝ)..(1 - paramDelta N 1), dirichletKernelDeriv N (α + c))
        + ∫ α in (1 - paramDelta N 1)..1, dirichletKernelDeriv N (α + c) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hAdj2 : (∫ α in (0 : ℝ)..(1 - paramDelta N 1), dirichletKernelDeriv N (α + c))
      = (∫ α in (0 : ℝ)..(paramDelta N 1), dirichletKernelDeriv N (α + c))
        + ∫ α in (paramDelta N 1)..(1 - paramDelta N 1), dirichletKernelDeriv N (α + c) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  -- conclude
  have hmain : (∫ α in (paramDelta N 1)..(1 - paramDelta N 1), dirichletKernelDeriv N (α + c))
      = - ((∫ α in (0 : ℝ)..(paramDelta N 1), dirichletKernelDeriv N (α + c))
        + ∫ α in (1 - paramDelta N 1)..1, dirichletKernelDeriv N (α + c)) := by
    have hsum : (∫ α in (0 : ℝ)..(paramDelta N 1), dirichletKernelDeriv N (α + c))
        + (∫ α in (paramDelta N 1)..(1 - paramDelta N 1), dirichletKernelDeriv N (α + c))
        + (∫ α in (1 - paramDelta N 1)..1, dirichletKernelDeriv N (α + c)) = 0 := by
      rw [← hAdj2, ← hAdj1]
      exact hzero
    linear_combination hsum
  rw [hone, show (1 : ℝ) / paramQ N = paramDelta N 1 from hΔ₁eq.symm]
  exact hmain


lemma sum_majorArc_eq_pole_add_of_Q2' (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hqP : (poleDen m b : ℝ) ≤ paramP N)
    (F : ℕ → ℕ → ℂ) :
    (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), F q a)
      = F (poleDen m b) (poleNum m b)
        + ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else F q a) := by
  have hq0 := two_le_poleDen m b hb hbm
  have hp := poleNum_pos_lt m b hb hbm
  have hcop := poleDen_coprime m b hb hbm
  have hq0mem : poleDen m b ∈
      ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q) := by
    have hq0P : (poleDen m b : ℝ) ≤ paramP N := hqP
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hq0P), by omega⟩, by omega⟩
  have ha0mem : poleNum m b ∈
      (Finset.range (poleDen m b)).filter (fun a => Nat.Coprime a (poleDen m b)) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.2, hcop⟩
  have hinner : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), F q a)
        = (if q = poleDen m b then F (poleDen m b) (poleNum m b) else 0)
          + ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else F q a) := by
    intro q hq
    by_cases hqq : q = poleDen m b
    · rw [hqq]
      have h1 : (∑ a ∈ (Finset.range (poleDen m b)).filter
            (fun a => Nat.Coprime a (poleDen m b)),
            (if (a = poleNum m b) then (0 : ℂ) else F (poleDen m b) a))
          = (∑ a ∈ (Finset.range (poleDen m b)).filter
              (fun a => Nat.Coprime a (poleDen m b)), F (poleDen m b) a)
            - F (poleDen m b) (poleNum m b) := by
        have hsplit : (∑ a ∈ (Finset.range (poleDen m b)).filter
              (fun a => Nat.Coprime a (poleDen m b)),
              (if (a = poleNum m b) then (0 : ℂ) else F (poleDen m b) a))
            = ∑ a ∈ (Finset.range (poleDen m b)).filter
                (fun a => Nat.Coprime a (poleDen m b)),
                (F (poleDen m b) a - (if (a = poleNum m b) then F (poleDen m b) a else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : a = poleNum m b
          · simp [ha]
          · simp [ha]
        rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp [ha0mem]
      simp only [eq_self_iff_true, true_and, if_true]
      rw [h1]
      ring
    · simp only [hqq, if_false, false_and]
      ring
  have houter : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), (if q = poleDen m b then F (poleDen m b) (poleNum m b) else 0))
      = F (poleDen m b) (poleNum m b) := by
    rw [Finset.sum_ite_eq']
    simp [hq0mem]
  calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), F q a)
      = ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
          ((if q = poleDen m b then F (poleDen m b) (poleNum m b) else 0)
            + ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else F q a)) :=
        Finset.sum_congr rfl hinner
    _ = F (poleDen m b) (poleNum m b)
          + ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
              ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else F q a) := by
        rw [Finset.sum_add_distrib, houter]

lemma norm_integral_majorArc_dirichletKernelDeriv_le_pole_of_Q2 (N q a m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q)
    (hm : 1 ≤ m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N)
    (hb : 1 ≤ b) (hbm : b < m) (ha1 : 1 ≤ a) (haq : a < q)
    (hcop : Nat.Coprime a q) :
    ‖∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
      ≤ (if (q = poleDen m b ∧ a = poleNum m b) then (poleDen m b : ℝ) * paramQ N
          else 2 * ((q : ℝ) * (m : ℝ))) := by
  by_cases hp : q = poleDen m b ∧ a = poleNum m b
  · rw [if_pos hp]
    rw [hp.1, hp.2]
    exact norm_integral_poleArc_dirichletKernelDeriv_le N m b hN hb hbm
  · rw [if_neg hp]
    have hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ) := by
      intro n hn
      exact hp ((majorArc_center_int_iff_pole m b hb hbm (q := q) (a := a) (by omega) haq
        hcop).mp ⟨n, hn⟩)
    exact norm_integral_majorArc_dirichletKernelDeriv_le_of_Q2 N q a m b hN hq hm hQ2m ha1 haq hint

lemma sum_norm_intervalIntegral_majorArc_deriv_le_of_Q2 (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hm : 1 ≤ m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖)
      ≤ 16 * (m : ℝ) * (paramP N) ^ 3 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0 : ℝ) < paramP N := by linarith
  have hterm : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
        else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
        ≤ 2 * ((q : ℝ) * (m : ℝ)) := by
    intro q hq a ha
    by_cases hp : q = poleDen m b ∧ a = poleNum m b
    · rw [if_pos hp, norm_zero]
      positivity
    · rw [if_neg hp]
      have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2
      have haq : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
      have ha1 : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with h | h
        · subst h
          have hg : Nat.gcd 0 q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
          rw [Nat.gcd_zero_left] at hg
          omega
        · exact h
      have h := norm_integral_majorArc_dirichletKernelDeriv_le_pole_of_Q2 N q a m b hN hq2 hm hQ2m hb hbm
        ha1 haq hcop
      rwa [if_neg hp] at h
  have hinner : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖)
        ≤ 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) := by
    intro q hq
    calc (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖)
        ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), 2 * ((q : ℝ) * (m : ℝ)) :=
          Finset.sum_le_sum (fun a ha => hterm q hq a ha)
      _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
            * (2 * ((q : ℝ) * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (2 * ((q : ℝ) * (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
              ≤ ((Finset.range q).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            _ = (q : ℝ) := by simp
      _ = 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) := by ring
  have hsub : ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q) ⊆ Finset.range (Nat.floor (paramP N) + 1) :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsum2 : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
      ≤ 8 * (paramP N) ^ 3 := by
    have hcard_le : ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ≤ 2 * paramP N := by
      have h1 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (by positivity)
      push_cast
      linarith
    calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
        ≤ ∑ q ∈ Finset.range (Nat.floor (paramP N) + 1), (q : ℝ) * (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ^ 3 := sum_range_mul_self_le_cube _
      _ ≤ (2 * paramP N) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity) hcard_le
      _ = 8 * (paramP N) ^ 3 := by ring
  calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
            else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖)
      ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = 2 * (m : ℝ) * (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (m : ℝ) * (8 * (paramP N) ^ 3) := by
        apply mul_le_mul_of_nonneg_left hsum2
        positivity
    _ = 16 * (m : ℝ) * (paramP N) ^ 3 := by ring


lemma integral_minorArcs_dirichletKernelDeriv_eq_of_Q2 (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) (hb : 1 ≤ b) (hbm : b < m)
    (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    (∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
      = - ((∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))
        + (if (poleDen m b : ℝ) ≤ paramP N then
            (∫ α in majorArc N (poleDen m b) (poleNum m b),
              dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))) else 0)
        + ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))) := by
  set c : ℝ := (b : ℝ) / (m : ℝ) with hcdef
  have hcont : Continuous (fun α : ℝ => dirichletKernelDeriv N (α + c)) :=
    (continuous_dirichletKernelDeriv N).comp (by fun_prop)
  have hper : ∀ x : ℝ, dirichletKernelDeriv N (x + 1 + c) = dirichletKernelDeriv N (x + c) := by
    intro x
    have h := dirichletKernelDeriv_add_one N (x + c)
    simpa only [add_assoc, add_comm, add_left_comm] using h
  have hIcc : (∫ α in Set.Icc (0 : ℝ) 1, dirichletKernelDeriv N (α + c)) = 0 := by
    rw [← interval_integral_eq_setIntegral_Icc' 0 1 (by norm_num)
      (fun α => dirichletKernelDeriv N (α + c))]
    exact integral_dirichletKernelDeriv_one N c
  have hdec := integral_minorArcs_eq_Icc_inv_paramQ_sub_sum N hN hP2 hP4 hcont hper
  have hwin := integral_Icc_inv_paramQ_dirichletKernelDeriv_eq_neg_oneArc_of_Q2 N m b hN hP2 hP4 hb hbm hQ2m
  by_cases hqP : (poleDen m b : ℝ) ≤ paramP N
  · rw [if_pos hqP]
    have hsplit := sum_majorArc_eq_pole_add_of_Q2' N m b hN hb hbm hqP
      (fun q a => ∫ α in majorArc N q a, dirichletKernelDeriv N (α + c))
    rw [hdec, hwin, hsplit]
    ring
  · rw [if_neg hqP]
    have hzero : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          (q = poleDen m b ∧ a = poleNum m b) → False := by
      intro q hq a ha hpq
      rw [Finset.mem_filter] at hq
      obtain ⟨hq1, _⟩ := hq
      rw [Finset.mem_filter] at hq1
      obtain ⟨hqr, _⟩ := hq1
      have hqle : (q : ℝ) ≤ paramP N := by
        have h1 : q ≤ Nat.floor (paramP N) := Nat.le_of_lt_succ (Finset.mem_range.mp hqr)
        have h1' : (q : ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast h1
        have h2 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (by positivity)
        exact le_trans h1' h2
      rw [hpq.1] at hqle
      exact hqP hqle
    have hsum : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
              else ∫ α in majorArc N q a, dirichletKernelDeriv N (α + c)))
        = ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ α in majorArc N q a, dirichletKernelDeriv N (α + c) := by
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro a ha
      rw [if_neg (hzero q hq a ha)]
    rw [hdec, hwin, hsum]
    ring

lemma norm_integral_minorArcs_dirichletKernelDeriv_le_of_Q2 (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) (hb : 1 ≤ b) (hbm : b < m)
    (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    ‖∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 19 * (m : ℝ) * paramQ N := by
  have hm0 : 0 < m := by omega
  have hm : 1 ≤ m := by omega
  have hQpos : (0 : ℝ) < paramQ N := by
    have := paramQ_ge_two N hN
    linarith
  have hdecomp := integral_minorArcs_dirichletKernelDeriv_eq_of_Q2 N m b hN hP2 hP4 hb hbm hQ2m
  rw [hdecomp]
  set I1 : ℂ := ∫ α in majorArc N 1 0, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)) with hI1def
  set I2 : ℂ := (if (poleDen m b : ℝ) ≤ paramP N then
      ∫ α in majorArc N (poleDen m b) (poleNum m b),
        dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)) else 0) with hI2def
  set S : ℂ := ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
          else ∫ α in majorArc N q a,
            dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))) with hSdef
  have hI1b : ‖I1‖ ≤ 2 * (m : ℝ) := by
    rw [hI1def]
    exact norm_integral_oneArc_dirichletKernelDeriv_le_of_Q2 N m b hN hb hbm hQ2m
  have hI2b : ‖I2‖ ≤ (m : ℝ) * paramQ N := by
    rw [hI2def]
    by_cases hqP : (poleDen m b : ℝ) ≤ paramP N
    · rw [if_pos hqP]
      have h1 : ‖∫ α in majorArc N (poleDen m b) (poleNum m b),
            dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
          ≤ (poleDen m b : ℝ) * paramQ N :=
        norm_integral_poleArc_dirichletKernelDeriv_le N m b hN hb hbm
      have h2 : (poleDen m b : ℝ) * paramQ N ≤ (m : ℝ) * paramQ N := by
        apply mul_le_mul_of_nonneg_right _ hQpos.le
        exact_mod_cast poleDen_le m b
      linarith
    · rw [if_neg hqP, norm_zero]
      positivity
  have hSb : ‖S‖ ≤ 16 * (m : ℝ) * (paramP N) ^ 3 := by
    rw [hSdef]
    calc ‖∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
              else ∫ α in majorArc N q a,
                dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))‖
        ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ‖(if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ)))‖ :=
          Finset.sum_le_sum (fun q _ => norm_sum_le _ _)
      _ ≤ 16 * (m : ℝ) * (paramP N) ^ 3 :=
          sum_norm_intervalIntegral_majorArc_deriv_le_of_Q2 N m b hN hb hbm hm hQ2m
  have htri : ‖-(I1 + I2 + S)‖ ≤ ‖I1‖ + ‖I2‖ + ‖S‖ := by
    have h1 : ‖-(I1 + I2 + S)‖ = ‖I1 + I2 + S‖ := norm_neg _
    rw [h1]
    have h2 := norm_add_le (I1 + I2) S
    have h3 := norm_add_le I1 I2
    linarith
  have hcube : (paramP N) ^ 3 ≤ paramQ N := paramP_cube_le_paramQ N hP4
  have hQ1 : (1 : ℝ) ≤ paramQ N := by
    have h2 := paramQ_ge_two N hN
    linarith
  have h16 : 16 * (m : ℝ) * (paramP N) ^ 3 ≤ 16 * (m : ℝ) * paramQ N := by
    have := mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ 16 * (m : ℝ))
    linarith
  have h2m : 2 * (m : ℝ) ≤ 2 * (m : ℝ) * paramQ N := by
    have := mul_le_mul_of_nonneg_left hQ1 (by linarith : (0 : ℝ) ≤ 2 * (m : ℝ))
    linarith
  have hstep : ‖I1‖ + ‖I2‖ + ‖S‖ ≤ 19 * (m : ℝ) * paramQ N := by
    linarith
  calc ‖-(I1 + I2 + S)‖ ≤ ‖I1‖ + ‖I2‖ + ‖S‖ := htri
    _ ≤ 19 * (m : ℝ) * paramQ N := hstep


/-- In the absent-pole case `poleDen m b > P`, no major-arc centre `a/q` with `q ≤ P`
can satisfy `a/q + b/m ∈ ℤ`: the only such centre is the pole arc, which is absent. -/
lemma majorArc_center_add_shift_ne_int_of_poleDen_gt (N m b q a : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m)
    (hqP : paramP N < (poleDen m b : ℝ))
    (hq : 2 ≤ q) (hqqP : (q : ℝ) ≤ paramP N)
    (haq : a < q) (hcop : Nat.Coprime a q) :
    ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) ≠ (n : ℝ) := by
  intro n hn
  have hint : ∃ n : ℤ, (a : ℝ) / (q : ℝ) + (b : ℝ) / (m : ℝ) = (n : ℝ) :=
    ⟨n, hn⟩
  have hp := (majorArc_center_int_iff_pole m b hb hbm (q := q) (a := a) (by omega) haq hcop).mp hint
  rw [hp.1] at hqqP
  linarith


/-- The shifted Dirichlet-kernel integral over the pole interval equals the centred integral
`∫_{(-Δ,Δ)} D_N`: shift by `b/m` lands on `1 ± Δ`, and `D_N` is `1`-periodic. -/
lemma integral_pole_interval_dirichletKernel_shift_eq (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hb : 1 ≤ b) (hbm : b < m) :
    (∫ α in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
              (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)),
        dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
      = ∫ y in (-(paramDelta N (poleDen m b)))..(paramDelta N (poleDen m b)), dirichletKernel N y := by
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N]
    exact_mod_cast h2
  have hm0 : 0 < m := by omega
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hΔpos : 0 < paramDelta N (poleDen m b) := paramDelta_pos N (poleDen m b) hNpos hq0
  have hpadd : poleNum m b / (poleDen m b : ℝ) + (b : ℝ) / (m : ℝ) = 1 :=
    poleNum_div_poleDen_add m b hb hbm
  set p : ℝ := poleNum m b / (poleDen m b : ℝ) with hpdef
  set Δ : ℝ := paramDelta N (poleDen m b) with hΔdef
  have hab : p - Δ ≤ p + Δ := by linarith
  -- Step 1: substitute `y = α + b/m`
  have h1 : (∫ α in (p - Δ)..(p + Δ), dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
      = ∫ y in (p + (b : ℝ) / (m : ℝ) - Δ)..(p + (b : ℝ) / (m : ℝ) + Δ),
          dirichletKernel N y := by
    have hcomp : (∫ α in (p - Δ)..(p + Δ), dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
        = ∫ y in ((p - Δ) + (b : ℝ) / (m : ℝ))..((p + Δ) + (b : ℝ) / (m : ℝ)),
            dirichletKernel N y :=
      intervalIntegral.integral_comp_add_right (a := p - Δ) (b := p + Δ)
        (fun y : ℝ => dirichletKernel N y) ((b : ℝ) / (m : ℝ))
    rw [hcomp]
    congr 1 <;> ring
  -- Step 2: the shifted interval is `1 ± Δ`
  have h2 : (p + (b : ℝ) / (m : ℝ) - Δ) = 1 - Δ := by linarith
  have h3 : (p + (b : ℝ) / (m : ℝ) + Δ) = 1 + Δ := by linarith
  rw [h1, h2, h3]
  -- Step 3: translate by `1` and use periodicity
  have htrans : (∫ z in (-Δ)..Δ, dirichletKernel N (z + 1))
      = ∫ y in (-Δ + 1)..(Δ + 1), dirichletKernel N y :=
    intervalIntegral.integral_comp_add_right (a := -Δ) (b := Δ)
      (fun y : ℝ => dirichletKernel N y) 1
  have hends : (∫ y in (1 - Δ)..(1 + Δ), dirichletKernel N y)
      = ∫ y in (-Δ + 1)..(Δ + 1), dirichletKernel N y := by
    congr 1 <;> ring
  rw [hends, ← htrans]
  apply intervalIntegral.integral_congr
  intro z _
  exact dirichletKernel_add_one N z


/-- `‖D_N(y)‖ ≤ 2N+1` everywhere. -/
lemma norm_dirichletKernel_le_succ (N : ℕ) (y : ℝ) :
    ‖dirichletKernel N y‖ ≤ ((2 * N + 1 : ℕ) : ℝ) := by
  unfold dirichletKernel
  calc ‖∑ k ∈ Finset.range (2 * N + 1),
        e ((((k : ℤ) - (N : ℤ) : ℝ)) * y)‖
      ≤ ∑ k ∈ Finset.range (2 * N + 1),
          ‖e ((((k : ℤ) - (N : ℤ) : ℝ)) * y)‖ := norm_sum_le _ _
    _ = ((2 * N + 1 : ℕ) : ℝ) := by
        have hone : ∀ k : ℕ, ‖e ((((k : ℤ) - (N : ℤ) : ℝ)) * y)‖ = 1 := by
          intro k
          rw [e]
          have h : (2 * (Real.pi : ℂ) * Complex.I
                * ((((((k : ℤ) - (N : ℤ) : ℝ)) * y : ℝ)) : ℂ))
              = ((2 * Real.pi * ((((k : ℤ) - (N : ℤ) : ℝ)) * y) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [h, Complex.norm_exp_ofReal_mul_I]
        calc ∑ k ∈ Finset.range (2 * N + 1),
              ‖e ((((k : ℤ) - (N : ℤ) : ℝ)) * y)‖
            = ∑ k ∈ Finset.range (2 * N + 1), (1 : ℝ) :=
              Finset.sum_congr rfl (fun k _ => hone k)
          _ = ((2 * N + 1 : ℕ) : ℝ) := by simp


/-- Away from the integers, `‖D_N(y)‖ ≤ 1/(2|y|)` on `|y| ≤ 1/2`. -/
lemma norm_dirichletKernel_le_inv_two_abs (N : ℕ) {y : ℝ}
    (hy : y ≠ 0) (hyh : |y| ≤ 1 / 2) :
    ‖dirichletKernel N y‖ ≤ 1 / (2 * |y|) := by
  have habs : 0 < |y| := abs_pos.mpr hy
  have hdist : distToInteger y = |y| := by
    by_cases hy0 : 0 ≤ y
    · rw [abs_of_nonneg hy0]
      exact distToInteger_eq_self y hy0 (by rwa [abs_of_nonneg hy0] at hyh)
    · have hyneg : y < 0 := lt_of_not_ge hy0
      have h1 : |y| = -y := abs_of_neg hyneg
      rw [h1, ← distToInteger_neg y]
      exact distToInteger_eq_self (-y) (by linarith) (by rwa [h1] at hyh)
  have hposd : 0 < distToInteger y := by rw [hdist]; exact habs
  have h := norm_dirichletKernel_le_inv_two_dist N hposd
  simpa [hdist] using h


/-- Near-pole bound: `‖∫_{-Δ}^{Δ} D_N‖ ≤ 2 + log(2N+2)` for `0 < Δ ≤ 1/2`. -/
lemma norm_intervalIntegral_dirichletKernel_centered_le (N : ℕ) (Δ : ℝ)
    (hΔ0 : 0 < Δ) (hΔhalf : Δ ≤ 1 / 2) :
    ‖∫ y in (-Δ)..Δ, dirichletKernel N y‖ ≤ 2 + Real.log (2 * (N : ℝ) + 2) := by
  set M : ℝ := ((2 * N + 1 : ℕ) : ℝ) with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  set m0 : ℝ := 1 / M with hm0def
  have hm0pos : 0 < m0 := by rw [hm0def]; positivity
  have hMm0 : M * m0 = 1 := by rw [hm0def]; field_simp
  have hcont : Continuous (fun y : ℝ => dirichletKernel N y) := dirichletKernel_continuous N
  have hboundM : ∀ y : ℝ, ‖dirichletKernel N y‖ ≤ M := by
    intro y; rw [hMdef]; exact norm_dirichletKernel_le_succ N y
  have hboundpos : ∀ y : ℝ, 0 < y → y ≤ 1 / 2 → ‖dirichletKernel N y‖ ≤ 1 / (2 * y) := by
    intro y hy0 hyh
    have h := norm_dirichletKernel_le_inv_two_abs N (ne_of_gt hy0) (by rw [abs_of_pos hy0]; exact hyh)
    simpa [abs_of_pos hy0] using h
  have hboundneg : ∀ y : ℝ, y < 0 → -1 / 2 ≤ y → ‖dirichletKernel N y‖ ≤ 1 / (2 * (-y)) := by
    intro y hy0 hyh
    have h := norm_dirichletKernel_le_inv_two_abs N (ne_of_lt hy0) (by rw [abs_of_neg hy0]; linarith)
    simpa [abs_of_neg hy0] using h
  have hlog_nonneg : (0 : ℝ) ≤ Real.log (2 * (N : ℝ) + 2) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ (N : ℝ) := by positivity
    linarith
  by_cases hcase : Δ ≤ m0
  · -- small interval: constant bound `M`
    have habs : |Δ - (-Δ)| = 2 * Δ := by
      rw [show Δ - (-Δ) = 2 * Δ by ring, abs_of_nonneg (by linarith)]
    have h1 : ‖∫ y in (-Δ)..Δ, dirichletKernel N y‖ ≤ M * |Δ - (-Δ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hboundM x)
    rw [habs] at h1
    have h2 : M * (2 * Δ) ≤ 2 := by
      have h3 : M * Δ ≤ M * m0 := mul_le_mul_of_nonneg_left hcase (le_of_lt hMpos)
      rw [hMm0] at h3
      linarith
    linarith
  · push_neg at hcase
    have hm0le : m0 ≤ Δ := le_of_lt hcase
    -- integral of `1/(2y)`
    have hInt2 : IntervalIntegrable (fun y : ℝ => 1 / (2 * y)) MeasureTheory.volume m0 Δ := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div continuousOn_const
        (ContinuousOn.mul continuousOn_const continuousOn_id)
      intro y hy
      have hyR : y ∈ Set.Icc m0 Δ := by simpa [Set.uIcc_of_le hm0le] using hy
      have hy0 : 0 < y := lt_of_lt_of_le hm0pos hyR.1
      exact ne_of_gt (by positivity : (0 : ℝ) < 2 * y)
    have hInt : (∫ y in m0..Δ, 1 / (2 * y)) = (1 / 2) * Real.log (Δ / m0) := by
      have hfun : (fun y : ℝ => 1 / (2 * y)) = (fun y : ℝ => (1 / 2) * y⁻¹) := by
        funext y; ring
      rw [hfun, intervalIntegral.integral_const_mul]
      have h0mem : (0 : ℝ) ∉ Set.uIcc m0 Δ := by
        rw [Set.uIcc_of_le hm0le]
        intro h0
        linarith [h0.1, hm0pos]
      rw [integral_inv h0mem]
    -- middle piece
    have hmid : ‖∫ y in (-m0)..m0, dirichletKernel N y‖ ≤ 2 := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -m0) (b := m0) (C := M)
        (fun x _ => hboundM x)
      have habs : |m0 - (-m0)| = 2 * m0 := by
        rw [show m0 - (-m0) = 2 * m0 by ring, abs_of_nonneg (by linarith)]
      rw [habs] at h
      have h3 : M * (2 * m0) = 2 := by rw [show M * (2 * m0) = 2 * (M * m0) by ring, hMm0]; ring
      linarith [h, h3.le]
    -- right piece
    have hright : ‖∫ y in m0..Δ, dirichletKernel N y‖ ≤ (1 / 2) * Real.log (Δ / m0) := by
      have hni := intervalIntegral.norm_integral_le_integral_norm (f := fun y : ℝ => dirichletKernel N y) (a := m0) (b := Δ) (μ := MeasureTheory.volume) hm0le
      have hmono : (∫ y in m0..Δ, ‖dirichletKernel N y‖) ≤ ∫ y in m0..Δ, 1 / (2 * y) := by
        apply intervalIntegral.integral_mono_on hm0le
        · exact (hcont.norm).intervalIntegrable _ _
        · exact hInt2
        · intro x hx
          exact hboundpos x (lt_of_lt_of_le hm0pos hx.1) (le_trans hx.2 hΔhalf)
      calc ‖∫ y in m0..Δ, dirichletKernel N y‖
          ≤ ∫ y in m0..Δ, ‖dirichletKernel N y‖ := hni
        _ ≤ ∫ y in m0..Δ, 1 / (2 * y) := hmono
        _ = (1 / 2) * Real.log (Δ / m0) := hInt
    -- left piece by substitution
    have hleft : ‖∫ y in (-Δ)..(-m0), dirichletKernel N y‖ ≤ (1 / 2) * Real.log (Δ / m0) := by
      have hcomp : (∫ y in m0..Δ, ‖dirichletKernel N (-y)‖)
          = ∫ x in (-Δ)..(-m0), ‖dirichletKernel N x‖ := by
        rw [intervalIntegral.integral_comp_neg (f := fun y : ℝ => ‖dirichletKernel N y‖) (a := m0) (b := Δ)]
      have hmono : (∫ y in m0..Δ, ‖dirichletKernel N (-y)‖) ≤ ∫ y in m0..Δ, 1 / (2 * y) := by
        apply intervalIntegral.integral_mono_on hm0le
        · exact (hcont.comp continuous_neg).norm.intervalIntegrable _ _
        · exact hInt2
        · intro x hx
          have hx0 : 0 < x := lt_of_lt_of_le hm0pos hx.1
          have hb := hboundneg (-x) (by linarith) (by linarith [hx.2, hΔhalf])
          simpa using hb
      calc ‖∫ y in (-Δ)..(-m0), dirichletKernel N y‖
          ≤ ∫ y in (-Δ)..(-m0), ‖dirichletKernel N y‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ = ∫ y in m0..Δ, ‖dirichletKernel N (-y)‖ := by rw [hcomp]
        _ ≤ ∫ y in m0..Δ, 1 / (2 * y) := hmono
        _ = (1 / 2) * Real.log (Δ / m0) := hInt
    -- combine
    have hadj1 : (∫ y in (-Δ)..Δ, dirichletKernel N y)
        = (∫ y in (-Δ)..(-m0), dirichletKernel N y) + (∫ y in (-m0)..Δ, dirichletKernel N y) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (a := -Δ) (b := -m0) (c := Δ)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hadj2 : (∫ y in (-m0)..Δ, dirichletKernel N y)
        = (∫ y in (-m0)..m0, dirichletKernel N y) + (∫ y in m0..Δ, dirichletKernel N y) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (a := -m0) (b := m0) (c := Δ)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hratio : Δ / m0 ≤ 2 * (N : ℝ) + 2 := by
      have h1 : Δ / m0 = Δ * M := by rw [hm0def]; field_simp
      rw [h1]
      have : Δ * M ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hΔhalf (le_of_lt hMpos)
      have hMle : M ≤ 2 * (N : ℝ) + 2 := by rw [hMdef]; push_cast; linarith
      nlinarith
    have hratio_pos : 0 < Δ / m0 := by positivity
    have hlogle : Real.log (Δ / m0) ≤ Real.log (2 * (N : ℝ) + 2) :=
      Real.log_le_log hratio_pos hratio
    rw [hadj1, hadj2]
    calc ‖(∫ y in (-Δ)..(-m0), dirichletKernel N y)
          + ((∫ y in (-m0)..m0, dirichletKernel N y) + (∫ y in m0..Δ, dirichletKernel N y))‖
        ≤ ‖∫ y in (-Δ)..(-m0), dirichletKernel N y‖
          + ‖(∫ y in (-m0)..m0, dirichletKernel N y) + (∫ y in m0..Δ, dirichletKernel N y)‖ :=
          norm_add_le _ _
      _ ≤ ‖∫ y in (-Δ)..(-m0), dirichletKernel N y‖
          + (‖∫ y in (-m0)..m0, dirichletKernel N y‖ + ‖∫ y in m0..Δ, dirichletKernel N y‖) := by
          have h := norm_add_le (∫ y in (-m0)..m0, dirichletKernel N y) (∫ y in m0..Δ, dirichletKernel N y)
          linarith
      _ ≤ (1 / 2) * Real.log (Δ / m0) + (2 + (1 / 2) * Real.log (Δ / m0)) := by linarith
      _ ≤ 2 + Real.log (2 * (N : ℝ) + 2) := by linarith



/-- Absent-pole split: if `poleDen m b > P`, then no arc in the family is the pole arc, so the
arc double sum already equals its "pole-killed" form. -/
lemma sum_majorArc_eq_of_absent (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (habs : paramP N < (poleDen m b : ℝ))
    (F : ℕ → ℕ → ℂ) :
    (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), F q a)
      = ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ) else F q a) := by
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro a ha
  rw [if_neg]
  intro hpq
  rw [Finset.mem_filter] at hq
  obtain ⟨hq1, _⟩ := hq
  rw [Finset.mem_filter] at hq1
  obtain ⟨hqr, _⟩ := hq1
  have hqle : (q : ℝ) ≤ paramP N := by
    have h1 : q ≤ Nat.floor (paramP N) := Nat.le_of_lt_succ (Finset.mem_range.mp hqr)
    have h1' : (q : ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast h1
    have h2 : (Nat.floor (paramP N) : ℝ) ≤ paramP N :=
      Nat.floor_le (le_of_lt (paramP_pos N))
    exact le_trans h1' h2
  rw [hpq.1] at hqle
  linarith

/-- Absent-pole case of the minor-arc shifted-kernel bound: when `poleDen m b > P` (which forces
`m > P`), the shifted kernel has its interior singularity at a point of the minor arcs; the
window is split at that point and the near-pole piece contributes `O(log N)`, absorbed into the
polylogarithmic loss allowed by Lemma 17.9a. -/
lemma norm_integral_minorArcs_dirichletKernel_shift_le_of_Q2_absent (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N)
    (habs : paramP N < (poleDen m b : ℝ)) :
    ‖∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 50 * Real.log (2 * (N : ℝ) + 2) * (m : ℝ) * paramQ N
          / ((2 * N + 1 : ℕ) : ℝ) := by
  have hm0 : 0 < m := by omega
  have hm : 1 ≤ m := by omega
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [hN, paramP_ge_one N]
    exact_mod_cast h2
  have hPpos : (0 : ℝ) < paramP N := paramP_pos N
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hq02 : 2 ≤ poleDen m b := two_le_poleDen m b hb hbm
  have hq0m : (poleDen m b : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast poleDen_le m b
  have hdp : 0 < paramDelta N (poleDen m b) := paramDelta_pos N (poleDen m b) hNpos hq0
  have hdh : paramDelta N (poleDen m b) ≤ 1 / 2 :=
    paramDelta_le_half N (poleDen m b) hN hq02
  have hcont : Continuous (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (m : ℝ))) :=
    (dirichletKernel_continuous N).comp (by fun_prop)
  have hper : ∀ x : ℝ,
      dirichletKernel N (x + 1 + (b : ℝ) / (m : ℝ))
        = dirichletKernel N (x + (b : ℝ) / (m : ℝ)) := by
    intro x
    have h := dirichletKernel_add_one N (x + (b : ℝ) / (m : ℝ))
    simpa only [add_assoc, add_comm, add_left_comm] using h
  set M : ℝ := ((2 * N + 1 : ℕ) : ℝ) with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  have hQnn : (0 : ℝ) ≤ paramQ N := by
    have h2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
    linarith
  have hcube : (paramP N) ^ 3 ≤ paramQ N := paramP_cube_le_paramQ N hP4
  have hL1 : (1 : ℝ) ≤ Real.log (2 * (N : ℝ) + 2) := by
    have hexp : Real.exp 1 < 2 * (N : ℝ) + 2 := by
      have h4 : Real.exp 1 < 4 := by
        have h3 := Real.exp_one_lt_three
        linarith
      have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      linarith
    have h := Real.log_le_log (Real.exp_pos 1) hexp.le
    simpa using h
  have hmq : (1 : ℝ) / 3 < (m : ℝ) * paramQ N / M := by
    have hQeq : paramQ N = (N : ℝ) / paramP N := by
      unfold paramQ arcScale
      rfl
    have hmP : (paramP N) < (m : ℝ) := lt_of_lt_of_le habs hq0m
    have hfrac : (1 : ℝ) / 3 * (2 * (N : ℝ) + 1) ≤ (N : ℝ) := by
      have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      nlinarith
    rw [hQeq, hMdef]
    push_cast
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1)]
    rw [← mul_div_assoc]
    rw [lt_div_iff₀ (paramP_pos N)]
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    calc (1 : ℝ) / 3 * (2 * (N : ℝ) + 1) * paramP N
        = paramP N * ((1 : ℝ) / 3 * (2 * (N : ℝ) + 1)) := by ring
      _ ≤ paramP N * (N : ℝ) := mul_le_mul_of_nonneg_left hfrac hPpos.le
      _ < (m : ℝ) * (N : ℝ) := mul_lt_mul_of_pos_right hmP hNposR
  have h23 := integral_minorArcs_eq_Icc_inv_paramQ_sub_sum N hN hP2 hP4 hcont hper
  have hwin := integral_Icc_inv_paramQ_split_at_pole_of_Q2 N m b hN hb hbm hQ2m
  have hsum := sum_majorArc_eq_of_absent N m b hN hb hbm habs
    (fun q a => ∫ α in majorArc N q a,
      dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
  have hmain : (∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
      = ((∫ x in (1 / paramQ N)..
            (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
          dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        + (∫ x in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
            (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)),
          dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        + (∫ x in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
            (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ))))
        - (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))) := by
    rw [h23, hwin, hsum]
  rw [hmain]
  set I1 : ℂ := ∫ x in (1 / paramQ N)..
        (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
      dirichletKernel N (x + (b : ℝ) / (m : ℝ)) with hI1def
  set Imid : ℂ := ∫ x in
        (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
        (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)),
      dirichletKernel N (x + (b : ℝ) / (m : ℝ)) with hImiddef
  set I2 : ℂ := ∫ x in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
        (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ)) with hI2def
  set S : ℂ := ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
          else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))) with hSdef
  have hI1b : ‖I1‖ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / M := by
    rw [hI1def]
    simpa [hMdef] using
      norm_intervalIntegral_dirichletKernel_pole_left_le_of_Q2 N m b hN hP2 hb hbm hQ2m
  have hI2b : ‖I2‖ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / M := by
    rw [hI2def]
    simpa [hMdef] using
      norm_intervalIntegral_dirichletKernel_pole_right_le_of_Q2 N m b hN hP2 hb hbm hQ2m
  have hmidb : ‖Imid‖ ≤ 2 + Real.log (2 * (N : ℝ) + 2) := by
    rw [hImiddef]
    rw [integral_pole_interval_dirichletKernel_shift_eq N m b hN hb hbm]
    exact norm_intervalIntegral_dirichletKernel_centered_le N
      (paramDelta N (poleDen m b)) hdp hdh
  have hSb : ‖S‖ ≤ 32 * (m : ℝ) * (paramP N) ^ 3 / M := by
    rw [hSdef]
    calc ‖∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
              else ∫ α in majorArc N q a,
                dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖
        ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ‖(if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖ :=
          Finset.sum_le_sum (fun q _ => norm_sum_le _ _)
      _ ≤ 32 * (m : ℝ) * (paramP N) ^ 3 / M := by
          simpa [hMdef] using
            sum_norm_intervalIntegral_majorArc_shift_le_of_Q2 N m b hN hb hbm hm hQ2m
  have htri : ‖(I1 + Imid + I2) - S‖ ≤ ‖I1‖ + ‖Imid‖ + ‖I2‖ + ‖S‖ := by
    have h1 := norm_sub_le (I1 + Imid + I2) S
    have h2 := norm_add_le (I1 + Imid) I2
    have h3 := norm_add_le I1 Imid
    linarith
  have hZ13 : (1 : ℝ) / 3 < (m : ℝ) * paramQ N / M := hmq
  have hZnn : (0 : ℝ) ≤ (m : ℝ) * paramQ N / M := by linarith
  have hA : 2 * ((poleDen m b : ℝ) * paramQ N) / M
      ≤ 2 * ((m : ℝ) * paramQ N / M) := by
    have hle : (poleDen m b : ℝ) * paramQ N ≤ (m : ℝ) * paramQ N :=
      mul_le_mul_of_nonneg_right hq0m hQnn
    have h2 := div_le_div_of_nonneg_right hle hMpos.le
    rw [mul_div_assoc]
    linarith
  have hB : 32 * (m : ℝ) * (paramP N) ^ 3 / M
      ≤ 32 * ((m : ℝ) * paramQ N / M) := by
    have hle : (m : ℝ) * (paramP N) ^ 3 ≤ (m : ℝ) * paramQ N :=
      mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ (m : ℝ))
    have h3 : 32 * ((m : ℝ) * (paramP N) ^ 3) / M
        ≤ 32 * ((m : ℝ) * paramQ N) / M :=
      div_le_div_of_nonneg_right (by linarith) hMpos.le
    calc 32 * (m : ℝ) * (paramP N) ^ 3 / M
        = 32 * ((m : ℝ) * (paramP N) ^ 3) / M := by ring_nf
      _ ≤ 32 * ((m : ℝ) * paramQ N) / M := h3
      _ = 32 * ((m : ℝ) * paramQ N / M) := by rw [mul_div_assoc]
  have htotal : 2 * ((poleDen m b : ℝ) * paramQ N) / M
        + (2 + Real.log (2 * (N : ℝ) + 2))
        + 2 * ((poleDen m b : ℝ) * paramQ N) / M
        + 32 * (m : ℝ) * (paramP N) ^ 3 / M
      ≤ 50 * Real.log (2 * (N : ℝ) + 2) * (m : ℝ) * paramQ N / M := by
    set L : ℝ := Real.log (2 * (N : ℝ) + 2) with hLdef
    set Z : ℝ := (m : ℝ) * paramQ N / M with hZdef
    have hZ13' : (1 : ℝ) / 3 < Z := by rw [hZdef]; exact hZ13
    have hZnn' : (0 : ℝ) ≤ Z := by linarith
    have hL1' : (1 : ℝ) ≤ L := by rw [hLdef]; exact hL1
    have hLnn : (0 : ℝ) ≤ L := by linarith
    have hLZ : (0 : ℝ) ≤ L * Z := mul_nonneg hLnn hZnn'
    have hC : 2 + L ≤ 9 * L * Z := by
      have h3Z : (0 : ℝ) < 3 * Z - 1 := by linarith
      have hprod : (0 : ℝ) ≤ L * (3 * Z - 1) := mul_nonneg hLnn h3Z.le
      nlinarith [hprod]
    have hD : 36 * Z ≤ 36 * L * Z := by
      have hLm1 : (0 : ℝ) ≤ L - 1 := by linarith
      have hprod : (0 : ℝ) ≤ Z * (L - 1) := mul_nonneg hZnn' hLm1
      nlinarith [hprod]
    have hA' : 2 * ((poleDen m b : ℝ) * paramQ N) / M ≤ 2 * Z := by
      rw [hZdef]; exact hA
    have hB' : 32 * (m : ℝ) * (paramP N) ^ 3 / M ≤ 32 * Z := by
      rw [hZdef]; exact hB
    calc 2 * ((poleDen m b : ℝ) * paramQ N) / M
          + (2 + L)
          + 2 * ((poleDen m b : ℝ) * paramQ N) / M
          + 32 * (m : ℝ) * (paramP N) ^ 3 / M
        ≤ 2 * Z + (9 * L * Z) + 2 * Z + 32 * Z := by linarith [hA', hC, hB']
      _ = 36 * Z + 9 * L * Z := by ring
      _ ≤ 36 * L * Z + 9 * L * Z := by linarith [hD]
      _ = 45 * L * Z := by ring
      _ ≤ 50 * L * Z := by nlinarith [hLZ]
      _ = 50 * Real.log (2 * (N : ℝ) + 2) * (m : ℝ) * paramQ N / M := by
          rw [hLdef, hZdef]
          ring
  calc ‖(I1 + Imid + I2) - S‖ ≤ ‖I1‖ + ‖Imid‖ + ‖I2‖ + ‖S‖ := htri
    _ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / M
          + (2 + Real.log (2 * (N : ℝ) + 2))
          + 2 * ((poleDen m b : ℝ) * paramQ N) / M
          + 32 * (m : ℝ) * (paramP N) ^ 3 / M := by linarith [hI1b, hmidb, hI2b, hSb]
    _ ≤ 50 * Real.log (2 * (N : ℝ) + 2) * (m : ℝ) * paramQ N / M := htotal


/-- `1 ≤ log(2N+2)` for `N ≥ 1`. -/
lemma one_le_log_two_mul_add_two (N : ℕ) (hN : 1 ≤ N) :
    (1 : ℝ) ≤ Real.log (2 * (N : ℝ) + 2) := by
  have h4 : Real.exp 1 < 4 := by
    have h3 := Real.exp_one_lt_three
    linarith
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hexp : Real.exp 1 < 2 * (N : ℝ) + 2 := by linarith
  have h := Real.log_le_log (Real.exp_pos 1) hexp.le
  simpa using h

/-- Absent-pole case of the minor-arc shifted-kernel bound, **without logarithmic loss**: when
`poleDen m b > P` (which forces `m > P`) the pole is at distance `> 1/N` from the outer window
endpoints, so the near-pole piece is `<= 6` by the trivial bound; the total is `<= 54 mQ/(2N+1)`
with no log factor.  (This replaces the earlier `50*log(2N+2)*mQ/(2N+1)` version for the purpose
of the sharp main-term estimate, where a factor `log N` is not affordable.) -/
lemma norm_integral_minorArcs_dirichletKernel_shift_le_of_Q2_absent_const (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N)
    (habs : paramP N < (poleDen m b : ℝ)) :
    ‖∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 54 * (m : ℝ) * paramQ N / ((2 * N + 1 : ℕ) : ℝ) := by
  have hm0 : 0 < m := by omega
  have hm : 1 ≤ m := by omega
  have hNpos : 0 < N := by
    have h2 : (0 : ℝ) < (N : ℝ) := by nlinarith [hN, paramP_ge_one N]
    exact_mod_cast h2
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hPpos : (0 : ℝ) < paramP N := paramP_pos N
  have hq0 : 0 < poleDen m b := poleDen_pos m b hm0
  have hq02 : 2 ≤ poleDen m b := two_le_poleDen m b hb hbm
  have hq0m : (poleDen m b : ℝ) ≤ (m : ℝ) := by exact_mod_cast poleDen_le m b
  have hcont : Continuous (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (m : ℝ))) :=
    (dirichletKernel_continuous N).comp (by fun_prop)
  have hper : ∀ x : ℝ,
      dirichletKernel N (x + 1 + (b : ℝ) / (m : ℝ))
        = dirichletKernel N (x + (b : ℝ) / (m : ℝ)) := by
    intro x
    have h := dirichletKernel_add_one N (x + (b : ℝ) / (m : ℝ))
    simpa only [add_assoc, add_comm, add_left_comm] using h
  set M : ℝ := ((2 * N + 1 : ℕ) : ℝ) with hMdef
  have hMpos : 0 < M := by rw [hMdef]; positivity
  have hQpos : (0 : ℝ) < paramQ N := by
    have h2 : (2 : ℝ) ≤ paramQ N := paramQ_ge_two N hN
    linarith
  have hQnn : (0 : ℝ) ≤ paramQ N := le_of_lt hQpos
  have hcube : (paramP N) ^ 3 ≤ paramQ N := paramP_cube_le_paramQ N hP4
  have hq0Qgt : (N : ℝ) < (poleDen m b : ℝ) * paramQ N := by
    have hQNP : paramQ N = (N : ℝ) / paramP N := by
      rw [show paramQ N = (N : ℝ) / paramP N from rfl]
    rw [hQNP]
    have h2 : (paramP N) * ((N : ℝ) / paramP N) = (N : ℝ) := by field_simp
    nlinarith [habs, hPpos]
  have hΔlt : paramDelta N (poleDen m b) < 1 / (N : ℝ) := by
    rw [paramDelta]
    exact one_div_lt_one_div_of_lt hNposR hq0Qgt
  have hΔM : paramDelta N (poleDen m b) * M ≤ 3 := by
    have h1 : paramDelta N (poleDen m b) * M < (1 / (N : ℝ)) * M :=
      mul_lt_mul_of_pos_right hΔlt hMpos
    have h2 : (1 / (N : ℝ)) * M ≤ 3 := by
      rw [hMdef]
      push_cast
      rw [div_mul_eq_mul_div, div_le_iff₀ hNposR]
      nlinarith [hNposR]
    linarith
  have hmq : (1 : ℝ) / 3 < (m : ℝ) * paramQ N / M := by
    have hQeq : paramQ N = (N : ℝ) / paramP N := by
      unfold paramQ arcScale
      rfl
    have hmP : (paramP N) < (m : ℝ) := lt_of_lt_of_le habs hq0m
    have hfrac : (1 : ℝ) / 3 * (2 * (N : ℝ) + 1) ≤ (N : ℝ) := by
      have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNpos
      nlinarith
    rw [hQeq, hMdef]
    push_cast
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ) + 1)]
    rw [← mul_div_assoc]
    rw [lt_div_iff₀ (paramP_pos N)]
    calc (1 : ℝ) / 3 * (2 * (N : ℝ) + 1) * paramP N
        = paramP N * ((1 : ℝ) / 3 * (2 * (N : ℝ) + 1)) := by ring
      _ ≤ paramP N * (N : ℝ) := mul_le_mul_of_nonneg_left hfrac hPpos.le
      _ < (m : ℝ) * (N : ℝ) := mul_lt_mul_of_pos_right hmP hNposR
  have h23 := integral_minorArcs_eq_Icc_inv_paramQ_sub_sum N hN hP2 hP4 hcont hper
  have hwin := integral_Icc_inv_paramQ_split_at_pole_of_Q2 N m b hN hb hbm hQ2m
  have hsum := sum_majorArc_eq_of_absent N m b hN hb hbm habs
    (fun q a => ∫ α in majorArc N q a,
      dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
  have hmain : (∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (m : ℝ)))
      = ((∫ x in (1 / paramQ N)..
            (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
          dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        + (∫ x in (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
            (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)),
          dirichletKernel N (x + (b : ℝ) / (m : ℝ)))
        + (∫ x in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
            (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ))))
        - (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
              (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))) := by
    rw [h23, hwin, hsum]
  rw [hmain]
  set I1 : ℂ := ∫ x in (1 / paramQ N)..
        (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b)),
      dirichletKernel N (x + (b : ℝ) / (m : ℝ)) with hI1def
  set Imid : ℂ := ∫ x in
        (poleNum m b / (poleDen m b : ℝ) - paramDelta N (poleDen m b))..
        (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b)),
      dirichletKernel N (x + (b : ℝ) / (m : ℝ)) with hImiddef
  set I2 : ℂ := ∫ x in (poleNum m b / (poleDen m b : ℝ) + paramDelta N (poleDen m b))..
        (1 - 1 / paramQ N), dirichletKernel N (x + (b : ℝ) / (m : ℝ)) with hI2def
  set S : ℂ := ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
          else ∫ α in majorArc N q a, dirichletKernel N (α + (b : ℝ) / (m : ℝ))) with hSdef
  have hI1b : ‖I1‖ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / M := by
    rw [hI1def]
    simpa [hMdef] using
      norm_intervalIntegral_dirichletKernel_pole_left_le_of_Q2 N m b hN hP2 hb hbm hQ2m
  have hI2b : ‖I2‖ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / M := by
    rw [hI2def]
    simpa [hMdef] using
      norm_intervalIntegral_dirichletKernel_pole_right_le_of_Q2 N m b hN hP2 hb hbm hQ2m
  have hmidb : ‖Imid‖ ≤ 6 := by
    rw [hImiddef]
    rw [integral_pole_interval_dirichletKernel_shift_eq N m b hN hb hbm]
    have h1 : ‖∫ y in (-(paramDelta N (poleDen m b)))..(paramDelta N (poleDen m b)),
          dirichletKernel N y‖
        ≤ M * |paramDelta N (poleDen m b) - (-(paramDelta N (poleDen m b)))| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun y _ => by simpa [hMdef] using norm_dirichletKernel_le_succ N y)
    have hdpos : (0 : ℝ) ≤ paramDelta N (poleDen m b) :=
      le_of_lt (paramDelta_pos N (poleDen m b) hNpos hq0)
    rw [show paramDelta N (poleDen m b) - (-(paramDelta N (poleDen m b)))
          = 2 * paramDelta N (poleDen m b) from by ring,
        abs_of_nonneg (by linarith)] at h1
    have h2 : M * (2 * paramDelta N (poleDen m b)) ≤ 6 := by
      have hΔle : paramDelta N (poleDen m b) * M ≤ 3 := hΔM
      nlinarith [hΔle]
    linarith [h1]
  have hSb : ‖S‖ ≤ 32 * (m : ℝ) * (paramP N) ^ 3 / M := by
    rw [hSdef]
    calc ‖∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
              else ∫ α in majorArc N q a,
                dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖
        ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
            (fun q => 2 ≤ q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ‖(if (q = poleDen m b ∧ a = poleNum m b) then (0 : ℂ)
                else ∫ α in majorArc N q a,
                  dirichletKernel N (α + (b : ℝ) / (m : ℝ)))‖ :=
          Finset.sum_le_sum (fun q _ => norm_sum_le _ _)
      _ ≤ 32 * (m : ℝ) * (paramP N) ^ 3 / M := by
          simpa [hMdef] using
            sum_norm_intervalIntegral_majorArc_shift_le_of_Q2 N m b hN hb hbm hm hQ2m
  have htri : ‖(I1 + Imid + I2) - S‖ ≤ ‖I1‖ + ‖Imid‖ + ‖I2‖ + ‖S‖ := by
    have h1 := norm_sub_le (I1 + Imid + I2) S
    have h2 := norm_add_le (I1 + Imid) I2
    have h3 := norm_add_le I1 Imid
    linarith
  have hZ13 : (1 : ℝ) / 3 < (m : ℝ) * paramQ N / M := hmq
  have hZnn : (0 : ℝ) ≤ (m : ℝ) * paramQ N / M := by linarith
  have hA : 2 * ((poleDen m b : ℝ) * paramQ N) / M
      ≤ 2 * ((m : ℝ) * paramQ N / M) := by
    have hle : (poleDen m b : ℝ) * paramQ N ≤ (m : ℝ) * paramQ N :=
      mul_le_mul_of_nonneg_right hq0m hQnn
    have h2 := div_le_div_of_nonneg_right hle hMpos.le
    rw [mul_div_assoc]
    linarith
  have hB : 32 * (m : ℝ) * (paramP N) ^ 3 / M
      ≤ 32 * ((m : ℝ) * paramQ N / M) := by
    have hle : (m : ℝ) * (paramP N) ^ 3 ≤ (m : ℝ) * paramQ N :=
      mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ (m : ℝ))
    have h3 : 32 * ((m : ℝ) * (paramP N) ^ 3) / M
        ≤ 32 * ((m : ℝ) * paramQ N) / M :=
      div_le_div_of_nonneg_right (by linarith) hMpos.le
    calc 32 * (m : ℝ) * (paramP N) ^ 3 / M
        = 32 * ((m : ℝ) * (paramP N) ^ 3) / M := by ring_nf
      _ ≤ 32 * ((m : ℝ) * paramQ N) / M := h3
      _ = 32 * ((m : ℝ) * paramQ N / M) := by rw [mul_div_assoc]
  have htotal : 2 * ((poleDen m b : ℝ) * paramQ N) / M + 6
        + 2 * ((poleDen m b : ℝ) * paramQ N) / M
        + 32 * (m : ℝ) * (paramP N) ^ 3 / M
      ≤ 54 * (m : ℝ) * paramQ N / M := by
    set Z : ℝ := (m : ℝ) * paramQ N / M with hZdef
    have hZ13' : (1 : ℝ) / 3 < Z := by rw [hZdef]; exact hZ13
    have hA' : 2 * ((poleDen m b : ℝ) * paramQ N) / M ≤ 2 * Z := by
      rw [hZdef]; exact hA
    have hB' : 32 * (m : ℝ) * (paramP N) ^ 3 / M ≤ 32 * Z := by
      rw [hZdef]; exact hB
    have h6 : (6 : ℝ) ≤ 18 * Z := by linarith
    calc 2 * ((poleDen m b : ℝ) * paramQ N) / M + 6
          + 2 * ((poleDen m b : ℝ) * paramQ N) / M
          + 32 * (m : ℝ) * (paramP N) ^ 3 / M
        ≤ 2 * Z + 18 * Z + 2 * Z + 32 * Z := by linarith [hA', hB', h6]
      _ = 54 * Z := by ring
      _ = 54 * (m : ℝ) * paramQ N / M := by rw [hZdef]; ring
  calc ‖(I1 + Imid + I2) - S‖ ≤ ‖I1‖ + ‖Imid‖ + ‖I2‖ + ‖S‖ := htri
    _ ≤ 2 * ((poleDen m b : ℝ) * paramQ N) / M + 6
          + 2 * ((poleDen m b : ℝ) * paramQ N) / M
          + 32 * (m : ℝ) * (paramP N) ^ 3 / M := by linarith [hI1b, hmidb, hI2b, hSb]
    _ ≤ 54 * (m : ℝ) * paramQ N / M := htotal

/-- Combined minor-arc shifted-kernel bound for `2m ≤ Q` (i.e. `m ≤ 2P`), with an absolute
constant (no `log N` factor): the `poleDen ≤ P` case has constant 36 and the absent-pole case
constant 54, and `36 ≤ 54`. -/
lemma norm_integral_minorArcs_dirichletKernel_shift_le_2P (N m b : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ))
    (hb : 1 ≤ b) (hbm : b < m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    ‖∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
      ≤ 54 * (m : ℝ) * paramQ N / ((2 * N + 1 : ℕ) : ℝ) := by
  by_cases hqP : (poleDen m b : ℝ) ≤ paramP N
  · have hpos := norm_integral_minorArcs_dirichletKernel_shift_le_of_Q2 N m b hN hP2 hP4 hb hbm hQ2m hqP
    have hm0 : 0 < m := by omega
    have hDpos : (0 : ℝ) < (((2 * N + 1 : ℕ) : ℝ)) := by positivity
    have hZnn : (0 : ℝ) ≤ (m : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ)) := by
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
      have hQpos : (0 : ℝ) < paramQ N := by
        have := paramQ_ge_two N hN
        linarith
      exact div_nonneg (mul_nonneg (le_of_lt hmpos) (le_of_lt hQpos)) (le_of_lt hDpos)
    calc ‖∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / (m : ℝ))‖
        ≤ 36 * (m : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ)) := hpos
      _ = 36 * ((m : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by ring_nf
      _ ≤ 54 * ((m : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
          apply mul_le_mul_of_nonneg_right (by norm_num : (36 : ℝ) ≤ 54) hZnn
      _ = 54 * (m : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ)) := by ring_nf
  · have habs : paramP N < (poleDen m b : ℝ) := lt_of_not_ge hqP
    exact norm_integral_minorArcs_dirichletKernel_shift_le_of_Q2_absent_const N m b hN hP2 hP4 hb hbm hQ2m habs

lemma sum_norm_intervalIntegral_majorArc_deriv_le_zero_of_Q2 (N m : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hm : 1 ≤ m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖)
      ≤ 16 * (m : ℝ) * (paramP N) ^ 3 := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hterm : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖ ≤ 2 * ((q : ℝ) * (m : ℝ)) := by
    intro q hq a ha
    have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2
    have haq : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        have hg : Nat.gcd 0 q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
        rw [Nat.gcd_zero_left] at hg
        omega
      · exact h
    have hint : ∀ n : ℤ, (a : ℝ) / (q : ℝ) + (↑(0 : ℕ) : ℝ) / (m : ℝ) ≠ (n : ℝ) := by
      intro n hn
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hn' : (a : ℝ) / (q : ℝ) = (n : ℝ) := by
        simpa using hn
      have hmul : (a : ℝ) = (n : ℝ) * (q : ℝ) := by
        rw [div_eq_iff (ne_of_gt hqR)] at hn'
        linarith [hn']
      have hmulZ : (a : ℤ) = n * (q : ℤ) := by
        have hcast := hmul
        push_cast at hcast
        exact_mod_cast hcast
      have hdvd : (q : ℤ) ∣ (a : ℤ) := ⟨n, by rw [hmulZ]; ring⟩
      have hdvdN : q ∣ a := by exact_mod_cast hdvd
      have hgcd1 : Nat.gcd a q = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
      have hgcd2 : Nat.gcd a q = q := Nat.gcd_eq_right hdvdN
      omega
    have hle := norm_integral_majorArc_dirichletKernelDeriv_le_of_Q2 N q a m 0 hN hq2 hm hQ2m ha1 haq hint
    simpa using hle
  have hinner : ∀ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖)
        ≤ 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) := by
    intro q hq
    have hqR : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have hfac : (0 : ℝ) ≤ 2 * ((q : ℝ) * (m : ℝ)) := by positivity
    calc (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖)
        ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), 2 * ((q : ℝ) * (m : ℝ)) :=
          Finset.sum_le_sum (fun a ha => hterm q hq a ha)
      _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
            * (2 * ((q : ℝ) * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * (2 * ((q : ℝ) * (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ hfac
          have hcard : (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) ≤ (q : ℝ) := by
            have h1 : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card ≤ (Finset.range q).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            have h2 : (Finset.range q).card = q := Finset.card_range q
            calc (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
                ≤ ((Finset.range q).card : ℝ) := by exact_mod_cast h1
              _ = (q : ℝ) := by rw [h2]
          exact hcard
      _ = 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) := by ring
  have hsub : ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q) ⊆ Finset.range (Nat.floor (paramP N) + 1) :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsum2 : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
      ≤ 8 * (paramP N) ^ 3 := by
    have hcard_le : ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ≤ 2 * paramP N := by
      have hPpos : (0 : ℝ) < paramP N := by
        have hh := paramP_ge_one N
        linarith
      have h1 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le hPpos.le
      push_cast
      linarith [paramP_ge_one N]
    calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ))
        ≤ ∑ q ∈ Finset.range (Nat.floor (paramP N) + 1), (q : ℝ) * (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ^ 3 := sum_range_mul_self_le_cube _
      _ ≤ (2 * paramP N) ^ 3 := by
          apply pow_le_pow_left₀ (by positivity) hcard_le
      _ = 8 * (paramP N) ^ 3 := by ring
  calc (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖)
      ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), 2 * (m : ℝ) * ((q : ℝ) * (q : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = 2 * (m : ℝ) * (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q), (q : ℝ) * (q : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (m : ℝ) * (8 * (paramP N) ^ 3) := by
        apply mul_le_mul_of_nonneg_left hsum2
        positivity
    _ = 16 * (m : ℝ) * (paramP N) ^ 3 := by ring

lemma norm_integral_minorArcs_dirichletKernelDeriv_le_zero_of_Q2 (N m : ℕ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) (hm : 1 ≤ m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    ‖∫ α in minorArcs N, dirichletKernelDeriv N α‖ ≤ 19 * (m : ℝ) * paramQ N := by
  have hcont : Continuous (fun α : ℝ => dirichletKernelDeriv N α) :=
    continuous_dirichletKernelDeriv N
  have hper : ∀ x : ℝ, dirichletKernelDeriv N (x + 1) = dirichletKernelDeriv N x :=
    fun x => dirichletKernelDeriv_add_one N x
  have hdec := integral_minorArcs_eq_Icc_inv_paramQ_sub_sum N hN hP2 hP4 hcont hper
  have hwin := integral_Icc_inv_paramQ_dirichletKernelDeriv_zero N hN
  have hsum := sum_norm_intervalIntegral_majorArc_deriv_le_zero_of_Q2 N m hN hm hQ2m
  have hnorm : ‖∫ α in minorArcs N, dirichletKernelDeriv N α‖
      ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖ := by
    rw [hdec, hwin, zero_sub]
    exact le_trans (norm_neg _ |>.le) (le_trans (norm_sum_le _ _)
      (Finset.sum_le_sum (fun q _ => norm_sum_le _ _)))
  have hmQ : (0 : ℝ) < (m : ℝ) * paramQ N := by
    have h1 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have h2 : (0 : ℝ) < paramQ N := by
      have := paramQ_ge_two N hN
      linarith
    positivity
  have hcube : (paramP N) ^ 3 ≤ paramQ N := paramP_cube_le_paramQ N hP4
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have h16 : 16 * (m : ℝ) * (paramP N) ^ 3 ≤ 16 * (m : ℝ) * paramQ N := by
    have := mul_le_mul_of_nonneg_left hcube (by positivity : (0 : ℝ) ≤ 16 * (m : ℝ))
    linarith
  have h19 : 16 * (m : ℝ) * paramQ N ≤ 19 * (m : ℝ) * paramQ N := by
    have h1 : (0 : ℝ) ≤ (m : ℝ) * paramQ N := le_of_lt hmQ
    nlinarith
  calc ‖∫ α in minorArcs N, dirichletKernelDeriv N α‖
      ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => 2 ≤ q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, dirichletKernelDeriv N α‖ := hnorm
    _ ≤ 16 * (m : ℝ) * (paramP N) ^ 3 := hsum
    _ ≤ 16 * (m : ℝ) * paramQ N := h16
    _ ≤ 19 * (m : ℝ) * paramQ N := h19

lemma abs_Vterm_le_2P (N m : ℕ) (a : ℤ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) (hm : 1 ≤ m) (hQ2m : 2 * (m : ℝ) ≤ paramQ N) :
    |Vterm N m a| ≤ 19 * (m : ℝ) * paramQ N / (2 * Real.pi) := by
  rw [Vterm_eq_re_classWeightedIntegral]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hQpos : (0 : ℝ) < paramQ N := by
    have := paramQ_ge_two N hN
    linarith
  have hC : (0 : ℝ) ≤ 19 * (m : ℝ) * paramQ N := by positivity
  have hbound : ∀ b ∈ Finset.range m,
      ‖∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (m : ℝ))‖
        ≤ 19 * (m : ℝ) * paramQ N := by
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0
      simpa using norm_integral_minorArcs_dirichletKernelDeriv_le_zero_of_Q2 N m hN hP2 hP4 hm hQ2m
    · have hb1 : 1 ≤ b := by omega
      have hbm : b < m := Finset.mem_range.mp hb
      exact norm_integral_minorArcs_dirichletKernelDeriv_le_of_Q2 N m b hN hP2 hP4 hb1 hbm hQ2m
  have hbound2 := norm_classWeightedIntegral_le N m (by omega : 0 < m) a hC hbound
  have hre : |(classWeightedIntegral N m a).re| ≤ ‖classWeightedIntegral N m a‖ :=
    Complex.abs_re_le_norm _
  exact le_trans hre hbound2


lemma sum_shift_dirichletKernel_bound_2P (C0 : ℝ) (N m' : ℕ) (a : ℤ)
    (hC0 : ∀ N : ℕ, 2 * paramP N * paramP N ≤ (N : ℝ) →
      ‖∫ α in minorArcs N, dirichletKernel N α‖ ≤ C0 / paramP N)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP2 : 2 ≤ paramP N)
    (hP4 : (paramP N) ^ 4 ≤ (N : ℝ))
    (hQ2m : 2 * ((m' + 1 : ℕ) : ℝ) ≤ paramQ N) :
    (∑ b ∈ Finset.range (m' + 1),
        ‖e (-((a : ℝ) * (b : ℝ) / ((m' + 1 : ℕ) : ℝ))) *
          ∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / ((m' + 1 : ℕ) : ℝ))‖)
      ≤ C0 / paramP N
        + (m' : ℝ) * (54 * ((m' + 1 : ℕ) : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
  rw [Finset.sum_range_succ']
  have h0 : ‖e (-((a : ℝ) * ((0 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) *
      ∫ α in minorArcs N, dirichletKernel N (α + ((0 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))‖
      ≤ C0 / paramP N := by
    have h1 : e (-((a : ℝ) * ((0 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) = 1 := by
      unfold e
      simp
    rw [h1, one_mul]
    have h2 : ((0 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ) = 0 := by simp
    rw [h2]
    simpa using hC0 N hN
  have hrest : (∑ b ∈ Finset.range m',
      ‖e (-((a : ℝ) * ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) *
        ∫ α in minorArcs N, dirichletKernel N (α + ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))‖)
      ≤ (m' : ℝ) * (54 * ((m' + 1 : ℕ) : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
    have hterm : ∀ b ∈ Finset.range m',
        ‖e (-((a : ℝ) * ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) *
          ∫ α in minorArcs N, dirichletKernel N (α + ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))‖
        ≤ 54 * ((m' + 1 : ℕ) : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ)) := by
      intro b hb
      have hb1 : 1 ≤ b + 1 := by omega
      have hbm : b + 1 < m' + 1 := by
        have := Finset.mem_range.mp hb
        omega
      have hs := norm_integral_minorArcs_dirichletKernel_shift_le_2P N (m' + 1) (b + 1) hN hP2 hP4
        hb1 hbm hQ2m
      rw [norm_mul, norm_e_eq_one, one_mul]
      exact hs
    calc (∑ b ∈ Finset.range m',
          ‖e (-((a : ℝ) * ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))) *
            ∫ α in minorArcs N, dirichletKernel N (α + ((b + 1 : ℕ) : ℝ) / ((m' + 1 : ℕ) : ℝ))‖)
        ≤ ∑ _b ∈ Finset.range m', 54 * ((m' + 1 : ℕ) : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (m' : ℝ) * (54 * ((m' + 1 : ℕ) : ℝ) * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- **`U`-term bound for `m ≤ 2P` with an absolute constant** (no `log N`): for `1 ≤ m`,
`2m ≤ Q` one has `|U_m(a)| ≤ C m/P`. -/
lemma abs_Uterm_le_2P : ∃ C : ℝ, ∀ (N m : ℕ) (a : ℤ),
    2 * paramP N * paramP N ≤ (N : ℝ) → 2 ≤ paramP N →
    (paramP N) ^ 4 ≤ (N : ℝ) → 1 ≤ m → 2 * (m : ℝ) ≤ paramQ N →
    |Uterm N m a| ≤ C * (m : ℝ) / paramP N := by
  obtain ⟨C1, hC1⟩ := norm_integral_minorArcs_dirichletKernel_bound
  refine ⟨max C1 0 + 54, fun N m a hN hP2 hP4 hm hQ2m => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set M : ℝ := ((m' + 1 : ℕ) : ℝ) with hM
  set C1' : ℝ := max C1 0 with hC1'def
  have hC1'nn : (0 : ℝ) ≤ C1' := by rw [hC1'def]; exact le_max_right C1 0
  have hC1le : C1 ≤ C1' := by rw [hC1'def]; exact le_max_left C1 0
  have hMpos : (0 : ℝ) < M := by rw [hM]; exact_mod_cast (by omega : 0 < m' + 1)
  have hM1 : (1 : ℝ) ≤ M := by rw [hM]; exact_mod_cast Nat.le_add_left 1 m'
  have hPpos : (0 : ℝ) < paramP N := lt_of_lt_of_le zero_lt_one (paramP_ge_one N)
  have hQpos : (0 : ℝ) < paramQ N := by
    have := paramQ_ge_two N hN
    linarith
  have hQ2m' : 2 * M ≤ paramQ N := by rw [hM]; exact hQ2m
  set S : ℂ := ∑ b ∈ Finset.range (m' + 1),
      e (-((a : ℝ) * (b : ℝ) / M)) *
        ∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / M) with hS
  have hU : Uterm N (m' + 1) a = ((1 / (M : ℂ)) * S).re := by
    have := Uterm_eq_re_classIntegral N (m' + 1) (by omega : 0 < m' + 1) a
    simpa [M, S] using this
  have hSbound : ‖S‖ ≤ C1' / paramP N
      + (m' : ℝ) * (54 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
    have h := sum_shift_dirichletKernel_bound_2P C1 N m' a hC1 hN hP2 hP4 hQ2m'
    have h2 : ‖S‖ ≤ ∑ b ∈ Finset.range (m' + 1),
        ‖e (-((a : ℝ) * (b : ℝ) / M)) *
          ∫ α in minorArcs N, dirichletKernel N (α + (b : ℝ) / M)‖ := by
      rw [hS]
      exact norm_sum_le _ _
    have h3 : ‖S‖ ≤ C1 / paramP N
        + (m' : ℝ) * (54 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
      refine le_trans h2 ?_
      simpa [M] using h
    have h4 : C1 / paramP N ≤ C1' / paramP N :=
      div_le_div_of_nonneg_right hC1le (le_of_lt hPpos)
    linarith
  have hcast : ‖(M : ℂ)‖ = M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
  have hnorm : |Uterm N (m' + 1) a| ≤ (1 / M) * ‖S‖ := by
    rw [hU]
    calc |((1 / (M : ℂ)) * S).re| ≤ ‖(1 / (M : ℂ)) * S‖ := Complex_abs_re_le_abs _
      _ = (1 / M) * ‖S‖ := by
          rw [norm_mul, norm_div, norm_one, hcast]
  have hQbound : 54 * paramQ N / (((2 * N + 1 : ℕ) : ℝ)) ≤ 54 / paramP N := by
    have hQN : paramQ N = (N : ℝ) / paramP N := by
      rw [show paramQ N = (N : ℝ) / paramP N from rfl]
    have hDval : (((2 * N + 1 : ℕ) : ℝ)) = 2 * (N : ℝ) + 1 := by push_cast; ring
    rw [hDval, hQN]
    have hdiv : (N : ℝ) / (paramP N * (2 * (N : ℝ) + 1)) ≤ 1 / paramP N := by
      have hDpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < paramP N * (2 * (N : ℝ) + 1)) hPpos]
      nlinarith
    calc 54 * ((N : ℝ) / paramP N) / (2 * (N : ℝ) + 1)
        = 54 * ((N : ℝ) / (paramP N * (2 * (N : ℝ) + 1))) := by field_simp
      _ ≤ 54 * (1 / paramP N) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = 54 / paramP N := by ring
  have hA : (1 / M) * (C1' / paramP N) ≤ C1' * M / paramP N := by
    have h1 : (1 / M) ≤ M := by
      rw [div_le_iff₀ hMpos]
      nlinarith [hM1]
    calc (1 / M) * (C1' / paramP N) ≤ M * (C1' / paramP N) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg hC1'nn (le_of_lt hPpos))
      _ = C1' * M / paramP N := by field_simp
  have hB : (1 / M) * ((m' : ℝ) * (54 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ))))
      ≤ 54 * M / paramP N := by
    have hmle : (m' : ℝ) ≤ M := by
      have : ((m' : ℕ) : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m'
      simpa [hM] using this
    have heq : (1 / M) * ((m' : ℝ) * (54 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ))))
        = (m' : ℝ) * (54 * paramQ N / (((2 * N + 1 : ℕ) : ℝ))) := by
      have hMne : M ≠ 0 := ne_of_gt hMpos
      field_simp
    rw [heq]
    have hQnonneg : (0 : ℝ) ≤ 54 * paramQ N / (((2 * N + 1 : ℕ) : ℝ)) :=
      div_nonneg (mul_nonneg (by norm_num) (le_of_lt hQpos)) (by positivity)
    calc (m' : ℝ) * (54 * paramQ N / (((2 * N + 1 : ℕ) : ℝ)))
        ≤ M * (54 / paramP N) := mul_le_mul hmle hQbound hQnonneg (le_of_lt hMpos)
      _ = 54 * M / paramP N := by field_simp
  have hsplit : (1 / M) * (C1' / paramP N + (m' : ℝ) * (54 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ))))
      = (1 / M) * (C1' / paramP N)
        + (1 / M) * ((m' : ℝ) * (54 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ)))) := by
    ring
  calc |Uterm N (m' + 1) a| ≤ (1 / M) * ‖S‖ := hnorm
    _ ≤ (1 / M) * (C1' / paramP N + (m' : ℝ) * (54 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hSbound (by positivity)
    _ = (1 / M) * (C1' / paramP N) + (1 / M) * ((m' : ℝ) * (54 * M * paramQ N / (((2 * N + 1 : ℕ) : ℝ)))) := hsplit
    _ ≤ C1' * M / paramP N + 54 * M / paramP N := by linarith [hA, hB]
    _ = (C1' + 54) * M / paramP N := by field_simp

/-- **Lemma 17.9a (weighted class finite-truncation bound) for `m ≤ 2P` with an absolute
constant**: `|T_m(a)| ≤ C m Q` for `1 ≤ m`, `2m ≤ Q` (no `log N` loss). -/
lemma abs_Tterm_le_2P : ∃ C : ℝ, ∀ (N m : ℕ) (a : ℤ),
    2 * paramP N * paramP N ≤ (N : ℝ) → 2 ≤ paramP N →
    (paramP N) ^ 4 ≤ (N : ℝ) → 1 ≤ m → 2 * (m : ℝ) ≤ paramQ N →
    |Tterm N m a| ≤ C * (m : ℝ) * paramQ N := by
  obtain ⟨CU, hU⟩ := abs_Uterm_le_2P
  refine ⟨max CU 0 + 19 / (2 * Real.pi), fun N m a hN hP2 hP4 hm hQ2m => ?_⟩
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hQnn : (0 : ℝ) ≤ paramQ N := by
    have := paramQ_ge_two N hN
    linarith
  have hQeq : paramQ N = (N : ℝ) / paramP N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl]
  have hUmax : |Uterm N m a| ≤ max CU 0 * (m : ℝ) / paramP N := by
    have h := hU N m a hN hP2 hP4 hm hQ2m
    have hfac : (0 : ℝ) ≤ (m : ℝ) / paramP N := by positivity
    have hle : CU * ((m : ℝ) / paramP N) ≤ max CU 0 * ((m : ℝ) / paramP N) :=
      mul_le_mul_of_nonneg_right (le_max_left CU 0) hfac
    calc |Uterm N m a| ≤ CU * (m : ℝ) / paramP N := h
      _ = CU * ((m : ℝ) / paramP N) := by ring
      _ ≤ max CU 0 * ((m : ℝ) / paramP N) := hle
      _ = max CU 0 * (m : ℝ) / paramP N := by ring
  have hVbound := abs_Vterm_le_2P N m a hN hP2 hP4 hm hQ2m
  have hVle : 19 * (m : ℝ) * paramQ N / (2 * Real.pi)
      ≤ (19 / (2 * Real.pi)) * (m : ℝ) * paramQ N := by
    have heqv : (19 / (2 * Real.pi)) * (m : ℝ) * paramQ N
        = 19 * (m : ℝ) * paramQ N / (2 * Real.pi) := by ring
    rw [heqv]
  have hprod : (N : ℝ) * (max CU 0 * (m : ℝ) / paramP N)
      = max CU 0 * (m : ℝ) * paramQ N := by
    rw [hQeq]
    field_simp
  calc |Tterm N m a| = |(N : ℝ) * Uterm N m a + Vterm N m a| := by rw [Tterm_eq]
    _ ≤ |(N : ℝ) * Uterm N m a| + |Vterm N m a| := abs_add_le _ _
    _ = (N : ℝ) * |Uterm N m a| + |Vterm N m a| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ))]
    _ ≤ (N : ℝ) * (max CU 0 * (m : ℝ) / paramP N)
          + 19 * (m : ℝ) * paramQ N / (2 * Real.pi) := by
        have h1 : (N : ℝ) * |Uterm N m a|
            ≤ (N : ℝ) * (max CU 0 * (m : ℝ) / paramP N) :=
          mul_le_mul_of_nonneg_left hUmax (by positivity : (0 : ℝ) ≤ (N : ℝ))
        linarith [h1, hVbound]
    _ ≤ max CU 0 * (m : ℝ) * paramQ N
          + (19 / (2 * Real.pi)) * (m : ℝ) * paramQ N := by
        rw [hprod]
        linarith [hVle]
    _ = (max CU 0 + 19 / (2 * Real.pi)) * (m : ℝ) * paramQ N := by ring

/-- Uniform version of `sum_div_phi2_le`: the constant does not depend on the range `X`. -/
lemma sum_div_phi2_le_uniform : ∃ C : Real, 0 < C ∧ ∀ X : Nat,
    (∑ d ∈ (Finset.range (X + 1)).filter (fun d => Odd d ∧ Squarefree d),
        (d : Real) / (phi2 d))
      ≤ C * ((X : Real) + 1) * (Real.log ((X : Real) + 2)) ^ 6 := by
  obtain ⟨C, hCpos, hunif⟩ := phi2_inv_pointwise_le_uniform
  refine ⟨C, hCpos, ?_⟩
  intro X
  set S : Finset Nat := (Finset.range (X + 1)).filter (fun d => Odd d ∧ Squarefree d) with hS
  have hXR : (0 : Real) ≤ (X : Real) := Nat.cast_nonneg X
  have hL : (0 : Real) ≤ Real.log ((X : Real) + 2) := Real.log_nonneg (by linarith)
  have hterm : ∀ d ∈ S, (d : Real) / (phi2 d) ≤ C * (Real.log ((X : Real) + 2)) ^ 6 := by
    intro d hd
    rw [hS, Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨hdX, hodd, hsq⟩ := hd
    have h := hunif d hodd hsq
    have hd1 : 1 ≤ d := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hdpos : (0 : Real) < (d : Real) := by exact_mod_cast (by omega : 0 < d)
    have hphi : 0 < phi2 d := phi2_pos hodd
    have hdle : (d : Real) + 2 ≤ (X : Real) + 2 := by
      have : (d : Real) ≤ (X : Real) := by exact_mod_cast (Nat.le_of_lt_succ hdX)
      linarith
    have hpos1 : (0 : Real) < (d : Real) + 2 := by positivity
    have hlogle : Real.log ((d : Real) + 2) ≤ Real.log ((X : Real) + 2) :=
      Real.log_le_log hpos1 hdle
    have hpowle : (Real.log ((d : Real) + 2)) ^ 6 ≤ (Real.log ((X : Real) + 2)) ^ 6 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogle 6
    calc (d : Real) / (phi2 d)
        = (d : Real) ^ 2 * (1 / ((d : Real) * phi2 d)) := by field_simp
      _ ≤ (d : Real) ^ 2 * (C * (Real.log ((d : Real) + 2)) ^ 6 / (d : Real) ^ 2) := by
          apply mul_le_mul_of_nonneg_left h (by positivity)
      _ = C * (Real.log ((d : Real) + 2)) ^ 6 := by field_simp
      _ ≤ C * (Real.log ((X : Real) + 2)) ^ 6 := by
          apply mul_le_mul_of_nonneg_left hpowle (le_of_lt hCpos)
  calc (∑ d ∈ S, (d : Real) / (phi2 d))
      ≤ ∑ d ∈ S, (C * (Real.log ((X : Real) + 2)) ^ 6) := Finset.sum_le_sum hterm
    _ = (S.card : Real) * (C * (Real.log ((X : Real) + 2)) ^ 6) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((X : Real) + 1) * (C * (Real.log ((X : Real) + 2)) ^ 6) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard : S.card ≤ X + 1 := by
          rw [hS]
          exact le_trans (Finset.card_filter_le _ _) (by simp)
        exact_mod_cast hcard
    _ = C * ((X : Real) + 1) * (Real.log ((X : Real) + 2)) ^ 6 := by ring


/-- `Σ_{n<X+1} 1/n² ≤ 2` (the `n = 0` term is zero by convention). -/
lemma sum_inv_sq_range_le (X : ℕ) :
    (∑ n ∈ Finset.range (X + 1), (1 : ℝ) / (n : ℝ) ^ 2) ≤ 2 := by
  rw [Finset.sum_range_succ']
  have hzero : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
  rw [hzero]
  simp only [zero_add, add_zero]
  have htele : ∀ m : ℕ,
      (∑ i ∈ Finset.range m, ((1 : ℝ) / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)))
        = 1 - 1 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        field_simp
        ring
  have hterm : ∀ i ∈ Finset.range X,
      (1 : ℝ) / (((i + 1 : ℕ) : ℝ)) ^ 2
        ≤ 2 * ((1 : ℝ) / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := by
    intro i hi
    have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (i : ℝ) + 2 := by positivity
    push_cast
    rw [show (2 : ℝ) * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))
          = 2 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((i : ℝ) + 1) ^ 2)
      (by positivity : (0 : ℝ) < ((i : ℝ) + 1) * ((i : ℝ) + 2))]
    nlinarith [h1, h2]
  have hsum : (∑ i ∈ Finset.range X, (1 : ℝ) / (((i + 1 : ℕ) : ℝ)) ^ 2)
      ≤ ∑ i ∈ Finset.range X,
        2 * ((1 : ℝ) / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) :=
    Finset.sum_le_sum hterm
  have hfin : (∑ i ∈ Finset.range X,
        2 * ((1 : ℝ) / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))) ≤ 2 := by
    rw [← Finset.mul_sum, htele X]
    have hm : (0 : ℝ) ≤ 1 / ((X : ℝ) + 1) := by positivity
    nlinarith
  linarith [hsum, hfin]

/-- The convergence weight: `Σ_{e odd squarefree ≤ X} ∏_{p | e} 2/(p(p-2)) ≤ exp 12`. -/
lemma sum_geometric_weight_le (X : ℕ) :
    (∑ e ∈ (Finset.range (X + 1)).filter (fun e => Odd e ∧ Squarefree e),
        ∏ p ∈ e.primeFactors, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ Real.exp 12 := by
  classical
  set S : Finset ℕ := (Finset.range (X + 1)).filter (fun e => Odd e ∧ Squarefree e) with hS
  set Ps : Finset ℕ := ((Finset.range (X + 1)).filter (fun p => p.Prime)).filter
    (fun p => p ≠ 2) with hPs
  have ha : ∀ p ∈ Ps, (0 : ℝ) ≤ (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    have hp' : p ∈ ((Finset.range (X + 1)).filter (fun p => p.Prime)) := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := (Finset.mem_filter.mp hp').2
    have hpne2 : p ≠ 2 := (Finset.mem_filter.mp hp).2
    have hp3 : 3 ≤ p := by
      have h2 := hpprime.two_le
      omega
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 2) := by nlinarith
    positivity
  have hinj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.primeFactors = e₂.primeFactors → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ heq
    have hs₁ : Squarefree e₁ := ((Finset.mem_filter.mp h₁).2).2
    have hs₂ : Squarefree e₂ := ((Finset.mem_filter.mp h₂).2).2
    rw [← Nat.prod_primeFactors_of_squarefree hs₁,
      ← Nat.prod_primeFactors_of_squarefree hs₂, heq]
  have himage : ∀ t ∈ S.image (fun e => e.primeFactors), t ⊆ Ps := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨e, he, rfl⟩ := ht
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpprime, hpdvd, hene⟩ := hp
    have heS := Finset.mem_filter.mp he
    have hodd : Odd e := heS.2.1
    have hne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpdvd
      exact hodd.not_two_dvd_nat hpdvd
    have hepos : 0 < e := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hpmemrange : p ∈ Finset.range (X + 1) := by
      rw [Finset.mem_range]
      have hpX : p ≤ e := Nat.le_of_dvd hepos hpdvd
      have heX : e < X + 1 := Finset.mem_range.mp heS.1
      omega
    rw [hPs, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨hpmemrange, hpprime⟩, hne2⟩
  have hsum_image : (∑ e ∈ S, ∏ p ∈ e.primeFactors,
        (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)))
      = ∑ t ∈ S.image (fun e : ℕ => e.primeFactors),
        ∏ p ∈ t, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) := by
    refine Finset.sum_bij'
      (fun e _ => e.primeFactors) (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_ ?_
    · intro e he
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    · intro t ht
      rw [Finset.mem_image] at ht
      obtain ⟨e, he, rfl⟩ := ht
      have heS := Finset.mem_filter.mp he
      have hodd : Odd e := heS.2.1
      have hsq : Squarefree e := heS.2.2
      have hprod_eq : (∏ p ∈ e.primeFactors, p) = e :=
        Nat.prod_primeFactors_of_squarefree hsq
      have hprime : ∀ p ∈ e.primeFactors, p.Prime :=
        fun p hp => (Nat.mem_primeFactors.mp hp).1
      have hgt2 : ∀ p ∈ e.primeFactors, 2 < p := by
        intro p hp
        have hpp := hprime p hp
        have hpdvd : p ∣ e := (Nat.mem_primeFactors.mp hp).2.1
        have hne2 : p ≠ 2 := by
          intro h2
          rw [h2] at hpdvd
          exact hodd.not_two_dvd_nat hpdvd
        have := hpp.two_le
        omega
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, odd_prod_primes hprime hgt2, squarefree_prod_primes hprime⟩
      rw [hprod_eq]
      exact Finset.mem_range.mp heS.1
    · intro e he
      exact Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp he).2.2
    · intro t ht
      rw [Finset.mem_image] at ht
      obtain ⟨e, he, rfl⟩ := ht
      exact Nat.primeFactors_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    · intro e he
      rfl
  rw [hsum_image]
  have hle : (∑ t ∈ S.image (fun e : ℕ => e.primeFactors),
        ∏ p ∈ t, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ ∑ t ∈ Ps.powerset,
        ∏ p ∈ t, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun t : Finset ℕ => ∏ p ∈ t, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) ?_ ?_
    · intro t ht
      exact Finset.mem_powerset.mpr (himage t ht)
    · intro t ht _
      exact Finset.prod_nonneg (fun p hp => ha p ((Finset.mem_powerset.mp ht) hp))
  refine le_trans hle ?_
  rw [← Finset.prod_one_add]
  have hfac : ∀ p ∈ Ps, (1 : ℝ) + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))
      ≤ Real.exp ((2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) := by
    intro p hp
    have h := Real.add_one_le_exp ((2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)))
    linarith
  have hnonneg : ∀ p ∈ Ps, (0 : ℝ) ≤ 1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) := by
    intro p hp
    have := ha p hp
    linarith
  have hprod : (∏ p ∈ Ps, (1 + (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))))
      ≤ ∏ p ∈ Ps, Real.exp ((2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))) :=
    Finset.prod_le_prod hnonneg hfac
  rw [← Real.exp_sum] at hprod
  refine le_trans hprod ?_
  apply Real.exp_le_exp.mpr
  have hper : ∀ p ∈ Ps, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))
      ≤ 6 / ((p : ℝ)) ^ 2 := by
    intro p hp
    have hp' : p ∈ ((Finset.range (X + 1)).filter (fun p => p.Prime)) := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := (Finset.mem_filter.mp hp').2
    have hp3 : 3 ≤ p := by
      have h2 := hpprime.two_le
      have hne2 : p ≠ 2 := (Finset.mem_filter.mp hp).2
      omega
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpRpos : (0 : ℝ) < (p : ℝ) := by linarith
    have hden : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 2) := by nlinarith
    rw [div_le_div_iff₀ hden (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)]
    nlinarith
  have hsum_le : (∑ p ∈ Ps, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ ∑ p ∈ Ps, 6 / ((p : ℝ)) ^ 2 := Finset.sum_le_sum hper
  have hpsub : Ps ⊆ Finset.range (X + 1) := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsix : (∑ p ∈ Ps, 6 / ((p : ℝ)) ^ 2)
      ≤ ∑ n ∈ Finset.range (X + 1), 6 / ((n : ℝ)) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hpsub
    intro n hn _
    positivity
  have hsix2 : (∑ n ∈ Finset.range (X + 1), 6 / ((n : ℝ)) ^ 2) ≤ 12 := by
    have h := sum_inv_sq_range_le X
    have hsplit : (∑ n ∈ Finset.range (X + 1), 6 / ((n : ℝ)) ^ 2)
        = 6 * (∑ n ∈ Finset.range (X + 1), (1 : ℝ) / ((n : ℝ)) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    rw [hsplit]
    linarith
  linarith [hsum_le, hsix, hsix2]


/-- The `(1*h)` convolution weight `g(e) = ∏_{p | e} 2/(p-2)` (for odd squarefree `e` this is
`2^omega(e)/φ₂(e)`). -/
noncomputable def phi2ConvWeight (e : ℕ) : ℝ :=
  ∏ p ∈ e.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

/-- The convergent weight `g(e)/e = ∏_{p | e} 2/(p(p-2))`. -/
noncomputable def phi2ConvWeightDiv (e : ℕ) : ℝ :=
  ∏ p ∈ e.primeFactors, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))

lemma phi2ConvWeight_nonneg (e : ℕ) : 0 ≤ phi2ConvWeight e := by
  unfold phi2ConvWeight
  apply Finset.prod_nonneg
  intro p hp
  have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hpge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
  have hnonneg : (0 : ℝ) ≤ (p : ℝ) - 2 := by linarith
  by_cases hzero : (p : ℝ) - 2 = 0
  · simp [hzero]
  · exact div_nonneg (by norm_num) (le_of_lt (lt_of_le_of_ne hnonneg (Ne.symm hzero)))

lemma phi2ConvWeightDiv_nonneg (e : ℕ) : 0 ≤ phi2ConvWeightDiv e := by
  unfold phi2ConvWeightDiv
  apply Finset.prod_nonneg
  intro p hp
  have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hpge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
  have hnonneg : (0 : ℝ) ≤ (p : ℝ) - 2 := by linarith
  by_cases hzero : (p : ℝ) - 2 = 0
  · rw [hzero]
    simp
  · have hpos : (0 : ℝ) < (p : ℝ) - 2 := lt_of_le_of_ne hnonneg (Ne.symm hzero)
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    exact div_nonneg (by norm_num) (le_of_lt (mul_pos hppos hpos))

/-- The `(1*h)` convolution identity: `d/φ₂(d) = Σ_{e | d} g(e)` for odd squarefree `d`. -/
lemma div_phi2_eq_sum_divisors {d : ℕ} (hodd : Odd d) (hsq : Squarefree d) :
    (d : ℝ) / phi2 d = ∑ e ∈ d.divisors, phi2ConvWeight e := by
  have hd0 : d ≠ 0 := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hdprod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    simpa only [Nat.cast_prod] using
      congrArg (fun n : ℕ => (n : ℝ))
        (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hstep1 : (d : ℝ) / phi2 d = ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 2)) := by
    rw [hdprod, phi2]
    exact (Finset.prod_div_distrib (s := d.primeFactors) (f := fun p : ℕ => (p : ℝ))
      (g := fun p : ℕ => (p : ℝ) - 2)).symm
  have hstep2 : ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 2))
      = ∏ p ∈ d.primeFactors, (1 + 2 / ((p : ℝ) - 2)) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    have hpne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpd
      exact hodd.not_two_dvd_nat hpd
    have hne : (p : ℝ) - 2 ≠ 0 := by
      intro h
      have hpe : (p : ℝ) = 2 := by linarith
      exact hpne2 (by exact_mod_cast hpe)
    field_simp
    ring
  have hstep3 : ∏ p ∈ d.primeFactors, (1 + 2 / ((p : ℝ) - 2))
      = ∑ t ∈ (d.primeFactors).powerset, ∏ p ∈ t, (2 : ℝ) / ((p : ℝ) - 2) :=
    Finset.prod_one_add (s := d.primeFactors) (f := fun p : ℕ => (2 : ℝ) / ((p : ℝ) - 2))
  have hbij : (∑ t ∈ (d.primeFactors).powerset, ∏ p ∈ t, (2 : ℝ) / ((p : ℝ) - 2))
      = ∑ e ∈ d.divisors, phi2ConvWeight e := by
    refine Finset.sum_bij'
      (fun t _ => ∏ p ∈ t, p) (fun e _ => e.primeFactors) ?_ ?_ ?_ ?_ ?_
    · -- image in divisors
      intro t ht
      rw [Finset.mem_powerset] at ht
      have htvd : (∏ p ∈ t, p) ∣ d := by
        have h1 : (∏ p ∈ t, p) ∣ ∏ p ∈ d.primeFactors, p :=
          Finset.prod_dvd_prod_of_subset t d.primeFactors (fun p => p) ht
        rwa [Nat.prod_primeFactors_of_squarefree hsq] at h1
      rw [Nat.mem_divisors]
      exact ⟨htvd, hd0⟩
    · -- image in powerset
      intro e he
      rw [Nat.mem_divisors] at he
      rw [Finset.mem_powerset]
      intro p hp
      have hpnd := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hpnd.1, dvd_trans hpnd.2.1 he.1, hd0⟩
    · -- left inverse
      intro t ht
      rw [Finset.mem_powerset] at ht
      exact Nat.primeFactors_prod (fun p hp => hprime p (ht hp))
    · -- right inverse
      intro e he
      rw [Nat.mem_divisors] at he
      exact Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd he.1 hsq)
    · -- values agree
      intro t ht
      rw [Finset.mem_powerset] at ht
      simp only [phi2ConvWeight]
      rw [Nat.primeFactors_prod (fun p hp => hprime p (ht hp))]
  calc (d : ℝ) / phi2 d = ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 2)) := hstep1
    _ = ∏ p ∈ d.primeFactors, (1 + 2 / ((p : ℝ) - 2)) := hstep2
    _ = ∑ t ∈ (d.primeFactors).powerset, ∏ p ∈ t, (2 : ℝ) / ((p : ℝ) - 2) := hstep3
    _ = ∑ e ∈ d.divisors, phi2ConvWeight e := hbij

/-- Number of multiples of `e` in `[0, X]` is at most `X / e + 1`. -/
lemma card_multiples_le (X e : ℕ) :
    ((Finset.range (X + 1)).filter (fun d => e ∣ d)).card ≤ X / e + 1 := by
  classical
  rcases Nat.eq_zero_or_pos e with he0 | hepos
  · subst he0
    have hsing : (Finset.range (X + 1)).filter (fun d => (0 : ℕ) ∣ d) = {0} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        exact zero_dvd_iff.mp h
      · intro h
        subst h
        exact ⟨Nat.succ_pos X, dvd_zero 0⟩
    rw [hsing, Finset.card_singleton]
    omega
  · set s : Finset ℕ := (Finset.range (X + 1)).filter (fun d => e ∣ d) with hs
    have hsub : s ⊆ (Finset.range (X / e + 1)).image (fun t => e * t) := by
      intro d hd
      obtain ⟨hdX, hedvd⟩ := Finset.mem_filter.mp hd
      obtain ⟨t, ht⟩ := hedvd
      rw [Finset.mem_image]
      refine ⟨t, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hdX' : d < X + 1 := Finset.mem_range.mp hdX
        rw [ht] at hdX'
        have htle : t ≤ X / e := by
          rw [Nat.le_div_iff_mul_le hepos]
          have h' : e * t ≤ X := by omega
          rwa [mul_comm e t] at h'
        exact Nat.lt_succ_of_le htle
      · exact ht.symm
    calc s.card ≤ ((Finset.range (X / e + 1)).image (fun t => e * t)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (X / e + 1)).card := Finset.card_image_le
      _ = X / e + 1 := Finset.card_range _

/-- For odd squarefree `e >= 1`: `e * (g(e)/e) = g(e)`. -/
lemma convWeight_mul_div {e : ℕ} (he : 1 ≤ e) (hsq : Squarefree e) :
    (e : ℝ) * phi2ConvWeightDiv e = phi2ConvWeight e := by
  have hprod : (e : ℝ) = ∏ p ∈ e.primeFactors, (p : ℝ) := by
    simpa only [Nat.cast_prod] using
      congrArg (fun n : ℕ => (n : ℝ))
        (Nat.prod_primeFactors_of_squarefree hsq).symm
  nth_rewrite 1 [hprod]
  unfold phi2ConvWeightDiv phi2ConvWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  by_cases h2 : p = 2
  · subst h2
    norm_num
  · have hp3 : 3 ≤ p := by
      have h2le := hprime.two_le
      omega
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hden : (p : ℝ) * ((p : ℝ) - 2) ≠ 0 := by nlinarith
    have hden2 : (p : ℝ) - 2 ≠ 0 := by nlinarith
    field_simp

lemma sum_convWeightDiv_le (X : ℕ) :
    (∑ e ∈ (Finset.range (X + 1)).filter (fun e => Odd e ∧ Squarefree e),
        phi2ConvWeightDiv e) ≤ Real.exp 12 := by
  simpa [phi2ConvWeightDiv] using sum_geometric_weight_le X

lemma sum_convWeight_le (X : ℕ) :
    (∑ e ∈ (Finset.range (X + 1)).filter (fun e => Odd e ∧ Squarefree e),
        phi2ConvWeight e) ≤ (X : ℝ) * Real.exp 12 := by
  set S' : Finset ℕ := (Finset.range (X + 1)).filter (fun e => Odd e ∧ Squarefree e) with hS'
  have hterm : ∀ e ∈ S', phi2ConvWeight e ≤ (X : ℝ) * phi2ConvWeightDiv e := by
    intro e he
    have heS := Finset.mem_filter.mp he
    have hlt : e < X + 1 := Finset.mem_range.mp heS.1
    have hodd : Odd e := heS.2.1
    have hsq : Squarefree e := heS.2.2
    have he1 : 1 ≤ e := by
      rcases hodd with ⟨k, hk⟩
      omega
    have heX : (e : ℝ) ≤ (X : ℝ) := by
      have : e ≤ X := by omega
      exact_mod_cast this
    have hconv := convWeight_mul_div he1 hsq
    have hGnn : (0 : ℝ) ≤ phi2ConvWeightDiv e := phi2ConvWeightDiv_nonneg e
    calc phi2ConvWeight e = (e : ℝ) * phi2ConvWeightDiv e := hconv.symm
      _ ≤ (X : ℝ) * phi2ConvWeightDiv e := mul_le_mul_of_nonneg_right heX hGnn
  calc (∑ e ∈ S', phi2ConvWeight e)
      ≤ ∑ e ∈ S', (X : ℝ) * phi2ConvWeightDiv e := Finset.sum_le_sum hterm
    _ = (X : ℝ) * (∑ e ∈ S', phi2ConvWeightDiv e) := by
        rw [Finset.mul_sum]
    _ ≤ (X : ℝ) * Real.exp 12 := by
        apply mul_le_mul_of_nonneg_left (sum_convWeightDiv_le X)
        positivity

/-- **Linear bounded mean**: `Σ_{d ≤ X, odd, squarefree} d/φ₂(d) ≤ C(X+1)` with an absolute
constant.  Proof: `d/φ₂(d) = Σ_{e|d} g(e)` (`(1*h)` convolution), swap the two sums, and use the
convergent weight bound `Σ_{e odd squarefree} g(e)/e ≤ exp 12` (round 62) together with
`g(e) = e·(g(e)/e) ≤ X·(g(e)/e)` for `e ≤ X`. -/
lemma sum_div_phi2_le_linear : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
    (∑ d ∈ (Finset.range (X + 1)).filter (fun d => Odd d ∧ Squarefree d),
        (d : ℝ) / (phi2 d))
      ≤ C * ((X : ℝ) + 1) := by
  refine ⟨2 * Real.exp 12 + 2, by positivity, fun X => ?_⟩
  set S : Finset ℕ := (Finset.range (X + 1)).filter (fun d => Odd d ∧ Squarefree d) with hS
  have hstep1 : (∑ d ∈ S, (d : ℝ) / (phi2 d))
      = ∑ d ∈ S, ∑ e ∈ Finset.range (X + 1),
          (if e ∣ d then phi2ConvWeight e else 0) := by
    apply Finset.sum_congr rfl
    intro d hd
    have hdS := Finset.mem_filter.mp hd
    have hodd : Odd d := hdS.2.1
    have hsq : Squarefree d := hdS.2.2
    have hd0 : d ≠ 0 := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hsub1 : (∑ e ∈ d.divisors, phi2ConvWeight e)
        = ∑ e ∈ d.divisors, (if e ∣ d then phi2ConvWeight e else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [if_pos (Nat.mem_divisors.mp he).1]
    rw [div_phi2_eq_sum_divisors hodd hsq, hsub1]
    refine Finset.sum_subset (s₁ := d.divisors) (s₂ := Finset.range (X + 1))
      (f := fun e => if e ∣ d then phi2ConvWeight e else 0) ?_ ?_
    · intro e he
      rw [Finset.mem_range]
      have he' : e ≤ d := Nat.divisor_le he
      have hdX : d < X + 1 := Finset.mem_range.mp hdS.1
      omega
    · intro e _ hne
      rw [if_neg]
      intro h
      exact hne (Nat.mem_divisors.mpr ⟨h, hd0⟩)
  rw [hstep1, Finset.sum_comm]
  have hterm : ∀ e ∈ Finset.range (X + 1),
      (∑ d ∈ S, (if e ∣ d then phi2ConvWeight e else 0))
        ≤ (if e ∈ S then phi2ConvWeight e * (((X / e : ℕ) : ℝ) + 1) else 0) := by
    intro e he
    by_cases heS : e ∈ S
    · rw [if_pos heS]
      have hinner : (∑ d ∈ S, (if e ∣ d then phi2ConvWeight e else 0))
          = phi2ConvWeight e * ((((S.filter (fun d => e ∣ d)).card : ℕ) : ℝ)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hinner]
      have hcard : (((S.filter (fun d => e ∣ d)).card : ℕ) : ℝ)
          ≤ (((X / e : ℕ) : ℝ)) + 1 := by
        have hcard' : (S.filter (fun d => e ∣ d)).card ≤ X / e + 1 := by
          have hsub : S.filter (fun d => e ∣ d)
              ⊆ (Finset.range (X + 1)).filter (fun d => e ∣ d) := by
            intro d hd
            rw [Finset.mem_filter] at hd ⊢
            exact ⟨(by rw [hS] at hd; exact (Finset.mem_filter.mp hd.1).1), hd.2⟩
          exact le_trans (Finset.card_le_card hsub) (card_multiples_le X e)
        exact_mod_cast hcard'
      exact mul_le_mul_of_nonneg_left hcard (phi2ConvWeight_nonneg e)
    · rw [if_neg heS]
      have hzero : (∑ d ∈ S, (if e ∣ d then phi2ConvWeight e else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        rw [if_neg]
        intro hdvd
        have hdS := Finset.mem_filter.mp hd
        have hodd : Odd d := hdS.2.1
        have hsq : Squarefree d := hdS.2.2
        have hodd_e : Odd e := by
          by_contra hno
          have hev : Even e := Nat.not_odd_iff_even.mp hno
          have h2e : 2 ∣ e := even_iff_two_dvd.mp hev
          exact hodd.not_two_dvd_nat (dvd_trans h2e hdvd)
        have hsq_e : Squarefree e := Squarefree.squarefree_of_dvd hdvd hsq
        have herange : e ∈ Finset.range (X + 1) := by
          rw [Finset.mem_range]
          have hdpos : 0 < d := by
            rcases hodd with ⟨k, hk⟩
            omega
          have hed : e ≤ d := Nat.le_of_dvd hdpos hdvd
          have hdX : d < X + 1 := Finset.mem_range.mp hdS.1
          omega
        exact heS (by rw [hS]; exact Finset.mem_filter.mpr ⟨herange, hodd_e, hsq_e⟩)
      rw [hzero]
  have hswap : (∑ e ∈ Finset.range (X + 1),
        ∑ d ∈ S, (if e ∣ d then phi2ConvWeight e else 0))
      ≤ ∑ e ∈ Finset.range (X + 1),
          (if e ∈ S then phi2ConvWeight e * (((X / e : ℕ) : ℝ) + 1) else 0) :=
    Finset.sum_le_sum hterm
  have hfilter : (∑ e ∈ Finset.range (X + 1),
        (if e ∈ S then phi2ConvWeight e * (((X / e : ℕ) : ℝ) + 1) else 0))
      = ∑ e ∈ S, phi2ConvWeight e * (((X / e : ℕ) : ℝ) + 1) := by
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨-, heS⟩
      exact heS
    · intro heS
      exact ⟨(by rw [hS] at heS; exact (Finset.mem_filter.mp heS).1), heS⟩
  have hsplit : (∑ e ∈ S, phi2ConvWeight e * (((X / e : ℕ) : ℝ) + 1))
      = (∑ e ∈ S, phi2ConvWeight e * (((X / e : ℕ) : ℝ)))
        + ∑ e ∈ S, phi2ConvWeight e := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hpart1 : (∑ e ∈ S, phi2ConvWeight e * (((X / e : ℕ) : ℝ)))
      ≤ (X : ℝ) * Real.exp 12 := by
    have hterm1 : ∀ e ∈ S,
        phi2ConvWeight e * (((X / e : ℕ) : ℝ)) ≤ (X : ℝ) * phi2ConvWeightDiv e := by
      intro e he
      have heS := Finset.mem_filter.mp he
      have hodd : Odd e := heS.2.1
      have hsq : Squarefree e := heS.2.2
      have he1 : 1 ≤ e := by
        rcases hodd with ⟨k, hk⟩
        omega
      have heposR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
      have hdivle : (((X / e : ℕ) : ℝ)) ≤ (X : ℝ) / (e : ℝ) := by
        have h := Nat.div_mul_le_self X e
        have hR : (((X / e : ℕ) : ℝ)) * (e : ℝ) ≤ (X : ℝ) := by exact_mod_cast h
        rw [le_div_iff₀ heposR]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdivle (phi2ConvWeight_nonneg e)
      have hconv := convWeight_mul_div he1 hsq
      calc phi2ConvWeight e * (((X / e : ℕ) : ℝ))
          ≤ phi2ConvWeight e * ((X : ℝ) / (e : ℝ)) := hmul
        _ = (X : ℝ) * phi2ConvWeightDiv e := by
            rw [← hconv]
            have hkey : ∀ (c G Y : ℝ), c ≠ 0 → (c * G) * (Y / c) = Y * G := by
              intro c G Y hc
              field_simp
            exact hkey (e : ℝ) (phi2ConvWeightDiv e) (X : ℝ) (ne_of_gt heposR)
    calc (∑ e ∈ S, phi2ConvWeight e * (((X / e : ℕ) : ℝ)))
        ≤ ∑ e ∈ S, (X : ℝ) * phi2ConvWeightDiv e := Finset.sum_le_sum hterm1
      _ = (X : ℝ) * (∑ e ∈ S, phi2ConvWeightDiv e) := by rw [Finset.mul_sum]
      _ ≤ (X : ℝ) * Real.exp 12 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := sum_convWeightDiv_le X
          rwa [← hS] at this
  have hpart2 : (∑ e ∈ S, phi2ConvWeight e) ≤ (X : ℝ) * Real.exp 12 := by
    have := sum_convWeight_le X
    rwa [← hS] at this
  calc (∑ e ∈ Finset.range (X + 1),
        ∑ d ∈ S, (if e ∣ d then phi2ConvWeight e else 0))
      ≤ ∑ e ∈ Finset.range (X + 1),
          (if e ∈ S then phi2ConvWeight e * (((X / e : ℕ) : ℝ) + 1) else 0) := hswap
    _ = ∑ e ∈ S, phi2ConvWeight e * (((X / e : ℕ) : ℝ) + 1) := hfilter
    _ = (∑ e ∈ S, phi2ConvWeight e * (((X / e : ℕ) : ℝ)))
          + ∑ e ∈ S, phi2ConvWeight e := hsplit
    _ ≤ (X : ℝ) * Real.exp 12 + (X : ℝ) * Real.exp 12 := by linarith [hpart1, hpart2]
    _ ≤ (2 * Real.exp 12 + 2) * ((X : ℝ) + 1) := by
        have hX : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
        have he12 : (0 : ℝ) < Real.exp 12 := Real.exp_pos 12
        nlinarith

/-- **Main term of Prop 17.9 with an absolute constant**: the main part of the `S`-weighted sum
is `≤ C N` (no polylog loss), using Lemma 17.9a at `m = 2d ≤ 2P` with an absolute constant and
the linear bounded mean `sum_{d≤P} d/phi2(d) ≤ C P`. -/
theorem sw_main_complete_le_linear : ∃ C : ℝ, ∀ N : ℕ,
    2 * paramP N * paramP N ≤ (N : ℝ) → 2 ≤ paramP N → (paramP N) ^ 4 ≤ (N : ℝ) →
    ‖∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
          (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N),
        (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ C * (N : ℝ) := by
  obtain ⟨CT, hCT⟩ := abs_Tterm_le_2P
  obtain ⟨Cd, hCdpos, hCd⟩ := sum_div_phi2_le_linear
  refine ⟨6 * max CT 0 * Cd, fun N hN hP2 hP4 => ?_⟩
  classical
  set Cs : Finset ℕ := ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
          (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N) with hCs
  have hPpos : (0 : ℝ) < paramP N := paramP_pos N
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hNpos : (0 : ℝ) < (N : ℝ) := by nlinarith [hN, hP1]
  have hQpos : (0 : ℝ) < paramQ N := by
    have := paramQ_ge_two N hN
    linarith
  have hcube : (paramP N) ^ 3 ≤ paramQ N := paramP_cube_le_paramQ N hP4
  have h4PQ : 4 * paramP N ≤ paramQ N := by
    have hfac : (0 : ℝ) ≤ (paramP N - 2) * (paramP N + 2) :=
      mul_nonneg (by linarith) (by linarith)
    have hprod : (0 : ℝ) ≤ paramP N * ((paramP N - 2) * (paramP N + 2)) :=
      mul_nonneg (le_of_lt hPpos) hfac
    have hPP : 4 * paramP N ≤ (paramP N) ^ 3 := by nlinarith [hprod]
    linarith [hcube]
  have hterm : ∀ d ∈ Cs,
      ‖(1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        ≤ (max CT 0) * paramQ N * (2 * ((d : ℝ) / (phi2 d : ℝ))) := by
    intro d hd
    have hd1 := Finset.mem_filter.mp hd
    have h2d2P : ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N := hd1.2
    have hodd : Odd d := (Finset.mem_filter.mp hd1.1).2.1
    have hdpos : 1 ≤ d := by
      rcases hodd with ⟨k, hk⟩
      omega
    have h2d1 : 1 ≤ 2 * d := by omega
    have hQ2m : 2 * ((2 * d : ℕ) : ℝ) ≤ paramQ N := by
      have h2 : 2 * ((2 * d : ℕ) : ℝ) ≤ 4 * paramP N := by linarith
      linarith
    have hT := hCT N (2 * d) (-(N : ℤ)) hN hP2 hP4 h2d1 hQ2m
    have hTn : |Tterm N (2 * d) (-(N : ℤ))|
        ≤ (max CT 0) * ((2 * d : ℕ) : ℝ) * paramQ N := by
      have hfac : (0 : ℝ) ≤ ((2 * d : ℕ) : ℝ) * paramQ N := by positivity
      have hle : CT * ((2 * d : ℕ) : ℝ) * paramQ N
          ≤ (max CT 0) * ((2 * d : ℕ) : ℝ) * paramQ N := by
        have h := mul_le_mul_of_nonneg_right (le_max_left CT 0) hfac
        nlinarith [h]
      linarith
    have hphi : (0 : ℝ) < phi2 d := phi2_pos hodd
    have hinvpos : (0 : ℝ) < 1 / (phi2 d : ℝ) := div_pos one_pos hphi
    calc ‖(1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        = (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))| := by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hinvpos]
      _ ≤ (1 / (phi2 d : ℝ)) * ((max CT 0) * ((2 * d : ℕ) : ℝ) * paramQ N) :=
          mul_le_mul_of_nonneg_left hTn (le_of_lt hinvpos)
      _ = (max CT 0) * paramQ N * (2 * ((d : ℝ) / (phi2 d : ℝ))) := by
          push_cast
          ring_nf
  have hsum1 : ‖∑ d ∈ Cs, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ ∑ d ∈ Cs, (max CT 0) * paramQ N * (2 * ((d : ℝ) / (phi2 d : ℝ))) := by
    calc ‖∑ d ∈ Cs, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        ≤ ∑ d ∈ Cs, ‖(1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ Cs, (max CT 0) * paramQ N * (2 * ((d : ℝ) / (phi2 d : ℝ))) :=
          Finset.sum_le_sum hterm
  have hsum2 : (∑ d ∈ Cs, (max CT 0) * paramQ N * (2 * ((d : ℝ) / (phi2 d : ℝ))))
      = 2 * (max CT 0) * paramQ N * (∑ d ∈ Cs, (d : ℝ) / (phi2 d : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  set X : ℕ := Nat.floor (paramP N) + 1 with hX
  have hsub : Cs ⊆ (Finset.range (X + 1)).filter (fun d => Odd d ∧ Squarefree d) := by
    intro d hd
    have hd1 := Finset.mem_filter.mp hd
    have h2d2P : ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N := hd1.2
    have hmem0 := Finset.mem_filter.mp hd1.1
    have hodd : Odd d := hmem0.2.1
    have hsq : Squarefree d := hmem0.2.2
    have hdP : (d : ℝ) ≤ paramP N := by
      have h2d : 2 * (d : ℝ) ≤ 2 * paramP N := by
        have h := h2d2P
        push_cast at h
        linarith
      linarith
    have hdle : d ≤ Nat.floor (paramP N) := Nat.le_floor hdP
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hodd, hsq⟩
    rw [hX]
    omega
  have hdsum : (∑ d ∈ Cs, (d : ℝ) / (phi2 d : ℝ))
      ≤ (∑ d ∈ (Finset.range (X + 1)).filter (fun d => Odd d ∧ Squarefree d),
          (d : ℝ) / (phi2 d : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => ?_)
    exact div_nonneg (by positivity) (le_of_lt (phi2_pos (Finset.mem_filter.mp hi).2.1))
  have hXle : (X : ℝ) + 1 ≤ paramP N + 2 := by
    have h1 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le hPpos.le
    rw [hX]
    push_cast
    linarith
  have hQP : paramQ N * (paramP N + 2) ≤ 3 * (N : ℝ) := by
    have hQN : paramQ N = (N : ℝ) / paramP N := by
      rw [show paramQ N = (N : ℝ) / paramP N from rfl]
    rw [hQN, div_mul_eq_mul_div, div_le_iff₀ hPpos]
    nlinarith
  have hcoef : (0 : ℝ) ≤ 2 * (max CT 0) * Cd := by
    have h1 : (0 : ℝ) ≤ max CT 0 := le_max_right CT 0
    have h2 : (0 : ℝ) ≤ Cd := le_of_lt hCdpos
    exact mul_nonneg (mul_nonneg (by norm_num) h1) h2
  have hcoef2 : (0 : ℝ) ≤ 2 * (max CT 0) * paramQ N := by
    have h1 : (0 : ℝ) ≤ max CT 0 := le_max_right CT 0
    exact mul_nonneg (mul_nonneg (by norm_num) h1) (le_of_lt hQpos)
  calc ‖∑ d ∈ Cs, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ ∑ d ∈ Cs, (max CT 0) * paramQ N * (2 * ((d : ℝ) / (phi2 d : ℝ))) := hsum1
    _ = 2 * (max CT 0) * paramQ N * (∑ d ∈ Cs, (d : ℝ) / (phi2 d : ℝ)) := hsum2
    _ ≤ 2 * (max CT 0) * paramQ N
          * (∑ d ∈ (Finset.range (X + 1)).filter (fun d => Odd d ∧ Squarefree d),
              (d : ℝ) / (phi2 d : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hdsum hcoef2
    _ ≤ 2 * (max CT 0) * paramQ N * (Cd * ((X : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hcoef2
        exact hCd X
    _ ≤ 2 * (max CT 0) * paramQ N * (Cd * (paramP N + 2)) := by
        apply mul_le_mul_of_nonneg_left _ hcoef2
        exact mul_le_mul_of_nonneg_left hXle (le_of_lt hCdpos)
    _ = (2 * (max CT 0) * Cd) * (paramQ N * (paramP N + 2)) := by ring
    _ ≤ (2 * (max CT 0) * Cd) * (3 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hQP hcoef
    _ = 6 * max CT 0 * Cd * (N : ℝ) := by ring



/-- For `d ≥ 1`: the non-`k = 0` part of `T_{2d}(-N)` is bounded by
`4(P+1)P(N/d+1)` (from `|kappa(k)| ≤ 2(P+1)/Q` and the number of multiples). -/
lemma Tterm_two_mul_nonzero_le (N d : ℕ) (hd : 1 ≤ d) (hP2 : 2 ≤ paramP N)
    (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    |Tterm N (2 * d) (-(N : ℤ)) - (if (2 * d) ∣ N then (N : ℝ) * kappa N 0 else 0)|
      ≤ 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1) := by
  have hPpos : (0 : ℝ) < paramP N := lt_of_lt_of_le zero_lt_one (paramP_ge_one N)
  have hQpos : (0 : ℝ) < paramQ N := by
    have := paramQ_gt_one N (le_of_lt hstrict)
    linarith
  have hQN : paramQ N = (N : ℝ) / paramP N := by
    rw [show paramQ N = (N : ℝ) / paramP N from rfl]
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h2 : (0 : ℝ) < 2 * paramP N * paramP N := by positivity
    linarith
  -- rewrite the class condition in `ℕ` form
  have hiff : ∀ j : ℕ, (((2 * d : ℕ) : ℤ) ∣ ((j : ℤ) - (N : ℤ) - (-(N : ℤ)))) ↔ (2 * d) ∣ j := by
    intro j
    have hz : ((j : ℤ) - (N : ℤ) - (-(N : ℤ))) = (j : ℤ) := by ring
    rw [hz]
    constructor
    · intro hh
      exact_mod_cast hh
    · intro hh
      exact_mod_cast hh
  have hT : Tterm N (2 * d) (-(N : ℤ))
      = ∑ j ∈ Finset.range (2 * N + 1),
          (if (2 * d) ∣ j
            then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
              kappa N ((j : ℤ) - (N : ℤ)) else 0) := by
    unfold Tterm
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (2 * d) ∣ j
    · rw [if_pos (hiff j |>.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (hiff j |>.mp hc)), if_neg h]
  -- bound the erased sum
  have hM : (0 : ℝ) ≤ 2 * (N : ℝ) * (2 / paramQ N * (paramP N + 1)) := by positivity
  have hterm : ∀ j ∈ (Finset.range (2 * N + 1)).erase N,
      ‖(if (2 * d) ∣ j
        then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
          kappa N ((j : ℤ) - (N : ℤ)) else 0)‖
        ≤ (if (2 * d) ∣ j then 2 * (N : ℝ) * (2 / paramQ N * (paramP N + 1)) else 0) := by
    intro j hj
    rw [Finset.mem_erase] at hj
    by_cases hc : (2 * d) ∣ j
    · rw [if_pos hc, if_pos hc, norm_mul]
      have hkz : ((j : ℤ) - (N : ℤ)) ≠ 0 := by
        intro h
        apply hj.1
        have : (j : ℤ) = (N : ℤ) := by linarith [h]
        exact_mod_cast this
      have hkap := abs_kappa_le_two_P_div_Q N ((j : ℤ) - (N : ℤ)) hkz hstrict
      have hjk : ‖(((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))))‖ ≤ 2 * (N : ℝ) := by
        rw [Real.norm_eq_abs]
        have hjle : j ≤ 2 * N := by have := Finset.mem_range.mp hj.2; omega
        have hkR : (((j : ℤ) - (N : ℤ) : ℝ)) = (j : ℝ) - (N : ℝ) := by
          push_cast
          ring
        rw [hkR, abs_le]
        constructor
        · have : (0 : ℝ) ≤ (j : ℝ) := by positivity
          linarith
        · have : (j : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hjle
          linarith
      exact mul_le_mul hjk hkap (norm_nonneg _) (by positivity)
    · rw [if_neg hc, if_neg hc, norm_zero]
  have hcard : ((((Finset.range (2 * N + 1)).erase N).filter (fun j => (2 * d) ∣ j)).card : ℝ)
      ≤ (N : ℝ) / (d : ℝ) + 1 := by
    have hA : (((Finset.range (2 * N + 1)).erase N).filter (fun j => (2 * d) ∣ j)).card
        ≤ ((Finset.range (2 * N + 1)).filter (fun j => (2 * d) ∣ j)).card := by
      apply Finset.card_le_card
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_filter]
      exact ⟨(Finset.mem_erase.mp hj.1).2, hj.2⟩
    have hB : ((Finset.range (N / d + 1)).card) = N / d + 1 := Finset.card_range _
    have hcast : ((N / d + 1 : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) + 1 := by
      have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
      push_cast
      linarith
    exact le_trans (by exact_mod_cast le_trans hA (card_multiples_two_mul_le N d hd)) hcast
  have hsumfin : |∑ j ∈ (Finset.range (2 * N + 1)).erase N,
      (if (2 * d) ∣ j
        then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
          kappa N ((j : ℤ) - (N : ℤ)) else 0)|
      ≤ 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1) := by
    calc ‖∑ j ∈ (Finset.range (2 * N + 1)).erase N,
          (if (2 * d) ∣ j
            then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
              kappa N ((j : ℤ) - (N : ℤ)) else 0)‖
        ≤ ∑ j ∈ (Finset.range (2 * N + 1)).erase N,
            (if (2 * d) ∣ j then 2 * (N : ℝ) * (2 / paramQ N * (paramP N + 1)) else 0) :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
      _ = ((((Finset.range (2 * N + 1)).erase N).filter (fun j => (2 * d) ∣ j)).card : ℝ)
            * (2 * (N : ℝ) * (2 / paramQ N * (paramP N + 1))) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) / (d : ℝ) + 1) * (2 * (N : ℝ) * (2 / paramQ N * (paramP N + 1))) := by
          apply mul_le_mul_of_nonneg_right hcard hM
      _ = 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1) := by
          rw [hQN]
          field_simp
          ring
  have hNmem : N ∈ Finset.range (2 * N + 1) := by
    rw [Finset.mem_range]
    omega
  have hsub : Tterm N (2 * d) (-(N : ℤ))
        - (if (2 * d) ∣ N then (N : ℝ) * kappa N 0 else 0)
      = ∑ j ∈ (Finset.range (2 * N + 1)).erase N,
          (if (2 * d) ∣ j
            then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
              kappa N ((j : ℤ) - (N : ℤ)) else 0) := by
    rw [hT, ← Finset.add_sum_erase (Finset.range (2 * N + 1))
      (fun j => (if (2 * d) ∣ j
        then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) *
          kappa N ((j : ℤ) - (N : ℤ)) else 0)) hNmem]
    by_cases hc : (2 * d) ∣ N
    · rw [if_pos hc, if_pos hc]
      have h1 : ((N : ℝ) + (((N : ℤ) - (N : ℤ) : ℝ))) = (N : ℝ) := by
        push_cast
        ring
      have h2 : ((N : ℤ) - (N : ℤ)) = (0 : ℤ) := by ring
      rw [h1, h2]
      ring
    · rw [if_neg hc, if_neg hc, sub_zero, zero_add]
  rw [hsub]
  exact hsumfin


/-- `(log x)^6 <= 12^6 * sqrt x` for `x >= 1`. -/
lemma log_pow_six_le_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 6 ≤ (12 : ℝ) ^ 6 * Real.sqrt x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlog : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ 12 * x ^ ((1 : ℝ) / 12) := by
    have h := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 1 / 12)
    have h12 : x ^ ((1 : ℝ) / 12) / (1 / 12) = 12 * x ^ ((1 : ℝ) / 12) := by
      field_simp
    linarith [h]
  have h2 : (Real.log x) ^ 6 ≤ (12 * x ^ ((1 : ℝ) / 12)) ^ 6 :=
    pow_le_pow_left₀ hlog h1 6
  have h3 : (12 * x ^ ((1 : ℝ) / 12)) ^ 6 = (12 : ℝ) ^ 6 * Real.sqrt x := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 12)) 6]
    rw [← Real.rpow_mul hx0]
    have h16 : ((1 : ℝ) / 12) * ((6 : ℕ) : ℝ) = 1 / 2 := by norm_num
    rw [h16, ← Real.sqrt_eq_rpow]
  linarith [h2, h3]

/-- `1/(d sqrt d) <= 8 * (1/sqrt d - 1/sqrt(d+1))` for `d >= 1`. -/
lemma inv_d_pow_three_half_le (d : ℕ) (hd : 1 ≤ d) :
    1 / ((d : ℝ) * Real.sqrt (d : ℝ))
      ≤ 8 * (1 / Real.sqrt (d : ℝ) - 1 / Real.sqrt ((d : ℝ) + 1)) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  set s : ℝ := Real.sqrt (d : ℝ) with hs
  set t : ℝ := Real.sqrt ((d : ℝ) + 1) with ht
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hdpos
  have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = (d : ℝ) := by rw [hs]; exact Real.sq_sqrt (le_of_lt hdpos)
  have ht2 : t ^ 2 = (d : ℝ) + 1 := by rw [ht]; exact Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := by
    have h : (1 : ℝ) ^ 2 ≤ s ^ 2 := by rw [hs2]; linarith
    nlinarith [hs0, h]
  have htle : t ≤ s + 1 := by
    have h : ((d : ℝ) + 1) ≤ (s + 1) ^ 2 := by nlinarith [hs0]
    rw [ht]
    exact (Real.sqrt_le_left (x := (d : ℝ) + 1) (y := s + 1) (by linarith)).mpr h
  have hstle : s + t ≤ 2 * s + 1 := by linarith
  have hprod : t * (s + t) ≤ (s + 1) * (2 * s + 1) :=
    mul_le_mul htle hstle (by linarith) (by linarith)
  have hkey : s * (t * (s + t)) ≤ 8 * s ^ 2 * s := by
    have h1 : s * (t * (s + t)) ≤ s * ((s + 1) * (2 * s + 1)) :=
      mul_le_mul_of_nonneg_left hprod (le_of_lt hs0)
    nlinarith [h1, hs1, hs0]
  -- `1/s - 1/t = 1/(s*t*(s+t))`
  have hdiff : 1 / s - 1 / t = 1 / (s * t * (s + t)) := by
    have hmul : (t - s) * (s + t) = 1 := by nlinarith [hs2, ht2]
    have hsne : s ≠ 0 := ne_of_gt hs0
    have htne : t ≠ 0 := ne_of_gt ht0
    have hstne : s * t * (s + t) ≠ 0 := by positivity
    field_simp
    nlinarith [hmul]
  have hs2d : (d : ℝ) = s ^ 2 := hs2.symm
  rw [hdiff, hs2d]
  rw [mul_one_div]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < s ^ 2 * s)
    (by positivity : (0 : ℝ) < s * t * (s + t))]
  have hkey' : s * t * (s + t) ≤ 8 * (s ^ 2 * s) := by
    have h : s * (t * (s + t)) = s * t * (s + t) := by ring
    have h8 : 8 * (s ^ 2 * s) = 8 * s ^ 3 := by ring
    linarith [hkey, h, h8]
  linarith [hkey']

/-- Convergence: `sum_{d < X+1} (log(d+2))^6 / d^2` is bounded uniformly in `X`. -/
lemma sum_log_pow_six_div_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
    (∑ d ∈ Finset.range (X + 1), (Real.log ((d : ℝ) + 2)) ^ 6 / ((d : ℝ) ^ 2)) ≤ C := by
  refine ⟨(12 : ℝ) ^ 6 * Real.sqrt 3 * 8 + 1, by positivity, fun X => ?_⟩
  have hf0 : (Real.log (((0 : ℕ) : ℝ) + 2)) ^ 6 / (((0 : ℕ) : ℝ) ^ 2) = 0 := by
    norm_num
  rw [Finset.sum_range_succ']
  rw [hf0]
  simp only [zero_add, add_zero]
  have htele : ∀ m : ℕ,
      (∑ i ∈ Finset.range m,
          ((1 : ℝ) / Real.sqrt ((i : ℝ) + 1) - 1 / Real.sqrt ((i : ℝ) + 2)))
        = 1 - 1 / Real.sqrt ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  have hterm : ∀ i ∈ Finset.range X,
      (Real.log (((i + 1 : ℕ) : ℝ) + 2)) ^ 6 / ((((i + 1 : ℕ) : ℝ)) ^ 2)
        ≤ (12 : ℝ) ^ 6 * Real.sqrt 3 * 8
          * ((1 : ℝ) / Real.sqrt ((i : ℝ) + 1) - 1 / Real.sqrt ((i : ℝ) + 2)) := by
    intro i _
    have hx1 : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have hd : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    have hlog := log_pow_six_le_sqrt (x := ((i + 1 : ℕ) : ℝ) + 2) (by linarith)
    have hsqrt : Real.sqrt (((i + 1 : ℕ) : ℝ) + 2)
        ≤ Real.sqrt (3 * (((i + 1 : ℕ) : ℝ))) := by
      apply Real.sqrt_le_sqrt
      nlinarith [hx1]
    have hsq3 : Real.sqrt (3 * (((i + 1 : ℕ) : ℝ)))
        = Real.sqrt 3 * Real.sqrt (((i + 1 : ℕ) : ℝ)) :=
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) _
    have hlog6 : (Real.log (((i + 1 : ℕ) : ℝ) + 2)) ^ 6
        ≤ (12 : ℝ) ^ 6 * (Real.sqrt 3 * Real.sqrt (((i + 1 : ℕ) : ℝ))) := by
      calc (Real.log (((i + 1 : ℕ) : ℝ) + 2)) ^ 6
          ≤ (12 : ℝ) ^ 6 * Real.sqrt (((i + 1 : ℕ) : ℝ) + 2) := hlog
        _ ≤ (12 : ℝ) ^ 6 * Real.sqrt (3 * (((i + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt (by positivity)
        _ = (12 : ℝ) ^ 6 * (Real.sqrt 3 * Real.sqrt (((i + 1 : ℕ) : ℝ))) := by
            rw [hsq3]
    have hdpos : (0 : ℝ) < ((((i + 1 : ℕ) : ℝ)) ^ 2) := by positivity
    have hdiv : (Real.log (((i + 1 : ℕ) : ℝ) + 2)) ^ 6 / ((((i + 1 : ℕ) : ℝ)) ^ 2)
        ≤ ((12 : ℝ) ^ 6 * (Real.sqrt 3 * Real.sqrt (((i + 1 : ℕ) : ℝ))))
          / ((((i + 1 : ℕ) : ℝ)) ^ 2) :=
      div_le_div_of_nonneg_right hlog6 (le_of_lt hdpos)
    have heq : ((12 : ℝ) ^ 6 * (Real.sqrt 3 * Real.sqrt (((i + 1 : ℕ) : ℝ))))
          / ((((i + 1 : ℕ) : ℝ)) ^ 2)
        = (12 : ℝ) ^ 6 * Real.sqrt 3
          * (1 / ((((i + 1 : ℕ) : ℝ)) * Real.sqrt (((i + 1 : ℕ) : ℝ)))) := by
      have hne : ((((i + 1 : ℕ) : ℝ))) ≠ 0 := by positivity
      have hsne : Real.sqrt ((((i + 1 : ℕ) : ℝ))) ≠ 0 := by
        have : (0 : ℝ) < (((i + 1 : ℕ) : ℝ)) := by positivity
        exact ne_of_gt (Real.sqrt_pos.mpr this)
      field_simp
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (((i + 1 : ℕ) : ℝ)))]
    have hinv := inv_d_pow_three_half_le (i + 1) (by omega)
    calc (Real.log (((i + 1 : ℕ) : ℝ) + 2)) ^ 6 / ((((i + 1 : ℕ) : ℝ)) ^ 2)
        ≤ ((12 : ℝ) ^ 6 * (Real.sqrt 3 * Real.sqrt (((i + 1 : ℕ) : ℝ))))
          / ((((i + 1 : ℕ) : ℝ)) ^ 2) := hdiv
      _ = (12 : ℝ) ^ 6 * Real.sqrt 3
          * (1 / ((((i + 1 : ℕ) : ℝ)) * Real.sqrt (((i + 1 : ℕ) : ℝ)))) := heq
      _ ≤ (12 : ℝ) ^ 6 * Real.sqrt 3
          * (8 * (1 / Real.sqrt (((i + 1 : ℕ) : ℝ))
            - 1 / Real.sqrt ((((i + 1 : ℕ) : ℝ)) + 1))) := by
          apply mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (12 : ℝ) ^ 6 * Real.sqrt 3 * 8
          * ((1 : ℝ) / Real.sqrt ((i : ℝ) + 1) - 1 / Real.sqrt ((i : ℝ) + 2)) := by
          have hi1 : ((((i + 1 : ℕ) : ℝ))) = (i : ℝ) + 1 := by push_cast; ring
          rw [hi1]
          ring
  have hsum : (∑ i ∈ Finset.range X,
        (Real.log (((i + 1 : ℕ) : ℝ) + 2)) ^ 6 / ((((i + 1 : ℕ) : ℝ)) ^ 2))
      ≤ ∑ i ∈ Finset.range X,
        ((12 : ℝ) ^ 6 * Real.sqrt 3 * 8
          * ((1 : ℝ) / Real.sqrt ((i : ℝ) + 1) - 1 / Real.sqrt ((i : ℝ) + 2))) :=
    Finset.sum_le_sum hterm
  have hfin : (∑ i ∈ Finset.range X,
        ((12 : ℝ) ^ 6 * Real.sqrt 3 * 8
          * ((1 : ℝ) / Real.sqrt ((i : ℝ) + 1) - 1 / Real.sqrt ((i : ℝ) + 2))))
      ≤ (12 : ℝ) ^ 6 * Real.sqrt 3 * 8 + 1 := by
    rw [← Finset.mul_sum, htele X]
    have h1 : (0 : ℝ) ≤ 1 / Real.sqrt ((X : ℝ) + 1) := by positivity
    have h2 : (0 : ℝ) ≤ (12 : ℝ) ^ 6 * Real.sqrt 3 * 8 := by positivity
    nlinarith [h1, h2]
  linarith [hsum, hfin]


/-- `Σ_{p | N} 1/p ≤ C (log log log N + 1)` (Mertens' second theorem + splitting at `log N`). -/
lemma sum_inv_primeFactors_le_logloglog_self :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ))
        ≤ C * (Real.log (Real.log (Real.log (N : ℝ))) + 1) := by
  obtain ⟨Cm, hCmpos, Nm, hCm⟩ := mertens_second_nat
  refine ⟨Cm + 2, by positivity,
    max (max Nm 3) (Nat.ceil (Real.exp ((max Nm 3 : ℕ) : ℝ)) + 10), fun N hN => ?_⟩
  have hA : max Nm 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNm : Nm ≤ N := le_trans (le_max_left Nm 3) hA
  have hN3 : 3 ≤ N := le_trans (le_max_right Nm 3) hA
  have hNexp : Nat.ceil (Real.exp ((max Nm 3 : ℕ) : ℝ)) ≤ N :=
    le_trans (Nat.le_add_right _ 10) (le_trans (le_max_right _ _) hN)
  have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  -- `log N >= max Nm 2`
  have hexp_le : Real.exp (((max Nm 3 : ℕ) : ℝ)) ≤ (N : ℝ) := by
    calc Real.exp (((max Nm 3 : ℕ) : ℝ)) ≤ (Nat.ceil (Real.exp (((max Nm 3 : ℕ) : ℝ))) : ℝ) :=
          Nat.le_ceil _
      _ ≤ (N : ℝ) := by exact_mod_cast hNexp
  have hlog_ge : (((max Nm 3 : ℕ) : ℝ)) ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  set Y : ℕ := Nat.floor (Real.log (N : ℝ)) with hY
  have hYm : Nm ≤ Y := by
    rw [hY]
    exact Nat.le_floor (le_trans (by exact_mod_cast le_max_left Nm 3 : (Nm : ℝ) ≤ ((max Nm 3 : ℕ) : ℝ)) hlog_ge)
  have hY2 : 2 ≤ Y := by
    rw [hY]
    apply Nat.le_floor
    have h2 : ((2 : ℕ) : ℝ) ≤ ((max Nm 3 : ℕ) : ℝ) := by
      exact_mod_cast (le_trans (by norm_num : 2 ≤ 3) (le_max_right Nm 3))
    linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hYle : (Y : ℝ) ≤ Real.log (N : ℝ) := by
    rw [hY]; exact Nat.floor_le (by linarith)
  have hYlt : (Y : ℝ) + 1 > Real.log (N : ℝ) := by
    rw [hY]; exact Nat.lt_floor_add_one _
  -- split the sum at `Y`
  have hsplit : (∑ p ∈ N.primeFactors, (1 : ℝ) / (p : ℝ))
      = (∑ p ∈ N.primeFactors.filter (fun p => p ≤ Y), (1 : ℝ) / (p : ℝ))
        + (∑ p ∈ N.primeFactors.filter (fun p => Y < p), (1 : ℝ) / (p : ℝ)) := by
    have hset : N.primeFactors.filter (fun p => Y < p)
        = N.primeFactors.filter (fun p => ¬ p ≤ Y) := by
      ext p
      simp only [Finset.mem_filter, not_le]
    rw [hset, ← Finset.sum_filter_add_sum_filter_not (s := N.primeFactors) (p := fun p => p ≤ Y)]
  -- small primes: at most all primes `<= Y`
  have hS1 : (∑ p ∈ N.primeFactors.filter (fun p => p ≤ Y), (1 : ℝ) / (p : ℝ))
      ≤ (Cm + Real.log (Real.log (Y : ℝ))) := by
    have hsub : N.primeFactors.filter (fun p => p ≤ Y)
        ⊆ (Finset.range (Y + 1)).filter (fun p => p.Prime) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      obtain ⟨hpF, hpY⟩ := hp
      obtain ⟨hprime, hpdvd, -⟩ := Nat.mem_primeFactors.mp hpF
      exact ⟨Finset.mem_range.mpr (by omega), hprime⟩
    have hle : (∑ p ∈ N.primeFactors.filter (fun p => p ≤ Y), (1 : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ (Finset.range (Y + 1)).filter (fun p => p.Prime), (1 : ℝ) / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _
      positivity
    have h := hCm Y hYm
    linarith
  -- large primes: `1/p <= 1/Y` and the count is `<= log N / log(Y+1)`
  have hS2 : (∑ p ∈ N.primeFactors.filter (fun p => Y < p), (1 : ℝ) / (p : ℝ))
      ≤ 2 := by
    have hterm : ∀ p ∈ N.primeFactors.filter (fun p => Y < p),
        (1 : ℝ) / (p : ℝ) ≤ 1 / (Y : ℝ) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨-, hpY⟩ := hp
      have hpR : (Y : ℝ) < (p : ℝ) := by exact_mod_cast hpY
      have hpYpos : (0 : ℝ) < (Y : ℝ) := hYpos
      have hppos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [div_le_div_iff₀ hppos hpYpos]
      nlinarith
    have hsum1 : (∑ p ∈ N.primeFactors.filter (fun p => Y < p), (1 : ℝ) / (p : ℝ))
        ≤ ((N.primeFactors.filter (fun p => Y < p)).card : ℝ) * (1 / (Y : ℝ)) := by
      calc (∑ p ∈ N.primeFactors.filter (fun p => Y < p), (1 : ℝ) / (p : ℝ))
          ≤ ∑ _p ∈ N.primeFactors.filter (fun p => Y < p), (1 / (Y : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((N.primeFactors.filter (fun p => Y < p)).card : ℝ) * (1 / (Y : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    -- count bound
    set T := N.primeFactors.filter (fun p => Y < p) with hT
    have hsub : T ⊆ N.primeFactors := Finset.filter_subset _ _
    have hprod_dvd : (∏ p ∈ T, p) ∣ N :=
      (Finset.prod_dvd_prod_of_subset T N.primeFactors (fun p => p) hsub).trans
        (Nat.prod_primeFactors_dvd N)
    have hprod_le : (∏ p ∈ T, p) ≤ N := Nat.le_of_dvd (by omega : 0 < N) hprod_dvd
    have hbig : ((Y : ℝ) + 1) ^ T.card ≤ (∏ p ∈ T, (p : ℝ)) := by
      have hconst : ((Y : ℝ) + 1) ^ T.card = ∏ p ∈ T, ((Y : ℝ) + 1) := by
        rw [Finset.prod_const]
      rw [hconst]
      apply Finset.prod_le_prod
      · intro p _
        positivity
      · intro p hp
        rw [Finset.mem_filter] at hp
        have hpY : Y < p := hp.2
        have : (Y : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpY
        linarith
    have hlogpow : (T.card : ℝ) * Real.log ((Y : ℝ) + 1) ≤ Real.log (N : ℝ) := by
      have hpos : (0 : ℝ) < (Y : ℝ) + 1 := by positivity
      calc (T.card : ℝ) * Real.log ((Y : ℝ) + 1)
          = Real.log (((Y : ℝ) + 1) ^ T.card) := by rw [Real.log_pow]
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) (by
            have hprodcast : (∏ p ∈ T, (p : ℝ)) ≤ (N : ℝ) := by
              rw [show (∏ p ∈ T, (p : ℝ)) = ((∏ p ∈ T, p : ℕ) : ℝ) from
                (Nat.cast_prod _ _).symm]
              exact_mod_cast hprod_le
            exact le_trans hbig hprodcast)
    have hcard_le : ((T.card : ℝ)) ≤ Real.log (N : ℝ) / Real.log ((Y : ℝ) + 1) := by
      have hlogY : (0 : ℝ) < Real.log ((Y : ℝ) + 1) := by
        apply Real.log_pos
        have : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
        linarith
      rw [le_div_iff₀ hlogY]
      linarith [hlogpow]
    have hratio : Real.log (N : ℝ) / ((Y : ℝ) * Real.log ((Y : ℝ) + 1)) ≤ 2 := by
      have hlogY1 : (1 : ℝ) ≤ Real.log ((Y : ℝ) + 1) := by
        have h2R : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2
        have h1 : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
          have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
          rwa [Real.log_exp] at h
        have h3 : Real.log 3 ≤ Real.log ((Y : ℝ) + 1) :=
          Real.log_le_log (by norm_num) (by linarith)
        linarith
      have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y)
      have hden2 : (0 : ℝ) < (Y : ℝ) * Real.log ((Y : ℝ) + 1) := by positivity
      rw [div_le_iff₀ hden2]
      have hnum : Real.log (N : ℝ) ≤ (Y : ℝ) + 1 := le_of_lt hYlt
      have hYlog : (Y : ℝ) ≤ (Y : ℝ) * Real.log ((Y : ℝ) + 1) := by
        have h := mul_le_mul_of_nonneg_left hlogY1 (le_of_lt hYpos)
        rwa [mul_one] at h
      nlinarith [hnum, hYlog, hY1]
    calc (∑ p ∈ N.primeFactors.filter (fun p => Y < p), (1 : ℝ) / (p : ℝ))
        ≤ ((T.card : ℝ)) * (1 / (Y : ℝ)) := hsum1
      _ = ((T.card : ℝ)) / (Y : ℝ) := by ring
      _ ≤ (Real.log (N : ℝ) / Real.log ((Y : ℝ) + 1)) / (Y : ℝ) := by
          apply div_le_div_of_nonneg_right hcard_le (le_of_lt hYpos)
      _ = Real.log (N : ℝ) / ((Y : ℝ) * Real.log ((Y : ℝ) + 1)) := by
          field_simp
      _ ≤ 2 := hratio
  -- log log Y <= log log log N
  have hloglog : Real.log (Real.log (Y : ℝ))
      ≤ Real.log (Real.log (Real.log (N : ℝ))) := by
    have hYgt1 : (1 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 1 < Y)
    have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos hYgt1
    have h1 : Real.log (Y : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_le_log hYpos hYle
    exact Real.log_le_log hlogY_pos h1
  have hlog3_1 : (1 : ℝ) ≤ Real.log 3 := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
    rwa [Real.log_exp] at h
  have hlogN3 : (3 : ℝ) ≤ Real.log (N : ℝ) := le_trans (by exact_mod_cast le_max_right Nm 3) hlog_ge
  have hLLge1 : (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
    have h4 : Real.log 3 ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_le_log (by norm_num) hlogN3
    linarith
  have hLLnn : (0 : ℝ) ≤ Real.log (Real.log (Real.log (N : ℝ))) :=
    Real.log_nonneg hLLge1
  have hCmnn : (0 : ℝ) < Cm := hCmpos
  rw [hsplit]
  have hCu : (0 : ℝ) ≤ Cm * Real.log (Real.log (Real.log (N : ℝ))) :=
    mul_nonneg (le_of_lt hCmpos) hLLnn
  have hRHS : (Cm + 2) * (Real.log (Real.log (Real.log (N : ℝ))) + 1)
      = Cm * Real.log (Real.log (Real.log (N : ℝ))) + Cm
        + 2 * Real.log (Real.log (Real.log (N : ℝ))) + 2 := by ring
  rw [hRHS]
  nlinarith [hS1, hS2, hloglog, hLLnn, hCu]


/-- Uniform divisor bound: `sum_{d | N, d odd squarefree} 1/phi2(d) <= C (log log N + 2)^K`
for `N` large, with absolute `C` and `K`. -/
lemma sum_inv_phi2_dvd_le : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N →
      (∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d ∧ d ∣ N),
          1 / phi2 d)
        ≤ C * (Real.log (Real.log (N : ℝ)) + 2) ^ K := by
  obtain ⟨Cs, hCspos, Ns, hCs⟩ := sum_inv_primeFactors_le_logloglog_self
  refine ⟨Real.exp (3 * Cs), by positivity, Nat.ceil (3 * Cs) + 1, max Ns 3, fun N hN => ?_⟩
  have hNs : Ns ≤ N := le_trans (le_max_left Ns 3) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right Ns 3) hN
  have hN1 : 1 ≤ N := by omega
  have hN3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hlogN1 : (1 : ℝ) < Real.log (N : ℝ) := by
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
      rwa [Real.log_exp] at h
    have h3 : Real.log 3 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) hN3R
    linarith
  set t : ℝ := Real.log (Real.log (N : ℝ)) with ht
  have htpos : 0 < t := by rw [ht]; exact Real.log_pos hlogN1
  -- rewrite the divisor sum as an Euler product
  rw [sum_divisors_phi2_eq_powerset N hN1, ← Finset.prod_one_add]
  -- termwise exponential bound
  have hfactor : ∀ p ∈ singularPrimes N,
      (1 : ℝ) + 1 / ((p : ℝ) - 2) ≤ Real.exp (3 / (p : ℝ)) := by
    intro p hp
    rw [singularPrimes_eq] at hp
    obtain ⟨-, hprime, hp2, hpdvd⟩ := Finset.mem_filter.mp hp
    have hp3 : 3 ≤ p := by
      have := hprime.two_le
      omega
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hpRpos : (0 : ℝ) < (p : ℝ) := by linarith
    have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hle : 1 / ((p : ℝ) - 2) ≤ 3 / (p : ℝ) := by
      rw [div_le_div_iff₀ hden hpRpos]
      nlinarith
    have hexp : 1 + 3 / (p : ℝ) ≤ Real.exp (3 / (p : ℝ)) := by
      have h := Real.add_one_le_exp (3 / (p : ℝ))
      linarith
    linarith
  have hprod : (∏ p ∈ singularPrimes N, ((1 : ℝ) + 1 / ((p : ℝ) - 2)))
      ≤ Real.exp (∑ p ∈ singularPrimes N, 3 / (p : ℝ)) := by
    have hnonneg : ∀ p ∈ singularPrimes N,
        (0 : ℝ) ≤ (1 : ℝ) + 1 / ((p : ℝ) - 2) := by
      intro p hp
      rw [singularPrimes_eq] at hp
      obtain ⟨-, hprime, hp2, hpdvd⟩ := Finset.mem_filter.mp hp
      have hp3 : 3 ≤ p := by
        have := hprime.two_le
        omega
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have : (0 : ℝ) < 1 / ((p : ℝ) - 2) := div_pos one_pos hden
      linarith
    calc (∏ p ∈ singularPrimes N, ((1 : ℝ) + 1 / ((p : ℝ) - 2)))
        ≤ ∏ p ∈ singularPrimes N, Real.exp (3 / (p : ℝ)) :=
          Finset.prod_le_prod hnonneg hfactor
      _ = Real.exp (∑ p ∈ singularPrimes N, 3 / (p : ℝ)) := by
          rw [Real.exp_sum]
  -- sum over singular primes <= sum over prime factors
  have hsub : singularPrimes N ⊆ N.primeFactors := by
    intro p hp
    rw [singularPrimes_eq] at hp
    obtain ⟨-, hprime, hp2, hpdvd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, hpdvd, by omega⟩
  have hsumle : (∑ p ∈ singularPrimes N, 3 / (p : ℝ))
      ≤ 3 * (Cs * (Real.log t + 1)) := by
    have h1 : (∑ p ∈ singularPrimes N, 3 / (p : ℝ))
        ≤ ∑ p ∈ N.primeFactors, 3 / (p : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _
      positivity
    have h2 : (∑ p ∈ N.primeFactors, 3 / (p : ℝ))
        = 3 * (∑ p ∈ N.primeFactors, 1 / (p : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    have h3 := hCs N hNs
    have hlogid : Real.log t = Real.log (Real.log (Real.log (N : ℝ))) := by
      rw [ht]
    have h2' : (∑ p ∈ singularPrimes N, 3 / (p : ℝ))
        ≤ 3 * (∑ p ∈ N.primeFactors, 1 / (p : ℝ)) := by
      calc (∑ p ∈ singularPrimes N, 3 / (p : ℝ))
          ≤ ∑ p ∈ N.primeFactors, 3 / (p : ℝ) := h1
        _ = 3 * (∑ p ∈ N.primeFactors, 1 / (p : ℝ)) := h2
    rw [hlogid] at h3
    nlinarith [h2', h3]
  -- final exponential comparison
  have hexpfin : Real.exp (∑ p ∈ singularPrimes N, 3 / (p : ℝ))
      ≤ Real.exp (3 * Cs) * (Real.log (Real.log (N : ℝ)) + 2) ^ (Nat.ceil (3 * Cs) + 1) := by
    have hexp_bound : Real.exp (∑ p ∈ singularPrimes N, 3 / (p : ℝ))
        ≤ Real.exp (3 * (Cs * (Real.log t + 1))) := by
      apply Real.exp_le_exp.mpr
      linarith [hsumle]
    have hsplit : Real.exp (3 * (Cs * (Real.log t + 1)))
        = Real.exp (3 * Cs) * Real.exp (3 * Cs * Real.log t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hconv : Real.exp (3 * Cs * Real.log t) = t ^ (3 * Cs) := by
      rw [show 3 * Cs * Real.log t = Real.log t * (3 * Cs) from by ring,
        Real.exp_mul, Real.exp_log htpos]
    have hKle : 3 * Cs ≤ ((Nat.ceil (3 * Cs) + 1 : ℕ) : ℝ) := by
      have h := Nat.le_ceil (3 * Cs)
      have h2 : (0 : ℝ) ≤ 3 * Cs := by linarith [hCspos]
      push_cast
      linarith
    have hbase : (1 : ℝ) ≤ t + 2 := by linarith [htpos]
    have hr1 : t ^ (3 * Cs) ≤ (t + 2) ^ (3 * Cs) :=
      Real.rpow_le_rpow (le_of_lt htpos) (by linarith) (by linarith [hCspos])
    have hr2 : (t + 2) ^ (3 * Cs)
        ≤ (t + 2) ^ ((Nat.ceil (3 * Cs) + 1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hbase hKle
    have hr3 : (t + 2) ^ ((Nat.ceil (3 * Cs) + 1 : ℕ) : ℝ)
        = (t + 2) ^ (Nat.ceil (3 * Cs) + 1) := Real.rpow_natCast _ _
    have htfin : t ^ (3 * Cs) ≤ (t + 2) ^ (Nat.ceil (3 * Cs) + 1) := by
      calc t ^ (3 * Cs) ≤ (t + 2) ^ (3 * Cs) := hr1
        _ ≤ (t + 2) ^ ((Nat.ceil (3 * Cs) + 1 : ℕ) : ℝ) := hr2
        _ = (t + 2) ^ (Nat.ceil (3 * Cs) + 1) := hr3
    refine le_trans hexp_bound ?_
    rw [hsplit, hconv]
    have hEpos : (0 : ℝ) ≤ Real.exp (3 * Cs) := le_of_lt (Real.exp_pos _)
    calc Real.exp (3 * Cs) * t ^ (3 * Cs)
        ≤ Real.exp (3 * Cs) * (t + 2) ^ (Nat.ceil (3 * Cs) + 1) :=
          mul_le_mul_of_nonneg_left htfin hEpos
      _ = Real.exp (3 * Cs) * (Real.log (Real.log (N : ℝ)) + 2) ^ (Nat.ceil (3 * Cs) + 1) := by
          rw [ht]
  linarith [hprod, hexpfin]


/-- `T_{2d}(-N)` in `Nat`-form: only the multiples `j` of `2d` in `[0,2N]` contribute, with weight
`j` (since `N + (j-N) = j`).  This is the form in which the `kappa`-Ramanujan expansion is applied. -/
lemma Tterm_two_mul_eq_nat_form (N d : ℕ) :
    Tterm N (2 * d) (-(N : ℤ))
      = ∑ j ∈ (Finset.range (2 * N + 1)).filter (fun j => (2 * d) ∣ j),
          (j : ℝ) * kappa N ((j : ℤ) - (N : ℤ)) := by
  unfold Tterm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (2 * d) ∣ j
  · have hz : ((2 * d : ℕ) : ℤ) ∣ ((j : ℤ) - (N : ℤ) - (-(N : ℤ))) := by
      have h1 : ((j : ℤ) - (N : ℤ) - (-(N : ℤ))) = (j : ℤ) := by ring
      rw [h1]
      exact_mod_cast h
    rw [if_pos hz, if_pos h]
    congr 1
    push_cast
    ring
  · have hz : ¬ ((2 * d : ℕ) : ℤ) ∣ ((j : ℤ) - (N : ℤ) - (-(N : ℤ))) := by
      intro hc
      apply h
      have h1 : ((j : ℤ) - (N : ℤ) - (-(N : ℤ))) = (j : ℤ) := by ring
      rw [h1] at hc
      exact_mod_cast hc
    rw [if_neg hz, if_neg h]


/-- Main-part bound: `(2C_2/L^2) * mainSum_N <= C * N / L^2` eventually. -/
lemma sw_mainPart_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (2 * twinPrimeConst / (logN N) ^ 2) *
      ‖∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
            (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N),
          (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ C * ((N : ℝ) / (logN N) ^ 2) := by
  obtain ⟨C0, hC0⟩ := sw_main_complete_le_linear
  have hKpos : 0 < 2 * twinPrimeConst * max C0 0 + 1 := by
    have h1 : 0 < twinPrimeConst := twin_prime_constant_pos
    have h2 : 0 ≤ max C0 0 := le_max_right _ _
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_of_lt h1)) h2]
  refine ⟨2 * twinPrimeConst * max C0 0 + 1, hKpos, ?_⟩
  have hP2 : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ paramP N :=
    arcCutoff_tendsto_atTop.eventually (Filter.eventually_ge_atTop 2)
  have hsq : ∀ᶠ N : ℕ in Filter.atTop, 2 * paramP N * paramP N ≤ (N : ℝ) :=
    Goldbach.CrossTerm.eventually_two_paramP_sq_le_N
  have hp4 : ∀ᶠ N : ℕ in Filter.atTop, (paramP N) ^ 4 ≤ (N : ℝ) :=
    Goldbach.EvenMoment.eventually_paramP_pow4_le'
  have htwin : 0 < twinPrimeConst := twin_prime_constant_pos
  filter_upwards [hP2, hsq, hp4, Filter.eventually_ge_atTop 2] with N hP2N hsqN hp4N hN
  have hmain := hC0 N hsqN hP2N hp4N
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hCnn : 0 ≤ max C0 0 := le_max_right C0 0
  have hstep : ‖∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
            (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N),
          (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ max C0 0 * (N : ℝ) :=
    le_trans hmain (mul_le_mul_of_nonneg_right (le_max_left C0 0) (le_of_lt hNpos))
  have hcoef : 0 < 2 * twinPrimeConst / (logN N) ^ 2 := by positivity
  calc (2 * twinPrimeConst / (logN N) ^ 2) *
        ‖∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
              (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N),
            (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
      ≤ (2 * twinPrimeConst / (logN N) ^ 2) * (max C0 0 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep (le_of_lt hcoef)
    _ = (2 * twinPrimeConst * max C0 0) * ((N : ℝ) / (logN N) ^ 2) := by
        field_simp
    _ ≤ (2 * twinPrimeConst * max C0 0 + 1) * ((N : ℝ) / (logN N) ^ 2) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Main part of Prop 17.9 is `o(N/L)`. -/
lemma sw_mainPart_tendsto_zero :
    Filter.Tendsto (fun N : ℕ =>
      (2 * twinPrimeConst / (logN N) ^ 2) *
        ‖∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
              (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N),
            (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        / ((N : ℝ) / logN N)) Filter.atTop (nhds 0) := by
  obtain ⟨C, hCpos, hC⟩ := sw_mainPart_le
  have hLtend : Filter.Tendsto (fun N : ℕ => logN N) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun N : ℕ => (logN N)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hLtend
  have hupper : Filter.Tendsto (fun N : ℕ => C * (logN N)⁻¹) Filter.atTop (nhds 0) := by
    simpa using hinv.const_mul C
  have hnn : ∀ᶠ N : ℕ in Filter.atTop,
      0 ≤ (2 * twinPrimeConst / (logN N) ^ 2) *
        ‖∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
              (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N),
            (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        / ((N : ℝ) / logN N) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h1 : 0 < twinPrimeConst := twin_prime_constant_pos
    have h2 : 0 < (logN N) ^ 2 := by positivity
    have hcoef : 0 < 2 * twinPrimeConst / (logN N) ^ 2 := div_pos (by linarith) h2
    have hfrac : 0 < (N : ℝ) / logN N := by positivity
    exact div_nonneg (mul_nonneg (le_of_lt hcoef) (norm_nonneg _)) (le_of_lt hfrac)
  have hle : ∀ᶠ N : ℕ in Filter.atTop,
      (2 * twinPrimeConst / (logN N) ^ 2) *
        ‖∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
              (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N),
            (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        / ((N : ℝ) / logN N) ≤ C * (logN N)⁻¹ := by
    filter_upwards [hC, Filter.eventually_ge_atTop 2] with N hb hN
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hden : (0 : ℝ) < (N : ℝ) / logN N := by positivity
    rw [div_le_iff₀ hden]
    calc (2 * twinPrimeConst / (logN N) ^ 2) *
          ‖∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
                (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N),
              (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ))‖
        ≤ C * ((N : ℝ) / (logN N) ^ 2) := hb
      _ = C * (logN N)⁻¹ * ((N : ℝ) / logN N) := by
          field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hnn hle


/-- `e x = 1` forces `x` to be an integer. -/
lemma e_eq_one_imp_int (x : ℝ) (h : e x = 1) : ∃ n : ℤ, x = (n : ℝ) := by
  unfold e at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  set A : ℂ := 2 * (Real.pi : ℂ) * Complex.I with hA
  have hne : A ≠ 0 := by
    rw [hA]
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have h2 : A * (x : ℂ) = A * (n : ℂ) := by
    rw [hA] at hn ⊢
    calc 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) := rfl
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
  have h3 : (x : ℂ) = (n : ℂ) := mul_left_cancel₀ hne h2
  exact_mod_cast h3

/-- Orthogonality of additive characters modulo `m`: for `b < m`,
`sum_b e(-ab/m) e(kb/m) = m` if `m | k - a`, else `0`. -/
lemma sum_range_e_orthogonality (m : ℕ) (a k : ℤ) :
    (∑ b ∈ Finset.range m,
        e (-((a : ℝ) * (b : ℝ) / (m : ℝ))) * e ((k : ℝ) * (b : ℝ) / (m : ℝ)))
      = if ((m : ℤ) ∣ (k - a)) then (m : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
  -- rewrite each summand as `e (beta * b)` with `beta = (k - a)/m`
  have hterm : ∀ b : ℕ,
      e (-((a : ℝ) * (b : ℝ) / (m : ℝ))) * e ((k : ℝ) * (b : ℝ) / (m : ℝ))
        = e ((((k - a : ℤ) : ℝ) / (m : ℝ)) * (b : ℝ)) := by
    intro b
    rw [e_add]
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  by_cases hdvd : ((m : ℤ) ∣ (k - a))
  · -- then `beta` is an integer and every term is `1`
    rw [if_pos hdvd]
    obtain ⟨c, hc⟩ := hdvd
    have hcR : (((k - a : ℤ) : ℝ) / (m : ℝ)) = (c : ℝ) := by
      rw [hc]
      push_cast
      field_simp
    have h1 : ∀ b : ℕ, e ((((k - a : ℤ) : ℝ) / (m : ℝ)) * (b : ℝ)) = 1 := by
      intro b
      rw [hcR]
      have : (c : ℝ) * (b : ℝ) = (((c * (b : ℤ)) : ℤ) : ℝ) := by push_cast; ring
      rw [this]
      exact e_int (c * (b : ℤ))
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp
  · rw [if_neg hdvd]
    set beta : ℝ := (((k - a : ℤ) : ℝ)) / (m : ℝ) with hbeta
    have hne1 : e beta ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := e_eq_one_imp_int beta h
      apply hdvd
      have : ((k - a : ℤ) : ℝ) = (m : ℝ) * (n : ℝ) := by
        rw [hbeta] at hn
        field_simp at hn
        linarith [hn]
      have : (k - a : ℤ) = (m : ℤ) * n := by exact_mod_cast this
      exact ⟨n, this⟩
    have hgeom := e_geom_sum m beta hne1
    have hnum : e (beta * (m : ℝ)) - 1 = 0 := by
      have hb : beta * (m : ℝ) = ((k - a : ℤ) : ℝ) := by
        rw [hbeta]
        field_simp
      rw [hb, e_int]
      ring
    rw [hgeom, hnum, zero_div]


lemma integral_majorArcs_class_cexp_eq (N q : ℕ) (hq : 0 < q) (a : ℤ) :
    (∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then ∫ α in majorArcs N, e (((j : ℤ) - (N : ℤ) : ℝ) * α) else 0)
      = (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            ∫ α in majorArcs N, dirichletKernel N (α + (b : ℝ) / (q : ℝ)) := by
  have hmeas : MeasurableSet (majorArcs N) := majorArcs_measurable N
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.1⟩
  -- integrability of the class summands
  have hintL : ∀ j ∈ Finset.range (2 * N + 1), MeasureTheory.IntegrableOn
      (fun α : ℝ => if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
        then e (((j : ℤ) - (N : ℤ) : ℝ) * α) else 0) (majorArcs N) := by
    intro j _
    by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
    · simp only [h, if_true]
      have hcont : Continuous (fun α : ℝ => e (((j : ℤ) - (N : ℤ) : ℝ) * α)) := by
        unfold e
        fun_prop
      exact (hcont.integrableOn_Icc).mono_set hsub
    · simp only [h, if_false]
      exact MeasureTheory.integrableOn_zero
  -- integrability of the shifted Dirichlet kernels
  have hintR : ∀ b ∈ Finset.range q, MeasureTheory.IntegrableOn
      (fun α : ℝ => e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
        dirichletKernel N (α + (b : ℝ) / (q : ℝ))) (majorArcs N) := by
    intro b _
    have hcont : Continuous
        (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (q : ℝ))) := by
      exact (dirichletKernel_continuous N).comp (by fun_prop)
    have hint : MeasureTheory.IntegrableOn
        (fun α : ℝ => dirichletKernel N (α + (b : ℝ) / (q : ℝ))) (majorArcs N) :=
      (hcont.integrableOn_Icc).mono_set hsub
    exact hint.const_mul _
  calc (∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
          then ∫ α in majorArcs N, e (((j : ℤ) - (N : ℤ) : ℝ) * α) else 0)
      = ∫ α in majorArcs N, ∑ j ∈ Finset.range (2 * N + 1),
          if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then e (((j : ℤ) - (N : ℤ) : ℝ) * α) else 0 := by
        rw [MeasureTheory.integral_finsetSum (Finset.range (2 * N + 1)) hintL]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
        · simp [h]
        · simp [h]
    _ = ∫ α in majorArcs N, (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            dirichletKernel N (α + (b : ℝ) / (q : ℝ)) := by
        apply MeasureTheory.setIntegral_congr_fun hmeas
        intro α _
        exact class_sum_cexp_eq_shifted_kernel N q hq a α
    _ = (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            ∫ α in majorArcs N, dirichletKernel N (α + (b : ℝ) / (q : ℝ)) := by
        rw [MeasureTheory.integral_const_mul]
        congr 1
        rw [MeasureTheory.integral_finsetSum (Finset.range q) hintR]
        apply Finset.sum_congr rfl
        intro b _
        rw [MeasureTheory.integral_const_mul]

/-- `kappa` as the full-circle character minus the major-arc integral (set decomposition of the
circle plus `volume_minorArcs`). -/
lemma kappa_eq_delta_sub_majorArc (N : ℕ) (k : ℤ)
    (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    kappa N k = (if k = 0 then (1 : ℝ) else 0)
      - (∫ α in majorArcs N, e ((k : ℝ) * α)).re := by
  have hsub_maj : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.1⟩
  have hmeas_minor : MeasurableSet (minorArcs N) := by
    rw [minorArcs]
    exact measurableSet_Icc.diff (majorArcs_measurable N)
  by_cases hk : k = 0
  · subst hk
    have hvol := volume_minorArcs N hstrict
    have hmaj_le : MeasureTheory.volume (majorArcs N) ≤ 1 := by
      have hI : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = 1 := by
        rw [Real.volume_Icc]
        norm_num
      rw [← hI]
      exact MeasureTheory.measure_mono hsub_maj
    have htoReal : (MeasureTheory.volume (minorArcs N)).toReal
        = 1 - (MeasureTheory.volume (majorArcs N)).toReal := by
      rw [hvol, ENNReal.toReal_sub_of_le hmaj_le ENNReal.one_ne_top]
      norm_num
    have hL : kappa N 0 = (MeasureTheory.volume (minorArcs N)).toReal := by
      unfold kappa
      have hcongr : (fun α : ℝ => (e ((((0 : ℤ) : ℝ)) * α)).re) = (fun _ : ℝ => (1 : ℝ)) := by
        funext α
        simp [e]
      rw [hcongr]
      rw [MeasureTheory.integral_const]
      simp [MeasureTheory.measureReal_def]
    have hR : (∫ α in majorArcs N, e ((((0 : ℤ) : ℝ)) * α)).re
        = (MeasureTheory.volume (majorArcs N)).toReal := by
      have hcongr : (fun α : ℝ => e ((((0 : ℤ) : ℝ)) * α)) = (fun _ : ℝ => (1 : ℂ)) := by
        funext α
        simp [e]
      rw [hcongr]
      rw [MeasureTheory.integral_const]
      simp [MeasureTheory.measureReal_def]
    rw [hL, hR, htoReal]
    simp
  · have hcos := integral_minorArcs_eq_neg_majorArcs N k hk
    have hL : kappa N k = ∫ α in minorArcs N, Real.cos (2 * Real.pi * ((k : ℝ) * α)) := by
      unfold kappa
      apply MeasureTheory.setIntegral_congr_fun hmeas_minor
      intro α _
      change (e ((k : ℝ) * α)).re = Real.cos (2 * Real.pi * ((k : ℝ) * α))
      rw [e_re]
    have hR : (∫ α in majorArcs N, e ((k : ℝ) * α)).re
        = ∫ α in majorArcs N, Real.cos (2 * Real.pi * ((k : ℝ) * α)) := by
      have hcont : Continuous (fun α : ℝ => e ((k : ℝ) * α)) := by
        unfold e
        fun_prop
      have hint : MeasureTheory.IntegrableOn (fun α : ℝ => e ((k : ℝ) * α))
          (majorArcs N) := hcont.integrableOn_Icc.mono_set hsub_maj
      have h := Complex.reCLM.integral_comp_comm hint
      simpa [e_re] using h.symm
    have hcos' : (∫ α in minorArcs N, Real.cos (2 * Real.pi * ((k : ℝ) * α)))
        = -∫ α in majorArcs N, Real.cos (2 * Real.pi * ((k : ℝ) * α)) := by
      simpa only [mul_assoc] using hcos
    rw [hL, hR, if_neg hk]
    linarith

/-- **`U`-term decomposition**: the whole-circle part gives `1_{q | a}`, the rest is the
major-arc class integral. -/
lemma Uterm_eq_delta_sub_majorArc (N q : ℕ) (hq : 0 < q) (a : ℤ)
    (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    Uterm N q a = (if (q : ℤ) ∣ a then (1 : ℝ) else 0)
      - ((1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            ∫ α in majorArcs N, dirichletKernel N (α + (b : ℝ) / (q : ℝ))).re := by
  unfold Uterm
  have h1 : (∑ j ∈ Finset.range (2 * N + 1),
        if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a) then kappa N ((j : ℤ) - (N : ℤ)) else 0)
      = (∑ j ∈ Finset.range (2 * N + 1),
          if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then (if ((j : ℤ) - (N : ℤ)) = 0 then (1 : ℝ) else 0) else 0)
        - (∑ j ∈ Finset.range (2 * N + 1),
          if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then (∫ α in majorArcs N, e ((((j : ℤ) - (N : ℤ) : ℝ)) * α)).re else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
    · rw [if_pos h, if_pos h, if_pos h]
      have hk := kappa_eq_delta_sub_majorArc N ((j : ℤ) - (N : ℤ)) hstrict
      rw [hk]
      push_cast
      ring
    · rw [if_neg h, if_neg h, if_neg h]
      ring
  have hfirst : (∑ j ∈ Finset.range (2 * N + 1),
          if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then (if ((j : ℤ) - (N : ℤ)) = 0 then (1 : ℝ) else 0) else 0)
      = (if (q : ℤ) ∣ a then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single N]
    · have hz : ((N : ℤ) - (N : ℤ)) = 0 := by ring
      rw [hz, if_pos rfl]
      have hcond : ((q : ℤ) ∣ ((0 : ℤ) - a)) ↔ ((q : ℤ) ∣ a) := by
        rw [zero_sub, Int.dvd_neg]
      by_cases h : (q : ℤ) ∣ a
      · rw [if_pos (hcond.mpr h), if_pos h]
      · rw [if_neg (fun hc => h (hcond.mp hc)), if_neg h]
    · intro j _ hjN
      have hk0 : ((j : ℤ) - (N : ℤ)) ≠ 0 := by
        intro h
        apply hjN
        have : (j : ℤ) = (N : ℤ) := by linarith
        exact_mod_cast this
      rw [if_neg hk0]
      simp
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hsecond : (∑ j ∈ Finset.range (2 * N + 1),
          if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then (∫ α in majorArcs N, e ((((j : ℤ) - (N : ℤ) : ℝ)) * α)).re else 0)
      = ((∑ j ∈ Finset.range (2 * N + 1),
          if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
            then ∫ α in majorArcs N, e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0)).re := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      simp
  rw [h1, hfirst, hsecond, integral_majorArcs_class_cexp_eq N q hq a]


/-- The tail index set `d > P` (equivalently `2d > 2P`) among odd squarefree `d <= N`. -/
noncomputable def tailIdx (N : ℕ) : Finset ℕ :=
  ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
    (fun d => ¬ ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N)

/-- **Paper (2255) => (2259)**: if for every `m > 2P` the class sum satisfies
`|T_m(-N)| <= N * 1_{m | N} + N * (log log N + 2)^K / m`, then the `d > P` tail of the weighted
`S`-sum is bounded by `C N (log log N + 2)^K + C' N (log log N + 2)^{K'}` with absolute constants. -/
lemma sum_div_phi2_tail_le_of_class_bound :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∃ Kdiv : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (1 ≤ N) → 2 ≤ paramP N → (paramP N) ^ 4 ≤ (N : ℝ) → ∀ (K : ℕ),
    (∀ m : ℕ, 2 * paramP N < (m : ℝ) →
      |Tterm N m (-(N : ℤ))|
        ≤ (N : ℝ) * (if ((m : ℤ) ∣ (N : ℤ)) then (1 : ℝ) else 0)
          + (N : ℝ) * ((Real.log (Real.log (N : ℝ)) + 2) ^ K) / (m : ℝ)) →
    (∑ d ∈ tailIdx N, (1 / phi2 d) * |Tterm N (2 * d) (-(N : ℤ))|)
      ≤ C * (N : ℝ) * ((Real.log (Real.log (N : ℝ)) + 2) ^ K)
        + C' * (N : ℝ) * ((Real.log (Real.log (N : ℝ)) + 2) ^ Kdiv) := by
  obtain ⟨Cd, hCdpos, Kd, Nd, hCd⟩ := sum_inv_phi2_dvd_le
  obtain ⟨Cconv, hCconvpos, hCconv⟩ := sum_log_pow_six_div_sq_le
  obtain ⟨Ck, hCkpos, hCk⟩ := phi2_inv_pointwise_le_uniform
  refine ⟨Ck * Cconv, Cd, mul_pos hCkpos hCconvpos, hCdpos, Kd, max Nd 3, fun N hN => ?_⟩
  intro hN1 hP2 hP4 K hclass
  have hNd : Nd ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  set dlog : ℝ := Real.log (Real.log (N : ℝ)) + 2 with hdlog
  have hdlog1 : (1 : ℝ) ≤ dlog := by
    have hlogN1 : (1 : ℝ) < Real.log (N : ℝ) := by
      have h3 : Real.log 3 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
      have hlog3 : (1 : ℝ) < Real.log 3 := by
        have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
        rwa [Real.log_exp] at h
      linarith
    have h2 : (0 : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_nonneg (le_of_lt hlogN1)
    rw [hdlog]
    linarith
  -- termwise bound from the hypothesis
  have hterm : ∀ d ∈ tailIdx N,
      (1 / phi2 d) * |Tterm N (2 * d) (-(N : ℤ))|
        ≤ (1 / phi2 d) * ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)
            + (N : ℝ) * dlog ^ K / ((2 * d : ℕ) : ℝ)) := by
    intro d hd
    rw [tailIdx, Finset.mem_filter] at hd
    obtain ⟨hd0, hdgt⟩ := hd
    have hodd : Odd d := (Finset.mem_filter.mp hd0).2.1
    have hphi : (0 : ℝ) < phi2 d := phi2_pos hodd
    have hinv : (0 : ℝ) < 1 / phi2 d := div_pos one_pos hphi
    have hgt : 2 * paramP N < ((2 * d : ℕ) : ℝ) := by
      push_cast at hdgt ⊢
      linarith
    have hb := hclass (2 * d) hgt
    exact mul_le_mul_of_nonneg_left hb (le_of_lt hinv)
  have hsum1 := Finset.sum_le_sum hterm
  -- split into the `1_{2d | N}` and the `1/(2d)` parts
  have hsplit : (∑ d ∈ tailIdx N, (1 / phi2 d) *
        ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)
          + (N : ℝ) * dlog ^ K / ((2 * d : ℕ) : ℝ)))
      = (N : ℝ) * (∑ d ∈ tailIdx N, (1 / phi2 d) *
          (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
        + ((N : ℝ) * dlog ^ K / 2) * (∑ d ∈ tailIdx N, 1 / ((d : ℝ) * phi2 d)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    rw [tailIdx, Finset.mem_filter] at hd
    obtain ⟨hd0, -⟩ := hd
    have hodd : Odd d := (Finset.mem_filter.mp hd0).2.1
    have hdpos : 1 ≤ d := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
    have hphi : (0 : ℝ) < phi2 d := phi2_pos hodd
    have h22 : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
    by_cases hind : ((2 * d : ℕ) : ℤ) ∣ (N : ℤ)
    · rw [if_pos hind, h22]
      field_simp
    · rw [if_neg hind, h22]
      field_simp
  -- the `1_{2d | N}` part is at most the full odd-squarefree divisor sum
  have hdelta : (∑ d ∈ tailIdx N, (1 / phi2 d) *
        (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
      ≤ Cd * dlog ^ Kd := by
    have hstep : (∑ d ∈ tailIdx N, (1 / phi2 d) *
          (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
        = ∑ d ∈ (tailIdx N).filter (fun d => ((2 * d : ℕ) : ℤ) ∣ (N : ℤ)), 1 / phi2 d := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : ((2 * d : ℕ) : ℤ) ∣ (N : ℤ)
      · rw [if_pos h, if_pos h]
        ring
      · rw [if_neg h, if_neg h]
        ring
    rw [hstep]
    have hsub : (tailIdx N).filter (fun d => ((2 * d : ℕ) : ℤ) ∣ (N : ℤ))
        ⊆ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d ∧ d ∣ N) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hdt, hdvd⟩ := hd
      rw [tailIdx, Finset.mem_filter] at hdt
      obtain ⟨hdt0, -⟩ := hdt
      obtain ⟨hdmem, hodd, hsq⟩ := Finset.mem_filter.mp hdt0
      have h2N : (2 * d) ∣ N := by exact_mod_cast hdvd
      have hdvdN : d ∣ N := dvd_trans (dvd_mul_left d 2) h2N
      have hle : 2 * d ≤ N := Nat.le_of_dvd (by omega : 0 < N) h2N
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hodd, hsq, hdvdN⟩
      omega
    calc (∑ d ∈ (tailIdx N).filter (fun d => ((2 * d : ℕ) : ℤ) ∣ (N : ℤ)), 1 / phi2 d)
        ≤ ∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d ∧ d ∣ N), 1 / phi2 d := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d hd _
          have hodd : Odd d := (Finset.mem_filter.mp hd).2.1
          exact le_of_lt (div_pos one_pos (phi2_pos hodd))
      _ ≤ Cd * (Real.log (Real.log (N : ℝ)) + 2) ^ Kd := hCd N hNd
      _ = Cd * dlog ^ Kd := by rw [hdlog]
  -- the `1/(d phi2(d))` part is bounded by the convergent logarithmic sum
  have hKsum : (∑ d ∈ tailIdx N, 1 / ((d : ℝ) * phi2 d)) ≤ Ck * Cconv := by
    have hsub : tailIdx N ⊆ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d) :=
      Finset.filter_subset _ _
    have h1 : (∑ d ∈ tailIdx N, 1 / ((d : ℝ) * phi2 d))
        ≤ ∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d),
            1 / ((d : ℝ) * phi2 d) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hd _
      obtain ⟨-, hodd, -⟩ := Finset.mem_filter.mp hd
      have hphi : (0 : ℝ) < phi2 d := phi2_pos hodd
      rcases hodd with ⟨k, hk⟩
      have hdR : (0 : ℝ) < (d : ℝ) := by
        have : 0 < d := by omega
        exact_mod_cast this
      positivity
    have h2 : (∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d),
            1 / ((d : ℝ) * phi2 d))
        ≤ ∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d),
            Ck * ((Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨-, hodd, hsq⟩ := Finset.mem_filter.mp hd
      simpa only [mul_div_assoc] using hCk d hodd hsq
    have h3 : (∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d),
            Ck * ((Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2))
        ≤ Ck * ∑ d ∈ Finset.range (N + 1), ((Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro d _ _
      have h1 : (0 : ℝ) ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
      have h2 : (0 : ℝ) ≤ (Real.log ((d : ℝ) + 2)) ^ 6 := pow_nonneg h1 6
      have h3 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
      exact mul_nonneg (le_of_lt hCkpos) (div_nonneg h2 h3)
    have hfin : (∑ d ∈ Finset.range (N + 1), ((Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2))
        ≤ Cconv := hCconv N
    calc (∑ d ∈ tailIdx N, 1 / ((d : ℝ) * phi2 d))
        ≤ ∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d),
            1 / ((d : ℝ) * phi2 d) := h1
      _ ≤ ∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d),
            Ck * ((Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2) := h2
      _ ≤ Ck * ∑ d ∈ Finset.range (N + 1), ((Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2) := h3
      _ ≤ Ck * Cconv := by
          apply mul_le_mul_of_nonneg_left hfin (le_of_lt hCkpos)
  have hsumnn : (0 : ℝ) ≤ (∑ d ∈ tailIdx N, 1 / ((d : ℝ) * phi2 d)) := by
    apply Finset.sum_nonneg
    intro d hd
    rw [tailIdx, Finset.mem_filter] at hd
    obtain ⟨hd0, -⟩ := hd
    obtain ⟨-, hodd, -⟩ := Finset.mem_filter.mp hd0
    have hphi : (0 : ℝ) < phi2 d := phi2_pos hodd
    rcases hodd with ⟨k, hk⟩
    have hdR : (0 : ℝ) < (d : ℝ) := by
      have : 0 < d := by omega
      exact_mod_cast this
    positivity
  calc (∑ d ∈ tailIdx N, (1 / phi2 d) * |Tterm N (2 * d) (-(N : ℤ))|)
      ≤ ∑ d ∈ tailIdx N, (1 / phi2 d) *
          ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)
            + (N : ℝ) * dlog ^ K / ((2 * d : ℕ) : ℝ)) := hsum1
    _ = (N : ℝ) * (∑ d ∈ tailIdx N, (1 / phi2 d) *
          (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
        + ((N : ℝ) * dlog ^ K / 2) * (∑ d ∈ tailIdx N, 1 / ((d : ℝ) * phi2 d)) := hsplit
    _ ≤ Ck * Cconv * (N : ℝ) * dlog ^ K + Cd * (N : ℝ) * dlog ^ Kd := by
        have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hdK : (0 : ℝ) ≤ dlog ^ K := pow_nonneg (le_trans zero_le_one hdlog1) K
        have h1 : (N : ℝ) * (∑ d ∈ tailIdx N, (1 / phi2 d) *
            (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
            ≤ Cd * (N : ℝ) * dlog ^ Kd := by
          calc (N : ℝ) * (∑ d ∈ tailIdx N, (1 / phi2 d) *
              (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
              ≤ (N : ℝ) * (Cd * dlog ^ Kd) := mul_le_mul_of_nonneg_left hdelta hNnn
            _ = Cd * (N : ℝ) * dlog ^ Kd := by ring
        have h2 : ((N : ℝ) * dlog ^ K / 2) * (∑ d ∈ tailIdx N, 1 / ((d : ℝ) * phi2 d))
            ≤ Ck * Cconv * (N : ℝ) * dlog ^ K := by
          have hcoef : (N : ℝ) * dlog ^ K / 2 ≤ (N : ℝ) * dlog ^ K := by
            nlinarith [mul_nonneg (le_of_lt hNpos) hdK]
          calc ((N : ℝ) * dlog ^ K / 2) * (∑ d ∈ tailIdx N, 1 / ((d : ℝ) * phi2 d))
              ≤ ((N : ℝ) * dlog ^ K) * (∑ d ∈ tailIdx N, 1 / ((d : ℝ) * phi2 d)) :=
                mul_le_mul_of_nonneg_right hcoef hsumnn
            _ ≤ ((N : ℝ) * dlog ^ K) * (Ck * Cconv) :=
                mul_le_mul_of_nonneg_left hKsum (mul_nonneg hNnn hdK)
            _ = Ck * Cconv * (N : ℝ) * dlog ^ K := by ring
        linarith


/-- Minor-arc integral of the derivative kernel is minus its major-arc integral (circle integral
 vanishes by periodicity). -/
lemma integral_minorArcs_dirichletKernelDeriv_neg_majorArcs (N : ℕ) (c : ℝ)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∫ α in minorArcs N, dirichletKernelDeriv N (α + c))
      = -∫ α in majorArcs N, dirichletKernelDeriv N (α + c) := by
  have hcont : Continuous (fun α : ℝ => dirichletKernelDeriv N (α + c)) :=
    (continuous_dirichletKernelDeriv N).comp (by fun_prop)
  have hdec := integral_minorArcs_eq_Icc_sub_sum N hcont hN
  have hIcc : (∫ α in Set.Icc (0 : ℝ) 1, dirichletKernelDeriv N (α + c)) = 0 := by
    rw [← interval_integral_eq_setIntegral_Icc' 0 1 (by norm_num : (0:ℝ) ≤ 1)
      (fun α => dirichletKernelDeriv N (α + c))]
    exact integral_dirichletKernelDeriv_one N c
  have hmaj : (∫ α in majorArcs N, dirichletKernelDeriv N (α + c))
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ α in majorArc N q a, dirichletKernelDeriv N (α + c) :=
    integral_majorArcs_eq_sum_of_continuous N hcont hN
  rw [hdec, hIcc, zero_sub, hmaj]

/-- The major-arc class integral remainder of `T_m(a)` (paper (2251)). -/
noncomputable def majorArcClassIntegral (N q : ℕ) (a : ℤ) : ℂ :=
  (N : ℂ) * ((1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
      e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
        ∫ α in majorArcs N, dirichletKernel N (α + (b : ℝ) / (q : ℝ)))
  + (1 / (2 * Real.pi * Complex.I)) * ((1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
      e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
        ∫ α in majorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ)))

/-- **Paper (2251)**: the class sum is `N * 1_{q | a}` minus the real part of the major-arc class
integral. -/
lemma Tterm_eq_delta_sub_majorArcClassIntegral (N q : ℕ) (hq : 0 < q) (a : ℤ)
    (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    Tterm N q a = (N : ℝ) * (if (q : ℤ) ∣ a then (1 : ℝ) else 0)
      - (majorArcClassIntegral N q a).re := by
  have hN : 2 * paramP N * paramP N ≤ (N : ℝ) := le_of_lt hstrict
  have hTU := Tterm_eq N q a
  have hU := Uterm_eq_delta_sub_majorArc N q hq a hstrict
  have hV := Vterm_eq_re_classWeightedIntegral N q a
  -- the weighted class identity for the derivative kernel
  have hW := integral_minorArcs_class_weighted_cexp_eq N q hq a
  -- relate the weighted class integral to the major-arc weighted integral
  have hweighted : (2 * Real.pi * Complex.I) * classWeightedIntegral N q a
      = -((1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            ∫ α in majorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))) := by
    have h1 : (2 * Real.pi * Complex.I) * classWeightedIntegral N q a
        = ∑ j ∈ Finset.range (2 * N + 1),
            if (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
              then (2 * Real.pi * Complex.I * (((j : ℤ) - (N : ℤ) : ℝ))) *
                ∫ α in minorArcs N, e ((((j : ℤ) - (N : ℤ) : ℝ)) * α) else 0 := by
      unfold classWeightedIntegral
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : (q : ℤ) ∣ ((j : ℤ) - (N : ℤ) - a)
      · rw [if_pos h, if_pos h]
        ring
      · rw [if_neg h, if_neg h]
        ring
    rw [h1, hW]
    -- replace each minor-arc derivative integral by minus the major-arc one
    have hstep : ((1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            ∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ)))
        = -((1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
          e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
            ∫ α in majorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))) := by
      have hs : (∑ b ∈ Finset.range q,
            e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
              ∫ α in minorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ)))
          = -(∑ b ∈ Finset.range q,
            e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
              ∫ α in majorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro b _
        rw [integral_minorArcs_dirichletKernelDeriv_neg_majorArcs N ((b : ℝ) / (q : ℝ)) hN]
        ring
      rw [hs]
      ring
    rw [hstep]
  -- combine
  set MU : ℂ := (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
      e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
        ∫ α in majorArcs N, dirichletKernel N (α + (b : ℝ) / (q : ℝ)) with hMU
  set MV : ℂ := (1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
      e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
        ∫ α in majorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ)) with hMV
  have hcWI : classWeightedIntegral N q a = -((1 / (2 * Real.pi * Complex.I)) * MV) := by
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have h := congrArg (fun z => (1 / (2 * Real.pi * Complex.I)) * z) hweighted
    rw [← mul_assoc, one_div, inv_mul_cancel₀ hne, one_mul] at h
    calc classWeightedIntegral N q a
        = (2 * Real.pi * Complex.I)⁻¹ *
            -((1 / (q : ℂ)) * ∑ b ∈ Finset.range q,
              e (-((a : ℝ) * (b : ℝ) / (q : ℝ))) *
                ∫ α in majorArcs N, dirichletKernelDeriv N (α + (b : ℝ) / (q : ℝ))) := h
      _ = (2 * Real.pi * Complex.I)⁻¹ * -MV := by
          rw [hMV]
      _ = -((1 / (2 * Real.pi * Complex.I)) * MV) := by
          rw [one_div]
          ring
  have hU' : Uterm N q a = (if (q : ℤ) ∣ a then (1 : ℝ) else 0) - MU.re := by
    rw [hU, hMU]
  have hV' : Vterm N q a = (-((1 / (2 * Real.pi * Complex.I)) * MV)).re := by
    rw [hV, hcWI]
  rw [hTU, hU', hV', hMU, hMV]
  simp only [majorArcClassIntegral]
  have hneg : (-((1 / (2 * Real.pi * Complex.I)) * MV)).re
      = -(((1 / (2 * Real.pi * Complex.I)) * MV).re) := Complex.neg_re _
  have hmulN : ((N : ℂ) * MU).re = (N : ℝ) * MU.re := by
    rw [Complex.mul_re]
    simp
  have hsum : ((N : ℂ) * MU + (1 / (2 * Real.pi * Complex.I)) * MV).re
      = (N : ℝ) * MU.re + ((1 / (2 * Real.pi * Complex.I)) * MV).re := by
    rw [Complex.add_re, hmulN]
  rw [hneg, hsum]
  ring


/-- **Tail reduction with an arbitrary pointwise majorant.**  If every class sum in the tail is
bounded by `N * 1_{2d|N} + N * f(d)`, then the weighted tail is bounded by the same expression
summed with the weights `1/phi2(d)`.  This decouples the analytic estimates (which provide the
pointwise majorant `f`) from the (purely combinatorial) tail summation. -/
lemma sum_div_phi2_tail_le_of_pointwise (N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ d ∈ tailIdx N,
      |Tterm N (2 * d) (-(N : ℤ))|
        ≤ (N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)
          + (N : ℝ) * f d) :
    (∑ d ∈ tailIdx N, (1 / phi2 d) * |Tterm N (2 * d) (-(N : ℤ))|)
      ≤ (N : ℝ) * (∑ d ∈ tailIdx N, (1 / phi2 d) *
            (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
          + (N : ℝ) * (∑ d ∈ tailIdx N, (1 / phi2 d) * f d) := by
  have hterm : ∀ d ∈ tailIdx N,
      (1 / phi2 d) * |Tterm N (2 * d) (-(N : ℤ))|
        ≤ (1 / phi2 d) * ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)
          + (N : ℝ) * f d) := by
    intro d hd
    have hdmem : d ∈ tailIdx N := hd
    rw [tailIdx, Finset.mem_filter] at hd
    obtain ⟨hd0, -⟩ := hd
    have hodd : Odd d := (Finset.mem_filter.mp hd0).2.1
    have hphi : (0 : ℝ) < phi2 d := phi2_pos hodd
    exact mul_le_mul_of_nonneg_left (hf d hdmem) (le_of_lt (div_pos one_pos hphi))
  have hsum := Finset.sum_le_sum hterm
  have hsplit : (∑ d ∈ tailIdx N, (1 / phi2 d) *
        ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)
          + (N : ℝ) * f d))
      = (N : ℝ) * (∑ d ∈ tailIdx N, (1 / phi2 d) *
            (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
          + (N : ℝ) * (∑ d ∈ tailIdx N, (1 / phi2 d) * f d) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  exact le_trans hsum (le_of_eq hsplit)


/-- For `d <= N` and `2 <= N`, `log (d+2) <= log N + 2`. -/
lemma log_succ_two_le_log_add (N d : ℕ) (hN : 2 ≤ N) (hd : d ≤ N) :
    Real.log ((d : ℝ) + 2) ≤ Real.log (N : ℝ) + 2 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have h1 : Real.log ((d : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (Nat.add_le_add_right hd 2))
  have h2 : Real.log ((N : ℝ) + 2) ≤ Real.log ((N : ℝ) * 2) := by
    apply Real.log_le_log (by positivity)
    linarith
  have h3 : Real.log ((N : ℝ) * 2) = Real.log (N : ℝ) + Real.log 2 :=
    Real.log_mul (by positivity) (by norm_num)
  have h4 : Real.log 2 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  linarith


/-- The total weight `sum_{d in tailIdx} 1/phi2(d)` is `O((log N)^6 log N)`. -/
lemma sum_inv_phi2_tailIdx_le (Ck : ℝ) (hCkpos : 0 < Ck)
    (hCk : ∀ d : ℕ, Odd d → Squarefree d →
      1 / ((d : ℝ) * phi2 d) ≤ Ck * (Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2)
    (N : ℕ) (hN2 : 2 ≤ N) :
    (∑ d ∈ tailIdx N, 1 / phi2 d)
      ≤ Ck * ((Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ))) := by
  set L : ℝ := Real.log (N : ℝ) with hL
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- pointwise bound
  have hpt : ∀ d ∈ tailIdx N, 1 / phi2 d ≤ Ck * (L + 2) ^ 6 * (1 / (d : ℝ)) := by
    intro d hd
    rw [tailIdx, Finset.mem_filter] at hd
    obtain ⟨hd0, -⟩ := hd
    obtain ⟨hdmem, hodd, hsq⟩ := Finset.mem_filter.mp hd0
    have hdN : d ≤ N := by
      have := Finset.mem_range.mp hdmem
      omega
    have hd1 : 1 ≤ d := by
      rcases hodd with ⟨k, hk⟩
      omega
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hphi : (0 : ℝ) < phi2 d := phi2_pos hodd
    have h := hCk d hodd hsq
    -- 1/phi2 = (1/(d phi2)) * d
    have h1 : 1 / phi2 d = (1 / ((d : ℝ) * phi2 d)) * (d : ℝ) := by
      have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
      have hphine : phi2 d ≠ 0 := ne_of_gt hphi
      field_simp
    have hlogd : Real.log ((d : ℝ) + 2) ≤ L + 2 := by
      rw [hL]
      exact log_succ_two_le_log_add N d hN2 hdN
    have hlog6 : (Real.log ((d : ℝ) + 2)) ^ 6 ≤ (L + 2) ^ 6 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogd 6
    have hCknn : (0 : ℝ) ≤ Ck * (Real.log ((d : ℝ) + 2)) ^ 6 :=
      mul_nonneg (le_of_lt hCkpos) (pow_nonneg (Real.log_nonneg (by linarith)) 6)
    have hstep : (1 / ((d : ℝ) * phi2 d)) * (d : ℝ)
        ≤ (Ck * (Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2) * (d : ℝ) :=
      mul_le_mul_of_nonneg_right h (le_of_lt hdpos)
    have hmid : (Ck * (Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2) * (d : ℝ)
        = Ck * (Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) := by
      field_simp
    have hfin : Ck * (Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ)
        ≤ Ck * (L + 2) ^ 6 * (1 / (d : ℝ)) := by
      rw [show Ck * (Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ)
          = (Ck * (Real.log ((d : ℝ) + 2)) ^ 6) * (1 / (d : ℝ)) from by ring]
      rw [show Ck * (L + 2) ^ 6 * (1 / (d : ℝ))
          = (Ck * (L + 2) ^ 6) * (1 / (d : ℝ)) from by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hlog6 (le_of_lt hCkpos)
    rw [h1]
    exact le_trans hstep (le_trans (le_of_eq hmid) hfin)
  have hsum1 : (∑ d ∈ tailIdx N, 1 / phi2 d)
      ≤ ∑ d ∈ tailIdx N, Ck * (L + 2) ^ 6 * (1 / (d : ℝ)) :=
    Finset.sum_le_sum hpt
  have hsub : tailIdx N ⊆ Finset.range (N + 1) := by
    intro d hd
    rw [tailIdx, Finset.mem_filter] at hd
    exact (Finset.mem_filter.mp hd.1).1
  have hsum2 : (∑ d ∈ tailIdx N, Ck * (L + 2) ^ 6 * (1 / (d : ℝ)))
      ≤ Ck * (L + 2) ^ 6 * (∑ d ∈ Finset.range (N + 1), (1 : ℝ) / (d : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro d _ _
    positivity
  have hharm : (∑ d ∈ Finset.range (N + 1), (1 : ℝ) / (d : ℝ)) ≤ 1 + L := by
    rw [hL]
    rw [Finset.sum_range_succ']
    have hzero : (1 : ℝ) / (((0 : ℕ)) : ℝ) = 0 := by norm_num
    rw [hzero, add_zero]
    have hconv : (∑ i ∈ Finset.range N, (1 : ℝ) / (((i + 1 : ℕ)) : ℝ))
        = ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) := by
      have h1 : (∑ i ∈ Finset.range N, (1 : ℝ) / (((i + 1 : ℕ)) : ℝ))
          = ∑ k ∈ Finset.range (N + 1 - 1), (1 : ℝ) / (((1 + k : ℕ)) : ℝ) := by
        rw [show N = N + 1 - 1 from by omega]
        apply Finset.sum_congr rfl
        intro x _
        rw [Nat.add_comm 1 x]
      rw [h1]
      rw [← Finset.sum_Ico_eq_sum_range (fun x : ℕ => (1 : ℝ) / (x : ℝ)) 1 (N + 1)]
      rw [show Finset.Ico 1 (N + 1) = Finset.Icc 1 N from by
        ext d
        simp only [Finset.mem_Ico, Finset.mem_Icc]
        omega]
    rw [hconv]
    exact sum_Icc_inv_le_log N
  calc (∑ d ∈ tailIdx N, 1 / phi2 d)
      ≤ ∑ d ∈ tailIdx N, Ck * (L + 2) ^ 6 * (1 / (d : ℝ)) := hsum1
    _ ≤ Ck * (L + 2) ^ 6 * (∑ d ∈ Finset.range (N + 1), (1 : ℝ) / (d : ℝ)) := hsum2
    _ ≤ Ck * (L + 2) ^ 6 * (1 + L) := by
        apply mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = Ck * ((Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ))) := by
        rw [show L = Real.log (N : ℝ) from hL]
        ring


/-! ## L1: the exact geometric-integral identity for the weighted class sum `T_m(−N)`

This is the first step of the sharp-range bound (paper (2255) is not used):
`T_m(−N) = m·Re ∫_𝔪 e(−Nα)·G_{2N/m}(e(mα)) dα`, `G_J(x) = Σ_{j<J} (j+1) x^{j+1}`.
-/

/-- The weighted geometric polynomial `G_J(x) = Σ_{j<J} (j+1) x^{j+1}`
(the Abel/summation-by-parts form of `Σ_{i≤J} i x^i`). -/
noncomputable def geomWeight (J : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℂ) * x ^ (j + 1)

lemma continuous_geomWeight (J : ℕ) : Continuous (fun x : ℂ => geomWeight J x) := by
  unfold geomWeight
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_id.pow (j + 1)))

/-- `Σ_{i≤J} i x^i = G_J(x)` (the `i = 0` term vanishes). -/
lemma sum_range_cast_mul_pow_eq_geomWeight (J : ℕ) (x : ℂ) :
    (∑ i ∈ Finset.range (J + 1), (i : ℂ) * x ^ i) = geomWeight J x := by
  rw [Finset.sum_range_succ']
  simp [geomWeight]

/-- Reindex a sum over the multiples of `m` in `[0,2N]` as a range sum. -/
lemma sum_range_filter_dvd_eq_sum_range_div {M : Type*} [AddCommMonoid M]
    (N m : ℕ) (hm : 0 < m) (f : ℕ → M) :
    (∑ j ∈ (Finset.range (2 * N + 1)).filter (fun j => m ∣ j), f j)
      = ∑ i ∈ Finset.range (2 * N / m + 1), f (m * i) := by
  have hfilter : (Finset.range (2 * N / m + 1)).image (fun i => m * i)
      = (Finset.range (2 * N + 1)).filter (fun j => m ∣ j) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have h1 : m * i ≤ 2 * N := by
        calc m * i ≤ m * (2 * N / m) := Nat.mul_le_mul_left m (by omega)
          _ = 2 * N / m * m := Nat.mul_comm m _
          _ ≤ 2 * N := Nat.div_mul_le_self (2 * N) m
      exact ⟨by omega, ⟨i, rfl⟩⟩
    · rintro ⟨hj, i, rfl⟩
      have h2 : i * m ≤ 2 * N := by
        calc i * m = m * i := Nat.mul_comm i m
          _ ≤ 2 * N := by omega
      have hle : i ≤ 2 * N / m := (Nat.le_div_iff_mul_le hm).mpr h2
      exact ⟨by omega, by omega⟩
  rw [← hfilter]
  exact Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hm hxy)

/-- The real part commutes with the set integral of an integrable complex function. -/
lemma integral_re_eq (s : Set ℝ) (F : ℝ → ℂ) (h : MeasureTheory.IntegrableOn F s) :
    ∫ α in s, (F α).re = (∫ α in s, F α).re := by
  have h1 : ∫ α in s, Complex.reCLM (F α) = Complex.reCLM (∫ α in s, F α) :=
    ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) Complex.reCLM h
  rw [show (fun α : ℝ => (F α).re) = (fun α : ℝ => Complex.reCLM (F α)) from
    funext fun α => (Complex.reCLM_apply (F α)).symm]
  rw [show (∫ α in s, F α).re = Complex.reCLM (∫ α in s, F α) from
    (Complex.reCLM_apply _).symm]
  exact h1

/-- Exact `k`-domain identity: the weighted class sum `T_m(−N)` is `m` times the real part of
the single minor-arc integral of `e(−Nα)·G_{2N/m}(e(mα))`. -/
lemma Tterm_eq_geometric_integral (N m : ℕ) (hm : 1 ≤ m) :
    Tterm N m (-(N : ℤ))
      = (m : ℝ) * (∫ α in minorArcs N,
          e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))).re := by
  have hmpos : 0 < m := hm
  have hsub : minorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1.1, hx.1.2⟩
  have hmeas : MeasurableSet (minorArcs N) := by
    unfold minorArcs
    exact measurableSet_Icc.diff (majorArcs_measurable N)
  -- (1) `Tterm N m (−N)` as a filtered sum over the multiples of `m`, with weight `j`
  have hT : Tterm N m (-(N : ℤ))
      = ∑ j ∈ (Finset.range (2 * N + 1)).filter (fun j => m ∣ j),
          (j : ℝ) * kappa N ((j : ℤ) - (N : ℤ)) := by
    unfold Tterm
    have step : ∀ j : ℕ,
        (if ((m : ℤ) ∣ ((j : ℤ) - (N : ℤ) - -(N : ℤ)))
          then ((N : ℝ) + (((j : ℤ) - (N : ℤ) : ℝ))) * kappa N ((j : ℤ) - (N : ℤ)) else 0)
        = (if m ∣ j then (j : ℝ) * kappa N ((j : ℤ) - (N : ℤ)) else 0) := by
      intro j
      have harg : ((j : ℤ) - (N : ℤ) - -(N : ℤ)) = (j : ℤ) := by ring
      have hw : (N : ℝ) + ((j : ℤ) - (N : ℤ) : ℝ) = (j : ℝ) := by push_cast; ring
      have hdvd : ((m : ℤ) ∣ ((j : ℤ) - (N : ℤ) - -(N : ℤ))) ↔ m ∣ j := by
        rw [harg, Int.natCast_dvd_natCast]
      by_cases h : m ∣ j
      · rw [if_pos (hdvd.mpr h), if_pos h, hw]
      · rw [if_neg (fun hh => h (hdvd.mp hh)), if_neg h]
    simp only [step]
    rw [Finset.sum_filter]
  -- (2) reindex as a range sum and expand each `κ` as a minor-arc integral
  have hS : Tterm N m (-(N : ℤ))
      = ∫ α in minorArcs N, ∑ i ∈ Finset.range (2 * N / m + 1),
          ((m * i : ℕ) : ℝ) * (e (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ) * α)).re := by
    rw [hT, sum_range_filter_dvd_eq_sum_range_div N m hmpos]
    have hkap : ∀ i : ℕ, kappa N ((((m * i : ℕ)) : ℤ) - (N : ℤ))
        = ∫ α in minorArcs N, (e (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ) * α)).re := by
      intro i
      unfold kappa
      push_cast
      rfl
    simp only [hkap]
    have hInt : ∀ i ∈ Finset.range (2 * N / m + 1), MeasureTheory.IntegrableOn
        (fun α : ℝ => ((m * i : ℕ) : ℝ) * (e (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ) * α)).re)
        (minorArcs N) := by
      intro i _
      have hcont : Continuous (fun α : ℝ =>
          ((m * i : ℕ) : ℝ) * (e (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ) * α)).re) := by
        apply Continuous.mul continuous_const
        exact Complex.continuous_re.comp
          (e_continuous.comp (continuous_const.mul continuous_id))
      exact (hcont.integrableOn_Icc).mono_set hsub
    rw [MeasureTheory.integral_finsetSum (Finset.range (2 * N / m + 1)) hInt]
    apply Finset.sum_congr rfl
    intro i hi
    rw [MeasureTheory.integral_const_mul]
  -- (3) pointwise complex identity
  have hpoint : ∀ α : ℝ,
      (∑ i ∈ Finset.range (2 * N / m + 1),
          (((m * i : ℕ) : ℝ) : ℂ) * e (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ) * α))
        = (m : ℂ) * e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α)) := by
    intro α
    have hterm : ∀ i : ℕ, e (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ) * α)
        = e (-((N : ℝ) * α)) * (e ((m : ℝ) * α)) ^ i := by
      intro i
      have harg : (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ)) * α
          = (i : ℝ) * ((m : ℝ) * α) + -((N : ℝ) * α) := by push_cast; ring
      rw [harg, ← e_add, e_nat_mul]
      ring
    calc (∑ i ∈ Finset.range (2 * N / m + 1),
          (((m * i : ℕ) : ℝ) : ℂ) * e (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ) * α))
        = ∑ i ∈ Finset.range (2 * N / m + 1),
            ((m : ℂ) * e (-((N : ℝ) * α))) * ((i : ℂ) * (e ((m : ℝ) * α)) ^ i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hterm i]
          have hc : ((((m * i : ℕ) : ℝ) : ℂ)) = (m : ℂ) * (i : ℂ) := by push_cast; ring
          rw [hc]; ring
      _ = ((m : ℂ) * e (-((N : ℝ) * α))) *
            (∑ i ∈ Finset.range (2 * N / m + 1), (i : ℂ) * (e ((m : ℝ) * α)) ^ i) := by
          rw [Finset.mul_sum]
      _ = (m : ℂ) * e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α)) := by
          rw [sum_range_cast_mul_pow_eq_geomWeight]
  -- (4) real form of the pointwise identity
  have hreal : ∀ α : ℝ,
      (∑ i ∈ Finset.range (2 * N / m + 1),
          ((m * i : ℕ) : ℝ) * (e (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ) * α)).re)
        = ((m : ℂ) * e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))).re := by
    intro α
    have h1 : (∑ i ∈ Finset.range (2 * N / m + 1),
          ((m * i : ℕ) : ℝ) * (e (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ) * α)).re)
        = (∑ i ∈ Finset.range (2 * N / m + 1),
          ((((m * i : ℕ) : ℝ) : ℂ) * e (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ) * α))).re := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Complex.mul_re]
      simp
    rw [h1, hpoint α]
  -- (5) assemble
  have hcontF : Continuous (fun α : ℝ =>
      (m : ℂ) * e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))) := by
    apply Continuous.mul (Continuous.mul continuous_const _) _
    · exact e_continuous.comp ((continuous_const.mul continuous_id).neg)
    · exact (continuous_geomWeight _).comp (e_continuous.comp (continuous_const.mul continuous_id))
  have hintF : MeasureTheory.IntegrableOn (fun α : ℝ =>
      (m : ℂ) * e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))) (minorArcs N) :=
    (hcontF.integrableOn_Icc).mono_set hsub
  rw [hS]
  rw [show (∫ α in minorArcs N, ∑ i ∈ Finset.range (2 * N / m + 1),
        ((m * i : ℕ) : ℝ) * (e (((((m * i : ℕ)) : ℤ) - (N : ℤ) : ℝ) * α)).re)
      = ∫ α in minorArcs N,
          ((m : ℂ) * e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))).re from by
    apply MeasureTheory.setIntegral_congr_fun hmeas
    intro α _
    exact hreal α]
  have hfin : (∫ α in minorArcs N,
        ((m : ℂ) * e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))).re)
      = (m : ℝ) * (∫ α in minorArcs N,
          e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))).re := by
    rw [integral_re_eq (minorArcs N) _ hintF]
    rw [show (∫ α in minorArcs N,
          (m : ℂ) * e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α)))
        = (m : ℂ) * (∫ α in minorArcs N,
          e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))) from by
      rw [show (fun α : ℝ =>
            (m : ℂ) * e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α)))
          = (fun α : ℝ =>
            (m : ℂ) * (e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α)))) from
        funext fun α => by ring]
      rw [MeasureTheory.integral_const_mul]]
    rw [show ((m : ℂ) * (∫ α in minorArcs N,
            e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α)))).re
        = (m : ℝ) * (∫ α in minorArcs N,
            e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))).re from by
      rw [Complex.mul_re]
      simp]
  exact hfin


/-! ## L2 (part 1): the whole-circle integral of the geometric integrand, and the Icc/arc split

`int_0^1 e(-Nx) G_{2N/m}(e(mx)) dx = (N/m)·1_{m|N}` in norm form, and
`T_m(-N) = m·Re int_{Icc 0 1} F - m·Re Σ_{q<=P} Σ_{(a,q)=1} int_{majorArc q a} F`.
-/

/-- `∫_0^1 e(k x) dx = 1` if `k = 0`, else `0`. -/
lemma intervalIntegral_cexp_int (k : ℤ) :
    (∫ x in (0:ℝ)..1, e ((k:ℝ) * x)) = if k = 0 then (1:ℂ) else 0 := by
  have h := e_integral_orthonormal k 0
  have hfun : (fun x : ℝ => e ((k:ℝ)*x) * e (-(((0:ℤ):ℝ) * x))) = (fun x : ℝ => e ((k:ℝ)*x)) := by
    funext x
    have hz : -(((0:ℤ):ℝ) * x) = (0:ℝ) := by push_cast; ring
    rw [hz, show e (0:ℝ) = 1 from by simpa using e_int 0, mul_one]
  rw [hfun] at h
  exact h

/-- Pointwise form of the geometric integrand: `e(-Nx)·G_J(e(mx)) = Σ_{j<J} (j+1)·e((m(j+1)-N)x)`. -/
lemma cexp_mul_geomWeight_eq_sum (N m J : ℕ) (x : ℝ) :
    e (-((N:ℝ)*x)) * geomWeight J (e ((m:ℝ)*x))
      = ∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℂ)
          * e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ) : ℤ) : ℝ) * x) := by
  unfold geomWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h1 : (e ((m:ℝ)*x)) ^ (j+1) = e ((((j+1:ℕ):ℝ) * ((m:ℝ)*x))) :=
    (e_nat_mul (j+1) ((m:ℝ)*x)).symm
  rw [h1]
  calc e (-((N:ℝ)*x)) * (((j + 1 : ℕ) : ℂ) * e ((((j+1:ℕ):ℝ)) * ((m:ℝ)*x)))
      = ((j + 1 : ℕ) : ℂ) * (e (-((N:ℝ)*x)) * e ((((j+1:ℕ):ℝ)) * ((m:ℝ)*x))) := by ring
    _ = ((j + 1 : ℕ) : ℂ) * e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ) : ℤ) : ℝ) * x) := by
        rw [e_add]
        congr 1
        push_cast
        ring_nf

/-- Bound: `‖∫_0^1 e(-Nx)·G_J(e(mx)) dx‖ ≤ N/m` (when `m | N`, else `0`). -/
lemma norm_intervalIntegral_cexp_geomWeight_le (N m : ℕ) (hm : 1 ≤ m) :
    ‖∫ x in (0:ℝ)..1, e (-((N:ℝ)*x)) * geomWeight (2*N/m) (e ((m:ℝ)*x))‖
      ≤ if m ∣ N then (N:ℝ) / (m:ℝ) else 0 := by
  have hmpos : 0 < m := hm
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hmpos
  have hpt : ∀ x : ℝ, e (-((N:ℝ)*x)) * geomWeight (2*N/m) (e ((m:ℝ)*x))
      = ∑ j ∈ Finset.range (2*N/m), ((j + 1 : ℕ) : ℂ)
          * e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ) : ℤ) : ℝ) * x) :=
    fun x => cexp_mul_geomWeight_eq_sum N m (2*N/m) x
  simp only [hpt]
  have hInt : ∀ j ∈ Finset.range (2*N/m), IntervalIntegrable (fun x : ℝ =>
      ((j + 1 : ℕ) : ℂ) * e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ) : ℤ) : ℝ) * x)) MeasureTheory.volume 0 1 :=
    fun j hj => (continuous_const.mul
      (e_continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint : (∫ x in (0:ℝ)..1, ∑ j ∈ Finset.range (2*N/m), ((j + 1 : ℕ) : ℂ)
        * e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ) : ℤ) : ℝ) * x))
      = ∑ j ∈ Finset.range (2*N/m), ∫ x in (0:ℝ)..1, ((j + 1 : ℕ) : ℂ)
        * e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ) : ℤ) : ℝ) * x) :=
    intervalIntegral.integral_finsetSum hInt
  rw [hint]
  -- exact value of each term
  have hterm : ∀ j : ℕ,
      (∫ x in (0:ℝ)..1, ((j + 1 : ℕ) : ℂ)
          * e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ) : ℤ) : ℝ) * x))
        = ((j + 1 : ℕ) : ℂ)
          * (if ((((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ)) = 0) then (1:ℂ) else 0) := by
    intro j
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_cexp_int (((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ))]
  simp only [hterm]
  -- sum over the `j` with `m*(j+1) = N`
  have hk0 : ∀ j : ℕ, ((((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ)) = 0) ↔ (m * (j+1) = N) := by
    intro j
    constructor
    · intro h
      have h1 : (m : ℤ) * ((j+1:ℕ) : ℤ) = (N : ℤ) := by
        have := sub_eq_zero.mp h
        simpa using this
      have h2 : ((m * (j+1) : ℕ) : ℤ) = (N : ℤ) := by push_cast; exact h1
      exact_mod_cast h2
    · intro h
      have h1 : ((m * (j+1) : ℕ) : ℤ) = (N : ℤ) := by exact_mod_cast h
      show (m : ℤ) * ((j+1:ℕ) : ℤ) - (N : ℤ) = 0
      rw [← h1]; push_cast; ring
  set s : Finset ℕ := (Finset.range (2*N/m)).filter (fun j => m * (j+1) = N) with hs
  have hsum : (∑ j ∈ Finset.range (2*N/m), ((j + 1 : ℕ) : ℂ)
        * (if ((((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ)) = 0) then (1:ℂ) else 0))
      = ∑ j ∈ s, ((j + 1 : ℕ) : ℂ) := by
    rw [hs, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : ((((m : ℤ) * ((j + 1 : ℕ) : ℤ)) - (N : ℤ)) = 0)
    · rw [if_pos h, mul_one, if_pos ((hk0 j).mp h)]
    · rw [if_neg h, mul_zero, if_neg (fun hh => h ((hk0 j).mpr hh))]
  rw [hsum]
  -- cardinality and value bound
  have hcard : s.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j1 hj1 j2 hj2
    rw [hs, Finset.mem_filter] at hj1 hj2
    exact Nat.succ_injective (Nat.mul_left_cancel hmpos (hj1.2.trans hj2.2.symm))
  by_cases hmn : m ∣ N
  · rw [if_pos hmn]
    have heach : ∀ j ∈ s, j + 1 = N / m := by
      intro j hj
      rw [hs, Finset.mem_filter] at hj
      exact Nat.eq_div_of_mul_eq_right hmpos.ne' hj.2
    have hsumK : ((∑ j ∈ s, (j + 1) : ℕ)) = s.card * (N / m) := by
      calc ((∑ j ∈ s, (j + 1) : ℕ)) = ((∑ _j ∈ s, (N / m) : ℕ)) :=
            Finset.sum_congr rfl heach
        _ = s.card * (N / m) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    have hK : ((∑ j ∈ s, (j + 1) : ℕ)) ≤ N / m := by
      rw [hsumK]
      calc s.card * (N / m) ≤ 1 * (N / m) := Nat.mul_le_mul_right _ hcard
        _ = N / m := one_mul _
    have hcast : ((↑((∑ j ∈ s, (j + 1) : ℕ)) : ℂ)) = ∑ j ∈ s, ((j + 1 : ℕ) : ℂ) := by
      exact Nat.cast_sum s (fun j => j + 1)
    have hnorm : ‖(↑((∑ j ∈ s, (j + 1) : ℕ)) : ℂ)‖ = ((↑((∑ j ∈ s, (j + 1) : ℕ)) : ℝ)) := by
      exact Complex.norm_natCast _
    calc ‖∑ j ∈ s, ((j + 1 : ℕ) : ℂ)‖
        = ‖(↑((∑ j ∈ s, (j + 1) : ℕ)) : ℂ)‖ := by rw [hcast]
      _ = ((↑((∑ j ∈ s, (j + 1) : ℕ)) : ℝ)) := hnorm
      _ ≤ ((↑(N / m : ℕ)) : ℝ) := by exact_mod_cast hK
      _ = (N:ℝ)/(m:ℝ) := by
          have hd : ((N / m : ℕ) : ℝ) * (m:ℝ) = (N:ℝ) := by
            rw [← Nat.cast_mul, Nat.div_mul_cancel hmn]
          field_simp
          linarith [hd]
  · rw [if_neg hmn]
    have hempty : s = ∅ := by
      rw [hs, Finset.filter_eq_empty_iff]
      intro j hj hmul
      exact hmn ⟨j+1, hmul.symm⟩
    rw [hempty]
    simp

/-- The minor-arc form of the identity, split as: whole-circle integral minus the sum over the
major arcs (Lemma 17.9a decomposition, but with the exact geometric integrand). -/
lemma Tterm_eq_geom_Icc_sub_arcs (N m : ℕ) (hm : 1 ≤ m)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    Tterm N m (-(N : ℤ))
      = (m : ℝ) * (∫ x in Set.Icc (0 : ℝ) 1,
            e (-((N : ℝ) * x)) * geomWeight (2 * N / m) (e ((m : ℝ) * x))).re
        - (m : ℝ) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ∫ α in majorArc N q a,
                e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))).re := by
  rw [Tterm_eq_geometric_integral N m hm]
  have hf : Continuous (fun x : ℝ =>
      e (-((N : ℝ) * x)) * geomWeight (2 * N / m) (e ((m : ℝ) * x))) := by
    apply Continuous.mul
    · exact e_continuous.comp ((continuous_const.mul continuous_id).neg)
    · exact (continuous_geomWeight _).comp (e_continuous.comp (continuous_const.mul continuous_id))
  rw [integral_minorArcs_eq_Icc_sub_sum N hf hN]
  rw [Complex.sub_re, mul_sub]


/-! ## L2a (arc distances), L2c-1 (`Σφ ≤ P²`), L3-2 (easy half), L5-1 (large tail, re-created)

`norm_one_sub_e`, `distToInteger (m a/q) >= 1/q` for `q ∤ m`, `Σ_{q<=P} φ(q) <= P^2`,
`‖∫_a^b e(kx)‖ <= b-a`, and the large-tail pair `tailLargeIdx` / `sum_inv_mul_phi2_tailLarge_le`
(the latter two were announced in round 76 but never landed; re-created here).
-/

/-! ## L2a-1: `‖1 − e x‖ = 2|sin (π x)|` -/

/-- `‖1 - e x‖ = 2 * |sin (π x)|` (chord length on the unit circle). -/
lemma norm_one_sub_e (x : ℝ) : ‖1 - e x‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hexp : e x = Complex.exp (((2 * Real.pi * x : ℝ)) * Complex.I) := by
    unfold e
    congr 1
    push_cast
    ring
  have hzR : (((((2 * Real.pi * x : ℝ)) : ℂ) * Complex.I).re) = 0 := by simp
  have hzI : (((((2 * Real.pi * x : ℝ)) : ℂ) * Complex.I).im) = 2 * Real.pi * x := by
    simp [Complex.mul_im]
  have hre : (1 - e x).re = 1 - Real.cos (2 * Real.pi * x) := by
    rw [hexp, Complex.sub_re, Complex.one_re, Complex.exp_re, hzR, hzI]
    norm_num
  have him : (1 - e x).im = -(Real.sin (2 * Real.pi * x)) := by
    rw [hexp, Complex.sub_im, Complex.one_im, Complex.exp_im, hzR, hzI]
    norm_num
  have hns : Complex.normSq (1 - e x) = 4 * (Real.sin (Real.pi * x)) ^ 2 := by
    rw [Complex.normSq_apply, hre, him]
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    have h2 := Real.sin_sq_add_cos_sq (Real.pi * x)
    have h3 : Real.cos (2 * Real.pi * x) = 2 * (Real.cos (Real.pi * x)) ^ 2 - 1 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) from by ring, Real.cos_two_mul]
    nlinarith
  rw [Complex.norm_def, hns]
  rw [show (4 * (Real.sin (Real.pi * x)) ^ 2) = (2 * |Real.sin (Real.pi * x)|) ^ 2 from by
    rw [mul_pow, sq_abs]; norm_num]
  rw [Real.sqrt_sq (by positivity)]

/-! ## L2a-2: distance of `m a / q` to the integers -/

/-- If `distToInteger x < ε` then some integer is within `ε` of `x`. -/
lemma exists_abs_sub_lt_of_distToInteger_lt (x : ℝ) {ε : ℝ} (h : distToInteger x < ε) :
    ∃ n : ℤ, |x - (n : ℝ)| < ε := by
  rw [distToInteger] at h
  rcases min_lt_iff.mp h with h1 | h2
  · refine ⟨Int.floor x, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    exact h1
  · refine ⟨Int.ceil x, ?_⟩
    have hnonpos : x - (Int.ceil x : ℝ) ≤ 0 := sub_nonpos.mpr (Int.le_ceil x)
    rw [abs_of_nonpos hnonpos]
    linarith

/-- `1/q ≤ ‖m a / q‖` when `q ∤ m` and `(a, q) = 1`. -/
lemma one_div_le_distToInteger_mul_div (m a q : ℕ) (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    (hqm : ¬ q ∣ m) : (1 : ℝ) / (q : ℝ) ≤ distToInteger ((m : ℝ) * (a : ℝ) / (q : ℝ)) := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  by_contra hcon
  have hlt : distToInteger ((m : ℝ) * (a : ℝ) / (q : ℝ)) < 1 / (q : ℝ) := by
    simpa using lt_of_not_ge hcon
  obtain ⟨n, hn⟩ := exists_abs_sub_lt_of_distToInteger_lt _ hlt
  have hcast : ((m : ℝ) * (a : ℝ) / (q : ℝ)) = (((m * a : ℕ) : ℝ) / (q : ℝ)) := by
    push_cast
    ring
  rw [hcast] at hn
  have hlt1 : |(((m * a : ℕ) : ℝ) - (n : ℝ) * (q : ℝ))| < 1 := by
    have hfac : (((m * a : ℕ) : ℝ) - (n : ℝ) * (q : ℝ))
        = ((((m * a : ℕ) : ℝ) / (q : ℝ) - (n : ℝ))) * (q : ℝ) := by
      field_simp
    rw [hfac, abs_mul, abs_of_pos hqR]
    calc |(((m * a : ℕ) : ℝ) / (q : ℝ) - (n : ℝ))| * (q : ℝ)
        < (1 / (q : ℝ)) * (q : ℝ) := mul_lt_mul_of_pos_right hn hqR
      _ = 1 := by field_simp
  set z : ℤ := ((m * a : ℕ) : ℤ) - n * (q : ℤ) with hz
  have hzR : (z : ℝ) = ((m * a : ℕ) : ℝ) - (n : ℝ) * (q : ℝ) := by
    rw [hz]
    push_cast
    ring
  have hz1 : |(z : ℝ)| < 1 := by rw [hzR]; exact hlt1
  have hz0 : z = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      have h2 : (1 : ℤ) ≤ |z| := Int.one_le_abs hne
      exact_mod_cast h2
    linarith
  have hEq : ((m * a : ℕ) : ℤ) = n * (q : ℤ) := by
    have hzz := hz0
    rw [hz] at hzz
    linarith
  have hdvd : (q : ℤ) ∣ ((m * a : ℕ) : ℤ) := ⟨n, by rw [hEq]; ring⟩
  have hdvdN : q ∣ m * a := by exact_mod_cast hdvd
  have hqm' : q ∣ m := by
    have hcop' : Nat.Coprime q a := hcop.symm
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop' (by rwa [mul_comm] at hdvdN)
  exact hqm hqm'

/-! ## L2c-1: `Σ_{q≤P} φ(q) ≤ P²` -/

/-- `Σ_{q < P+1} q = P (P+1)/2` (as a real sum). -/
lemma sum_range_cast_eq (P : ℕ) :
    (∑ q ∈ Finset.range (P + 1), (q : ℝ)) = (P : ℝ) * ((P : ℝ) + 1) / 2 := by
  induction P with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

lemma eulerPhi_le_self (q : ℕ) : eulerPhi q ≤ (q : ℝ) := by
  unfold eulerPhi
  exact_mod_cast Nat.totient_le q

/-- `Σ_{q ≤ P} φ(q) ≤ P^2`. -/
lemma sum_eulerPhi_range_le_sq (P : ℕ) :
    (∑ q ∈ Finset.range (P + 1), eulerPhi q) ≤ (P : ℝ) ^ 2 := by
  have h1 : (∑ q ∈ Finset.range (P + 1), eulerPhi q)
      ≤ ∑ q ∈ Finset.range (P + 1), (q : ℝ) :=
    Finset.sum_le_sum (fun q _ => eulerPhi_le_self q)
  have h2 := sum_range_cast_eq P
  rw [h2] at h1
  have hP : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have h3 : (P : ℝ) * ((P : ℝ) + 1) / 2 ≤ (P : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos P with h0 | hpos
    · subst h0
      norm_num
    · have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hpos
      have h4 : (P : ℝ) * 1 ≤ (P : ℝ) * (P : ℝ) :=
        mul_le_mul_of_nonneg_left hP1 hP
      nlinarith [h4]
  linarith

/-! ## L3-2 (easy half): the norm of `e` and the trivial integral bound -/

/-- `‖e x‖ = 1`. -/
lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  simp

/-- `‖∫_a^b e(k x) dx‖ ≤ b - a` for `a ≤ b` (the `2Δ` half of the two-sided bound). -/
lemma norm_intervalIntegral_cexp_le (k : ℤ) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ x in a..b, e ((k : ℝ) * x)‖ ≤ b - a := by
  have h1 := intervalIntegral.norm_integral_le_integral_norm
    (f := fun x : ℝ => e ((k : ℝ) * x)) (a := a) (b := b)
    (μ := MeasureTheory.volume) hab
  have h2 : (∫ x in a..b, ‖e ((k : ℝ) * x)‖) = b - a := by
    simp [norm_e]
  linarith [h1, h2]

/-! ## L5-1: the large part of the tail (re-created; announced in round 76 but never landed) -/

/-- The large part of the tail: `d ∈ tailIdx N` with `d > D`, `D = ceil (P^2 (log N + 2)^6)`. -/
noncomputable def tailLargeIdx (N : ℕ) : Finset ℕ :=
  (tailIdx N).filter
    (fun d => Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) < d)

lemma mem_tailIdx_iff (N d : ℕ) :
    d ∈ tailIdx N ↔ d ≤ N ∧ Odd d ∧ Squarefree d ∧ 2 * paramP N < (2 * d : ℕ) := by
  rw [tailIdx, Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hdN, hodd, hsq⟩, hbig⟩
    refine ⟨by omega, hodd, hsq, ?_⟩
    have : ¬ ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N := hbig
    exact not_le.mp this
  · rintro ⟨hdN, hodd, hsq, hbig⟩
    exact ⟨⟨by omega, hodd, hsq⟩, not_le.mpr hbig⟩

/-- `Σ_{d ∈ tailLargeIdx} 1/(d φ₂(d)) ≤ Ck (log N + 2)^6 / D`, `D = ceil (P^2 (log N + 2)^6)`. -/
lemma sum_inv_mul_phi2_tailLarge_le (Ck : ℝ) (hCkpos : 0 < Ck)
    (hCk : ∀ d : ℕ, Odd d → Squarefree d →
      1 / ((d : ℝ) * phi2 d) ≤ Ck * (Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2)
    (N : ℕ) (hN2 : 2 ≤ N)
    (hDleN : Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) ≤ N) :
    (∑ d ∈ tailLargeIdx N, 1 / ((d : ℝ) * phi2 d))
      ≤ Ck * ((Real.log (N : ℝ) + 2) ^ 6 *
          (1 / ((Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℕ) : ℝ))) := by
  set D : ℕ := Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) with hD
  have hDpos : 0 < D := by
    rw [hD]
    apply Nat.ceil_pos.mpr
    have hP2 : 0 < (paramP N) ^ 2 := by
      have := paramP_pos N
      positivity
    have hlog : 0 < Real.log ((N : ℝ) + 2) := by
      apply Real.log_pos
      have hNR : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    positivity
  have hsub : tailLargeIdx N ⊆ (Finset.range (N + 1)).filter (fun d => D < d) := by
    intro d hd
    rw [tailLargeIdx, Finset.mem_filter] at hd
    obtain ⟨hd1, hd2⟩ := hd
    rw [mem_tailIdx_iff] at hd1
    obtain ⟨hdN, -, -, -⟩ := hd1
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [hD]; exact hd2⟩
  have hterm : ∀ d ∈ tailLargeIdx N, 1 / ((d : ℝ) * phi2 d)
      ≤ Ck * (Real.log (N : ℝ) + 2) ^ 6 * (1 / (d : ℝ) ^ 2) := by
    intro d hd
    rw [tailLargeIdx, Finset.mem_filter] at hd
    obtain ⟨hd1, -⟩ := hd
    rw [mem_tailIdx_iff] at hd1
    obtain ⟨hdle, hodd, hsq, -⟩ := hd1
    have hstep := hCk d hodd hsq
    have hlog_le : Real.log ((d : ℝ) + 2) ≤ Real.log (N : ℝ) + 2 :=
      log_succ_two_le_log_add N d hN2 hdle
    have hlog0 : 0 ≤ Real.log ((d : ℝ) + 2) := by
      apply Real.log_nonneg
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    have hpow : (Real.log ((d : ℝ) + 2)) ^ 6 ≤ (Real.log (N : ℝ) + 2) ^ 6 :=
      pow_le_pow_left₀ hlog0 hlog_le 6
    calc 1 / ((d : ℝ) * phi2 d)
        ≤ Ck * (Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2 := hstep
      _ = Ck * (Real.log ((d : ℝ) + 2)) ^ 6 * (1 / (d : ℝ) ^ 2) := by ring
      _ ≤ Ck * (Real.log (N : ℝ) + 2) ^ 6 * (1 / (d : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left hpow hCkpos.le
  calc (∑ d ∈ tailLargeIdx N, 1 / ((d : ℝ) * phi2 d))
      ≤ ∑ d ∈ tailLargeIdx N, Ck * (Real.log (N : ℝ) + 2) ^ 6 * (1 / (d : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = Ck * (Real.log (N : ℝ) + 2) ^ 6 *
          (∑ d ∈ tailLargeIdx N, 1 / (d : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ Ck * (Real.log (N : ℝ) + 2) ^ 6 *
          (∑ d ∈ (Finset.range (N + 1)).filter (fun d => D < d), 1 / (d : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    _ ≤ Ck * (Real.log (N : ℝ) + 2) ^ 6 * (1 / (D : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_inv_sq_tail_le N D hDleN (by omega)
    _ = Ck * ((Real.log (N : ℝ) + 2) ^ 6 *
          (1 / ((Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℕ) : ℝ))) := by
        rw [hD]
        ring


/-! ## L2c-2 (core): the non-aligned arc distance bound `‖1 - e(m α)‖ >= 2/q`

`norm_one_sub_e_mul_div_ge` (`4/q` at a reduced shifted pole), `exists_majorArc_decomp`
(`α = a/q + n + β`, `|β| <= Δ_q`), and `norm_one_sub_e_ge_on_majorArc`.
-/

/-! ## L2c-2: the non-aligned arcs contribute at most `4 J P^3 / N` -/

/-- `‖1 - e (m a / q)‖ ≥ 4/q` for `q ∤ m`, `(a,q) = 1`, `q ≥ 2`. -/
lemma norm_one_sub_e_mul_div_ge (m a q : ℕ) (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    (hqm : ¬ q ∣ m) :
    (4 : ℝ) / (q : ℝ) ≤ ‖1 - e ((m : ℝ) * (a : ℝ) / (q : ℝ))‖ := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hdist : (1 : ℝ) / (q : ℝ) ≤ distToInteger ((m : ℝ) * (a : ℝ) / (q : ℝ)) :=
    one_div_le_distToInteger_mul_div m a q hq hcop hqm
  have hsin := abs_sin_ge_two_mul_distToInteger ((m : ℝ) * (a : ℝ) / (q : ℝ))
  rw [norm_one_sub_e]
  have h2 : 2 * ((1 : ℝ) / (q : ℝ))
      ≤ |Real.sin (Real.pi * ((m : ℝ) * (a : ℝ) / (q : ℝ)))| := by
    calc 2 * ((1 : ℝ) / (q : ℝ)) = 2 * (1 / (q : ℝ)) := rfl
      _ ≤ 2 * distToInteger ((m : ℝ) * (a : ℝ) / (q : ℝ)) := by linarith
      _ ≤ |Real.sin (Real.pi * ((m : ℝ) * (a : ℝ) / (q : ℝ)))| := hsin
  calc (4 : ℝ) / (q : ℝ) = 2 * (2 * ((1 : ℝ) / (q : ℝ))) := by ring
    _ ≤ 2 * |Real.sin (Real.pi * ((m : ℝ) * (a : ℝ) / (q : ℝ)))| := by linarith

/-- The decomposition of `α` on a major arc: `α = a/q + n + β` with `|β| ≤ Δ_q`. -/
lemma exists_majorArc_decomp (N q a : ℕ) {α : ℝ} (hα : α ∈ majorArc N q a) :
    ∃ n : ℤ, ∃ β : ℝ, |β| ≤ paramDelta N q ∧ α = (a : ℝ) / (q : ℝ) + (n : ℝ) + β := by
  rw [majorArc] at hα
  obtain ⟨-, -, hdist⟩ := hα
  rw [distToInteger_le_iff_exists] at hdist
  obtain ⟨n, hn⟩ := hdist
  refine ⟨n, α - (a : ℝ) / (q : ℝ) - (n : ℝ), hn, ?_⟩
  · ring

/-- On a non-aligned major arc, `‖1 - e (m α)‖ ≥ 2/q`. -/
lemma norm_one_sub_e_ge_on_majorArc (N m q a : ℕ) (hm : 1 ≤ m)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q)
    (hcop : Nat.Coprime a q) (hqm : ¬ q ∣ m)
    (hmP : (m : ℝ) * paramP N * 2 * Real.pi ≤ (N : ℝ)) :
    ∀ α ∈ majorArc N q a, (2 : ℝ) / (q : ℝ) ≤ ‖1 - e ((m : ℝ) * α)‖ := by
  intro α hα
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hPpos : 0 < paramP N := paramP_pos N
  have hNpos : 0 < (N : ℝ) := by nlinarith [paramP_ge_one N, hN]
  have hNposN : 0 < N := by exact_mod_cast hNpos
  have hdelta : paramDelta N q = paramP N / ((q : ℝ) * (N : ℝ)) := by
    unfold paramDelta paramQ arcScale paramP
    field_simp
  obtain ⟨n, β, hβle, hαeq⟩ := exists_majorArc_decomp N q a hα
  have hβle' : |β| ≤ paramP N / ((q : ℝ) * (N : ℝ)) := by rwa [← hdelta]
  have hmn : e ((m : ℝ) * (n : ℝ)) = 1 := by
    have hcast : (m : ℝ) * (n : ℝ) = (((m : ℤ) * n : ℤ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact e_int _
  have emα : e ((m : ℝ) * α) = e ((m : ℝ) * ((a : ℝ) / (q : ℝ))) * e ((m : ℝ) * β) := by
    rw [hαeq]
    have hsum : (m : ℝ) * ((a : ℝ) / (q : ℝ) + (n : ℝ) + β)
        = ((m : ℝ) * ((a : ℝ) / (q : ℝ)) + (m : ℝ) * (n : ℝ)) + (m : ℝ) * β := by ring
    rw [hsum, ← e_add, ← e_add, hmn, mul_one]
  have hmain : (4 : ℝ) / (q : ℝ) ≤ ‖1 - e ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ := by
    have hcast : (m : ℝ) * ((a : ℝ) / (q : ℝ)) = (m : ℝ) * (a : ℝ) / (q : ℝ) := by ring
    rw [hcast]
    exact norm_one_sub_e_mul_div_ge m a q hq hcop hqm
  have hsmall : ‖e ((m : ℝ) * β) - 1‖ ≤ 2 / (q : ℝ) := by
    have hmβ_le : |(m : ℝ) * β| ≤ (m : ℝ) * (paramP N / ((q : ℝ) * (N : ℝ))) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ))]
      exact mul_le_mul_of_nonneg_left hβle' (by positivity)
    have hmβ_le2 : |(m : ℝ) * β| ≤ 1 / (2 * Real.pi * (q : ℝ)) := by
      have h1 : (m : ℝ) * (paramP N / ((q : ℝ) * (N : ℝ)))
          = (m : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)) := by ring
      rw [h1] at hmβ_le
      have hstep : (m : ℝ) * paramP N / ((q : ℝ) * (N : ℝ))
          ≤ 1 / (2 * Real.pi * (q : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) * (N : ℝ))
          (by positivity : (0 : ℝ) < 2 * Real.pi * (q : ℝ))]
        nlinarith [mul_le_mul_of_nonneg_left hmP hqR.le, hqR, hNpos, Real.pi_pos]
      linarith
    have hmβ_abs : 2 * Real.pi * |(m : ℝ) * β| ≤ 1 := by
      have hle : 2 * Real.pi * |(m : ℝ) * β| ≤ 2 * Real.pi * (1 / (2 * Real.pi * (q : ℝ))) :=
        mul_le_mul_of_nonneg_left hmβ_le2 (by positivity)
      have heq : 2 * Real.pi * (1 / (2 * Real.pi * (q : ℝ))) = 1 / (q : ℝ) := by
        field_simp
      rw [heq] at hle
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have : 1 / (q : ℝ) ≤ 1 := by
        rw [div_le_one hqR]
        exact hq1
      linarith
    have h := e_norm_sub_le ((m : ℝ) * β) 0 (by simpa using hmβ_abs)
    have h1 : e ((m : ℝ) * β) - e 0 = e ((m : ℝ) * β) - 1 := by
      rw [show e (0 : ℝ) = 1 from by simpa using e_int 0]
    rw [h1] at h
    have hbound : 4 * Real.pi * |(m : ℝ) * β| ≤ 2 / (q : ℝ) := by
      have hle : 4 * Real.pi * |(m : ℝ) * β| ≤ 4 * Real.pi * (1 / (2 * Real.pi * (q : ℝ))) :=
        mul_le_mul_of_nonneg_left hmβ_le2 (by positivity)
      have heq : 4 * Real.pi * (1 / (2 * Real.pi * (q : ℝ))) = 2 / (q : ℝ) := by
        field_simp
        norm_num
      rw [heq] at hle
      exact hle
    have h2 : ‖e ((m : ℝ) * β) - 1‖ ≤ 4 * Real.pi * |(m : ℝ) * β - 0| := h
    have h3 : |(m : ℝ) * β - 0| = |(m : ℝ) * β| := by ring_nf
    rw [h3] at h2
    linarith
  rw [emα]
  have hA : ‖e ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ = 1 := norm_e _
  have hdecomp : (1 : ℂ) - e ((m : ℝ) * ((a : ℝ) / (q : ℝ))) * e ((m : ℝ) * β)
      = (1 - e ((m : ℝ) * ((a : ℝ) / (q : ℝ))))
        + e ((m : ℝ) * ((a : ℝ) / (q : ℝ))) * (1 - e ((m : ℝ) * β)) := by ring
  rw [hdecomp]
  have htri : ‖1 - e ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖
      - ‖1 - e ((m : ℝ) * β)‖
      ≤ ‖(1 - e ((m : ℝ) * ((a : ℝ) / (q : ℝ))))
          + e ((m : ℝ) * ((a : ℝ) / (q : ℝ))) * (1 - e ((m : ℝ) * β))‖ := by
    have h := norm_sub_norm_le (1 - e ((m : ℝ) * ((a : ℝ) / (q : ℝ))))
      (-(e ((m : ℝ) * ((a : ℝ) / (q : ℝ))) * (1 - e ((m : ℝ) * β))))
    have h2 : ‖-(e ((m : ℝ) * ((a : ℝ) / (q : ℝ))) * (1 - e ((m : ℝ) * β)))‖
        = ‖1 - e ((m : ℝ) * β)‖ := by
      rw [norm_neg, norm_mul, hA, one_mul]
    rw [h2] at h
    have harg : (1 - e ((m : ℝ) * ((a : ℝ) / (q : ℝ))))
        - (-(e ((m : ℝ) * ((a : ℝ) / (q : ℝ))) * (1 - e ((m : ℝ) * β))))
        = (1 - e ((m : ℝ) * ((a : ℝ) / (q : ℝ))))
          + e ((m : ℝ) * ((a : ℝ) / (q : ℝ))) * (1 - e ((m : ℝ) * β)) := by ring
    rwa [harg] at h
  have h1 : (1 : ℂ) - e ((m : ℝ) * β) = -(e ((m : ℝ) * β) - 1) := by ring
  have hsmall' : ‖1 - e ((m : ℝ) * β)‖ ≤ 2 / (q : ℝ) := by
    rw [h1, norm_neg]
    exact hsmall
  have key : (2 : ℝ) / (q : ℝ) ≤ ‖1 - e ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖
      - ‖1 - e ((m : ℝ) * β)‖ := by
    rw [div_le_iff₀ hqR]
    have hm : (4 : ℝ) ≤ ‖1 - e ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ * (q : ℝ) := by
      have h := hmain
      rw [div_le_iff₀ hqR] at h
      exact h
    have hs : ‖1 - e ((m : ℝ) * β)‖ * (q : ℝ) ≤ 2 := by
      have h := hsmall'
      rw [le_div_iff₀ hqR] at h
      exact h
    have hAB : (‖1 - e ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ - ‖1 - e ((m : ℝ) * β)‖) * (q : ℝ)
        = ‖1 - e ((m : ℝ) * ((a : ℝ) / (q : ℝ)))‖ * (q : ℝ)
          - ‖1 - e ((m : ℝ) * β)‖ * (q : ℝ) := by ring
    rw [hAB]
    linarith
  exact le_trans key htri


/-! ## L2c-2 (completion): the non-aligned arcs contribute at most `4 J P^3 / N`

`norm_geomWeight_le_on_majorArc` (`<= 2Jq`), `norm_setIntegral_majorArc_geomWeight_le`
(per arc `<= 4JP/N`, using `volume_majorArc_pos` and `norm_setIntegral_le_of_norm_le_const`),
and `nonaligned_arc_sum_le` (sum `<= 4JP^3/N`, using `sum_eulerPhi_range_le_sq`).
-/

/-- On a non-aligned major arc, `‖geomWeight J (e (m α))‖ ≤ 2 J q`. -/
lemma norm_geomWeight_le_on_majorArc (N m q a J : ℕ) (hm : 1 ≤ m)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    (hqm : ¬ q ∣ m) (hmP : (m : ℝ) * paramP N * 2 * Real.pi ≤ (N : ℝ)) :
    ∀ α ∈ majorArc N q a, ‖geomWeight J (e ((m : ℝ) * α))‖ ≤ 2 * (J : ℝ) * (q : ℝ) := by
  intro α hα
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hdist := norm_one_sub_e_ge_on_majorArc N m q a hm hN hq hcop hqm hmP α hα
  have hnorm1 : ‖e ((m : ℝ) * α)‖ = 1 := norm_e _
  have hne : e ((m : ℝ) * α) ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hdist
    have hpos : (0 : ℝ) < 2 / (q : ℝ) := by positivity
    linarith
  have hg := abs_sum_range_succ_mul_cexp_le J hne hnorm1
  have hgeom : ‖geomWeight J (e ((m : ℝ) * α))‖ ≤ 4 * (J : ℝ) / ‖1 - e ((m : ℝ) * α)‖ := by
    simpa [geomWeight] using hg
  have hpos : 0 < ‖1 - e ((m : ℝ) * α)‖ := by
    have h2 : (0 : ℝ) < 2 / (q : ℝ) := by positivity
    linarith
  have hmul1 : ‖geomWeight J (e ((m : ℝ) * α))‖ * ‖1 - e ((m : ℝ) * α)‖ ≤ 4 * (J : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hgeom (le_of_lt hpos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at h
  have hcoef : 2 * (J : ℝ) * (q : ℝ) * (2 / (q : ℝ)) = 4 * (J : ℝ) := by
    field_simp
    ring
  have hstep : 2 * (J : ℝ) * (q : ℝ) * (2 / (q : ℝ))
      ≤ 2 * (J : ℝ) * (q : ℝ) * ‖1 - e ((m : ℝ) * α)‖ :=
    mul_le_mul_of_nonneg_left hdist (by positivity)
  have hmul2 : 4 * (J : ℝ) ≤ 2 * (J : ℝ) * (q : ℝ) * ‖1 - e ((m : ℝ) * α)‖ := by
    linarith
  have hcomb : ‖geomWeight J (e ((m : ℝ) * α))‖ * ‖1 - e ((m : ℝ) * α)‖
      ≤ (2 * (J : ℝ) * (q : ℝ)) * ‖1 - e ((m : ℝ) * α)‖ := by
    linarith
  exact le_of_mul_le_mul_right hcomb hpos

/-- Per-arc bound: a non-aligned major arc contributes at most `4 J P / N`. -/
lemma norm_setIntegral_majorArc_geomWeight_le (N m J q a : ℕ) (hm : 1 ≤ m)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (hq : 2 ≤ q) (hcop : Nat.Coprime a q)
    (hqm : ¬ q ∣ m) (haq : a < q) (hmP : (m : ℝ) * paramP N * 2 * Real.pi ≤ (N : ℝ)) :
    ‖∫ α in majorArc N q a, e (-(N : ℝ) * α) * geomWeight J (e ((m : ℝ) * α))‖
      ≤ 4 * (J : ℝ) * (paramP N) / (N : ℝ) := by
  have hNpos : 0 < (N : ℝ) := by nlinarith [paramP_ge_one N, hN]
  have hPpos : 0 < paramP N := paramP_pos N
  have hqpos : 0 < q := by omega
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h
    · exfalso
      subst h0
      have hq1 : q = 1 := by simpa using hcop
      omega
    · exact h
  have hdelta : paramDelta N q = paramP N / ((q : ℝ) * (N : ℝ)) := by
    unfold paramDelta paramQ arcScale paramP
    field_simp
  have hvol : MeasureTheory.volume (majorArc N q a) = ENNReal.ofReal (2 * paramDelta N q) :=
    volume_majorArc_pos N q a hN hqpos ha1 haq
  have hfinite : MeasureTheory.volume (majorArc N q a) < ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_lt_top
  have hNposN : 0 < N := by exact_mod_cast hNpos
  have hreal : MeasureTheory.Measure.real MeasureTheory.volume (majorArc N q a) = 2 * paramDelta N q := by
    rw [MeasureTheory.Measure.real_def, hvol]
    exact ENNReal.toReal_ofReal (by
      have h := paramDelta_pos N q hNposN hqpos
      linarith)
  have hpt : ∀ α ∈ majorArc N q a,
      ‖e (-(N : ℝ) * α) * geomWeight J (e ((m : ℝ) * α))‖ ≤ 2 * (J : ℝ) * (q : ℝ) := by
    intro α hα
    rw [norm_mul, norm_e, one_mul]
    exact norm_geomWeight_le_on_majorArc N m q a J hm hN hq hcop hqm hmP α hα
  have hbound := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (f := fun α : ℝ => e (-(N : ℝ) * α) * geomWeight J (e ((m : ℝ) * α)))
    (s := majorArc N q a) (μ := MeasureTheory.volume)
    (C := 2 * (J : ℝ) * (q : ℝ)) hfinite hpt
  rw [hreal, hdelta] at hbound
  refine hbound.trans (le_of_eq ?_)
  field_simp
  ring

/-- The non-aligned arcs contribute at most `4 J P^3 / N` in total. -/
lemma nonaligned_arc_sum_le (N m J : ℕ) (hm : 1 ≤ m)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hmP : (m : ℝ) * paramP N * 2 * Real.pi ≤ (N : ℝ)) :
    (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q ∧ ¬ q ∣ m),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, e (-(N : ℝ) * α) * geomWeight J (e ((m : ℝ) * α))‖)
      ≤ 4 * (J : ℝ) * (paramP N) ^ 3 / (N : ℝ) := by
  have hNpos : 0 < (N : ℝ) := by nlinarith [paramP_ge_one N, hN]
  have hPpos : 0 < paramP N := paramP_pos N
  set Qf : Finset ℕ :=
    (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q ∧ ¬ q ∣ m) with hQf
  have hqP : ∀ q ∈ Qf, (q : ℝ) ≤ paramP N := by
    intro q hq
    rw [hQf, Finset.mem_filter, Finset.mem_range] at hq
    have hfloor : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (by positivity)
    have hqle : q ≤ Nat.floor (paramP N) := by omega
    calc (q : ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast hqle
      _ ≤ paramP N := hfloor
  have hq2 : ∀ q ∈ Qf, 2 ≤ q := by
    intro q hq
    rw [hQf, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨-, hq0, hqm⟩ := hq
    have hq1 : q ≠ 1 := by
      intro h
      subst h
      exact hqm (one_dvd m)
    omega
  have hinner : ∀ q ∈ Qf,
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, e (-(N : ℝ) * α) * geomWeight J (e ((m : ℝ) * α))‖)
        ≤ eulerPhi q * (4 * (J : ℝ) * (paramP N) / (N : ℝ)) := by
    intro q hq
    have hq2' : 2 ≤ q := hq2 q hq
    have hqmv : ¬ q ∣ m := by
      have h := hq
      rw [hQf, Finset.mem_filter] at h
      exact h.2.2
    have hterm : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖∫ α in majorArc N q a, e (-(N : ℝ) * α) * geomWeight J (e ((m : ℝ) * α))‖
          ≤ 4 * (J : ℝ) * (paramP N) / (N : ℝ) := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      exact norm_setIntegral_majorArc_geomWeight_le N m J q a hm hN hq2' ha.2 hqmv ha.1 hmP
    calc (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, e (-(N : ℝ) * α) * geomWeight J (e ((m : ℝ) * α))‖)
        ≤ ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (4 * (J : ℝ) * (paramP N) / (N : ℝ)) := Finset.sum_le_sum hterm
      _ = (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ)
            * (4 * (J : ℝ) * (paramP N) / (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = eulerPhi q * (4 * (J : ℝ) * (paramP N) / (N : ℝ)) := by
          have hcard : ((((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℕ) : ℝ)
              = eulerPhi q := by
            rw [show eulerPhi q = (Nat.totient q : ℝ) from rfl]
            congr 1
            rw [Nat.totient_eq_card_coprime q]
            congr 1
            ext a
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨h1, Nat.Coprime.symm h2⟩
            · rintro ⟨h1, h2⟩
              exact ⟨h1, Nat.Coprime.symm h2⟩
          rw [hcard]
  calc (∑ q ∈ Qf, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, e (-(N : ℝ) * α) * geomWeight J (e ((m : ℝ) * α))‖)
      ≤ ∑ q ∈ Qf, eulerPhi q * (4 * (J : ℝ) * (paramP N) / (N : ℝ)) :=
        Finset.sum_le_sum hinner
    _ = (4 * (J : ℝ) * (paramP N) / (N : ℝ)) * (∑ q ∈ Qf, eulerPhi q) := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ (4 * (J : ℝ) * (paramP N) / (N : ℝ)) * ((paramP N) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsub : Qf ⊆ Finset.range (Nat.floor (paramP N) + 1) := by
          intro q hq
          rw [hQf, Finset.mem_filter] at hq
          exact hq.1
        have h1 : (∑ q ∈ Qf, eulerPhi q)
            ≤ ∑ q ∈ Finset.range (Nat.floor (paramP N) + 1), eulerPhi q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by
            rw [show eulerPhi q = (Nat.totient q : ℝ) from rfl]
            positivity)
        have h2 : (∑ q ∈ Finset.range (Nat.floor (paramP N) + 1), eulerPhi q)
            ≤ ((Nat.floor (paramP N) : ℝ)) ^ 2 := sum_eulerPhi_range_le_sq (Nat.floor (paramP N))
        have h3 : ((Nat.floor (paramP N) : ℝ)) ^ 2 ≤ (paramP N) ^ 2 := by
          have hfloor : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (by positivity)
          exact pow_le_pow_left₀ (by positivity) hfloor 2
        linarith
    _ = 4 * (J : ℝ) * (paramP N) ^ 3 / (N : ℝ) := by ring


/-! ## L3-a/L3-b: symmetric integral norm bound and the Ramanujan `a`-sum

`norm_intervalIntegral_cexp_symm_le` (`1/(π|k|)`), `sum_coprime_reindex` (a -> q-a),
`e_im_eq_sin`, `ramanujanSumGeo_im_zero` (the geometric Ramanujan sum is real),
`ramanujanSumGeo_eq_ofReal_ramanujanSum`, and `norm_ramanujanSumGeo_le_gcd`.
-/

/-! ## L3-a: the norm bound for the symmetric interval integral of `e(k x)` -/

lemma norm_intervalIntegral_cexp_symm_le (k : ℤ) (hk : k ≠ 0) (Δ : ℝ) :
    ‖∫ x in (-Δ)..Δ, e ((k : ℝ) * x)‖ ≤ 1 / (Real.pi * |(k : ℝ)|) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hC : (2 * Real.pi * Complex.I * (k : ℝ)) ≠ 0 := by
    have hEq : (2 * Real.pi * Complex.I * (k : ℝ))
        = (((2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hEq]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun y : ℝ => e ((k : ℝ) * y) * (2 * Real.pi * Complex.I * (k : ℝ))⁻¹)
      (e ((k : ℝ) * x)) x := by
    intro x
    have h1 := hasDerivAt_e_mul ((k : ℝ)) x
    have h2 := h1.mul_const ((2 * Real.pi * Complex.I * (k : ℝ))⁻¹)
    have hder : (2 * Real.pi * Complex.I * (k : ℝ) * e ((k : ℝ) * x))
        * (2 * Real.pi * Complex.I * (k : ℝ))⁻¹ = e ((k : ℝ) * x) := by
      rw [show (2 * Real.pi * Complex.I * (k : ℝ) * e ((k : ℝ) * x))
          * (2 * Real.pi * Complex.I * (k : ℝ))⁻¹
          = (2 * Real.pi * Complex.I * (k : ℝ)) * (2 * Real.pi * Complex.I * (k : ℝ))⁻¹
            * e ((k : ℝ) * x) from by ring]
      rw [mul_inv_cancel₀ hC, one_mul]
    exact h2.congr_deriv hder
  have hint : IntervalIntegrable (fun x : ℝ => e ((k : ℝ) * x)) MeasureTheory.volume (-Δ) Δ :=
    (e_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => e ((k : ℝ) * y) * (2 * Real.pi * Complex.I * (k : ℝ))⁻¹)
    (f' := fun x : ℝ => e ((k : ℝ) * x)) (fun x _ => hderiv x) hint
  rw [hFTC]
  have hfact : e ((k : ℝ) * Δ) * (2 * Real.pi * Complex.I * (k : ℝ))⁻¹
        - e ((k : ℝ) * (-Δ)) * (2 * Real.pi * Complex.I * (k : ℝ))⁻¹
      = (e ((k : ℝ) * Δ) - e ((k : ℝ) * (-Δ))) * (2 * Real.pi * Complex.I * (k : ℝ))⁻¹ := by
    ring
  rw [hfact, norm_mul, norm_inv]
  have hnum : ‖e ((k : ℝ) * Δ) - e ((k : ℝ) * (-Δ))‖ ≤ 2 := by
    calc ‖e ((k : ℝ) * Δ) - e ((k : ℝ) * (-Δ))‖
        ≤ ‖e ((k : ℝ) * Δ)‖ + ‖e ((k : ℝ) * (-Δ))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_e, norm_e]; norm_num
  have hCnorm : ‖(2 * Real.pi * Complex.I * (k : ℝ))‖ = 2 * Real.pi * |(k : ℝ)| := by
    have hEq : (2 * Real.pi * Complex.I * (k : ℝ))
        = (((2 * Real.pi * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hEq, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [hCnorm]
  have hpos : (0 : ℝ) < 2 * Real.pi * |(k : ℝ)| := by
    have : (0 : ℝ) < |(k : ℝ)| := by rw [abs_pos]; exact hkR
    positivity
  calc ‖e ((k : ℝ) * Δ) - e ((k : ℝ) * (-Δ))‖ * (2 * Real.pi * |(k : ℝ)|)⁻¹
      ≤ 2 * (2 * Real.pi * |(k : ℝ)|)⁻¹ := by
        apply mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 1 / (Real.pi * |(k : ℝ)|) := by
        field_simp

/-! ## L3-b: the aligned-arc `a`-sum is the (real) Ramanujan sum -/

/-- Reindexing `a ↦ q - a` on the reduced residues mod `q`. -/
lemma sum_coprime_reindex (q : ℕ) (hq : 2 ≤ q) (f : ℕ → ℝ) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), f (q - a))
      = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), f a := by
  have hqpos : 0 < q := by omega
  have hmem : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      a ≠ 0 ∧ a < q ∧ Nat.Coprime a q := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    refine ⟨?_, ha.1, ha.2⟩
    rintro rfl
    have h1 : q = 1 := by simpa using ha.2
    omega
  refine Finset.sum_bij (fun a ha => q - a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha0, halt, hcop⟩ := hmem a ha
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, coprime_sub_left_of_lt halt hcop⟩
  · intro a1 ha1 a2 ha2 heq
    obtain ⟨h10, h1lt, -⟩ := hmem a1 ha1
    obtain ⟨h20, h2lt, -⟩ := hmem a2 ha2
    have h11 : q - (q - a1) = a1 := Nat.sub_sub_self h1lt.le
    have h22 : q - (q - a2) = a2 := Nat.sub_sub_self h2lt.le
    rw [← h11, ← h22, heq]
  · intro b hb
    obtain ⟨hb0, hblt, hcop⟩ := hmem b hb
    refine ⟨q - b, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, coprime_sub_left_of_lt hblt hcop⟩
    · exact Nat.sub_sub_self hblt.le
  · intro a ha
    rfl

/-- `(e x).im = sin (2π x)`. -/
lemma e_im_eq_sin (x : ℝ) : (e x).im = Real.sin (2 * Real.pi * x) := by
  have hEq : e x = Complex.exp (((2 * Real.pi * x : ℝ)) * Complex.I) := by
    unfold e
    congr 1
    push_cast
    ring
  have hre : ((((2 * Real.pi * x : ℝ)) : ℂ) * Complex.I).re = 0 := by simp
  have him : ((((2 * Real.pi * x : ℝ)) : ℂ) * Complex.I).im = 2 * Real.pi * x := by
    simp [Complex.mul_im]
  rw [hEq, Complex.exp_im, hre, him]
  simp

/-- The geometric Ramanujan sum is real: `(ramanujanSumGeo q k).im = 0` (`q >= 2`). -/
lemma ramanujanSumGeo_im_zero (q : ℕ) (k : ℤ) (hq : 2 ≤ q) :
    (ramanujanSumGeo q k).im = 0 := by
  unfold ramanujanSumGeo
  rw [Complex.im_sum]
  have hterm : ∀ a : ℕ, (e (((k : ℝ) * (a : ℝ) / (q : ℝ)))).im
      = Real.sin (2 * Real.pi * ((k : ℝ) * (a : ℝ) / (q : ℝ))) := by
    intro a
    rw [e_im_eq_sin]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  -- antisymmetry of the sine sum
  have hre : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Real.sin (2 * Real.pi * ((k : ℝ) * (a : ℝ) / (q : ℝ))))
      = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Real.sin (2 * Real.pi * ((k : ℝ) * ((q - a : ℕ) : ℝ) / (q : ℝ))) := by
    exact (sum_coprime_reindex q hq
      (fun a => Real.sin (2 * Real.pi * ((k : ℝ) * (a : ℝ) / (q : ℝ))))).symm
  have hneg : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Real.sin (2 * Real.pi * ((k : ℝ) * ((q - a : ℕ) : ℝ) / (q : ℝ))))
      = - ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Real.sin (2 * Real.pi * ((k : ℝ) * (a : ℝ) / (q : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨halt, hcop⟩ := ha
    have hcast : ((q - a : ℕ) : ℝ) = (q : ℝ) - (a : ℝ) := by
      rw [Nat.cast_sub halt.le]
    have harg : 2 * Real.pi * ((k : ℝ) * ((q : ℝ) - (a : ℝ)) / (q : ℝ))
        = -(2 * Real.pi * ((k : ℝ) * (a : ℝ) / (q : ℝ))) + (k : ℝ) * (2 * Real.pi) := by
      field_simp
      ring
    rw [hcast, harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  linarith

/-- `ramanujanSumGeo q k = ramanujanSum q |k|` (as a complex number), for `q >= 2`. -/
lemma ramanujanSumGeo_eq_ofReal_ramanujanSum (q : ℕ) (k : ℤ) (hq : 2 ≤ q) :
    ramanujanSumGeo q k = ((ramanujanSum q (Int.natAbs k) : ℝ) : ℂ) := by
  have hqpos : 0 < q := by omega
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact ramanujanSumGeo_re_eq q k hqpos
  · rw [Complex.ofReal_im]
    exact ramanujanSumGeo_im_zero q k hq

/-- Norm bound: `‖ramanujanSumGeo q k‖ <= gcd(q, |k|)` for `q >= 2`. -/
lemma norm_ramanujanSumGeo_le_gcd (q : ℕ) (k : ℤ) (hq : 2 ≤ q) :
    ‖ramanujanSumGeo q k‖ ≤ (Nat.gcd q (Int.natAbs k) : ℝ) := by
  rw [ramanujanSumGeo_eq_ofReal_ramanujanSum q k hq]
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact ramanujanSum_abs_le_gcd q (Int.natAbs k)


/-! ## L3-c (prerequisites): harmonic bound on shifted progressions and the `I_q` expansion

`sum_range_inv_add_mul_le` (`Σ 1/(s+m(h+1)) <= 2/m (1+log N)`),
`Iq_eq_sum_integrals` (`I_q = Σ_{j<J} (j+1) ∫ e((m(j+1)-N)β)`).
-/

#check @sum_Icc_inv_le_log
#check @sum_Icc_inv_sq_le_log
#check @cexp_mul_geomWeight_eq_sum
#check @norm_intervalIntegral_cexp_symm_le
#check @Finset.sum_Ico_eq_sum_range

/-- Harmonic bound for a shifted arithmetic progression:
`Σ_{h<H} 1/(s + m(h+1)) ≤ 2/m · (1 + log N)` when `H ≤ N`. -/
lemma sum_range_inv_add_mul_le (H m s N : ℕ) (hm : 0 < m) (hHN : H ≤ N) (hN1 : 1 ≤ N) :
    (∑ h ∈ Finset.range H, (1 : ℝ) / ((s : ℝ) + (m : ℝ) * ((h : ℝ) + 1)))
      ≤ (2 / (m : ℝ)) * (1 + Real.log (N : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hbase : ∀ h ∈ Finset.range H,
      (1 : ℝ) / ((s : ℝ) + (m : ℝ) * ((h : ℝ) + 1)) ≤ (1 / (m : ℝ)) * (1 / ((h : ℝ) + 1)) := by
    intro h hh
    have hden : (0 : ℝ) < (s : ℝ) + (m : ℝ) * ((h : ℝ) + 1) := by positivity
    rw [show (1 / (m : ℝ)) * (1 / ((h : ℝ) + 1)) = 1 / ((m : ℝ) * ((h : ℝ) + 1)) from by
      field_simp]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith
  have hlogH : Real.log (H : ℝ) ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos H with h0 | hpos
    · subst h0
      simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast hN1)
    · apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast hHN
  have hsum : (∑ h ∈ Finset.range H, (1 : ℝ) / ((h : ℝ) + 1)) ≤ 1 + Real.log (H : ℝ) := by
    rcases Nat.eq_zero_or_pos H with hH0 | hHpos
    · subst hH0
      simp only [Finset.range_zero, Finset.sum_empty]
      norm_num [Real.log_zero]
    · have hreind : (∑ h ∈ Finset.range H, (1 : ℝ) / ((h : ℝ) + 1))
          = ∑ k ∈ Finset.Ico 1 (H + 1), (1 : ℝ) / (k : ℝ) := by
        rw [Finset.sum_Ico_eq_sum_range (fun k : ℕ => (1 : ℝ) / (k : ℝ)) 1 (H + 1)]
        have hge : H + 1 - 1 = H := by omega
        rw [hge]
        apply Finset.sum_congr rfl
        intro h hh
        congr 1
        push_cast
        ring
      have hIcc : Finset.Ico 1 (H + 1) = Finset.Icc 1 H := by
        ext k
        rw [Finset.mem_Ico, Finset.mem_Icc]
        omega
      rw [hreind, hIcc]
      exact sum_Icc_inv_le_log H
  calc (∑ h ∈ Finset.range H, (1 : ℝ) / ((s : ℝ) + (m : ℝ) * ((h : ℝ) + 1)))
      ≤ ∑ h ∈ Finset.range H, (1 / (m : ℝ)) * (1 / ((h : ℝ) + 1)) := Finset.sum_le_sum hbase
    _ = (1 / (m : ℝ)) * (∑ h ∈ Finset.range H, (1 / ((h : ℝ) + 1))) := by rw [Finset.mul_sum]
    _ ≤ (1 / (m : ℝ)) * (1 + Real.log (H : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (2 / (m : ℝ)) * (1 + Real.log (N : ℝ)) := by
        have hlog_le : (1 + Real.log (H : ℝ)) ≤ 2 * (1 + Real.log (N : ℝ)) := by
          have hN0 : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
          linarith
        calc (1 / (m : ℝ)) * (1 + Real.log (H : ℝ))
            ≤ (1 / (m : ℝ)) * (2 * (1 + Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = (2 / (m : ℝ)) * (1 + Real.log (N : ℝ)) := by ring

/-- The aligned-arc kernel integral as a sum of single-exponential integrals. -/
lemma Iq_eq_sum_integrals (N m J : ℕ) (Δ : ℝ) :
    (∫ β in (-Δ)..Δ, e (-((N : ℝ) * β)) * geomWeight J (e ((m : ℝ) * β)))
      = ∑ j ∈ Finset.range J, (((j + 1 : ℕ) : ℂ)) *
          ∫ β in (-Δ)..Δ, e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) * β) := by
  have hpt : ∀ β : ℝ, e (-((N : ℝ) * β)) * geomWeight J (e ((m : ℝ) * β))
      = ∑ j ∈ Finset.range J, (((j + 1 : ℕ) : ℂ)) *
          e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) * β) :=
    fun β => cexp_mul_geomWeight_eq_sum N m J β
  simp only [hpt]
  have hInt : ∀ j ∈ Finset.range J, IntervalIntegrable (fun β : ℝ => (((j + 1 : ℕ) : ℂ)) *
      e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) * β))
      MeasureTheory.volume (-Δ) Δ :=
    fun j hj =>
      (continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint : (∫ β in (-Δ)..Δ, ∑ j ∈ Finset.range J, (((j + 1 : ℕ) : ℂ)) *
        e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) * β))
      = ∑ j ∈ Finset.range J, ∫ β in (-Δ)..Δ, (((j + 1 : ℕ) : ℂ)) *
        e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) * β) :=
    intervalIntegral.integral_finsetSum hInt
  rw [hint]
  apply Finset.sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_const_mul]


/-! ## L3-c (termwise bound and small-`k` count)

`norm_intervalIntegral_cexp_min_le` (`2Δ` at the resonance, `1/(π|k|)` otherwise) and
`card_small_k_le_two` (at most two non-resonant small `|m(j+1)-N| < m` indices).
-/

/-- Pointwise bound for the single-exponential integral: `2Δ` at the resonance `k = 0`,
`1/(π|k|)` otherwise. -/
lemma norm_intervalIntegral_cexp_min_le (N m j : ℕ) (Δ : ℝ) (hΔ0 : 0 ≤ Δ) :
    ‖∫ β in (-Δ)..Δ, e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) * β)‖
      ≤ if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * Δ
        else 1 / (Real.pi * |(((m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)))|) := by
  by_cases hk : ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0
  · rw [if_pos hk]
    have hkR : ((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) = 0 := by
      rw [hk]; norm_num
    rw [hkR]
    have h := norm_intervalIntegral_cexp_le ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ))
      (by linarith : -Δ ≤ Δ)
    rw [hkR] at h
    have h2 : Δ - (-Δ) = 2 * Δ := by ring
    rw [h2] at h
    simpa only [zero_mul, e_int] using h
  · rw [if_neg hk]
    have h := norm_intervalIntegral_cexp_symm_le ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) hk Δ
    have hcast : ((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ)
        = (m : ℝ) * ((j : ℝ) + 1) - (N : ℝ) := by push_cast; ring
    rw [hcast] at h
    simpa using h

/-- At most two integers `j` can satisfy `|m(j+1) - N| < m`. -/
lemma card_small_k_le_two (N m J : ℕ) (hm : 0 < m) :
    ((Finset.range J).filter (fun j : ℕ => |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)| < (m : ℝ))).card ≤ 2 := by
  set Jlo : ℕ := N / m with hJlo
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsub : (Finset.range J).filter (fun j : ℕ => |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)| < (m : ℝ))
      ⊆ ({Jlo - 1, Jlo} : Finset ℕ) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjJ, hjk⟩ := hj
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hjk
    -- key facts about `N` and `Jlo`
    have hdecomp : (N : ℝ) = (m : ℝ) * (Jlo : ℝ) + ((N % m : ℕ) : ℝ) := by
      have hN : m * Jlo + N % m = N := by
        rw [hJlo]
        exact Nat.div_add_mod N m
      exact_mod_cast hN.symm
    have hmod0 : (0 : ℝ) ≤ ((N % m : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmodlt : ((N % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast Nat.mod_lt N hm
    have h1 : (j + 1 : ℕ) ≤ Jlo + 1 := by
      by_contra hc
      push_neg at hc
      have hcast : ((j + 1 : ℕ) : ℝ) ≥ ((Jlo : ℕ) : ℝ) + 2 := by
        have : Jlo + 2 ≤ j + 1 := by omega
        exact_mod_cast this
      have hmul : (m : ℝ) * ((j : ℝ) + 1) ≥ (m : ℝ) * ((Jlo : ℝ) + 2) := by
        have hcast2 : ((j : ℝ) + 1) ≥ (Jlo : ℝ) + 2 := by
          have h : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          linarith [hcast, h]
        nlinarith [hmR]
      have hbound : (m : ℝ) * ((Jlo : ℝ) + 2)
          = (m : ℝ) * (Jlo : ℝ) + 2 * (m : ℝ) := by ring
      rw [hbound] at hmul
      linarith
    have h2 : Jlo ≤ j + 1 := by
      by_contra hc
      push_neg at hc
      have hcast : ((j + 1 : ℕ) : ℝ) ≤ ((Jlo : ℕ) : ℝ) - 1 := by
        have : j + 1 ≤ Jlo - 1 := by omega
        have hpos : 1 ≤ Jlo := by omega
        have h : ((Jlo - 1 : ℕ) : ℝ) = (Jlo : ℝ) - 1 := by
          rw [Nat.cast_sub hpos]; norm_num
        calc ((j + 1 : ℕ) : ℝ) ≤ ((Jlo - 1 : ℕ) : ℝ) := by exact_mod_cast this
          _ = (Jlo : ℝ) - 1 := h
      have hmul : (m : ℝ) * ((j : ℝ) + 1) ≤ (m : ℝ) * ((Jlo : ℝ) - 1) := by
        have hcast2 : ((j : ℝ) + 1) ≤ (Jlo : ℝ) - 1 := by
          have h : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          linarith [hcast, h]
        nlinarith [hmR]
      have hbound : (m : ℝ) * ((Jlo : ℝ) - 1) = (m : ℝ) * (Jlo : ℝ) - (m : ℝ) := by ring
      rw [hbound] at hmul
      linarith
    have hmem : j ∈ ({Jlo - 1, Jlo} : Finset ℕ) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      have hpairs : (j + 1 = Jlo) ∨ (j + 1 = Jlo + 1) := by omega
      rcases hpairs with h | h
      · left
        have h1 : 1 ≤ Jlo := by omega
        omega
      · right
        omega
    exact hmem
  have hcard : ((Finset.range J).filter (fun j : ℕ => |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)| < (m : ℝ))).card
      ≤ ({Jlo - 1, Jlo} : Finset ℕ).card := Finset.card_le_card hsub
  have hpair : ({Jlo - 1, Jlo} : Finset ℕ).card ≤ 2 := by
    have h := Finset.card_insert_le (Jlo - 1) ({Jlo} : Finset ℕ)
    rw [Finset.card_singleton] at h
    simpa using h
  linarith


/-! ## L3-c (small-`k` contribution to `I_q`)

`sum_small_k_min_le`: the exceptional indices (`|m(j+1)-N| < m`, at most two of them)
contribute at most `8 P/(q m)` to the sum defining `I_q`.
-/

/-- The contribution of the exceptional small-`|k|` indices (`<= 2` of them) to `I_q`. -/
lemma sum_small_k_min_le (N m J q : ℕ) (hm : 0 < m) (hq : 0 < q) (hN : 0 < N)
    (hJ : J = 2 * N / m) :
    (∑ j ∈ (Finset.range J).filter (fun j : ℕ => |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)| < (m : ℝ)),
        ((j : ℝ) + 1) * (2 * paramDelta N q))
      ≤ 8 * (paramP N) / ((q : ℝ) * (m : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdelta : paramDelta N q = paramP N / ((q : ℝ) * (N : ℝ)) := by
    unfold paramDelta paramQ arcScale paramP
    field_simp
  have hDelta_pos : (0 : ℝ) < paramDelta N q := paramDelta_pos N q hN hq
  have hcard : ((Finset.range J).filter
      (fun j : ℕ => |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)| < (m : ℝ))).card ≤ 2 :=
    card_small_k_le_two N m J hm
  rcases Nat.eq_zero_or_pos J with hJ0 | hJpos
  · subst hJ0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.sum_empty]
    have hPpos : (0 : ℝ) < paramP N := paramP_pos N
    have hnum : (0 : ℝ) ≤ 8 * paramP N := mul_nonneg (by norm_num) (le_of_lt hPpos)
    exact div_nonneg hnum (mul_nonneg (le_of_lt hqR) (le_of_lt hmR))
  · have hstep : (∑ j ∈ (Finset.range J).filter
        (fun j : ℕ => |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)| < (m : ℝ)),
        ((j : ℝ) + 1) * (2 * paramDelta N q))
        ≤ ∑ _j ∈ (Finset.range J).filter
          (fun j : ℕ => |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)| < (m : ℝ)),
          ((J : ℝ) * (2 * paramDelta N q)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hjJ, -⟩ := hj
      have hle : ((j : ℝ) + 1) ≤ (J : ℝ) := by
        have : j + 1 ≤ J := by omega
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    refine hstep.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardR : (((Finset.range J).filter
        (fun j : ℕ => |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)| < (m : ℝ))).card : ℝ) ≤ 2 := by
      exact_mod_cast hcard
    have hnn : (0 : ℝ) ≤ (J : ℝ) * (2 * paramDelta N q) := by positivity
    have hbound : (((Finset.range J).filter
        (fun j : ℕ => |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)| < (m : ℝ))).card : ℝ)
        * ((J : ℝ) * (2 * paramDelta N q)) ≤ 2 * ((J : ℝ) * (2 * paramDelta N q)) :=
      mul_le_mul_of_nonneg_right hcardR hnn
    refine hbound.trans ?_
    have hJle : (J : ℝ) ≤ 2 * (N : ℝ) / (m : ℝ) := by
      rw [hJ]
      have h := (Nat.cast_div_le (m := 2 * N) (n := m) : ((2 * N / m : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) / (m : ℝ))
      have h2 : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rw [h2] at h
      exact h
    have hΔpos : (0 : ℝ) ≤ paramDelta N q := le_of_lt hDelta_pos
    have h1 : 2 * ((J : ℝ) * (2 * paramDelta N q))
        ≤ 2 * ((2 * (N : ℝ) / (m : ℝ)) * (2 * paramDelta N q)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_right hJle (by positivity)
    refine h1.trans (le_of_eq ?_)
    rw [hdelta]
    field_simp
    ring


/-! ## L3-c (refined termwise bound: min of the two estimates)

`norm_intervalIntegral_cexp_le_min`: for `k ≠ 0` the integral is bounded by
`min (2Δ) (1/(π|k|))` (both bounds hold; needed for the `I_q` split).
-/

/-- For `k ≠ 0` the single-exponential integral is bounded by both `2Δ` and `1/(π|k|)`,
hence by their minimum. -/
lemma norm_intervalIntegral_cexp_le_min (k : ℤ) (hk : k ≠ 0) (Δ : ℝ) (hΔ0 : 0 ≤ Δ) :
    ‖∫ β in (-Δ)..Δ, e ((k : ℝ) * β)‖ ≤ min (2 * Δ) (1 / (Real.pi * |(k : ℝ)|)) := by
  have h1 : ‖∫ β in (-Δ)..Δ, e ((k : ℝ) * β)‖ ≤ 2 * Δ := by
    have h := norm_intervalIntegral_cexp_le k (by linarith : -Δ ≤ Δ)
    have h2 : Δ - (-Δ) = 2 * Δ := by ring
    rwa [h2] at h
  have h2 : ‖∫ β in (-Δ)..Δ, e ((k : ℝ) * β)‖ ≤ 1 / (Real.pi * |(k : ℝ)|) :=
    norm_intervalIntegral_cexp_symm_le k hk Δ
  exact le_min h1 h2


/-! ## L3-c (low and high parts of the `I_q` sum)

`sum_low_le` (`j+1 <= N/m`: `Jlo·2Δ + (N/(π m²))·2(1+log(2N+4))`) and
`sum_high_le` (`j = Jlo+h`: `(Jlo+1)·2Δ + ((Jlo+1)/(πm))·2(1+log(2N+4)) + H/(πm)`),
both using `norm_intervalIntegral_cexp_le_min`, `Finset.sum_range_reflect` and
`sum_range_inv_add_mul_le`.
-/

/-- The low part (`j + 1 <= N/m`) of the sum defining `I_q`: the `h = 0` boundary term costs
`2Δ`, and for `h >= 1` the reciprocal is bounded by `1/(π m h)`. -/
lemma sum_low_le (N m : ℕ) (hm : 2 ≤ m) (Δ : ℝ) (hΔ0 : 0 ≤ Δ) :
    (∑ j ∈ Finset.range (N / m), ((j : ℝ) + 1) *
        (if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * Δ
          else min (2 * Δ) (1 / (Real.pi * |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)|))))
      ≤ (((N / m : ℕ) : ℝ) * (2 * Δ)
          + ((N : ℝ) / (Real.pi * (m : ℝ) ^ 2)) * (2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ)))) := by
  set Jlo : ℕ := N / m with hJlo
  set s : ℕ := N - m * Jlo with hs
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hJlo_le_N : Jlo ≤ N := by
    rw [hJlo]
    exact Nat.div_le_self N m
  have hNdecomp : (N : ℝ) = (m : ℝ) * (Jlo : ℝ) + (s : ℝ) := by
    rw [hs, hJlo]
    push_cast
    rw [Nat.cast_sub (Nat.mul_div_le N m), Nat.cast_mul]
    ring
  -- pointwise bound
  have hpt : ∀ j ∈ Finset.range Jlo,
      ((j : ℝ) + 1) *
        (if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * Δ
          else min (2 * Δ) (1 / (Real.pi * |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)|)))
        ≤ (if Jlo - 1 - j = 0 then (Jlo : ℝ) * (2 * Δ)
            else (Jlo : ℝ) / (Real.pi * (m : ℝ)) * (1 / ((Jlo - 1 - j : ℕ) : ℝ))) := by
    intro j hj
    rw [Finset.mem_range] at hj
    set h : ℕ := Jlo - 1 - j with hh
    have hjle : j ≤ Jlo - 1 := by omega
    have hle_h : (j : ℝ) + 1 = (Jlo : ℝ) - (h : ℝ) := by
      have h1 : j + 1 = Jlo - h := by omega
      have h2 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [← h2, h1]
      exact Nat.cast_sub (by omega)
    have hkform : (m : ℝ) * ((j : ℝ) + 1) - (N : ℝ) = -((s : ℝ) + (m : ℝ) * (h : ℝ)) := by
      rw [hle_h, hNdecomp]
      ring
    by_cases hzero : h = 0
    · rw [if_pos hzero]
      have hjeq : ((j : ℝ) + 1) = (Jlo : ℝ) := by
        rw [hle_h, hzero]; push_cast; ring
      calc ((j : ℝ) + 1) *
            (if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * Δ
              else min (2 * Δ) (1 / (Real.pi * |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)|)))
          ≤ ((j : ℝ) + 1) * (2 * Δ) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            split_ifs with hk0
            · exact le_rfl
            · exact min_le_left _ _
        _ = (Jlo : ℝ) * (2 * Δ) := by rw [hjeq]
    · rw [if_neg hzero]
      have hh1 : 1 ≤ h := by omega
      have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      have hden_pos : (0 : ℝ) < (s : ℝ) + (m : ℝ) * (h : ℝ) := by nlinarith [hsR]
      have hk0 : ¬ ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 := by
        intro hc
        have hreal : (m : ℝ) * ((j : ℝ) + 1) - (N : ℝ) = 0 := by
          have : (((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) = 0 := by rw [hc]; norm_num
          simpa using this
        rw [hkform] at hreal
        linarith
      rw [if_neg hk0]
      have hkabs : |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)| = (s : ℝ) + (m : ℝ) * (h : ℝ) := by
        rw [hkform, abs_neg, abs_of_nonneg (le_of_lt hden_pos)]
      rw [hkabs]
      have hJle : ((j : ℝ) + 1) ≤ (Jlo : ℝ) := by
        rw [hle_h]
        linarith
      have hmin := min_le_right (2 * Δ) (1 / (Real.pi * ((s : ℝ) + (m : ℝ) * (h : ℝ))))
      calc ((j : ℝ) + 1) * min (2 * Δ) (1 / (Real.pi * ((s : ℝ) + (m : ℝ) * (h : ℝ))))
          ≤ (Jlo : ℝ) * (1 / (Real.pi * ((s : ℝ) + (m : ℝ) * (h : ℝ)))) := by
            apply mul_le_mul hJle hmin (by positivity) (by positivity)
        _ ≤ (Jlo : ℝ) * (1 / (Real.pi * (m : ℝ) * (h : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            nlinarith [hsR, hmR]
        _ = (Jlo : ℝ) / (Real.pi * (m : ℝ)) * (1 / (h : ℝ)) := by
            field_simp
  -- reflect the range and bound by the harmonic estimate
  have hstep : (∑ j ∈ Finset.range Jlo, ((j : ℝ) + 1) *
        (if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * Δ
          else min (2 * Δ) (1 / (Real.pi * |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)|))))
      ≤ ∑ h ∈ Finset.range Jlo, (if h = 0 then (Jlo : ℝ) * (2 * Δ)
          else (Jlo : ℝ) / (Real.pi * (m : ℝ)) * (1 / (h : ℝ))) := by
    rw [← Finset.sum_range_reflect (fun h : ℕ => (if h = 0 then (Jlo : ℝ) * (2 * Δ)
      else (Jlo : ℝ) / (Real.pi * (m : ℝ)) * (1 / (h : ℝ)))) Jlo]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    exact hpt j (Finset.mem_range.mpr hj)
  refine hstep.trans ?_
  rcases Nat.eq_zero_or_pos Jlo with hJlo0 | hJlopos
  · rw [hJlo0]
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_add]
    have hlog : (0 : ℝ) ≤ Real.log ((2 * N + 4 : ℕ) : ℝ) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ ((2 * N + 4 : ℕ) : ℝ) := by
        have : 1 ≤ 2 * N + 4 := by omega
        exact_mod_cast this
      exact h1
    have hcoef : (0 : ℝ) ≤ (N : ℝ) / (Real.pi * (m : ℝ) ^ 2) := by positivity
    have h2 : (0 : ℝ) ≤ 2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ)) := by linarith
    nlinarith [hcoef, h2]
  · -- split off the `h = 0` term
    nth_rewrite 1 [show Jlo = (Jlo - 1) + 1 from by omega]
    rw [Finset.sum_range_succ']
    have h0 : (if (0 : ℕ) = 0 then (Jlo : ℝ) * (2 * Δ)
        else (Jlo : ℝ) / (Real.pi * (m : ℝ)) * (1 / ((0 : ℕ) : ℝ))) = (Jlo : ℝ) * (2 * Δ) := by
      rw [if_pos rfl]
    rw [h0]
    have htail : (∑ h ∈ Finset.range (Jlo - 1), (if (h + 1) = 0 then (Jlo : ℝ) * (2 * Δ)
          else (Jlo : ℝ) / (Real.pi * (m : ℝ)) * (1 / ((h + 1 : ℕ) : ℝ))))
        = ∑ h ∈ Finset.range (Jlo - 1), ((Jlo : ℝ) / (Real.pi * (m : ℝ)) * (1 / ((h : ℝ) + 1))) := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [if_neg (by omega : (h + 1) ≠ 0)]
      congr 1
      push_cast
      ring
    rw [htail]
    have hcoef_nonneg : (0 : ℝ) ≤ (Jlo : ℝ) / (Real.pi * (m : ℝ)) := by positivity
    have hsum : (∑ h ∈ Finset.range (Jlo - 1), ((Jlo : ℝ) / (Real.pi * (m : ℝ)) * (1 / ((h : ℝ) + 1))))
        = ((Jlo : ℝ) / (Real.pi * (m : ℝ))) * (∑ h ∈ Finset.range (Jlo - 1), (1 / ((h : ℝ) + 1))) := by
      rw [Finset.mul_sum]
    rw [hsum]
    have hharm := sum_range_inv_add_mul_le (Jlo - 1) 1 0 (2 * N + 4) (by norm_num) (by omega) (by omega)
    have hsum_le : (∑ h ∈ Finset.range (Jlo - 1), (1 / ((h : ℝ) + 1)))
        ≤ 2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ)) := by
      have h1 : (∑ h ∈ Finset.range (Jlo - 1), (1 / ((h : ℝ) + 1)))
          = ∑ h ∈ Finset.range (Jlo - 1), (1 / ((0 : ℝ) + (1 : ℝ) * ((h : ℝ) + 1))) := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [zero_add, one_mul]
      rw [h1]
      simpa using hharm
    have hcomb : ((Jlo : ℝ) / (Real.pi * (m : ℝ))) * (∑ h ∈ Finset.range (Jlo - 1), (1 / ((h : ℝ) + 1)))
        ≤ ((N : ℝ) / (Real.pi * (m : ℝ) ^ 2)) * (2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ))) := by
      have hJloR : (Jlo : ℝ) / (Real.pi * (m : ℝ)) ≤ (N : ℝ) / (Real.pi * (m : ℝ) ^ 2) := by
        have hjle : (Jlo : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
          rw [hJlo]
          exact Nat.cast_div_le
        calc (Jlo : ℝ) / (Real.pi * (m : ℝ)) ≤ ((N : ℝ) / (m : ℝ)) / (Real.pi * (m : ℝ)) := by
              apply div_le_div_of_nonneg_right hjle (by positivity)
          _ = (N : ℝ) / (Real.pi * (m : ℝ) ^ 2) := by
              field_simp
      have hsum_nonneg : (0 : ℝ) ≤ ∑ h ∈ Finset.range (Jlo - 1), (1 / ((h : ℝ) + 1)) := by
        apply Finset.sum_nonneg
        intro h hh
        positivity
      calc ((Jlo : ℝ) / (Real.pi * (m : ℝ))) * (∑ h ∈ Finset.range (Jlo - 1), (1 / ((h : ℝ) + 1)))
          ≤ ((N : ℝ) / (Real.pi * (m : ℝ) ^ 2)) * (∑ h ∈ Finset.range (Jlo - 1), (1 / ((h : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hJloR hsum_nonneg
        _ ≤ ((N : ℝ) / (Real.pi * (m : ℝ) ^ 2)) * (2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
    linarith

/-- The high part (`j = Jlo + h`, leading terms) of the sum defining `I_q`. -/
lemma sum_high_le (N m Jlo H : ℕ) (hm : 2 ≤ m) (hJlo : Jlo = N / m) (hH : H ≤ 2 * N) (Δ : ℝ) (hΔ0 : 0 ≤ Δ) :
    (∑ h ∈ Finset.range H, ((Jlo : ℝ) + 1 + (h : ℝ)) *
        (if ((m : ℤ) * ((Jlo + h + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * Δ
          else min (2 * Δ) (1 / (Real.pi * |(m : ℝ) * ((Jlo + h + 1 : ℕ) : ℝ) - (N : ℝ)|))))
      ≤ ((Jlo : ℝ) + 1) * (2 * Δ)
          + (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ)))
          + (H : ℝ) / (Real.pi * (m : ℝ)) := by
  set s : ℕ := N - m * Jlo with hs
  set r : ℕ := m * (Jlo + 1) - N with hr
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsR : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hseq : s = N % m := by
    rw [hs, hJlo]
    have hdecomp := Nat.div_add_mod N m
    omega
  have hslt : s < m := by
    rw [hseq]
    exact Nat.mod_lt N (by omega : 0 < m)
  have hsRlt : (s : ℝ) < (m : ℝ) := by exact_mod_cast hslt
  have hNdecomp : (N : ℝ) = (m : ℝ) * (Jlo : ℝ) + (s : ℝ) := by
    rw [hs, hJlo]
    push_cast
    rw [Nat.cast_sub (Nat.mul_div_le N m), Nat.cast_mul]
    ring
  -- `r = m - s`
  have hdecompN : m * Jlo + s = N := by
    rw [hseq, hJlo]
    exact Nat.div_add_mod N m
  have hge1 : N ≤ m * (Jlo + 1) := by
    calc N = m * Jlo + s := hdecompN.symm
      _ ≤ m * Jlo + m := Nat.add_le_add_left (Nat.le_of_lt hslt) _
      _ = m * (Jlo + 1) := by ring
  have hrdef : (r : ℝ) = (m : ℝ) - (s : ℝ) := by
    rw [hr, Nat.cast_sub hge1]
    have h1 : ((m * (Jlo + 1) : ℕ) : ℝ) = (m : ℝ) * ((Jlo : ℝ) + 1) := by push_cast; ring
    rw [h1, hNdecomp]
    ring
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    rw [hrdef]
    linarith
  have hrle : (r : ℝ) ≤ (m : ℝ) := by rw [hrdef]; linarith [hsR]
  -- the key identity
  have hk_high : ∀ h : ℕ, (m : ℝ) * (((Jlo + h + 1 : ℕ) : ℝ)) - (N : ℝ)
      = (r : ℝ) + (m : ℝ) * (h : ℝ) := by
    intro h
    rw [hrdef]
    have h1 : ((Jlo + h + 1 : ℕ) : ℝ) = (Jlo : ℝ) + (h : ℝ) + 1 := by push_cast; ring
    rw [h1, hNdecomp]
    ring
  -- pointwise bound
  have hpt : ∀ h ∈ Finset.range H,
      ((Jlo : ℝ) + 1 + (h : ℝ)) *
        (if ((m : ℤ) * ((Jlo + h + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * Δ
          else min (2 * Δ) (1 / (Real.pi * |(m : ℝ) * ((Jlo + h + 1 : ℕ) : ℝ) - (N : ℝ)|)))
        ≤ (if h = 0 then ((Jlo : ℝ) + 1) * (2 * Δ)
            else (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (1 / (h : ℝ)) + 1 / (Real.pi * (m : ℝ))) := by
    intro h hh
    rw [Finset.mem_range] at hh
    have hkabs : |(m : ℝ) * ((Jlo + h + 1 : ℕ) : ℝ) - (N : ℝ)|
        = (r : ℝ) + (m : ℝ) * (h : ℝ) := by
      rw [hk_high h, abs_of_nonneg (by positivity)]
    by_cases hzero : h = 0
    · rw [if_pos hzero]
      subst hzero
      have hk0 : ¬ ((m : ℤ) * ((Jlo + 0 + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 := by
        intro hc
        have hreal : (m : ℝ) * ((Jlo + 0 + 1 : ℕ) : ℝ) - (N : ℝ) = 0 := by
          have : (((m : ℤ) * ((Jlo + 0 + 1 : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) = 0 := by rw [hc]; norm_num
          simpa using this
        rw [hk_high 0, Nat.cast_zero, mul_zero, add_zero] at hreal
        linarith
      rw [if_neg hk0]
      have hkabs0 : |(m : ℝ) * ((Jlo + 0 + 1 : ℕ) : ℝ) - (N : ℝ)| = (r : ℝ) := by
        rw [hk_high 0, Nat.cast_zero, mul_zero, add_zero, abs_of_nonneg (le_of_lt hrpos)]
      rw [hkabs0]
      have h1 : min (2 * Δ) (1 / (Real.pi * (r : ℝ))) ≤ 2 * Δ := min_le_left _ _
      have h2 : ((Jlo : ℝ) + 1 + ((0 : ℕ) : ℝ)) = ((Jlo : ℝ) + 1) := by push_cast; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    · rw [if_neg hzero]
      have hh1 : 1 ≤ h := by omega
      have hhR : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      have hk0' : ¬ ((m : ℤ) * ((Jlo + h + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 := by
        intro hc
        have hreal : (m : ℝ) * ((Jlo + h + 1 : ℕ) : ℝ) - (N : ℝ) = 0 := by
          have : (((m : ℤ) * ((Jlo + h + 1 : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) = 0 := by rw [hc]; norm_num
          simpa using this
        rw [hk_high h] at hreal
        have hmh : (0 : ℝ) < (m : ℝ) * (h : ℝ) := by positivity
        linarith
      rw [if_neg hk0', hkabs]
      have hmin := min_le_right (2 * Δ) (1 / (Real.pi * ((r : ℝ) + (m : ℝ) * (h : ℝ))))
      have hge : (Real.pi * (m : ℝ)) * (h : ℝ) ≤ Real.pi * ((r : ℝ) + (m : ℝ) * (h : ℝ)) := by
        nlinarith [hpi, hrpos]
      have hden : (0 : ℝ) < Real.pi * ((r : ℝ) + (m : ℝ) * (h : ℝ)) := by positivity
      have hden2 : (0 : ℝ) < Real.pi * (m : ℝ) * (h : ℝ) := by positivity
      have hle : 1 / (Real.pi * ((r : ℝ) + (m : ℝ) * (h : ℝ)))
          ≤ 1 / (Real.pi * (m : ℝ) * (h : ℝ)) := by
        apply div_le_div_of_nonneg_left (by norm_num) hden2
        calc (Real.pi * (m : ℝ)) * (h : ℝ) = Real.pi * (m : ℝ) * (h : ℝ) := by ring
          _ ≤ Real.pi * ((r : ℝ) + (m : ℝ) * (h : ℝ)) := hge
      have hcombined : ((Jlo : ℝ) + 1 + (h : ℝ)) * (1 / (Real.pi * ((r : ℝ) + (m : ℝ) * (h : ℝ))))
          ≤ (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (1 / (h : ℝ)) + 1 / (Real.pi * (m : ℝ)) := by
        calc ((Jlo : ℝ) + 1 + (h : ℝ)) * (1 / (Real.pi * ((r : ℝ) + (m : ℝ) * (h : ℝ))))
            ≤ ((Jlo : ℝ) + 1 + (h : ℝ)) * (1 / (Real.pi * (m : ℝ) * (h : ℝ))) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (1 / (h : ℝ)) + 1 / (Real.pi * (m : ℝ)) := by
              field_simp
      calc ((Jlo : ℝ) + 1 + (h : ℝ)) * min (2 * Δ) (1 / (Real.pi * ((r : ℝ) + (m : ℝ) * (h : ℝ))))
          ≤ ((Jlo : ℝ) + 1 + (h : ℝ)) * (1 / (Real.pi * ((r : ℝ) + (m : ℝ) * (h : ℝ)))) :=
            mul_le_mul_of_nonneg_left hmin (by positivity)
        _ ≤ _ := hcombined
  -- sum the pointwise bounds
  have hstep : (∑ h ∈ Finset.range H, ((Jlo : ℝ) + 1 + (h : ℝ)) *
        (if ((m : ℤ) * ((Jlo + h + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * Δ
          else min (2 * Δ) (1 / (Real.pi * |(m : ℝ) * ((Jlo + h + 1 : ℕ) : ℝ) - (N : ℝ)|))))
      ≤ ∑ h ∈ Finset.range H, (if h = 0 then ((Jlo : ℝ) + 1) * (2 * Δ)
            else (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (1 / (h : ℝ)) + 1 / (Real.pi * (m : ℝ))) :=
    Finset.sum_le_sum hpt
  refine hstep.trans ?_
  rcases Nat.eq_zero_or_pos H with hH0 | hHpos
  · rw [hH0]
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_div, add_zero]
    have hbase : (0 : ℝ) ≤ ((Jlo : ℝ) + 1) * (2 * Δ) := by positivity
    have hlog : (0 : ℝ) ≤ Real.log ((2 * N + 4 : ℕ) : ℝ) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ ((2 * N + 4 : ℕ) : ℝ) := by
        have : 1 ≤ 2 * N + 4 := by omega
        exact_mod_cast this
      exact h1
    have hcoef2 : (0 : ℝ) ≤ ((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ)) := by positivity
    have h2 : (0 : ℝ) ≤ 2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ)) := by linarith
    have hbase2 : (0 : ℝ) ≤ ((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ)) * (2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ))) :=
      mul_nonneg hcoef2 h2
    linarith
  · nth_rewrite 1 [show H = (H - 1) + 1 from by omega]
    rw [Finset.sum_range_succ']
    have h0 : (if (0 : ℕ) = 0 then ((Jlo : ℝ) + 1) * (2 * Δ)
        else (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (1 / ((0 : ℕ) : ℝ)) + 1 / (Real.pi * (m : ℝ)))
        = ((Jlo : ℝ) + 1) * (2 * Δ) := by
      rw [if_pos rfl]
    rw [h0]
    have htail : (∑ h ∈ Finset.range (H - 1), (if (h + 1) = 0 then ((Jlo : ℝ) + 1) * (2 * Δ)
          else (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (1 / ((h + 1 : ℕ) : ℝ)) + 1 / (Real.pi * (m : ℝ))))
        = ∑ h ∈ Finset.range (H - 1), ((((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (1 / ((h : ℝ) + 1))
            + 1 / (Real.pi * (m : ℝ))) := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [if_neg (by omega : (h + 1) ≠ 0)]
      congr 2
      push_cast
      ring
    rw [htail]
    have hsum_split : (∑ h ∈ Finset.range (H - 1), ((((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (1 / ((h : ℝ) + 1))
          + 1 / (Real.pi * (m : ℝ))))
        = (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (∑ h ∈ Finset.range (H - 1), (1 / ((h : ℝ) + 1)))
          + ((H - 1 : ℕ) : ℝ) * (1 / (Real.pi * (m : ℝ))) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      congr 1
      · rw [Finset.mul_sum]
      · rw [Finset.card_range]
    rw [hsum_split]
    have hharm := sum_range_inv_add_mul_le (H - 1) 1 0 (2 * N + 4) (by norm_num) (by omega) (by omega)
    have hsum_le : (∑ h ∈ Finset.range (H - 1), (1 / ((h : ℝ) + 1)))
        ≤ 2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ)) := by
      have h1 : (∑ h ∈ Finset.range (H - 1), (1 / ((h : ℝ) + 1)))
          = ∑ h ∈ Finset.range (H - 1), (1 / ((0 : ℝ) + (1 : ℝ) * ((h : ℝ) + 1))) := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [zero_add, one_mul]
      rw [h1]
      simpa using hharm
    have hcoef : (0 : ℝ) ≤ ((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ)) := by positivity
    have hHle : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by
      have : H - 1 ≤ H := by omega
      exact_mod_cast this
    have hright : (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (∑ h ∈ Finset.range (H - 1), (1 / ((h : ℝ) + 1)))
          + ((H - 1 : ℕ) : ℝ) * (1 / (Real.pi * (m : ℝ)))
        ≤ (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ)))
          + (H : ℝ) / (Real.pi * (m : ℝ)) := by
      have h1 : (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (∑ h ∈ Finset.range (H - 1), (1 / ((h : ℝ) + 1)))
          ≤ (((Jlo : ℝ) + 1) / (Real.pi * (m : ℝ))) * (2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le hcoef
      have h2 : ((H - 1 : ℕ) : ℝ) * (1 / (Real.pi * (m : ℝ))) ≤ (H : ℝ) * (1 / (Real.pi * (m : ℝ))) := by
        apply mul_le_mul_of_nonneg_right hHle (by positivity)
      have h3 : (H : ℝ) * (1 / (Real.pi * (m : ℝ))) = (H : ℝ) / (Real.pi * (m : ℝ)) := by ring
      linarith
    linarith


/-! ## L3-c assembly: the `I_q` bound (explicit low+high form)

`norm_intervalIntegral_cexp_min_le'` (min version, also valid at the resonance) and
`norm_Iq_le` (expansion + termwise + low/high sums).
-/

/-- Termwise bound with a `min` (also valid at the resonance). -/
lemma norm_intervalIntegral_cexp_min_le' (k : ℤ) (Δ : ℝ) (hΔ0 : 0 ≤ Δ) :
    ‖∫ β in (-Δ)..Δ, e ((k : ℝ) * β)‖ ≤ if k = 0 then 2 * Δ else min (2 * Δ) (1 / (Real.pi * |(k : ℝ)|)) := by
  by_cases hk : k = 0
  · rw [if_pos hk]
    subst hk
    have h := norm_intervalIntegral_cexp_le (0 : ℤ) (by linarith : -Δ ≤ Δ)
    have h2 : Δ - (-Δ) = 2 * Δ := by ring
    rw [h2] at h
    exact h
  · rw [if_neg hk]
    exact norm_intervalIntegral_cexp_le_min k hk Δ hΔ0

/-- The aligned-arc kernel integral bound: `‖I_q‖` is bounded by the explicit sum of the low and
high estimates (boundary `2Δ` terms plus harmonic terms). -/
lemma norm_Iq_le (N m q : ℕ) (hm : 2 ≤ m) (hq : 1 ≤ q) (hN : 0 < N)
    (hJ : 2 * N / m = 2 * N / m) :
    ‖∫ β in (-(paramDelta N q))..(paramDelta N q),
        e (-((N : ℝ) * β)) * geomWeight (2 * N / m) (e ((m : ℝ) * β))‖
      ≤ (((N / m : ℕ) : ℝ) * (2 * paramDelta N q)
            + ((N : ℝ) / (Real.pi * (m : ℝ) ^ 2)) * (2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ))))
          + ((((N / m : ℕ) : ℝ) + 1) * (2 * paramDelta N q)
            + ((((N / m : ℕ) : ℝ) + 1) / (Real.pi * (m : ℝ))) * (2 * (1 + Real.log ((2 * N + 4 : ℕ) : ℝ)))
            + ((2 * N / m - N / m : ℕ) : ℝ) / (Real.pi * (m : ℝ))) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hΔ0 : (0 : ℝ) ≤ paramDelta N q := le_of_lt (paramDelta_pos N q hN hq)
  have hJlo_le : N / m ≤ 2 * N / m := Nat.div_le_div_right (by omega)
  have hH : 2 * N / m - N / m ≤ 2 * N := by
    calc 2 * N / m - N / m ≤ 2 * N / m := Nat.sub_le _ _
      _ ≤ 2 * N := Nat.div_le_self (2 * N) m
  -- expansion and norm bound
  rw [Iq_eq_sum_integrals]
  have hnorm : ‖∑ j ∈ Finset.range (2 * N / m), (((j + 1 : ℕ) : ℂ)) *
        ∫ β in (-(paramDelta N q))..(paramDelta N q),
          e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) * β)‖
      ≤ ∑ j ∈ Finset.range (2 * N / m), ((j : ℝ) + 1) *
        (if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * paramDelta N q
          else min (2 * paramDelta N q)
            (1 / (Real.pi * |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)|))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j hj
    have hnorm1 : ‖(((j + 1 : ℕ) : ℂ))‖ = ((j : ℝ) + 1) := by
      rw [Complex.norm_natCast]
      push_cast
      ring
    have hterm := norm_intervalIntegral_cexp_min_le'
      ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) (paramDelta N q) hΔ0
    have hcast : ((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ)
        = (m : ℝ) * ((j : ℝ) + 1) - (N : ℝ) := by push_cast; ring
    calc ‖(((j + 1 : ℕ) : ℂ)) * ∫ β in (-(paramDelta N q))..(paramDelta N q),
          e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) * β)‖
        = ((j : ℝ) + 1) * ‖∫ β in (-(paramDelta N q))..(paramDelta N q),
            e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) * β)‖ := by
          rw [norm_mul, hnorm1]
      _ ≤ ((j : ℝ) + 1) *
          (if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * paramDelta N q
            else min (2 * paramDelta N q)
              (1 / (Real.pi * |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)|))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← hcast]
          exact hterm
  refine hnorm.trans ?_
  have hsplit : (∑ j ∈ Finset.range (2 * N / m), ((j : ℝ) + 1) *
        (if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * paramDelta N q
          else min (2 * paramDelta N q)
            (1 / (Real.pi * |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)|))))
      = (∑ j ∈ Finset.range (N / m), ((j : ℝ) + 1) *
        (if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * paramDelta N q
          else min (2 * paramDelta N q)
            (1 / (Real.pi * |(m : ℝ) * ((j : ℝ) + 1) - (N : ℝ)|))))
        + ∑ h ∈ Finset.range (2 * N / m - N / m), (((N / m + h : ℕ) : ℝ) + 1) *
            (if ((m : ℤ) * ((N / m + h + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * paramDelta N q
              else min (2 * paramDelta N q)
                (1 / (Real.pi * |(m : ℝ) * (((N / m + h : ℕ) : ℝ) + 1) - (N : ℝ)|))) := by
    nth_rewrite 1 [show 2 * N / m = N / m + (2 * N / m - N / m) from by omega]
    rw [Finset.sum_range_add]
  rw [hsplit]
  have hlow := sum_low_le N m hm (paramDelta N q) hΔ0
  have hhigh := sum_high_le N m (N / m) (2 * N / m - N / m) hm rfl hH (paramDelta N q) hΔ0
  have hcasts : (∑ h ∈ Finset.range (2 * N / m - N / m),
        (((N / m + h : ℕ) : ℝ) + 1) *
          (if ((m : ℤ) * ((N / m + h + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * paramDelta N q
            else min (2 * paramDelta N q)
              (1 / (Real.pi * |(m : ℝ) * (((N / m + h : ℕ) : ℝ) + 1) - (N : ℝ)|))))
      = ∑ h ∈ Finset.range (2 * N / m - N / m),
        (((N / m : ℕ) : ℝ) + 1 + (h : ℝ)) *
          (if ((m : ℤ) * ((N / m + h + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 2 * paramDelta N q
            else min (2 * paramDelta N q)
              (1 / (Real.pi * |(m : ℝ) * ((N / m + h + 1 : ℕ) : ℝ) - (N : ℝ)|))) := by
    apply Finset.sum_congr rfl
    intro h hh
    have harg : (m : ℝ) * (((N / m + h : ℕ) : ℝ) + 1) - (N : ℝ)
        = (m : ℝ) * (((N / m + h + 1 : ℕ) : ℝ)) - (N : ℝ) := by push_cast; ring
    have hfac : (((N / m + h : ℕ) : ℝ) + 1) = ((N / m : ℕ) : ℝ) + 1 + (h : ℝ) := by push_cast; ring
    rw [harg, hfac]
  rw [hcasts]
  linarith


/-! ## L3-d prerequisites: logarithmic and counting bounds

`log_two_mul_add_four_le` (`log (2N+4) <= log N + 3`), `card_shift_le_two_mul_div`
(`H = floor(2N/m) - floor(N/m) <= 2N/m`), `card_div_le`, `card_shift_div_le`.
-/

/-- `log (2N+4) ≤ log N + 3` (for `N ≥ 2`). -/
lemma log_two_mul_add_four_le (N : ℕ) (hN : 2 ≤ N) :
    Real.log ((2 * N + 4 : ℕ) : ℝ) ≤ Real.log (N : ℝ) + 3 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hle : ((2 * N + 4 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
    have h : (4 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * N)
    push_cast
    linarith
  have hpos : (0 : ℝ) < ((2 * N + 4 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((2 * N + 4 : ℕ) : ℝ) := by
      have h : 1 ≤ 2 * N + 4 := by omega
      exact_mod_cast h
    linarith
  have hlog4 : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  calc Real.log ((2 * N + 4 : ℕ) : ℝ) ≤ Real.log (4 * (N : ℝ)) := Real.log_le_log hpos hle
    _ = Real.log 4 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN0.ne'
    _ ≤ 3 + Real.log (N : ℝ) := by linarith
    _ = Real.log (N : ℝ) + 3 := by ring

/-- `2N/m - N/m ≤ 2N/m` and `⌊2N/m⌋ ≤ 2N/m` combined: the high-index count `H` is at most
`2N/m`. -/
lemma card_shift_le_two_mul_div (N m : ℕ) (hm : 0 < m) :
    ((2 * N / m - N / m : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (m : ℝ) := by
  have h1 : ((2 * N / m - N / m : ℕ) : ℝ) ≤ ((2 * N / m : ℕ) : ℝ) := by
    have h : 2 * N / m - N / m ≤ 2 * N / m := Nat.sub_le _ _
    exact_mod_cast h
  have h2 : ((2 * N / m : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (m : ℝ) := by
    have h := (Nat.cast_div_le (m := 2 * N) (n := m) :
      ((2 * N / m : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) / (m : ℝ))
    have h3 : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rwa [h3] at h
  linarith

/-- `N/m` as a real number is at most `N/m`. -/
lemma card_div_le (N m : ℕ) : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le

/-- `⌊2N/m⌋ ≤ 2N` (for `m ≥ 1`). -/
lemma card_shift_div_le (N m : ℕ) (hm : 0 < m) : 2 * N / m ≤ 2 * N := Nat.div_le_self (2 * N) m


/-! ## L3-d: absorption of the `I_q` bound (`<= 64 N (log N + 4)/m²`)

`norm_Iq_absorbed`: from `norm_Iq_le` and the aligned-arc size hypotheses
(`P m <= q N (L+1)`, `m <= N`, `m (L+1) <= N (L+4)`, `1 <= L`).
-/

-- Absorption: the explicit `norm_Iq_le` bound is `<= 64 N (log N + 4)/m²`.
set_option maxHeartbeats 800000 in
lemma norm_Iq_absorbed (N m q : ℕ) (hm : 2 ≤ m) (hq : 1 ≤ q) (hN : 2 ≤ N)
    (hPm : (paramP N) * (m : ℝ) ≤ (q : ℝ) * (N : ℝ) * (Real.log (N : ℝ) + 1))
    (hmN : (m : ℝ) ≤ (N : ℝ))
    (hmN2 : (m : ℝ) * (Real.log (N : ℝ) + 1) ≤ (N : ℝ) * (Real.log (N : ℝ) + 4))
    (hL1 : 1 ≤ Real.log (N : ℝ)) :
    ‖∫ β in (-(paramDelta N q))..(paramDelta N q),
        e (-((N : ℝ) * β)) * geomWeight (2 * N / m) (e ((m : ℝ) * β))‖
      ≤ 64 * (N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2 := by
  have hNpos : 0 < N := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  set L : ℝ := Real.log (N : ℝ) with hL
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hL4 : (0 : ℝ) < L + 4 := by linarith
  set L2 : ℝ := Real.log ((2 * N + 4 : ℕ) : ℝ) with hL2
  have hlog_bound : L2 ≤ L + 3 := by
    have hle : ((2 * N + 4 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
      have h : (4 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * N)
      push_cast
      linarith
    have hpos : (0 : ℝ) < ((2 * N + 4 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((2 * N + 4 : ℕ) : ℝ) := by
        have h : 1 ≤ 2 * N + 4 := by omega
        exact_mod_cast h
      linarith
    have hlog4 : Real.log 4 ≤ 3 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have h4N : (0 : ℝ) < 4 * (N : ℝ) := by positivity
    calc L2 ≤ Real.log (4 * (N : ℝ)) := Real.log_le_log hpos hle
      _ = Real.log 4 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hNR.ne'
      _ ≤ 3 + Real.log (N : ℝ) := by linarith
      _ = L + 3 := by rw [← hL]; ring
  have hL2b : (1 + L2) ≤ L + 4 := by linarith
  have hdelta : paramDelta N q = paramP N / ((q : ℝ) * (N : ℝ)) := by
    unfold paramDelta paramQ arcScale paramP
    field_simp
  have hexp := norm_Iq_le N m q hm hq hNpos (by rfl)
  rw [hdelta] at hexp
  -- `P/(qN) <= (L+1)/m`
  have hPqN : paramP N / ((q : ℝ) * (N : ℝ)) ≤ (L + 1) / (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hmR]
    linarith [hPm]
  have hPqN_nn : (0 : ℝ) ≤ paramP N / ((q : ℝ) * (N : ℝ)) :=
    div_nonneg (le_of_lt (paramP_pos N)) (by positivity)
  have h2Delta_nn : (0 : ℝ) ≤ 2 * (paramP N / ((q : ℝ) * (N : ℝ))) := by
    have := hPqN_nn; linarith
  have hDelta_le : 2 * (paramP N / ((q : ℝ) * (N : ℝ)))
      ≤ 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
    have h1 : 2 * (paramP N / ((q : ℝ) * (N : ℝ))) ≤ 2 * ((L + 1) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hPqN (by norm_num)
    have h2 : 2 * ((L + 1) / (m : ℝ)) ≤ 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
      rw [show 2 * ((L + 1) / (m : ℝ)) = 2 * (L + 1) / (m : ℝ) from by ring]
      rw [div_le_div_iff₀ hmR (by positivity)]
      nlinarith [hmN2]
    linarith
  have hA : (N : ℝ) / (m : ℝ) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
      ≤ 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
    have h1 : (N : ℝ) / (m : ℝ) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
        ≤ (N : ℝ) / (m : ℝ) * (2 * ((L + 1) / (m : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPqN (by norm_num)) (by positivity)
    have h2 : (N : ℝ) / (m : ℝ) * (2 * ((L + 1) / (m : ℝ)))
        = 2 * (N : ℝ) * (L + 1) / (m : ℝ) ^ 2 := by field_simp
    have h3 : 2 * (N : ℝ) * (L + 1) / (m : ℝ) ^ 2
        ≤ 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hJlo_le : (((N / m : ℕ) : ℝ)) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
  have hA' : (((N / m : ℕ) : ℝ)) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
      ≤ 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
    have h1 : (((N / m : ℕ) : ℝ)) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
        ≤ ((N : ℝ) / (m : ℝ)) * (2 * (paramP N / ((q : ℝ) * (N : ℝ)))) :=
      mul_le_mul_of_nonneg_right hJlo_le h2Delta_nn
    linarith
  have hB : (N : ℝ) / (Real.pi * (m : ℝ) ^ 2) * (2 * (1 + L2))
      ≤ 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
    have hstep : 2 * (1 + L2) ≤ 2 * (L + 4) * Real.pi := by
      nlinarith [hL2b, hpi2]
    have h2 : (N : ℝ) * (2 * (1 + L2)) / (Real.pi * (m : ℝ) ^ 2)
        ≤ (N : ℝ) * (2 * (L + 4) * Real.pi) / (Real.pi * (m : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hstep (le_of_lt hNR)
    have h3 : (N : ℝ) * (2 * (L + 4) * Real.pi) / (Real.pi * (m : ℝ) ^ 2)
        = 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by field_simp
    rw [h3] at h2
    have h1 : (N : ℝ) / (Real.pi * (m : ℝ) ^ 2) * (2 * (1 + L2))
        = (N : ℝ) * (2 * (1 + L2)) / (Real.pi * (m : ℝ) ^ 2) := by ring
    rw [h1]
    exact h2
  have hC : ((((N / m : ℕ) : ℝ)) + 1) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
      ≤ 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 + 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
    have h1 : ((((N / m : ℕ) : ℝ)) + 1) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
        = (((N / m : ℕ) : ℝ)) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
          + 2 * (paramP N / ((q : ℝ) * (N : ℝ))) := by ring
    rw [h1]
    linarith [hA', hDelta_le]
  have hD : ((((N / m : ℕ) : ℝ)) + 1) / (Real.pi * (m : ℝ)) * (2 * (1 + L2))
      ≤ 4 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
    have h1 : ((((N / m : ℕ) : ℝ)) + 1) ≤ 2 * ((N : ℝ) / (m : ℝ)) := by
      have h2 : (1 : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmR]
        linarith
      linarith [hJlo_le]
    have hpos : (0 : ℝ) < Real.pi * (m : ℝ) := by positivity
    have h2 : ((((N / m : ℕ) : ℝ)) + 1) / (Real.pi * (m : ℝ))
        ≤ 2 * ((N : ℝ) / (m : ℝ)) / (Real.pi * (m : ℝ)) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hpos)
    have h3 : ((((N / m : ℕ) : ℝ)) + 1) / (Real.pi * (m : ℝ)) * (2 * (1 + L2))
        ≤ (2 * ((N : ℝ) / (m : ℝ)) / (Real.pi * (m : ℝ))) * (2 * (1 + L2)) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have hstep : 2 * (1 + L2) ≤ 2 * (L + 4) * Real.pi := by
      nlinarith [hL2b, hpi2]
    have h4 : (2 * ((N : ℝ) / (m : ℝ)) / (Real.pi * (m : ℝ))) * (2 * (1 + L2))
        ≤ (2 * ((N : ℝ) / (m : ℝ)) / (Real.pi * (m : ℝ))) * (2 * (L + 4) * Real.pi) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    have h5 : (2 * ((N : ℝ) / (m : ℝ)) / (Real.pi * (m : ℝ))) * (2 * (L + 4) * Real.pi)
        = 4 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
      field_simp
      ring
    linarith
  have hHle : (((2 * N / m - N / m : ℕ) : ℝ)) ≤ 2 * (N : ℝ) / (m : ℝ) :=
    card_shift_le_two_mul_div N m (by omega)
  have hE : (((2 * N / m - N / m : ℕ) : ℝ)) / (Real.pi * (m : ℝ))
      ≤ 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) < Real.pi * (m : ℝ) := by positivity
    have h1 : (((2 * N / m - N / m : ℕ) : ℝ)) / (Real.pi * (m : ℝ))
        ≤ (2 * (N : ℝ) / (m : ℝ)) / (Real.pi * (m : ℝ)) :=
      div_le_div_of_nonneg_right hHle (le_of_lt hpos)
    have hinv : 1 / Real.pi ≤ L + 4 := by
      have h2 : 1 / Real.pi ≤ 1 := by
        rw [div_le_one hpi]
        linarith
      linarith
    have h2 : (2 * (N : ℝ) / (m : ℝ)) / (Real.pi * (m : ℝ))
        = (2 * (N : ℝ) / (m : ℝ) ^ 2) * (1 / Real.pi) := by field_simp
    have h3 : (2 * (N : ℝ) / (m : ℝ) ^ 2) * (1 / Real.pi)
        ≤ (2 * (N : ℝ) / (m : ℝ) ^ 2) * (L + 4) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    have h4 : (2 * (N : ℝ) / (m : ℝ) ^ 2) * (L + 4)
        = 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by ring
    calc (((2 * N / m - N / m : ℕ) : ℝ)) / (Real.pi * (m : ℝ))
        ≤ (2 * (N : ℝ) / (m : ℝ)) / (Real.pi * (m : ℝ)) := h1
      _ = (2 * (N : ℝ) / (m : ℝ) ^ 2) * (1 / Real.pi) := h2
      _ ≤ (2 * (N : ℝ) / (m : ℝ) ^ 2) * (L + 4) := h3
      _ = 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := h4
  have hexp2 : ‖∫ β in (-(paramP N / ((q : ℝ) * (N : ℝ))))..(paramP N / ((q : ℝ) * (N : ℝ))),
        e (-((N : ℝ) * β)) * geomWeight (2 * N / m) (e ((m : ℝ) * β))‖
      ≤ (((N / m : ℕ) : ℝ)) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
          + (N : ℝ) / (Real.pi * (m : ℝ) ^ 2) * (2 * (1 + L2))
          + ((((N / m : ℕ) : ℝ)) + 1) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
          + ((((N / m : ℕ) : ℝ)) + 1) / (Real.pi * (m : ℝ)) * (2 * (1 + L2))
          + (((2 * N / m - N / m : ℕ) : ℝ)) / (Real.pi * (m : ℝ)) := by
    simpa only [hL2, add_assoc] using hexp
  have hlow : (((N / m : ℕ) : ℝ)) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
        + (N : ℝ) / (Real.pi * (m : ℝ) ^ 2) * (2 * (1 + L2))
      ≤ 4 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
    have h1 := add_le_add hA' hB
    calc (((N / m : ℕ) : ℝ)) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
          + (N : ℝ) / (Real.pi * (m : ℝ) ^ 2) * (2 * (1 + L2))
        ≤ 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 + 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := h1
      _ = 4 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by ring
  have hhigh : ((((N / m : ℕ) : ℝ)) + 1) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
        + ((((N / m : ℕ) : ℝ)) + 1) / (Real.pi * (m : ℝ)) * (2 * (1 + L2))
        + (((2 * N / m - N / m : ℕ) : ℝ)) / (Real.pi * (m : ℝ))
      ≤ 10 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
    have h1 := add_le_add (add_le_add hC hD) hE
    calc ((((N / m : ℕ) : ℝ)) + 1) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
          + ((((N / m : ℕ) : ℝ)) + 1) / (Real.pi * (m : ℝ)) * (2 * (1 + L2))
          + (((2 * N / m - N / m : ℕ) : ℝ)) / (Real.pi * (m : ℝ))
        ≤ 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 + 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2
            + 4 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 + 2 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := h1
      _ = 10 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by ring
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2 := by positivity
  have hEeq : (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 = (N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2 := rfl
  calc ‖∫ β in (-(paramDelta N q))..(paramDelta N q),
        e (-((N : ℝ) * β)) * geomWeight (2 * N / m) (e ((m : ℝ) * β))‖
      ≤ (((N / m : ℕ) : ℝ)) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
          + (N : ℝ) / (Real.pi * (m : ℝ) ^ 2) * (2 * (1 + L2))
          + ((((N / m : ℕ) : ℝ)) + 1) * (2 * (paramP N / ((q : ℝ) * (N : ℝ))))
          + ((((N / m : ℕ) : ℝ)) + 1) / (Real.pi * (m : ℝ)) * (2 * (1 + L2))
          + (((2 * N / m - N / m : ℕ) : ℝ)) / (Real.pi * (m : ℝ)) := by
        rw [hdelta]
        exact hexp2
    _ ≤ 4 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 + 10 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by
        linarith [hlow, hhigh]
    _ = 14 * ((N : ℝ) * (L + 4) / (m : ℝ) ^ 2) := by ring
    _ ≤ 64 * ((N : ℝ) * (L + 4) / (m : ℝ) ^ 2) := by
        have hE0 : (0 : ℝ) ≤ (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by positivity
        nlinarith [hE0]
    _ = 64 * (N : ℝ) * (L + 4) / (m : ℝ) ^ 2 := by ring
    _ = 64 * (N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2 := by
        rw [hL]


/-! ## L3-d: aligned single-arc factorisation and the Ramanujan `a`-sum

`geomWeight_mul_unit`, `e_mul_div_pow_eq_one`, `e_geomWeight_shift`,
`majorArc_aligned_integral` (`∫_{arc(q,a)} = e(-N a/q)·I_q` for `q | m`),
`sum_coprime_e_eq_ramanujanSumGeo`, `norm_sum_coprime_e_le_gcd`.
-/

set_option maxHeartbeats 600000 in
/-- If `u` is a root of unity (all positive powers are `1`), then `G_J (u·x) = G_J x`. -/
lemma geomWeight_mul_unit (J : ℕ) (x u : ℂ) (hu : ∀ n : ℕ, u ^ (n + 1) = 1) :
    geomWeight J (u * x) = geomWeight J x := by
  unfold geomWeight
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_pow, hu j, one_mul]

set_option maxHeartbeats 600000 in
/-- `(e (m a / q)) ^ k = 1` when `q ∣ m` (and `1 ≤ q`). -/
lemma e_mul_div_pow_eq_one {m q : ℕ} (hq : 1 ≤ q) (hqm : q ∣ m) (a : ℕ) (n : ℕ) :
    (e ((m : ℝ) * (a : ℝ) / (q : ℝ))) ^ (n + 1) = 1 := by
  have hq0 : q ≠ 0 := by omega
  have hqR : ((q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq0
  have hm : m = q * (m / q) := (Nat.mul_div_cancel' hqm).symm
  rw [← e_nat_mul]
  have harg : ((n + 1 : ℕ) : ℝ) * ((m : ℝ) * (a : ℝ) / (q : ℝ))
      = (((m / q) * a * (n + 1) : ℕ) : ℝ) := by
    have hmR : (m : ℝ) = (q : ℝ) * ((m / q : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hqm]
    rw [hmR]
    push_cast
    field_simp
  rw [harg]
  exact e_int _

set_option maxHeartbeats 600000 in
/-- Pointwise identity on an aligned arc: shifting by `a/q` multiplies the integrand by
`e (-(N a/q))` when `q ∣ m`. -/
lemma e_geomWeight_shift (N m q a J : ℕ) (hq : 1 ≤ q) (hqm : q ∣ m) (x : ℝ) :
    e (-((N : ℝ) * (x + (a : ℝ) / (q : ℝ))))
        * geomWeight J (e ((m : ℝ) * (x + (a : ℝ) / (q : ℝ))))
      = e (-((N : ℝ) * ((a : ℝ) / (q : ℝ))))
        * (e (-((N : ℝ) * x)) * geomWeight J (e ((m : ℝ) * x))) := by
  have h1 : e (-((N : ℝ) * (x + (a : ℝ) / (q : ℝ))))
      = e (-((N : ℝ) * x)) * e (-((N : ℝ) * ((a : ℝ) / (q : ℝ)))) := by
    rw [e_add]
    congr 1
    ring
  have h2 : e ((m : ℝ) * (x + (a : ℝ) / (q : ℝ)))
      = e ((m : ℝ) * x) * e ((m : ℝ) * ((a : ℝ) / (q : ℝ))) := by
    rw [e_add]
    congr 1
    ring
  have h3 : geomWeight J (e ((m : ℝ) * x) * e ((m : ℝ) * ((a : ℝ) / (q : ℝ))))
      = geomWeight J (e ((m : ℝ) * x)) := by
    rw [mul_comm]
    exact geomWeight_mul_unit J (e ((m : ℝ) * x)) (e ((m : ℝ) * ((a : ℝ) / (q : ℝ))))
      (fun n => by
        have h := e_mul_div_pow_eq_one hq hqm a n
        rwa [mul_div_assoc] at h)
  rw [h2, h3]
  rw [h1]
  ring

set_option maxHeartbeats 800000 in
/-- **Aligned single-arc factorisation**: for `q ∣ m` the integral over the arc `(q,a)` factors
as `e (-(N a/q))` times the model integral `I_q`. -/
lemma majorArc_aligned_integral (N m q a J : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hq : 2 ≤ q) (hqm : q ∣ m) (hcop : Nat.Coprime a q) (haq : a < q) :
    (∫ α in majorArc N q a, e (-((N : ℝ) * α)) * geomWeight J (e ((m : ℝ) * α)))
      = e (-((N : ℝ) * ((a : ℝ) / (q : ℝ))))
          * ∫ β in (-(paramDelta N q))..(paramDelta N q),
              e (-((N : ℝ) * β)) * geomWeight J (e ((m : ℝ) * β)) := by
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h
    · exfalso
      subst h0
      have hq1 : q = 1 := by simpa using hcop
      omega
    · exact h
  set Δ := paramDelta N q with hΔ
  set f : ℝ → ℂ := fun α => e (-((N : ℝ) * α)) * geomWeight J (e ((m : ℝ) * α)) with hf
  have hmain : (∫ α in majorArc N q a, e (-((N : ℝ) * α)) * geomWeight J (e ((m : ℝ) * α)))
      = ∫ β in (-Δ)..Δ, f (β + (a : ℝ) / (q : ℝ)) := by
    rw [majorArc_integral_eq_interval N q a hN (by omega : 1 ≤ q) ha1 haq
      (fun α => e (-((N : ℝ) * α)) * geomWeight J (e ((m : ℝ) * α)))]
    rw [show (a : ℝ) / (q : ℝ) - Δ = (-Δ) + (a : ℝ) / (q : ℝ) from by ring]
    rw [show (a : ℝ) / (q : ℝ) + Δ = Δ + (a : ℝ) / (q : ℝ) from by ring]
    rw [← intervalIntegral.integral_comp_add_right f ((a : ℝ) / (q : ℝ))]
  rw [hmain]
  rw [intervalIntegral.integral_congr (fun x _ => e_geomWeight_shift N m q a J (by omega) hqm x)]
  rw [intervalIntegral.integral_const_mul]


set_option maxHeartbeats 600000 in
/-- The aligned `a`-sum is the geometric Ramanujan sum `c_q(-N)`. -/
lemma sum_coprime_e_eq_ramanujanSumGeo (N q : ℕ) (hq : 2 ≤ q) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        e (-((N : ℝ) * (a : ℝ) / (q : ℝ))))
      = ramanujanSumGeo q (-(N : ℤ)) := by
  unfold ramanujanSumGeo
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  push_cast
  ring

set_option maxHeartbeats 600000 in
/-- The norm of the aligned `a`-sum is at most `gcd(q,N)` (Ramanujan cancellation). -/
lemma norm_sum_coprime_e_le_gcd (N q : ℕ) (hq : 2 ≤ q) :
    ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        e (-((N : ℝ) * (a : ℝ) / (q : ℝ)))‖ ≤ (Nat.gcd q N : ℝ) := by
  rw [sum_coprime_e_eq_ramanujanSumGeo N q hq]
  have h := norm_ramanujanSumGeo_le_gcd q (-(N : ℤ)) hq
  rwa [Int.natAbs_neg, Int.natAbs_natCast] at h


/-! ## L3-d: the aligned-arc sum bound (`COMPLETE`)

`majorArc_one_zero_integral_eq` (`q=1` special arc), `norm_arc_sum_le` (Ramanujan
cancellation `gcd(q,N)`), and `aligned_arcs_sum_le`
(`‖Σ_{aligned arcs} ∫‖ <= 64·(N(log N+4)/m²)·Σ_{q|m,q<=P}gcd(q,N)`).
-/

set_option maxHeartbeats 600000 in
/-- The `q = 1` aligned arc integral is the model integral `I_1`. -/
lemma majorArc_one_zero_integral_eq (N m J : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    (∫ α in majorArc N 1 0, e (-((N : ℝ) * α)) * geomWeight J (e ((m : ℝ) * α)))
      = ∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          e (-((N : ℝ) * β)) * geomWeight J (e ((m : ℝ) * β)) := by
  set g : ℝ → ℂ := fun α => e (-((N : ℝ) * α)) * geomWeight J (e ((m : ℝ) * α)) with hg
  have hcont : Continuous g := by
    rw [hg]
    apply Continuous.mul
    · exact e_continuous.comp (by continuity : Continuous fun α : ℝ => -((N : ℝ) * α))
    · exact (continuous_geomWeight J).comp
        (e_continuous.comp (by continuity : Continuous fun α : ℝ => (m : ℝ) * α))
  have hper : ∀ x : ℝ, g (x + 1) = g x := by
    intro x
    rw [hg]
    simp only
    have h1 : e (-((N : ℝ) * (x + 1))) = e (-((N : ℝ) * x)) := by
      have harg : -((N : ℝ) * (x + 1)) = -((N : ℝ) * x) + ((-(N : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      rw [harg, ← e_add, e_int]
      ring
    have h2 : e ((m : ℝ) * (x + 1)) = e ((m : ℝ) * x) := by
      have harg : (m : ℝ) * (x + 1) = (m : ℝ) * x + ((m : ℤ) : ℝ) := by
        push_cast
        ring
      rw [harg, ← e_add, e_int]
      ring
    rw [h1, h2]
  have hmain := integral_majorArc_one_zero_general N hN hstrict g hcont hper
  rw [hmain]
  rw [← interval_integral_eq_setIntegral_Icc' (-(paramDelta N 1)) (paramDelta N 1)
    (by linarith [paramDelta_one_pos N hN])]


set_option maxHeartbeats 800000 in
/-- Norm bound for the sum over the coprime `a` on the aligned modulus `q`: Ramanujan
cancellation gives `gcd(q,N)`. -/
lemma norm_arc_sum_le (N m q J : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hstrict : 2 * paramP N * paramP N < (N : ℝ)) (hq : 0 < q) (hqm : q ∣ m) :
    ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (∫ α in majorArc N q a, e (-((N : ℝ) * α)) * geomWeight J (e ((m : ℝ) * α)))‖
      ≤ (Nat.gcd q N : ℝ)
          * ‖∫ β in (-(paramDelta N q))..(paramDelta N q),
              e (-((N : ℝ) * β)) * geomWeight J (e ((m : ℝ) * β))‖ := by
  rcases Nat.eq_or_lt_of_le hq with hq1 | hq2
  · -- `q = 1`: the only arc is `majorArc 1 0`
    subst hq1
    have hfilter : (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} := by
      decide
    rw [hfilter, Finset.sum_singleton]
    rw [majorArc_one_zero_integral_eq N m J hN hstrict]
    have hg : (Nat.gcd 1 N : ℝ) = 1 := by
      rw [Nat.gcd_one_left]
      norm_num
    rw [hg, one_mul]
  · -- `q >= 2`
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hsum_eq : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        (∫ α in majorArc N q a, e (-((N : ℝ) * α)) * geomWeight J (e ((m : ℝ) * α))))
        = (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              e (-((N : ℝ) * (a : ℝ) / (q : ℝ))))
          * ∫ β in (-(paramDelta N q))..(paramDelta N q),
              e (-((N : ℝ) * β)) * geomWeight J (e ((m : ℝ) * β)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [majorArc_aligned_integral N m q a J hN hq2 hqm ha.2 ha.1]
      congr 1
      ring
    rw [hsum_eq, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_coprime_e_le_gcd N q hq2) (norm_nonneg _)


set_option maxHeartbeats 1200000 in
/-- **L3-d**: the aligned-arc contribution is bounded by `C·(N·(log N+4)/m)·Σ gcd(q,N)`. -/
lemma aligned_arcs_sum_le (N m : ℕ) (hm : 2 ≤ m) (hN : 2 ≤ N)
    (hstrict : 2 * paramP N * paramP N < (N : ℝ))
    (hPm1 : (paramP N) * (m : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ) + 1))
    (hmN : (m : ℝ) ≤ (N : ℝ))
    (hmN2 : (m : ℝ) * (Real.log (N : ℝ) + 1) ≤ (N : ℝ) * (Real.log (N : ℝ) + 4))
    (hL1 : 1 ≤ Real.log (N : ℝ)) :
    ‖∑ p ∈ (majorArcIndex N).filter (fun p => p.1 ∣ m),
        ∫ α in majorArc N p.1 p.2,
          e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))‖
      ≤ 64 * ((N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2)
          * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q ∧ q ∣ m),
              (Nat.gcd q N : ℝ)) := by
  have hNlem : 2 * paramP N * paramP N ≤ (N : ℝ) := le_of_lt hstrict
  have hNpos : (0 : ℝ) < (N : ℝ) := by nlinarith [paramP_ge_one N, hstrict]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set f : ℝ → ℂ := fun α => e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α)) with hf
  set I : ℕ → ℂ := fun q => ∫ β in (-(paramDelta N q))..(paramDelta N q), f β with hI
  have h1 : (∑ p ∈ (majorArcIndex N).filter (fun p => p.1 ∣ m),
        ∫ α in majorArc N p.1 p.2, f α)
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if q ∣ m then (∫ α in majorArc N q a, f α) else 0) := by
    rw [Finset.sum_filter]
    exact sum_majorArcIndex_eq N (fun q a => if q ∣ m then (∫ α in majorArc N q a, f α) else 0)
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  have hinner : ∀ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          (if q ∣ m then (∫ α in majorArc N q a, f α) else 0)‖
        ≤ if q ∣ m then (Nat.gcd q N : ℝ) * ‖I q‖ else 0 := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqr, hqpos⟩ := hq
    by_cases hqm : q ∣ m
    · rw [if_pos hqm]
      have hsimp : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          (if q ∣ m then (∫ α in majorArc N q a, f α) else 0))
          = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              (∫ α in majorArc N q a, f α) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [if_pos hqm]
      rw [hsimp]
      exact norm_arc_sum_le N m q (2 * N / m) hNlem hstrict hqpos hqm
    · rw [if_neg hqm]
      refine le_of_eq ?_
      refine norm_eq_zero.mpr ?_
      apply Finset.sum_eq_zero
      intro a ha
      rw [if_neg hqm]
  have h2 : (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if q ∣ m then (∫ α in majorArc N q a, f α) else 0)‖)
      ≤ ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (if q ∣ m then (Nat.gcd q N : ℝ) * ‖I q‖ else 0) := Finset.sum_le_sum hinner
  refine h2.trans ?_
  have h3 : (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        (if q ∣ m then (Nat.gcd q N : ℝ) * ‖I q‖ else 0))
      = ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => q ∣ m), (Nat.gcd q N : ℝ) * ‖I q‖ := by
    rw [← Finset.sum_filter]
  rw [h3]
  have h4 : (∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => q ∣ m), (Nat.gcd q N : ℝ) * ‖I q‖)
      ≤ ∑ q ∈ ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
          (fun q => q ∣ m), (Nat.gcd q N : ℝ) * (64 * ((N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2)) := by
    apply Finset.sum_le_sum
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqs, hqm⟩ := hq
    rw [Finset.mem_filter] at hqs
    obtain ⟨-, hqpos⟩ := hqs
    have hq1 : 1 ≤ q := hqpos
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hPmq : (paramP N) * (m : ℝ) ≤ (q : ℝ) * (N : ℝ) * (Real.log (N : ℝ) + 1) := by
      have hLp : (0 : ℝ) < Real.log (N : ℝ) + 1 := by linarith
      have hqN : (N : ℝ) ≤ (q : ℝ) * (N : ℝ) := by nlinarith [hqR, hNpos]
      have h1 : (N : ℝ) * (Real.log (N : ℝ) + 1) ≤ (q : ℝ) * (N : ℝ) * (Real.log (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hqN (le_of_lt hLp)
      linarith
    have hIq := norm_Iq_absorbed N m q hm hq1 hN hPmq hmN hmN2 hL1
    have hshape : (64 : ℝ) * (N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2
        = 64 * ((N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2) := by ring
    rw [hshape] at hIq
    have hIq' : ‖I q‖ ≤ 64 * ((N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2) := by
      rw [hI]
      exact hIq
    have hgcd_nn : (0 : ℝ) ≤ (Nat.gcd q N : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left hIq' hgcd_nn
  have hfilter_eq : ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).filter
        (fun q => q ∣ m)
      = (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q ∧ q ∣ m) := by
    rw [Finset.filter_filter]
  rw [hfilter_eq] at h4
  rw [hfilter_eq]
  refine h4.trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  ring


/-! ## L4 (first half): the whole-circle integral and the shift identity

`integral_Icc_geomWeight_eq` (`∫_{[0,1]} e(-Nx)G_J(e(mx)) = N/m` iff `m | N`),
`Tterm_eq_shift` (`T_m(-N) = N·1_{m|N} - m·Re(Σ_all major arcs ∫)`).
-/

set_option maxHeartbeats 800000 in
/-- The whole-circle integral of the geometric kernel: `∫_{[0,1]} e(-Nx)·G_J(e(mx)) = N/m` when
`m | N` and `0` otherwise. -/
lemma integral_Icc_geomWeight_eq (N m : ℕ) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (∫ x in Set.Icc (0 : ℝ) 1,
        e (-((N : ℝ) * x)) * geomWeight (2 * N / m) (e ((m : ℝ) * x)))
      = if m ∣ N then (((N / m : ℕ) : ℂ)) else 0 := by
  have hNposN : 0 < N := hN
  set J : ℕ := 2 * N / m with hJ
  set F : ℝ → ℂ := fun x => e (-((N : ℝ) * x)) * geomWeight J (e ((m : ℝ) * x)) with hF
  have hfun : ∀ x : ℝ, F x = ∑ j ∈ Finset.range J,
      (((j + 1 : ℕ) : ℂ)) * e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) * x) := by
    intro x
    exact cexp_mul_geomWeight_eq_sum N m J x
  have hIcc : (∫ x in Set.Icc (0 : ℝ) 1, F x) = ∫ x in (0:ℝ)..1, F x := by
    rw [← interval_integral_eq_setIntegral_Icc' 0 1 (by norm_num) F]
  rw [hIcc]
  simp_rw [hfun]
  rw [intervalIntegral.integral_finsetSum]
  · -- each single-exponential integral
    have hstep : ∀ j ∈ Finset.range J,
        (∫ x in (0:ℝ)..1, (((j + 1 : ℕ) : ℂ)) *
          e (((((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) : ℤ) : ℝ) * x))
          = (((j + 1 : ℕ) : ℂ)) * (if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then 1 else 0) := by
      intro j hj
      rw [intervalIntegral.integral_const_mul, intervalIntegral_cexp_int]
    rw [Finset.sum_congr rfl hstep]
    have hstep2 : (∑ j ∈ Finset.range J, (((j + 1 : ℕ) : ℂ)) *
        (if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 then (1 : ℂ) else 0))
        = ∑ j ∈ Finset.range J, (if ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0
            then (((j + 1 : ℕ) : ℂ)) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0
      · rw [if_pos h, if_pos h, mul_one]
      · rw [if_neg h, if_neg h, mul_zero]
    rw [hstep2, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    by_cases hdvd : m ∣ N
    · have hge1 : 1 ≤ N / m := by
        rw [Nat.one_le_div_iff (by omega : 0 < m)]
        exact Nat.le_of_dvd hNposN hdvd
      rw [if_pos hdvd]
      have hset : (Finset.range J).filter
          (fun j => ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0)
          = {N / m - 1} := by
        ext j
        rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hjJ, hj0⟩
          have h1 : m * (j + 1) = N := by
            have hc : ((m : ℤ) * ((j + 1 : ℕ) : ℤ) = (N : ℤ)) := by linarith
            exact_mod_cast hc
          have h2 : (j + 1) = N / m := by
            rw [← h1, Nat.mul_comm m (j + 1), Nat.mul_div_left (j + 1) (by omega : 0 < m)]
          omega
        · rintro rfl
          have hval : (N / m - 1 + 1 : ℕ) = N / m := Nat.sub_add_cancel hge1
          constructor
          · have hNm : N / m ≤ J := by
              rw [hJ]
              exact Nat.div_le_div_right (by omega)
            omega
          · have h1 : m * (N / m) = N := Nat.mul_div_cancel' hdvd
            have h2 : m * (N / m - 1 + 1) = N := by rw [hval]; exact h1
            have hc : ((m : ℤ) * ((N / m - 1 + 1 : ℕ) : ℤ) = (N : ℤ)) := by
              exact_mod_cast h2
            linarith
      rw [hset, Finset.sum_singleton]
      have hval : (N / m - 1 + 1 : ℕ) = N / m := Nat.sub_add_cancel hge1
      have hk0 : ((m : ℤ) * ((N / m - 1 + 1 : ℕ) : ℤ) - (N : ℤ)) = 0 := by
        have h1 : m * (N / m) = N := Nat.mul_div_cancel' hdvd
        have h2 : m * (N / m - 1 + 1) = N := by rw [hval]; exact h1
        have hc : ((m : ℤ) * ((N / m - 1 + 1 : ℕ) : ℤ) = (N : ℤ)) := by
          exact_mod_cast h2
        linarith
      rw [hval]
    · rw [if_neg hdvd]
      have hempty : (Finset.range J).filter
          (fun j => ((m : ℤ) * ((j + 1 : ℕ) : ℤ) - (N : ℤ)) = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj hcon
        have h1 : m * (j + 1) = N := by
          have hc : ((m : ℤ) * ((j + 1 : ℕ) : ℤ) = (N : ℤ)) := by linarith
          exact_mod_cast hc
        exact hdvd ⟨j + 1, h1.symm⟩
      rw [hempty, Finset.sum_empty]
  · -- interval integrability
    intro j hj
    exact ((continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _


set_option maxHeartbeats 800000 in
/-- `T_m(-N) = N·1_{m|N} - m·Re(Σ_{all major arcs} ∫ ...)`. -/
lemma Tterm_eq_shift (N m : ℕ) (hm : 1 ≤ m) (hNle : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hN1 : 1 ≤ N) :
    Tterm N m (-(N : ℤ))
      = (if m ∣ N then (N : ℝ) else 0)
        - (m : ℝ) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ∫ α in majorArc N q a,
                e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α))).re := by
  rw [Tterm_eq_geom_Icc_sub_arcs N m hm hNle]
  rw [integral_Icc_geomWeight_eq N m hm hN1]
  by_cases hdvd : m ∣ N
  · rw [if_pos hdvd, if_pos hdvd]
    have hval : (m : ℝ) * (((N / m : ℕ) : ℂ)).re = (N : ℝ) := by
      have h1 : m * (N / m) = N := Nat.mul_div_cancel' hdvd
      have h2 : ((N / m : ℕ) : ℂ).re = ((N / m : ℕ) : ℝ) := Complex.ofReal_re _
      rw [h2, ← Nat.cast_mul, h1]
    linarith
  · rw [if_neg hdvd, if_neg hdvd]
    simp


/-! ## L4 (second half): the sharp `T_m` bound (`COMPLETE`)

`Tterm_sharp_le`: `|T_m(-N)| <= N·1_{m|N} + 8P^3 + 64·(N(log N+4)/m)·Σ_{q|m,q<=P}gcd(q,N)`.
-/

set_option maxHeartbeats 1200000 in
/-- **L4 (sharp `T_m` bound)**. -/
lemma Tterm_sharp_le (N m : ℕ) (hm : 2 ≤ m) (hN : 2 ≤ N)
    (hstrict : 2 * paramP N * paramP N < (N : ℝ))
    (hPm1 : (paramP N) * (m : ℝ) ≤ (N : ℝ) * (Real.log (N : ℝ) + 1))
    (hmN : (m : ℝ) ≤ (N : ℝ))
    (hmN2 : (m : ℝ) * (Real.log (N : ℝ) + 1) ≤ (N : ℝ) * (Real.log (N : ℝ) + 4))
    (hL1 : 1 ≤ Real.log (N : ℝ))
    (hmP : (m : ℝ) * paramP N * 2 * Real.pi ≤ (N : ℝ)) :
    |Tterm N m (-(N : ℤ))|
      ≤ (if m ∣ N then (N : ℝ) else 0) + 8 * (paramP N) ^ 3
        + 64 * ((N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ))
            * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
                (fun q => 0 < q ∧ q ∣ m), (Nat.gcd q N : ℝ)) := by
  have hNle : 2 * paramP N * paramP N ≤ (N : ℝ) := le_of_lt hstrict
  have hNposR : (0 : ℝ) < (N : ℝ) := by
    have hP1 : (1 : ℝ) ≤ paramP N := by exact_mod_cast paramP_ge_one N
    have hP0 : (0 : ℝ) ≤ paramP N := by linarith
    have hPP : (1 : ℝ) ≤ paramP N * paramP N := by
      calc (1:ℝ) = 1 * 1 := by norm_num
        _ ≤ paramP N * paramP N := mul_le_mul hP1 hP1 (by norm_num) hP0
    nlinarith [hPP, hstrict]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set f : ℝ → ℂ := fun α => e (-((N : ℝ) * α)) * geomWeight (2 * N / m) (e ((m : ℝ) * α)) with hf
  set S : Finset ℕ := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q) with hS
  set Bal : ℂ := ∑ q ∈ S.filter (fun q => q ∣ m),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ α in majorArc N q a, f α with hBal
  set Bnon : ℂ := ∑ q ∈ S.filter (fun q => ¬ q ∣ m),
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∫ α in majorArc N q a, f α with hBnon
  have hshift := Tterm_eq_shift N m (by omega) hNle (by omega)
  have hsplit : (∑ q ∈ S, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ∫ α in majorArc N q a, f α) = Bal + Bnon := by
    rw [hBal, hBnon]
    rw [Finset.sum_filter_add_sum_filter_not S (fun q => q ∣ m)]
  -- aligned part
  have hBal_pair : Bal = ∑ p ∈ (majorArcIndex N).filter (fun p => p.1 ∣ m),
      ∫ α in majorArc N p.1 p.2, f α := by
    have hA : Bal = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        (if q ∣ m then (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ α in majorArc N q a, f α) else 0) := by
      rw [hBal, hS, ← Finset.sum_filter]
    have hB : (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (if q ∣ m then (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ α in majorArc N q a, f α) else 0))
        = ∑ p ∈ majorArcIndex N, (if p.1 ∣ m then (∫ α in majorArc N p.1 p.2, f α) else 0) := by
      rw [show (∑ p ∈ majorArcIndex N, (if p.1 ∣ m then (∫ α in majorArc N p.1 p.2, f α) else 0))
          = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
              ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                (if q ∣ m then (∫ α in majorArc N q a, f α) else 0) from
        sum_majorArcIndex_eq N (fun q a => if q ∣ m then (∫ α in majorArc N q a, f α) else 0)]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases hqm : q ∣ m
      · rw [if_pos hqm]
        apply Finset.sum_congr rfl
        intro a ha
        rw [if_pos hqm]
      · rw [if_neg hqm]
        rw [Finset.sum_eq_zero]
        intro a ha
        rw [if_neg hqm]
    have hC : (∑ p ∈ majorArcIndex N, (if p.1 ∣ m then (∫ α in majorArc N p.1 p.2, f α) else 0))
        = ∑ p ∈ (majorArcIndex N).filter (fun p => p.1 ∣ m),
            ∫ α in majorArc N p.1 p.2, f α := by
      rw [← Finset.sum_filter]
    rw [hA, hB, hC]
  have hBal_bound : ‖Bal‖
      ≤ 64 * ((N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2)
          * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
              (fun q => 0 < q ∧ q ∣ m), (Nat.gcd q N : ℝ)) := by
    rw [hBal_pair]
    exact aligned_arcs_sum_le N m hm hN hstrict hPm1 hmN hmN2 hL1
  -- non-aligned part
  have hBnon_bound : ‖Bnon‖ ≤ 4 * ((2 * N / m : ℕ) : ℝ) * (paramP N) ^ 3 / (N : ℝ) := by
    have h := nonaligned_arc_sum_le N m (2 * N / m) (by omega) hNle hmP
    have hshape : ‖Bnon‖ ≤ ∑ q ∈ S.filter (fun q => ¬ q ∣ m),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ‖∫ α in majorArc N q a, f α‖ := by
      rw [hBnon]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro q hq
      exact norm_sum_le _ _
    refine hshape.trans ?_
    have hfil : S.filter (fun q => ¬ q ∣ m)
        = (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q ∧ ¬ q ∣ m) := by
      rw [hS, Finset.filter_filter]
    rw [hfil]
    simpa [hf] using h
  -- `m·(4JP³/N) ≤ 8P³`
  have hJle : ((2 * N / m : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (m : ℝ) := by
    have h := (Nat.cast_div_le (m := 2 * N) (n := m) :
      ((2 * N / m : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) / (m : ℝ))
    have h2 : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rwa [h2] at h
  have hmJ : (m : ℝ) * ((2 * N / m : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have h1 : (m : ℝ) * ((2 * N / m : ℕ) : ℝ) ≤ (m : ℝ) * (2 * (N : ℝ) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hJle (le_of_lt hmR)
    have h2 : (m : ℝ) * (2 * (N : ℝ) / (m : ℝ)) = 2 * (N : ℝ) := by field_simp
    linarith
  have hmnon : (m : ℝ) * (4 * ((2 * N / m : ℕ) : ℝ) * (paramP N) ^ 3 / (N : ℝ))
      ≤ 8 * (paramP N) ^ 3 := by
    have h1 : (m : ℝ) * (4 * ((2 * N / m : ℕ) : ℝ) * (paramP N) ^ 3 / (N : ℝ))
        = 4 * ((m : ℝ) * ((2 * N / m : ℕ) : ℝ)) * (paramP N) ^ 3 / (N : ℝ) := by ring
    rw [h1]
    have h2 : 4 * ((m : ℝ) * ((2 * N / m : ℕ) : ℝ)) * (paramP N) ^ 3 / (N : ℝ)
        ≤ 4 * (2 * (N : ℝ)) * (paramP N) ^ 3 / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hNposR)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (le_of_lt (paramP_pos N)) 3)
      linarith
    have h3 : 4 * (2 * (N : ℝ)) * (paramP N) ^ 3 / (N : ℝ) = 8 * (paramP N) ^ 3 := by
      field_simp
      ring
    linarith
  -- Re-bounds
  have hre : |((∑ q ∈ S, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ∫ α in majorArc N q a, f α)).re|
      ≤ ‖Bal‖ + ‖Bnon‖ := by
    rw [hsplit]
    calc |(Bal + Bnon).re| ≤ |Bal.re| + |Bnon.re| := by
          rw [Complex.add_re]
          exact abs_add_le _ _
      _ ≤ ‖Bal‖ + ‖Bnon‖ := by
          have h1 := Complex.abs_re_le_norm Bal
          have h2 := Complex.abs_re_le_norm Bnon
          linarith
  -- final
  have hEq : Tterm N m (-(N : ℤ))
      = (if m ∣ N then (N : ℝ) else 0)
          - (m : ℝ) * ((∑ q ∈ S, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ∫ α in majorArc N q a, f α)).re := by
    rw [hshift, hS]
  rw [hEq]
  have hchain : |(if m ∣ N then (N : ℝ) else 0)
        - (m : ℝ) * ((∑ q ∈ S, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∫ α in majorArc N q a, f α)).re|
      ≤ (if m ∣ N then (N : ℝ) else 0) + (m : ℝ) * (‖Bal‖ + ‖Bnon‖) := by
    calc |(if m ∣ N then (N : ℝ) else 0)
          - (m : ℝ) * ((∑ q ∈ S, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              ∫ α in majorArc N q a, f α)).re|
        ≤ |(if m ∣ N then (N : ℝ) else 0)|
            + |(m : ℝ) * ((∑ q ∈ S, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                ∫ α in majorArc N q a, f α)).re| := abs_sub _ _
      _ = (if m ∣ N then (N : ℝ) else 0)
            + (m : ℝ) * |((∑ q ∈ S, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                ∫ α in majorArc N q a, f α)).re| := by
          rw [abs_mul, abs_of_nonneg (le_of_lt hmR)]
          congr 1
          by_cases hd : m ∣ N
          · rw [if_pos hd, abs_of_nonneg (le_of_lt hNposR)]
          · rw [if_neg hd, abs_zero]
      _ ≤ (if m ∣ N then (N : ℝ) else 0) + (m : ℝ) * (‖Bal‖ + ‖Bnon‖) := by
          have h := mul_le_mul_of_nonneg_left hre (le_of_lt hmR)
          linarith
  refine hchain.trans ?_
  -- expand `m·(‖Bal‖+‖Bnon‖)` and rewrite the constant
  have hsum : (m : ℝ) * (‖Bal‖ + ‖Bnon‖)
      ≤ (m : ℝ) * (64 * ((N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2)
            * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
                (fun q => 0 < q ∧ q ∣ m), (Nat.gcd q N : ℝ)))
        + 8 * (paramP N) ^ 3 := by
    have h3 : (m : ℝ) * ‖Bal‖
        ≤ (m : ℝ) * (64 * ((N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2)
            * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
                (fun q => 0 < q ∧ q ∣ m), (Nat.gcd q N : ℝ))) :=
      mul_le_mul_of_nonneg_left hBal_bound (le_of_lt hmR)
    have h4 : (m : ℝ) * ‖Bnon‖ ≤ 8 * (paramP N) ^ 3 :=
      (mul_le_mul_of_nonneg_left hBnon_bound (le_of_lt hmR)).trans hmnon
    nlinarith [h3, h4]
  have hstep : (if m ∣ N then (N : ℝ) else 0) + (m : ℝ) * (‖Bal‖ + ‖Bnon‖)
      ≤ (if m ∣ N then (N : ℝ) else 0)
          + (m : ℝ) * (64 * ((N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2)
              * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
                  (fun q => 0 < q ∧ q ∣ m), (Nat.gcd q N : ℝ)))
          + 8 * (paramP N) ^ 3 := by linarith [hsum]
  refine hstep.trans ?_
  have hrewrite : (m : ℝ) * (64 * ((N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ) ^ 2)
        * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
            (fun q => 0 < q ∧ q ∣ m), (Nat.gcd q N : ℝ)))
      = 64 * ((N : ℝ) * (Real.log (N : ℝ) + 4) / (m : ℝ))
          * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
              (fun q => 0 < q ∧ q ∣ m), (Nat.gcd q N : ℝ)) := by
    field_simp
  linarith [hrewrite]



open Filter
open scoped Topology

/-! ## Round 97, L6-a: split `Sw` into the main part (`2d ≤ 2P`) and the tail (`tailIdx`) -/

theorem sw_eq_mainPart_add_tailPart (N : ℕ) :
    symPartialSum N (fun k => SwTerm N k) =
      (2 * twinPrimeConst / (logN N) ^ 2) *
        ((∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)).filter
              (fun d => ((2 * d : ℕ) : ℝ) ≤ 2 * paramP N),
            (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ)))
          + (∑ d ∈ tailIdx N, (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ)))) := by
  rw [Sw_eq_double_sum]
  have hinner : ∀ d : ℕ,
      (∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => (2 * d) ∣ m),
          kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ)) = Tterm N (2 * d) (-(N : ℤ)) := by
    intro d
    rw [Tterm_two_mul_eq_nat_form]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  have hcongr : (∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)),
        (1 / (phi2 d : ℝ)) *
          (∑ m ∈ (Finset.range (2 * N + 1)).filter (fun m => (2 * d) ∣ m),
            kappa N ((m : ℤ) - (N : ℤ)) * (m : ℝ)))
      = ∑ d ∈ ((Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d)),
          (1 / (phi2 d : ℝ)) * Tterm N (2 * d) (-(N : ℤ)) :=
    Finset.sum_congr rfl (fun d _ => by rw [hinner d])
  rw [hcongr, tailIdx]
  congr 1
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-! ## Round 97, L5-large: preparation -/

/-- `(log N)^6 / sqrt N → 0`. -/
lemma tendsto_log_pow_six_div_sqrt :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 6 / Real.sqrt (N : ℝ)) atTop (nhds 0) := by
  have hF : Tendsto (fun x : ℝ => (Real.log x) ^ ((6 : ℕ) : ℝ) / x ^ ((1 : ℝ) / 2))
      atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hcomp := hF.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr' ?_
  filter_upwards with N
  simp only [Function.comp_def, Real.sqrt_eq_rpow, Real.rpow_natCast]

/-- `D = ceil (P^2 (log N + 2)^6) ≤ N` eventually. -/
lemma eventually_tailLargeIdx_D_le : ∀ᶠ N : ℕ in atTop,
    Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) ≤ N := by
  have hsix := tendsto_log_pow_six_div_sqrt
  have hsixev : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ 6 ≤ Real.sqrt (N : ℝ) / 4096 := by
    have h1 : ∀ᶠ N : ℕ in atTop,
        (Real.log (N : ℝ)) ^ 6 / Real.sqrt (N : ℝ) ≤ 1 / 4096 :=
      hsix.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4096))
    filter_upwards [h1, Filter.eventually_ge_atTop 1] with N h1 hN
    have hs : (0 : ℝ) < Real.sqrt (N : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
    have hmul := mul_le_mul_of_nonneg_right h1 hs.le
    rw [div_mul_cancel₀ _ hs.ne'] at hmul
    calc (Real.log (N : ℝ)) ^ 6 ≤ (1 / 4096) * Real.sqrt (N : ℝ) := hmul
      _ = Real.sqrt (N : ℝ) / 4096 := by ring
  have hsqev : ∀ᶠ N : ℕ in atTop, (8192 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hs : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact hs.eventually (Filter.eventually_ge_atTop 8192)
  have hP4ev : ∀ᶠ N : ℕ in atTop, (paramP N) ^ 4 ≤ (N : ℝ) :=
    Goldbach.EvenMoment.eventually_paramP_pow4_le'
  filter_upwards [hsixev, hsqev, hP4ev, Filter.eventually_ge_atTop 2] with N hsixN hsqN hP4 hN2
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- `log (N+2) ≤ log N + 1`
  have hL2le : Real.log ((N : ℝ) + 2) ≤ Real.log (N : ℝ) + 1 := by
    have h2N : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hpos : (0 : ℝ) < (N : ℝ) + 2 := by linarith
    calc Real.log ((N : ℝ) + 2) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hpos h2N
      _ = Real.log (N : ℝ) + Real.log 2 := by
          rw [mul_comm, Real.log_mul hNposR.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ Real.log (N : ℝ) + 1 := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
  have hL2pos : (0 : ℝ) < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
  -- `(log (N+2))^6 ≤ sqrt N / 2`
  have hpow : (Real.log ((N : ℝ) + 2)) ^ 6 ≤ Real.sqrt (N : ℝ) / 2 := by
    have h1 : (Real.log ((N : ℝ) + 2)) ^ 6 ≤ (Real.log (N : ℝ) + 1) ^ 6 :=
      pow_le_pow_left₀ (le_of_lt hL2pos) hL2le 6
    have h2 : (Real.log (N : ℝ) + 1) ^ 6 ≤ 64 * ((Real.log (N : ℝ)) ^ 6 + 1) := by
      have hb : (Real.log (N : ℝ) + 1) ≤ 2 * max (Real.log (N : ℝ)) 1 := by
        have h1' := le_max_left (Real.log (N : ℝ)) (1 : ℝ)
        have h2' := le_max_right (Real.log (N : ℝ)) (1 : ℝ)
        linarith
      have hp : (Real.log (N : ℝ) + 1) ^ 6 ≤ (2 * max (Real.log (N : ℝ)) 1) ^ 6 :=
        pow_le_pow_left₀ (by linarith) hb 6
      have hm : (max (Real.log (N : ℝ)) 1) ^ 6 ≤ (Real.log (N : ℝ)) ^ 6 + 1 := by
        rcases le_total (Real.log (N : ℝ)) 1 with h | h
        · have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
          rw [max_eq_right h]
          nlinarith [pow_nonneg hlog0 6]
        · have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
          rw [max_eq_left h]
          nlinarith [pow_nonneg hlog0 6]
      calc (Real.log (N : ℝ) + 1) ^ 6 ≤ (2 * max (Real.log (N : ℝ)) 1) ^ 6 := hp
        _ = 64 * (max (Real.log (N : ℝ)) 1) ^ 6 := by ring
        _ ≤ 64 * ((Real.log (N : ℝ)) ^ 6 + 1) :=
            mul_le_mul_of_nonneg_left hm (by norm_num)
    calc (Real.log ((N : ℝ) + 2)) ^ 6 ≤ (Real.log (N : ℝ) + 1) ^ 6 := h1
      _ ≤ 64 * ((Real.log (N : ℝ)) ^ 6 + 1) := h2
      _ ≤ 64 * (Real.sqrt (N : ℝ) / 4096 + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          linarith
      _ = Real.sqrt (N : ℝ) / 64 + 64 := by ring
      _ ≤ Real.sqrt (N : ℝ) / 2 := by linarith
  -- `P^2 ≤ sqrt N`
  have hP2le : (paramP N) ^ 2 ≤ Real.sqrt (N : ℝ) := by
    have hP2nn : (0 : ℝ) ≤ (paramP N) ^ 2 := sq_nonneg _
    have h : Real.sqrt ((paramP N) ^ 2 * (paramP N) ^ 2) ≤ Real.sqrt (N : ℝ) :=
      Real.sqrt_le_sqrt (by nlinarith [hP4])
    rwa [show (paramP N) ^ 2 * (paramP N) ^ 2 = ((paramP N) ^ 2) ^ 2 by ring,
      Real.sqrt_sq hP2nn] at h
  have hle : (paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6 ≤ (N : ℝ) := by
    have h1 : (paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6
        ≤ Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) / 2) :=
      mul_le_mul hP2le hpow (by positivity) (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) / 2) = (N : ℝ) / 2 := by
      rw [← mul_div_assoc, Real.mul_self_sqrt (le_of_lt hNposR)]
    rw [h2] at h1
    linarith
  exact Nat.ceil_le.mpr (le_trans hle (by linarith))

/-- Pointwise sharp bound for the `d ∈ tailLargeIdx` region: the class sum has at most
one small nonzero term, so the crude `T_m` bound is already `O(N P^2 / d)`. -/
lemma tailLargeIdx_pointwise_le (N : ℕ) (hP2 : 2 ≤ paramP N)
    (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    ∀ d ∈ tailLargeIdx N,
      |Tterm N (2 * d) (-(N : ℤ))|
        ≤ (N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)
          + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1) := by
  intro d hd
  rw [tailLargeIdx, Finset.mem_filter] at hd
  obtain ⟨hdtail, -⟩ := hd
  rw [mem_tailIdx_iff] at hdtail
  obtain ⟨hdN, hodd, hsq, hbig⟩ := hdtail
  have hd1 : 1 ≤ d := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hb := Tterm_two_mul_nonzero_le N d hd1 hP2 hstrict
  have hkappa0 : |kappa N 0| ≤ 1 := kappa_zero_le_one N
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h2 : (0 : ℝ) < 2 * paramP N * paramP N := by
      have h3 : (0 : ℝ) < paramP N := paramP_pos N
      positivity
    linarith
  have hb2 : |(if (2 * d) ∣ N then (N : ℝ) * kappa N 0 else 0)|
      ≤ (N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0) := by
    by_cases hc : (2 * d) ∣ N
    · have hc' : ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) := by exact_mod_cast hc
      rw [if_pos hc, if_pos hc']
      rw [abs_mul, abs_of_nonneg hNpos.le]
      nlinarith [abs_nonneg (kappa N 0), hkappa0, hNpos]
    · have hc' : ¬ ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) := by
        intro hh
        exact hc (by exact_mod_cast hh)
      rw [if_neg hc, if_neg hc', abs_zero, mul_zero]
  have htri : |Tterm N (2 * d) (-(N : ℤ))|
      ≤ |Tterm N (2 * d) (-(N : ℤ)) - (if (2 * d) ∣ N then (N : ℝ) * kappa N 0 else 0)|
        + |(if (2 * d) ∣ N then (N : ℝ) * kappa N 0 else 0)| := by
    calc |Tterm N (2 * d) (-(N : ℤ))|
        = |(Tterm N (2 * d) (-(N : ℤ)) - (if (2 * d) ∣ N then (N : ℝ) * kappa N 0 else 0))
            + (if (2 * d) ∣ N then (N : ℝ) * kappa N 0 else 0)| := by
          congr 1
          ring
      _ ≤ |Tterm N (2 * d) (-(N : ℤ)) - (if (2 * d) ∣ N then (N : ℝ) * kappa N 0 else 0)|
            + |(if (2 * d) ∣ N then (N : ℝ) * kappa N 0 else 0)| :=
          abs_add_le _ _
  linarith [htri, hb, hb2]




open Filter
open scoped Topology

-- L5-large: the d ∈ tailLargeIdx part of the weighted d-sum is bounded by
-- C (N (log log N + 2)^K + P^2 (log N)^7 + N).
set_option maxHeartbeats 1000000 in
lemma sw_tailLarge_le : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
    (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
      ≤ C * ((N : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ K
          + (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7 + (N : ℝ)) := by
  obtain ⟨Cd, hCdpos, Kd, Nd, hCd⟩ := sum_inv_phi2_dvd_le
  obtain ⟨Ck, hCkpos, hCk⟩ := phi2_inv_pointwise_le_uniform
  refine ⟨Cd + 8 * (729 * Ck) + 1024 * Ck + 1, by linarith [hCdpos, hCkpos], Kd, ?_⟩
  have hP2ev : ∀ᶠ N : ℕ in atTop, 2 ≤ paramP N :=
    arcCutoff_tendsto_atTop.eventually (Filter.eventually_ge_atTop 2)
  have hP4ev : ∀ᶠ N : ℕ in atTop, (paramP N) ^ 4 ≤ (N : ℝ) :=
    Goldbach.EvenMoment.eventually_paramP_pow4_le'
  filter_upwards [hP2ev, hP4ev, eventually_tailLargeIdx_D_le,
      Filter.eventually_ge_atTop (max Nd 3)] with N hP2 hP4 hDleN hN
  have hNd : Nd ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : (0 : ℝ) < paramP N := paramP_pos N
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hstrict : 2 * paramP N * paramP N < (N : ℝ) := by
    have hP2sq : (2 : ℝ) < paramP N * paramP N := by nlinarith [hP2, hPpos]
    have hsq : 2 * paramP N * paramP N < (paramP N) ^ 4 := by
      have h1 : 2 * paramP N * paramP N = 2 * (paramP N * paramP N) := by ring
      have h2 : (paramP N) ^ 4 = (paramP N * paramP N) * (paramP N * paramP N) := by ring
      have h3 : 2 * (paramP N * paramP N) < (paramP N * paramP N) * (paramP N * paramP N) := by
        have hpos : (0 : ℝ) < paramP N * paramP N := by positivity
        nlinarith [hP2sq, hpos]
      rw [h1, h2]
      exact h3
    exact lt_of_lt_of_le hsq hP4
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
      rwa [Real.log_exp] at h
    exact le_trans (le_of_lt hlog3) (Real.log_le_log (by norm_num) h3)
  have hL2pos : (0 : ℝ) < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
  have hphi_nonneg : ∀ d : ℕ, 0 ≤ phi2 d := by
    intro d
    unfold phi2
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨hprime, -, -⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : 2 ≤ p := hprime.two_le
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hDpos : (0 : ℝ) < (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ) := by
    have h1 : (0 : ℝ) < (paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6 := by exact mul_pos (pow_pos hPpos 2) (pow_pos hL2pos 6)
    exact_mod_cast Nat.ceil_pos.mpr h1
  have hD1 : 1 ≤ Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) := by
    have h1 : (0 : ℝ) < (paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6 := by exact mul_pos (pow_pos hPpos 2) (pow_pos hL2pos 6)
    exact Nat.ceil_pos.mpr h1
  have hceil : (paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6
      ≤ (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ) := Nat.le_ceil _
  have hratio : (Real.log ((N : ℝ) + 2)) ^ 6
        / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ)
      ≤ 1 / (paramP N) ^ 2 := by
    rw [div_le_div_iff₀ hDpos (pow_pos hPpos 2)]
    calc (Real.log ((N : ℝ) + 2)) ^ 6 * (paramP N) ^ 2
        = (paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6 := by ring
      _ ≤ (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ) := hceil
      _ = 1 * (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ) := by ring
  -- (A) the `1_{2d|N}` part
  have hA : (∑ d ∈ tailLargeIdx N,
        (1 / (phi2 d : ℝ)) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
      ≤ Cd * (Real.log (Real.log (N : ℝ)) + 2) ^ Kd := by
    have hfilter : (∑ d ∈ tailLargeIdx N,
          (1 / (phi2 d : ℝ)) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
        = ∑ d ∈ (tailLargeIdx N).filter (fun d => ((2 * d : ℕ) : ℤ) ∣ (N : ℤ)),
            (1 / (phi2 d : ℝ)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hc : ((2 * d : ℕ) : ℤ) ∣ (N : ℤ)
      · rw [if_pos hc, if_pos hc, mul_one]
      · rw [if_neg hc, if_neg hc, mul_zero]
    rw [hfilter]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => by rw [one_div]; exact inv_nonneg.mpr (hphi_nonneg d)))
      (hCd N hNd)
    intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨hdL, hdiv⟩ := hd
    rw [tailLargeIdx, Finset.mem_filter] at hdL
    obtain ⟨hdtail, -⟩ := hdL
    rw [mem_tailIdx_iff] at hdtail
    obtain ⟨hdN, hodd, hsq, -⟩ := hdtail
    have h2dvd : (2 * d) ∣ N := by exact_mod_cast hdiv
    have hdvd : d ∣ N := dvd_trans (dvd_mul_left d 2) h2dvd
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hodd, hsq, hdvd⟩
  -- (B) the analytic part
  have hB1 : (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * (1 / (d : ℝ)))
      ≤ Ck * ((Real.log (N : ℝ) + 2) ^ 6
          * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))) := by
    have hEq : ∀ d ∈ tailLargeIdx N,
        (1 / (phi2 d : ℝ)) * (1 / (d : ℝ)) = 1 / ((d : ℝ) * phi2 d) := by
      intro d hd
      have hdmem := hd
      rw [tailLargeIdx, Finset.mem_filter] at hdmem
      obtain ⟨hdtail, -⟩ := hdmem
      rw [mem_tailIdx_iff] at hdtail
      obtain ⟨-, hodd, -, -⟩ := hdtail
      have hd1 : 1 ≤ d := by
        rcases hodd with ⟨k, hk⟩
        omega
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hφ : (0 : ℝ) < phi2 d := phi2_pos hodd
      field_simp
    calc (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * (1 / (d : ℝ)))
        = ∑ d ∈ tailLargeIdx N, 1 / ((d : ℝ) * phi2 d) := Finset.sum_congr rfl hEq
      _ ≤ Ck * ((Real.log (N : ℝ) + 2) ^ 6
            * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))) :=
          sum_inv_mul_phi2_tailLarge_le Ck hCkpos hCk N (by omega) hDleN
  have hB1' : (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * (1 / (d : ℝ)))
      ≤ (729 * Ck) * ((Real.log ((N : ℝ) + 2)) ^ 6
          * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))) := by
    have hconv : (Real.log (N : ℝ) + 2) ^ 6 ≤ 729 * (Real.log ((N : ℝ) + 2)) ^ 6 := by
      have h1 : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : (2 : ℝ) ≤ 2 * Real.log ((N : ℝ) + 2) := by
        have h3 : (1 : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
          le_trans hL1 (by
            apply Real.log_le_log (by positivity)
            linarith)
        linarith
      have h3 : Real.log (N : ℝ) + 2 ≤ 3 * Real.log ((N : ℝ) + 2) := by linarith
      have h4 : (Real.log (N : ℝ) + 2) ^ 6 ≤ (3 * Real.log ((N : ℝ) + 2)) ^ 6 :=
        pow_le_pow_left₀ (by linarith) h3 6
      calc (Real.log (N : ℝ) + 2) ^ 6 ≤ (3 * Real.log ((N : ℝ) + 2)) ^ 6 := h4
        _ = 729 * (Real.log ((N : ℝ) + 2)) ^ 6 := by ring
    calc (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * (1 / (d : ℝ)))
        ≤ Ck * ((Real.log (N : ℝ) + 2) ^ 6
            * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))) := hB1
      _ ≤ Ck * ((729 * (Real.log ((N : ℝ) + 2)) ^ 6)
            * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hCkpos.le
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hconv
      _ = (729 * Ck) * ((Real.log ((N : ℝ) + 2)) ^ 6
            * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))) := by ring
  have hB2 : (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)))
      ≤ Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 + Real.log (N : ℝ)) := by
    have hterm : ∀ d ∈ tailLargeIdx N,
        1 / (phi2 d : ℝ) ≤ Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 / (d : ℝ)) := by
      intro d hd
      have hdmem := hd
      rw [tailLargeIdx, Finset.mem_filter] at hdmem
      obtain ⟨hdtail, -⟩ := hdmem
      rw [mem_tailIdx_iff] at hdtail
      obtain ⟨hdNle, hodd, hsq, -⟩ := hdtail
      have hstep := hCk d hodd hsq
      have hd1 : 1 ≤ d := by
        rcases hodd with ⟨k, hk⟩
        omega
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hφ : (0 : ℝ) < phi2 d := phi2_pos hodd
      have h1 : (1 : ℝ) / (phi2 d : ℝ) = (d : ℝ) * (1 / ((d : ℝ) * phi2 d)) := by field_simp
      have hdNleR : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdNle
      have hlog : Real.log ((d : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) := by
        apply Real.log_le_log (by positivity)
        linarith
      have hlog0 : (0 : ℝ) ≤ Real.log ((d : ℝ) + 2) := by
        apply Real.log_nonneg
        linarith
      have hpow : (Real.log ((d : ℝ) + 2)) ^ 6 ≤ (Real.log ((N : ℝ) + 2)) ^ 6 :=
        pow_le_pow_left₀ hlog0 hlog 6
      calc 1 / (phi2 d : ℝ) = (d : ℝ) * (1 / ((d : ℝ) * phi2 d)) := h1
        _ ≤ (d : ℝ) * (Ck * (Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hstep (le_of_lt hdpos)
        _ = Ck * (Real.log ((d : ℝ) + 2)) ^ 6 / (d : ℝ) := by field_simp
        _ ≤ Ck * (Real.log ((N : ℝ) + 2)) ^ 6 / (d : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCkpos.le) (le_of_lt hdpos)
        _ = Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 / (d : ℝ)) := by ring
    calc (∑ d ∈ tailLargeIdx N, 1 / (phi2 d : ℝ))
        ≤ ∑ d ∈ tailLargeIdx N, Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 / (d : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (∑ d ∈ tailLargeIdx N, 1 / (d : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 + Real.log (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsub : tailLargeIdx N
              ⊆ (Finset.range (N + 1)).filter
                (fun d => Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) < d) := by
            intro d hd
            rw [tailLargeIdx, Finset.mem_filter] at hd
            obtain ⟨hd1, hd2⟩ := hd
            rw [mem_tailIdx_iff] at hd1
            obtain ⟨hdN, -, -, -⟩ := hd1
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hd2⟩
          have hfilter : (Finset.range (N + 1)).filter
                (fun d => Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) < d)
              = Finset.Ico (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) + 1)
                  (N + 1) := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
            omega
          have hsub2 : Finset.Ico (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) + 1)
                (N + 1) ⊆ Finset.Icc 1 N := by
            intro d hd
            simp only [Finset.mem_Ico, Finset.mem_Icc] at hd ⊢
            omega
          calc (∑ d ∈ tailLargeIdx N, 1 / (d : ℝ))
              ≤ ∑ d ∈ (Finset.range (N + 1)).filter
                  (fun d => Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) < d),
                  1 / (d : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by rw [one_div]; exact inv_nonneg.mpr (Nat.cast_nonneg d))
            _ = ∑ d ∈ Finset.Ico (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) + 1)
                  (N + 1), 1 / (d : ℝ) := by rw [hfilter]
            _ ≤ ∑ d ∈ Finset.Icc 1 N, 1 / (d : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun d _ _ => by rw [one_div]; exact inv_nonneg.mpr (Nat.cast_nonneg d))
            _ ≤ 1 + Real.log (N : ℝ) := sum_Icc_inv_le_log N
  -- combine
  have hpt := tailLargeIdx_pointwise_le N hP2 hstrict
  have hstep : ∀ d ∈ tailLargeIdx N,
      (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|
        ≤ (1 / (phi2 d : ℝ)) * ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
          + (1 / (phi2 d : ℝ)) * (4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1)) := by
    intro d hd
    have hdmem := hd
    rw [tailLargeIdx, Finset.mem_filter] at hdmem
    obtain ⟨hdtail, -⟩ := hdmem
    rw [mem_tailIdx_iff] at hdtail
    obtain ⟨-, hodd, -, -⟩ := hdtail
    have hφ : (0 : ℝ) < phi2 d := phi2_pos hodd
    have h1 := mul_le_mul_of_nonneg_left (hpt d hd) (le_of_lt (div_pos one_pos hφ))
    calc (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|
        ≤ (1 / (phi2 d : ℝ)) * ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)
            + 4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1)) := h1
      _ = (1 / (phi2 d : ℝ)) * ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
            + (1 / (phi2 d : ℝ)) * (4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1)) := by
          ring
  have hEqFirst : (∑ d ∈ tailLargeIdx N,
        (1 / (phi2 d : ℝ)) * ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)))
      = (N : ℝ) * (∑ d ∈ tailLargeIdx N,
          (1 / (phi2 d : ℝ)) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hEqSecond : (∑ d ∈ tailLargeIdx N,
        (1 / (phi2 d : ℝ)) * (4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1)))
      = 4 * (paramP N + 1) * paramP N *
          ((N : ℝ) * (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * (1 / (d : ℝ)))
            + (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)))) := by
    rw [Finset.mul_sum]
    rw [show (∑ x ∈ tailLargeIdx N, (1 / (phi2 x : ℝ))
          * (4 * (paramP N + 1) * paramP N * ((N : ℝ) / (x : ℝ) + 1)))
        = ∑ x ∈ tailLargeIdx N, 4 * (paramP N + 1) * paramP N *
            ((1 / (phi2 x : ℝ)) * ((N : ℝ) / (x : ℝ) + 1)) from
      Finset.sum_congr rfl (fun x _ => by ring)]
    rw [← Finset.mul_sum]
    congr 1
    rw [show (∑ x ∈ tailLargeIdx N, (1 / (phi2 x : ℝ)) * ((N : ℝ) / (x : ℝ) + 1))
        = ∑ x ∈ tailLargeIdx N, ((1 / (phi2 x : ℝ)) * ((N : ℝ) * (1 / (x : ℝ)))
            + (1 / (phi2 x : ℝ)) * 1) from
      Finset.sum_congr rfl (fun x _ => by ring)]
    rw [Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro x _
      ring
    · apply Finset.sum_congr rfl
      intro x _
      ring
  have hmain : (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
      ≤ (N : ℝ) * (Cd * (Real.log (Real.log (N : ℝ)) + 2) ^ Kd)
        + 4 * (paramP N + 1) * paramP N *
            ((N : ℝ) * ((729 * Ck) * ((Real.log ((N : ℝ) + 2)) ^ 6
                * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))))
              + Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 + Real.log (N : ℝ))) := by
    calc (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
        ≤ ∑ d ∈ tailLargeIdx N,
            ((1 / (phi2 d : ℝ)) * ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
              + (1 / (phi2 d : ℝ)) * (4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1))) :=
          Finset.sum_le_sum hstep
      _ = (∑ d ∈ tailLargeIdx N,
            (1 / (phi2 d : ℝ)) * ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)))
          + (∑ d ∈ tailLargeIdx N,
            (1 / (phi2 d : ℝ)) * (4 * (paramP N + 1) * paramP N * ((N : ℝ) / (d : ℝ) + 1))) :=
          Finset.sum_add_distrib
      _ = (N : ℝ) * (∑ d ∈ tailLargeIdx N,
            (1 / (phi2 d : ℝ)) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
          + 4 * (paramP N + 1) * paramP N *
            ((N : ℝ) * (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * (1 / (d : ℝ)))
              + (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)))) := by rw [hEqFirst, hEqSecond]
      _ ≤ (N : ℝ) * (Cd * (Real.log (Real.log (N : ℝ)) + 2) ^ Kd)
          + 4 * (paramP N + 1) * paramP N *
            ((N : ℝ) * ((729 * Ck) * ((Real.log ((N : ℝ) + 2)) ^ 6
                * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))))
              + Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 + Real.log (N : ℝ))) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hA (le_of_lt hNpos)
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact add_le_add (mul_le_mul_of_nonneg_left hB1' (le_of_lt hNpos)) hB2
  -- numeric packaging
  set dlog : ℝ := Real.log (Real.log (N : ℝ)) + 2 with hdlog
  have hdlogpos : 0 < dlog := by
    rw [hdlog]
    have h := Real.log_nonneg hL1
    linarith
  have hdlognn : (0 : ℝ) ≤ dlog ^ Kd := pow_nonneg hdlogpos.le Kd
  have hCpos : 0 < Cd + 8 * (729 * Ck) + 1024 * Ck + 1 := by linarith [hCdpos, hCkpos]
  have hratio'' : (Real.log ((N : ℝ) + 2)) ^ 6
        * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))
      ≤ 1 / (paramP N) ^ 2 := by
    rw [mul_one_div]
    exact hratio
  have hpiece1 : (N : ℝ) * (Cd * dlog ^ Kd)
      ≤ (Cd + 8 * (729 * Ck) + 1024 * Ck + 1) * ((N : ℝ) * dlog ^ Kd) := by
    have hc : Cd ≤ Cd + 8 * (729 * Ck) + 1024 * Ck + 1 := by nlinarith [hCkpos]
    calc (N : ℝ) * (Cd * dlog ^ Kd) = Cd * ((N : ℝ) * dlog ^ Kd) := by ring
      _ ≤ (Cd + 8 * (729 * Ck) + 1024 * Ck + 1) * ((N : ℝ) * dlog ^ Kd) :=
          mul_le_mul_of_nonneg_right hc (mul_nonneg hNpos.le hdlognn)
  have hpiece2 : 4 * (paramP N + 1) * paramP N
        * ((N : ℝ) * ((729 * Ck) * ((Real.log ((N : ℝ) + 2)) ^ 6
            * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ)))))
      ≤ 8 * (729 * Ck) * (N : ℝ) := by
    have hstep1 : (N : ℝ) * ((729 * Ck) * ((Real.log ((N : ℝ) + 2)) ^ 6
          * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))))
        ≤ (N : ℝ) * ((729 * Ck) * (1 / (paramP N) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hNpos)
      exact mul_le_mul_of_nonneg_left hratio'' (by linarith [hCkpos])
    have hstep2 : (paramP N + 1) / paramP N ≤ 2 := by
      rw [div_le_iff₀ hPpos]
      linarith
    have hstep3 : 4 * (paramP N + 1) * paramP N
          * ((N : ℝ) * ((729 * Ck) * (1 / (paramP N) ^ 2)))
        = 4 * (729 * Ck) * ((paramP N + 1) / paramP N) * (N : ℝ) := by
      field_simp
      try ring
    have hstep4 : 4 * (729 * Ck) * ((paramP N + 1) / paramP N) * (N : ℝ)
        ≤ 4 * (729 * Ck) * 2 * (N : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hNpos)
      exact mul_le_mul_of_nonneg_left hstep2 (by linarith [hCkpos])
    calc 4 * (paramP N + 1) * paramP N
          * ((N : ℝ) * ((729 * Ck) * ((Real.log ((N : ℝ) + 2)) ^ 6
              * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ)))))
        ≤ 4 * (paramP N + 1) * paramP N * ((N : ℝ) * ((729 * Ck) * (1 / (paramP N) ^ 2))) :=
          mul_le_mul_of_nonneg_left hstep1 (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (le_of_lt hPpos))
      _ = 4 * (729 * Ck) * ((paramP N + 1) / paramP N) * (N : ℝ) := hstep3
      _ ≤ 4 * (729 * Ck) * 2 * (N : ℝ) := hstep4
      _ = 8 * (729 * Ck) * (N : ℝ) := by ring
  have hpiece3 : 4 * (paramP N + 1) * paramP N
        * (Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 + Real.log (N : ℝ)))
      ≤ 1024 * Ck * ((paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7) := by
    have h1 : (paramP N + 1) ≤ 2 * paramP N := by linarith
    have h2 : Real.log ((N : ℝ) + 2) ≤ 2 * Real.log (N : ℝ) := by
      have h3 : Real.log ((N : ℝ) + 2) ≤ Real.log (N : ℝ) + 1 := by
        have h4 : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by
          have h5 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
          linarith
        calc Real.log ((N : ℝ) + 2) ≤ Real.log (2 * (N : ℝ)) :=
              Real.log_le_log (by linarith) h4
          _ = Real.log (N : ℝ) + Real.log 2 := by
              rw [mul_comm, Real.log_mul hNpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
          _ ≤ Real.log (N : ℝ) + 1 := by
              have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith
      linarith
    have h3 : (Real.log ((N : ℝ) + 2)) ^ 6 ≤ 64 * (Real.log (N : ℝ)) ^ 6 := by
      have h5 : (Real.log ((N : ℝ) + 2)) ^ 6 ≤ (2 * Real.log (N : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (by linarith) h2 6
      calc (Real.log ((N : ℝ) + 2)) ^ 6 ≤ (2 * Real.log (N : ℝ)) ^ 6 := h5
        _ = 64 * (Real.log (N : ℝ)) ^ 6 := by ring
    have h4 : (1 + Real.log (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by linarith
    have hPnn : (0 : ℝ) ≤ paramP N := le_of_lt hPpos
    calc 4 * (paramP N + 1) * paramP N
          * (Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 + Real.log (N : ℝ)))
        ≤ 4 * (2 * paramP N) * paramP N
            * (Ck * (64 * (Real.log (N : ℝ)) ^ 6) * (2 * Real.log (N : ℝ))) := by
          apply mul_le_mul
          · nlinarith [hPnn]
          · apply mul_le_mul _ _ _ (by positivity)
            · exact mul_le_mul_of_nonneg_left h3 hCkpos.le
            · exact h4
            · positivity
          · positivity
          · positivity
      _ = 1024 * Ck * ((paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7) := by ring
  have hfinal : (N : ℝ) * (Cd * dlog ^ Kd)
        + 4 * (paramP N + 1) * paramP N
            * ((N : ℝ) * ((729 * Ck) * ((Real.log ((N : ℝ) + 2)) ^ 6
                * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))))
              + Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 + Real.log (N : ℝ)))
      ≤ (Cd + 8 * (729 * Ck) + 1024 * Ck + 1) *
          ((N : ℝ) * dlog ^ Kd + (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7 + (N : ℝ)) := by
    have hsplit : 4 * (paramP N + 1) * paramP N
          * ((N : ℝ) * ((729 * Ck) * ((Real.log ((N : ℝ) + 2)) ^ 6
              * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ))))
            + Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 + Real.log (N : ℝ)))
        = 4 * (paramP N + 1) * paramP N
            * ((N : ℝ) * ((729 * Ck) * ((Real.log ((N : ℝ) + 2)) ^ 6
                * (1 / (Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) : ℝ)))))
          + 4 * (paramP N + 1) * paramP N
            * (Ck * (Real.log ((N : ℝ) + 2)) ^ 6 * (1 + Real.log (N : ℝ))) := by ring
    rw [hsplit]
    have hP2nn : (0 : ℝ) ≤ (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7 :=
      mul_nonneg (sq_nonneg _) (pow_nonneg (le_trans zero_le_one hL1) 7)
    have hAnn : (0 : ℝ) ≤ (N : ℝ) * dlog ^ Kd := mul_nonneg hNpos.le hdlognn
    have hNterm : 8 * (729 * Ck) * (N : ℝ)
        ≤ (Cd + 8 * (729 * Ck) + 1024 * Ck + 1) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [hCdpos, hCkpos]) hNpos.le
    have hBterm : 1024 * Ck * ((paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7)
        ≤ (Cd + 8 * (729 * Ck) + 1024 * Ck + 1) * ((paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7) :=
      mul_le_mul_of_nonneg_right (by linarith [hCdpos, hCkpos]) hP2nn
    nlinarith [hpiece1, hpiece2, hpiece3, hNterm, hBterm, hAnn, hdlognn, hNpos.le, hP2nn, hCpos]
  exact le_trans hmain hfinal




open Filter
open scoped Topology

/-- `(log (log N) + 2)^K / log N -> 0`. -/
lemma tendsto_loglog_pow_div_log (K : ℕ) :
    Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ)) + 2) ^ K / logN N) atTop (nhds 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun x : ℝ => (Real.log x) ^ K / x) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ ((K : ℕ) : ℝ) / x ^ ((1 : ℝ) / 2))
        atTop (nhds 0) :=
      (isLittleO_log_rpow_rpow_atTop (K : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h1' : Tendsto (fun x : ℝ => (Real.log x) ^ K / x ^ ((1 : ℝ) / 2)) atTop (nhds 0) := by
      simpa [Real.rpow_natCast] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1' ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
      exact div_nonneg (pow_nonneg hlog0 K) (by linarith : (0 : ℝ) ≤ x)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
      have hpos : (0 : ℝ) < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
      have hxpos : (0 : ℝ) < x := by linarith
      have hle : (1 : ℝ) / x ≤ 1 / x ^ ((1 : ℝ) / 2) := by
        rw [div_le_div_iff₀ hxpos hpos]
        have h1' : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := Real.one_le_rpow hx (by norm_num)
        have hsq : x ^ ((1 : ℝ) / 2) ≤ x := by
          have h := Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1 : ℝ) / 2 ≤ 1)
          simpa using h
        nlinarith
      calc (Real.log x) ^ K / x = (Real.log x) ^ K * (1 / x) := by ring
        _ ≤ (Real.log x) ^ K * (1 / x ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg hlog0 K)
        _ = (Real.log x) ^ K / x ^ ((1 : ℝ) / 2) := by ring
  have hcomp : Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ K / logN N) atTop (nhds 0) := by
    have := hbase.comp hlog
    simpa [logN, Function.comp_def] using this
  have hinv : Tendsto (fun N : ℕ => (logN N)⁻¹) atTop (nhds 0) := by
    have hL : Tendsto (fun N : ℕ => logN N) atTop atTop := by
      have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      simpa [logN, Function.comp_def] using h
    exact tendsto_inv_atTop_zero.comp hL
  have hmaj : Tendsto (fun N : ℕ => (2 : ℝ) ^ K *
      ((Real.log (Real.log (N : ℝ))) ^ K / logN N + 2 ^ K * (logN N)⁻¹)) atTop (nhds 0) := by
    have h2 : Tendsto (fun N : ℕ => 2 ^ K * (logN N)⁻¹) atTop (nhds 0) :=
      by
        simpa using hinv.const_mul ((2 : ℝ) ^ K)
    have hsum := hcomp.add h2
    simpa using hsum.const_mul ((2 : ℝ) ^ K)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hL1 : (1 : ℝ) ≤ logN N := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlog3 : (1 : ℝ) < Real.log 3 := by
        have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
        rwa [Real.log_exp] at h
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3
      have h4 : (3 : ℝ) ≤ (N : ℝ) := h3
      have h5 : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h4
      simpa [logN] using (lt_of_lt_of_le hlog3 h5).le
    have hlog0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by simpa [logN] using hL1)
    have hden : 0 < logN N := by linarith
    exact div_nonneg (by positivity) (le_of_lt hden)
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hL1 : (1 : ℝ) ≤ logN N := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hlog3 : (1 : ℝ) < Real.log 3 := by
        have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
        rwa [Real.log_exp] at h
      have h5 : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h3
      simpa [logN] using (lt_of_lt_of_le hlog3 h5).le
    have hLpos : (0 : ℝ) < logN N := by linarith
    have hlog0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by simpa [logN] using hL1)
    have hpow : (Real.log (Real.log (N : ℝ)) + 2) ^ K
        ≤ (2 : ℝ) ^ K * ((Real.log (Real.log (N : ℝ))) ^ K + 2 ^ K) := by
      have hb : Real.log (Real.log (N : ℝ)) + 2
          ≤ 2 * max (Real.log (Real.log (N : ℝ))) 2 := by
        have h1' := le_max_left (Real.log (Real.log (N : ℝ))) (2 : ℝ)
        have h2' := le_max_right (Real.log (Real.log (N : ℝ))) (2 : ℝ)
        linarith
      have hp : (Real.log (Real.log (N : ℝ)) + 2) ^ K
          ≤ (2 * max (Real.log (Real.log (N : ℝ))) 2) ^ K :=
        pow_le_pow_left₀ (by linarith) hb K
      have hm : (max (Real.log (Real.log (N : ℝ))) 2) ^ K
          ≤ (Real.log (Real.log (N : ℝ))) ^ K + 2 ^ K := by
        rcases le_total (Real.log (Real.log (N : ℝ))) 2 with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (by positivity)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (by positivity)
      calc (Real.log (Real.log (N : ℝ)) + 2) ^ K
          ≤ (2 * max (Real.log (Real.log (N : ℝ))) 2) ^ K := hp
        _ = (2 : ℝ) ^ K * (max (Real.log (Real.log (N : ℝ))) 2) ^ K := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ K * ((Real.log (Real.log (N : ℝ))) ^ K + 2 ^ K) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
    calc (Real.log (Real.log (N : ℝ)) + 2) ^ K / logN N
        ≤ (2 : ℝ) ^ K * ((Real.log (Real.log (N : ℝ))) ^ K + 2 ^ K) / logN N :=
          div_le_div_of_nonneg_right hpow (le_of_lt hLpos)
      _ = (2 : ℝ) ^ K *
            ((Real.log (Real.log (N : ℝ))) ^ K / logN N + 2 ^ K * (logN N)⁻¹) := by
          field_simp
          try ring

/-- `(log N)^7 / sqrt N -> 0`. -/
lemma tendsto_log_pow_seven_div_sqrt :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 7 / Real.sqrt (N : ℝ)) atTop (nhds 0) := by
  have hF : Tendsto (fun x : ℝ => (Real.log x) ^ ((7 : ℕ) : ℝ) / x ^ ((1 : ℝ) / 2))
      atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (7 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hF' : Tendsto (fun x : ℝ => (Real.log x) ^ 7 / x ^ ((1 : ℝ) / 2)) atTop (nhds 0) := by
    simpa [Real.rpow_natCast] using hF
  have hcomp := hF'.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, Real.sqrt_eq_rpow] using hcomp

/-- `1/log N -> 0`. -/
lemma tendsto_inv_logN : Tendsto (fun N : ℕ => (logN N)⁻¹) atTop (nhds 0) := by
  have hL : Tendsto (fun N : ℕ => logN N) atTop atTop := by
    have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    simpa [logN, Function.comp_def] using h
  exact tendsto_inv_atTop_zero.comp hL




/-- `phi2 d` is always nonnegative: it is the product of the nonnegative factors `p - 2`. -/
lemma phi2_nonneg (d : ℕ) : 0 ≤ phi2 d := by
  unfold phi2
  apply Finset.prod_nonneg
  intro p hp
  obtain ⟨hprime, -, -⟩ := Nat.mem_primeFactors.mp hp
  have hp2 : 2 ≤ p := hprime.two_le
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  linarith



open Filter
open scoped Topology

set_option maxHeartbeats 1000000 in
lemma sw_tailLarge_tendsto_zero :
    Tendsto (fun N : ℕ =>
      (2 * twinPrimeConst / (logN N) ^ 2) *
        (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
        / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  obtain ⟨C, hCpos, K, hle⟩ := sw_tailLarge_le
  have htwin : 0 < twinPrimeConst := twin_prime_constant_pos
  have hdlog := tendsto_loglog_pow_div_log K
  have hsix := tendsto_log_pow_six_div_sqrt
  have hinv := tendsto_inv_logN
  have hG : Tendsto (fun N : ℕ => 2 * C * twinPrimeConst *
      ((Real.log (Real.log (N : ℝ)) + 2) ^ K / logN N
        + (Real.log (N : ℝ)) ^ 6 / Real.sqrt (N : ℝ)
        + 1 / logN N)) atTop (nhds 0) := by
    have hsum : Tendsto (fun N : ℕ =>
        (Real.log (Real.log (N : ℝ)) + 2) ^ K / logN N
          + (Real.log (N : ℝ)) ^ 6 / Real.sqrt (N : ℝ)
          + 1 / logN N) atTop (nhds 0) := by
      have h1 := (hdlog.add hsix).add hinv
      simpa only [Pi.add_apply, add_zero, one_div] using h1
    have h2 := hsum.const_mul (2 * C * twinPrimeConst)
    simpa only [Pi.mul_apply, mul_assoc, mul_zero] using h2
  have hP4ev : ∀ᶠ N : ℕ in atTop, (paramP N) ^ 4 ≤ (N : ℝ) :=
    Goldbach.EvenMoment.eventually_paramP_pow4_le'
  have hnn : ∀ᶠ N : ℕ in atTop, 0 ≤
      (2 * twinPrimeConst / (logN N) ^ 2) *
        (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
        / ((N : ℝ) / logN N) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hcoef : 0 < 2 * twinPrimeConst / (logN N) ^ 2 :=
      div_pos (by linarith) (pow_pos hLpos 2)
    have hsum : 0 ≤ ∑ d ∈ tailLargeIdx N,
        (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))| :=
      Finset.sum_nonneg (fun d _ =>
        mul_nonneg (by rw [one_div]; exact inv_nonneg.mpr (phi2_nonneg d)) (abs_nonneg _))
    have hden : 0 < (N : ℝ) / logN N := by positivity
    exact div_nonneg (mul_nonneg hcoef.le hsum) hden.le
  have hbound : ∀ᶠ N : ℕ in atTop,
      (2 * twinPrimeConst / (logN N) ^ 2) *
        (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
        / ((N : ℝ) / logN N)
      ≤ 2 * C * twinPrimeConst *
          ((Real.log (Real.log (N : ℝ)) + 2) ^ K / logN N
            + (Real.log (N : ℝ)) ^ 6 / Real.sqrt (N : ℝ)
            + 1 / logN N) := by
    filter_upwards [Filter.eventually_ge_atTop 3, hle, hP4ev] with N hN hb hP4
    have hLpos : 0 < logN N := logN_pos N (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hPpos : (0 : ℝ) < paramP N := paramP_pos N
    have hP2le : (paramP N) ^ 2 ≤ Real.sqrt (N : ℝ) := by
      have hP2nn : (0 : ℝ) ≤ (paramP N) ^ 2 := sq_nonneg _
      have h : Real.sqrt ((paramP N) ^ 2 * (paramP N) ^ 2) ≤ Real.sqrt (N : ℝ) :=
        Real.sqrt_le_sqrt (by nlinarith [hP4])
      rwa [show (paramP N) ^ 2 * (paramP N) ^ 2 = ((paramP N) ^ 2) ^ 2 by ring,
        Real.sqrt_sq hP2nn] at h
    have hSle : (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
        ≤ C * ((N : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ K
            + (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7 + (N : ℝ)) := hb
    have hratio : (2 * twinPrimeConst / (logN N) ^ 2) *
          (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
          / ((N : ℝ) / logN N)
        = 2 * twinPrimeConst *
            ((∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
              / (N : ℝ)) * (1 / logN N) := by
      field_simp
    have hSdiv : (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
          / (N : ℝ)
        ≤ C * ((Real.log (Real.log (N : ℝ)) + 2) ^ K
            + (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7 / (N : ℝ) + 1) := by
      have h1 : (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
            / (N : ℝ)
          ≤ (C * ((N : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ K
              + (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7 + (N : ℝ))) / (N : ℝ) :=
        div_le_div_of_nonneg_right hSle hNpos.le
      have h2 : (C * ((N : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ K
              + (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7 + (N : ℝ))) / (N : ℝ)
          = C * ((Real.log (Real.log (N : ℝ)) + 2) ^ K
              + (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7 / (N : ℝ) + 1) := by
        field_simp
        try ring
      rw [h2] at h1
      exact h1
    have hcoefnn : (0 : ℝ) ≤ 2 * twinPrimeConst := by linarith
    have h1 : 2 * twinPrimeConst *
          ((∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
            / (N : ℝ)) * (1 / logN N)
        ≤ 2 * twinPrimeConst * (C * ((Real.log (Real.log (N : ℝ)) + 2) ^ K
              + (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7 / (N : ℝ) + 1)) * (1 / logN N) := by
      have hstep : (0 : ℝ) ≤ 1 / logN N := by positivity
      refine mul_le_mul_of_nonneg_right ?_ hstep
      exact mul_le_mul_of_nonneg_left hSdiv hcoefnn
    have h2 : 2 * twinPrimeConst * (C * ((Real.log (Real.log (N : ℝ)) + 2) ^ K
              + (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7 / (N : ℝ) + 1)) * (1 / logN N)
        = 2 * C * twinPrimeConst * (((Real.log (Real.log (N : ℝ)) + 2) ^ K / logN N)
            + ((paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 6 * (1 / (N : ℝ)))
            + (1 / logN N)) := by
      field_simp
      simp only [logN]
      try ring
    have hP2L6 : (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 6 * (1 / (N : ℝ))
        ≤ (Real.log (N : ℝ)) ^ 6 / Real.sqrt (N : ℝ) := by
      have hs : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
      have h1 : (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 6
          ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 6 :=
        mul_le_mul_of_nonneg_right hP2le (by positivity)
      calc (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 6 * (1 / (N : ℝ))
          ≤ (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 6) * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (Real.log (N : ℝ)) ^ 6 / Real.sqrt (N : ℝ) := by
            field_simp
            rw [Real.sq_sqrt (le_of_lt hNpos)]
            ring
    have h3 : 2 * C * twinPrimeConst *
          (((Real.log (Real.log (N : ℝ)) + 2) ^ K / logN N)
            + ((paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 6 * (1 / (N : ℝ)))
            + (1 / logN N))
        ≤ 2 * C * twinPrimeConst *
          (((Real.log (Real.log (N : ℝ)) + 2) ^ K / logN N)
            + ((Real.log (N : ℝ)) ^ 6 / Real.sqrt (N : ℝ))
            + (1 / logN N)) := by
      apply mul_le_mul_of_nonneg_left _ (by exact le_of_lt (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hCpos) htwin))
      linarith [hP2L6]
    calc (2 * twinPrimeConst / (logN N) ^ 2) *
          (∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
          / ((N : ℝ) / logN N)
        = 2 * twinPrimeConst *
            ((∑ d ∈ tailLargeIdx N, (1 / (phi2 d : ℝ)) * |Tterm N (2 * d) (-(N : ℤ))|)
              / (N : ℝ)) * (1 / logN N) := hratio
      _ ≤ 2 * twinPrimeConst * (C * ((Real.log (Real.log (N : ℝ)) + 2) ^ K
              + (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 7 / (N : ℝ) + 1)) * (1 / logN N) := h1
      _ = 2 * C * twinPrimeConst * (((Real.log (Real.log (N : ℝ)) + 2) ^ K / logN N)
            + ((paramP N) ^ 2 * (Real.log (N : ℝ)) ^ 6 * (1 / (N : ℝ)))
            + (1 / logN N)) := h2
      _ ≤ 2 * C * twinPrimeConst * (((Real.log (Real.log (N : ℝ)) + 2) ^ K / logN N)
            + ((Real.log (N : ℝ)) ^ 6 / Real.sqrt (N : ℝ))
            + (1 / logN N)) := h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG ?_ ?_
  · exact hnn
  · exact hbound




open Filter
open scoped Topology

/-- Any finite set of integers `≥ 2` has product at least `(card + 1)!`. -/
lemma prod_ge_factorial : ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n →
    (∀ x ∈ S, 2 ≤ x) → (S.card + 1).factorial ≤ ∏ x ∈ S, x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard h2
    classical
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have hn0 : n = 0 := by simpa using hcard.symm
      subst hn0
      simp
    · set m := S.max' hne with hm
      have hmmem : m ∈ S := Finset.max'_mem S hne
      have hle : ∀ x ∈ S, x ≤ m := fun x hx => Finset.le_max' S x hx
      have hm2 : 2 ≤ m := h2 m hmmem
      have hpos : 0 < S.card := Finset.card_pos.mpr hne
      have hcard_erase : (S.erase m).card = n - 1 := by
        rw [Finset.card_erase_of_mem hmmem]
        omega
      have hlt : (S.erase m).card < n := by
        rw [hcard_erase]
        omega
      have h2' : ∀ x ∈ S.erase m, 2 ≤ x := fun x hx => h2 x (Finset.mem_of_mem_erase hx)
      have ih' := ih (S.erase m).card hlt (S.erase m) rfl h2'
      have hsub : S ⊆ Finset.Icc 2 m := fun x hx => Finset.mem_Icc.mpr ⟨h2 x hx, hle x hx⟩
      have hcardle : n ≤ m - 1 := by
        have h1 : S.card ≤ (Finset.Icc 2 m).card := Finset.card_le_card hsub
        have h2c : (Finset.Icc 2 m).card = m - 1 := by
          rw [Nat.card_Icc]
          omega
        omega
      have hmge : S.card + 1 ≤ m := by omega
      have hfac : (S.card + 1).factorial = (S.card + 1) * S.card.factorial :=
        Nat.factorial_succ _
      have hn : (S.erase m).card + 1 = S.card := by
        rw [hcard_erase]; omega
      have hprod_eq : (∏ x ∈ S, x) = m * ∏ x ∈ S.erase m, x := by
        conv_lhs => rw [← Finset.insert_erase hmmem]
        rw [Finset.prod_insert (by simp)]
      calc (S.card + 1).factorial = (S.card + 1) * S.card.factorial := hfac
        _ ≤ m * S.card.factorial := by
            apply Nat.mul_le_mul_right
            exact hmge
        _ ≤ m * (∏ x ∈ S.erase m, x) := by
            apply Nat.mul_le_mul_left
            have := ih'
            rwa [hn] at this
        _ = ∏ x ∈ S, x := by
            rw [hprod_eq]
            try ring




open Filter
open scoped Topology

/-- Lower bound `(k/4)^(k+1-k/4) ≤ (k+1)!` from `n! * n^(m-n) ≤ m!`. -/
lemma factorial_lower_pow (k : ℕ) :
    ((k / 4 : ℕ) : ℝ) ^ (k + 1 - k / 4) ≤ ((Nat.factorial (k + 1) : ℕ) : ℝ) := by
  have h1 : (k / 4).factorial * (k / 4) ^ (k + 1 - k / 4) ≤ (k + 1).factorial :=
    Nat.factorial_mul_pow_sub_le_factorial (by omega : k / 4 ≤ k + 1)
  have h2 : (k / 4) ^ (k + 1 - k / 4) ≤ (k / 4).factorial * (k / 4) ^ (k + 1 - k / 4) :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  exact_mod_cast le_trans h2 h1




open Filter
open scoped Topology

/-- The "easy" part of the middle range `P < d <= D0 = ceil(P^2 (log N+2)^6)`:
the `N * 1_{2d | N}` and `8P^3` pieces of `Tterm_sharp_le` summed with weight `1/phi2 d`. -/
lemma sw_tailMiddle_easy_le : ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
    (∑ d ∈ (tailIdx N).filter
          (fun d => d ≤ Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6)),
        (1 / (phi2 d : ℝ)) * ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)
          + 8 * (paramP N) ^ 3))
      ≤ C * ((N : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ K
          + (paramP N) ^ 3 * (Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ))) := by
  obtain ⟨Cd, hCdpos, Kd, Nd, hCd⟩ := sum_inv_phi2_dvd_le
  obtain ⟨Ck, hCkpos, hCk⟩ := phi2_inv_pointwise_le_uniform
  refine ⟨Cd + 8 * Ck + 1, by positivity, Kd, ?_⟩
  have hP4ev : ∀ᶠ N : ℕ in atTop, (paramP N) ^ 4 ≤ (N : ℝ) :=
    Goldbach.EvenMoment.eventually_paramP_pow4_le'
  filter_upwards [hP4ev, Filter.eventually_ge_atTop (max Nd 3)] with N hP4 hN
  have hNd : Nd ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : (0 : ℝ) < paramP N := paramP_pos N
  set D : ℕ := Nat.ceil ((paramP N) ^ 2 * (Real.log ((N : ℝ) + 2)) ^ 6) with hDdef
  set M : Finset ℕ := (tailIdx N).filter (fun d => d ≤ D) with hM
  -- term (A): the `N * 1_{2d|N}` part
  have hA : (∑ d ∈ M, (1 / (phi2 d : ℝ)) *
        ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)))
      ≤ (N : ℝ) * (Cd * (Real.log (Real.log (N : ℝ)) + 2) ^ Kd) := by
    have h1 : (∑ d ∈ M, (1 / (phi2 d : ℝ)) *
          ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)))
        = (N : ℝ) * (∑ d ∈ M, (1 / (phi2 d : ℝ)) *
            (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [h1]
    have hfilter : (∑ d ∈ M, (1 / (phi2 d : ℝ)) *
          (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
        = ∑ d ∈ M.filter (fun d => ((2 * d : ℕ) : ℤ) ∣ (N : ℤ)), (1 / (phi2 d : ℝ)) := by
      calc (∑ d ∈ M, (1 / (phi2 d : ℝ)) *
            (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0))
          = ∑ d ∈ M, (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 / (phi2 d : ℝ)) else 0) := by
              apply Finset.sum_congr rfl
              intro d _
              by_cases hc : ((2 * d : ℕ) : ℤ) ∣ (N : ℤ)
              · simp [if_pos hc]
              · simp [if_neg hc]
        _ = ∑ d ∈ M.filter (fun d => ((2 * d : ℕ) : ℤ) ∣ (N : ℤ)), (1 / (phi2 d : ℝ)) := by
              exact (Finset.sum_filter (s := M) (p := fun d => ((2 * d : ℕ) : ℤ) ∣ (N : ℤ))
                (f := fun d => (1 / (phi2 d : ℝ)))).symm
    rw [hfilter]
    have hsub : M.filter (fun d => ((2 * d : ℕ) : ℤ) ∣ (N : ℤ))
        ⊆ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d ∧ d ∣ N) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hdM, hdiv⟩ := hd
      rw [hM, Finset.mem_filter] at hdM
      obtain ⟨hdtail, -⟩ := hdM
      rw [mem_tailIdx_iff] at hdtail
      obtain ⟨hdN, hodd, hsq, -⟩ := hdtail
      have h2dvd : (2 * d) ∣ N := by exact_mod_cast hdiv
      have hdvd : d ∣ N := dvd_trans (dvd_mul_left d 2) h2dvd
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hodd, hsq, hdvd⟩
    have hsuble : (∑ d ∈ M.filter (fun d => ((2 * d : ℕ) : ℤ) ∣ (N : ℤ)),
          (1 / (phi2 d : ℝ)))
        ≤ ∑ d ∈ (Finset.range (N + 1)).filter (fun d => Odd d ∧ Squarefree d ∧ d ∣ N),
            (1 / (phi2 d : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun d _ _ => by rw [one_div]; exact inv_nonneg.mpr (phi2_nonneg d))
    exact mul_le_mul_of_nonneg_left (le_trans hsuble (hCd N hNd)) hNpos.le
  -- term (B): the `8 P^3` part
  have hB : (∑ d ∈ M, (1 / (phi2 d : ℝ)) * (8 * (paramP N) ^ 3))
      ≤ (8 * Ck * (paramP N) ^ 3) * ((Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ))) := by
    have h1 : (∑ d ∈ M, (1 / (phi2 d : ℝ)) * (8 * (paramP N) ^ 3))
        = (8 * (paramP N) ^ 3) * (∑ d ∈ M, (1 / (phi2 d : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    rw [h1]
    have hsub : M ⊆ tailIdx N := by
      rw [hM]; exact Finset.filter_subset _ _
    have hle : (∑ d ∈ M, (1 / (phi2 d : ℝ))) ≤ ∑ d ∈ tailIdx N, (1 / (phi2 d : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun d _ _ => by rw [one_div]; exact inv_nonneg.mpr (phi2_nonneg d))
    have hB2 := sum_inv_phi2_tailIdx_le Ck hCkpos hCk N (by omega)
    have h8nn : (0 : ℝ) ≤ 8 * (paramP N) ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hPpos.le 3)
    calc (8 * (paramP N) ^ 3) * (∑ d ∈ M, (1 / (phi2 d : ℝ)))
        ≤ (8 * (paramP N) ^ 3) * (Ck * ((Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (le_trans hle hB2) h8nn
      _ = (8 * Ck * (paramP N) ^ 3) *
            ((Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ))) := by ring
  -- combine
  have hsplit : (∑ d ∈ M,
        (1 / (phi2 d : ℝ)) * ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)
          + 8 * (paramP N) ^ 3))
      = (∑ d ∈ M, (1 / (phi2 d : ℝ)) *
            ((N : ℝ) * (if ((2 * d : ℕ) : ℤ) ∣ (N : ℤ) then (1 : ℝ) else 0)))
        + (∑ d ∈ M, (1 / (phi2 d : ℝ)) * (8 * (paramP N) ^ 3)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hsplit]
  have hloglog_nn : (0 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      have hlog3 : (1 : ℝ) < Real.log 3 := by
        have h := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
        rwa [Real.log_exp] at h
      exact le_trans (le_of_lt hlog3) (Real.log_le_log (by norm_num) h3)
    exact h1
  have hdlognn : (0 : ℝ) ≤ (Real.log (Real.log (N : ℝ)) + 2) ^ Kd :=
    pow_nonneg (by linarith) Kd
  have hP3nn : (0 : ℝ) ≤ (paramP N) ^ 3 * (Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ)) := by
    have h1 : (0 : ℝ) ≤ (paramP N) ^ 3 := pow_nonneg hPpos.le 3
    have h2 : (0 : ℝ) ≤ (Real.log (N : ℝ) + 2) ^ 6 :=
      pow_nonneg (by have hLnn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)); linarith) 6
    have hLnn : (0 : ℝ) ≤ Real.log (N : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast (by omega : 1 ≤ N)
    have h3 : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hcombine : (N : ℝ) * (Cd * (Real.log (Real.log (N : ℝ)) + 2) ^ Kd)
        + (8 * Ck * (paramP N) ^ 3) * ((Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ)))
      ≤ (Cd + 8 * Ck + 1) * ((N : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ Kd
          + (paramP N) ^ 3 * (Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ))) := by
    have hNn : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNpos
    have hscale : (N : ℝ) * (Cd * (Real.log (Real.log (N : ℝ)) + 2) ^ Kd)
        ≤ (Cd + 8 * Ck + 1) * ((N : ℝ) * (Real.log (Real.log (N : ℝ)) + 2) ^ Kd) := by
      have hNd : (0 : ℝ) ≤ (N : ℝ) * ((Real.log (Real.log (N : ℝ)) + 2) ^ Kd) :=
        mul_nonneg hNn hdlognn
      calc (N : ℝ) * (Cd * (Real.log (Real.log (N : ℝ)) + 2) ^ Kd)
          = Cd * ((N : ℝ) * ((Real.log (Real.log (N : ℝ)) + 2) ^ Kd)) := by ring
        _ ≤ (Cd + 8 * Ck + 1) *
              ((N : ℝ) * ((Real.log (Real.log (N : ℝ)) + 2) ^ Kd)) :=
            mul_le_mul_of_nonneg_right (by nlinarith [hCkpos]) hNd
    have hscale2 : (8 * Ck * (paramP N) ^ 3) *
          ((Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ)))
        ≤ (Cd + 8 * Ck + 1) *
            ((paramP N) ^ 3 * (Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ))) := by
      have hLpartnn : (0 : ℝ) ≤ (Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ)) := by
        have hLnn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        exact mul_nonneg (pow_nonneg (by linarith) 6) (by linarith)
      have hcoef : 8 * Ck * (paramP N) ^ 3 ≤ (Cd + 8 * Ck + 1) * (paramP N) ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hPpos.le 3)
        nlinarith
      calc (8 * Ck * (paramP N) ^ 3) *
            ((Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ)))
          ≤ ((Cd + 8 * Ck + 1) * (paramP N) ^ 3) *
              ((Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoef hLpartnn
        _ = (Cd + 8 * Ck + 1) *
              ((paramP N) ^ 3 * (Real.log (N : ℝ) + 2) ^ 6 * (1 + Real.log (N : ℝ))) := by ring
    nlinarith [hscale, hscale2, hdlognn, hP3nn, hNn]
  linarith [hA, hB, hcombine]


/-- **Variable-distance Dirichlet-kernel transient bound** (per-gap form of Lemma 18.7a):
if `[a,b]` stays at distance `≥ δ` from the integers (`0 < δ < 1/2`), then
`‖∫_a^b D_J‖ ≤ 2/(δ·(2J+1))`.

This is the fixed-`1/Q` engine `intervalIntegral_dirichletKernel_sin_dist_le` instantiated at
`Q = 1/δ`, i.e. made parametric in the *actual* distance of the interval from the integers.  It is
the per-component tool for the minor-arc transient `Σ_{|k|≤J}κ(k) = ∫_𝔪 D_J` (Lemma 18.7a):
a Farey gap at distance `≈1/q` contributes `≪ q/J`, so summing over the `≪P²` gaps gives
`≪ P³/J`, which at `J=N` is `P³/N = o(1)` — enough for the sharp `Φ(1) ≪ 1/P`.  The remaining
inputs for the full Lemma 18.7a are the finite-interval decomposition of `𝔪` and the Farey count
`Σ_{q≤P} q·φ(q) ≪ P³`, not yet formalized here.  (Perron/residue route; unrelated to the Sw axiom.) -/
lemma norm_intervalIntegral_dirichletKernel_dist_var_le (J : ℕ) {a b : ℝ} (δ : ℝ)
    (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hab : a ≤ b)
    (hdist : ∀ x ∈ Set.Icc a b, δ ≤ distToInteger x) :
    ‖∫ x in a..b, dirichletKernel J x‖ ≤ 2 / (δ * ((2 * J + 1 : ℕ) : ℝ)) := by
  have hQ2 : 2 < 1 / δ := by
    rw [lt_div_iff₀ hδ]; linarith
  have hsin_ne : ∀ x ∈ Set.Icc a b, Real.sin (Real.pi * x) ≠ 0 := by
    intro x hx
    have hpos : 0 < distToInteger x := lt_of_lt_of_le hδ (hdist x hx)
    have h2 := abs_sin_ge_two_mul_distToInteger x
    have habs : 0 < |Real.sin (Real.pi * x)| := by nlinarith
    exact (abs_pos.mp habs)
  have hpt : Set.EqOn (fun x : ℝ => dirichletKernel J x)
      (fun x : ℝ =>
        ((Real.sin (Real.pi * (((2 * J + 1 : ℕ) : ℝ) * x)) / Real.sin (Real.pi * x) : ℝ) : ℂ))
      (Set.uIcc a b) := by
    intro x hx
    have hxI : x ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hx
    exact dirichletKernel_eq_sin J x (hsin_ne x hxI)
  have hnormeq : ‖∫ x in a..b, dirichletKernel J x‖
      = |∫ x in a..b,
          Real.sin (Real.pi * (((2 * J + 1 : ℕ) : ℝ)) * x) / Real.sin (Real.pi * x)| := by
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal, Complex.norm_real]
    simpa only [mul_assoc, Real.norm_eq_abs]
  rw [hnormeq]
  have h := intervalIntegral_dirichletKernel_sin_dist_le J (1 / δ) hQ2 hab
    (fun x hx => by simpa only [one_div, inv_inv] using hdist x hx)
  have hR : 2 * (1 / δ) / ((2 * J + 1 : ℕ) : ℝ) = 2 / (δ * ((2 * J + 1 : ℕ) : ℝ)) := by
    field_simp
  rw [hR] at h
  exact h


end Goldbach
