import Goldbach.Definitions
import Goldbach.Literature
import Goldbach.SumLogSqPrimes
import Goldbach.PNTThirdOrder

/-!
# Chapter 5: The von Mangoldt Weighted Substitution and Cancellation of the First Two Orders

The weight-decomposition identity `S₀ = F/L + E_S` and the cancellation of
the first two orders `‖E_S‖₂² = 2N/L³ + O(N/L⁴)`.

Proof of Lemma 5.4 (paper §5.2): for a prime p, `1 = ρ_p + log p/L`, so
`S₀ = E₁ + (1/L)Σ_p log p·e`; and `F = Σ_p log p·e + L·E₂`. The three
splittings below combine to give `S₀ = F/L + E_S`.
-/

open scoped BigOperators
open Complex
open Classical

noncomputable section

/-- `logN ≠ 0` in ℂ for `1 < N`. -/
lemma logN_ne_zero (N : ℕ) (hN : 1 < N) : (logN N : ℂ) ≠ 0 := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hN)
  have h : Real.log (N : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hNpos (by exact_mod_cast (ne_of_gt hN))
  simpa [logN] using (Complex.ofReal_ne_zero.mpr h)

/-- `logN · weight N p = logN − log p` (real version; the algebra behind Lemma 5.4). -/
lemma logN_mul_weight_real (N : ℕ) (p : ℕ) (hN : 1 < N) (hp : 0 < p) :
    Real.log (N : ℝ) * weight N p = Real.log (N : ℝ) - Real.log (p : ℝ) := by
  unfold weight
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hN)
  have hppos : 0 < (p : ℝ) := by exact_mod_cast hp
  rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt hppos)]
  have hlogN : Real.log (N : ℝ) ≠ 0 := by
    exact Real.log_ne_zero_of_pos_of_ne_one hNpos (by exact_mod_cast (ne_of_gt hN))
  field_simp [hlogN]

/-- `logN · weight N p = logN − log p`, coerced to `ℂ`. -/
lemma logN_mul_weight (N : ℕ) (p : ℕ) (hN : 1 < N) (hp : 0 < p) :
    (logN N : ℂ) * (weight N p : ℂ) = (logN N : ℂ) - (Real.log (p : ℝ) : ℂ) := by
  simpa [logN] using (congrArg (fun x : ℝ => (x : ℂ)) (logN_mul_weight_real N p hN hp))

/-- Λ on primes: `vonMangoldt n = log n` for prime `n`. -/
lemma vonMangoldt_eq_prime (n : ℕ) (hn : n.Prime) : vonMangoldt n = Real.log (n : ℝ) := by
  unfold vonMangoldt
  have hmin : Nat.minFac n = n := hn.minFac_eq
  have hnle : ¬ n ≤ 1 := not_le.mpr hn.one_lt
  rw [if_neg hnle]
  dsimp
  rw [hmin]
  rw [if_pos ⟨1, by omega, by simp⟩]

/-- Λ on higher prime powers: `vonMangoldt n = log (minFac n)` for `isPrimePowerGE2 n`. -/
lemma vonMangoldt_eq_ge2 (n : ℕ) (hn : isPrimePowerGE2 n) :
    vonMangoldt n = Real.log (Nat.minFac n : ℝ) := by
  unfold vonMangoldt
  have hnle : ¬ n ≤ 1 := not_le.mpr hn.1
  rw [if_neg hnle]
  dsimp
  rw [if_pos hn.2.2]

/-- If `n` is a prime power (exponent ≥ 1) then `n` is prime or a higher prime power. -/
lemma prime_or_isPrimePowerGE2_of_power (n : ℕ) (hn : 1 < n)
    (hk : ∃ k : ℕ, 0 < k ∧ (Nat.minFac n) ^ k = n) :
    n.Prime ∨ isPrimePowerGE2 n := by
  rcases hk with ⟨k, hkpos, hkeq⟩
  by_cases hk1 : k = 1
  · left
    have hmin : Nat.minFac n = n := by
      have : (Nat.minFac n) ^ 1 = n := by simpa [hk1] using hkeq
      simpa using this
    rw [← hmin]
    exact Nat.minFac_prime (ne_of_gt hn)
  · right
    have hk_gt1 : 1 < k := by omega
    have hn_min : n ≠ Nat.minFac n := by
      intro h
      have hp : Nat.Prime (Nat.minFac n) := Nat.minFac_prime (ne_of_gt hn)
      have hdecomp : (Nat.minFac n)^k = (Nat.minFac n)^2 * (Nat.minFac n)^(k-2) := by
        nth_rewrite 1 [show k = 2 + (k - 2) by omega]
        rw [pow_add]
      have hge1 : 1 ≤ (Nat.minFac n)^(k-2) := by
        exact Nat.one_le_pow (k-2) (Nat.minFac n) (by omega : 0 < Nat.minFac n)
      have hle : (Nat.minFac n)^2 ≤ (Nat.minFac n)^k := by
        rw [hdecomp]
        have hle' : (Nat.minFac n)^2 * 1 ≤ (Nat.minFac n)^2 * (Nat.minFac n)^(k-2) :=
          Nat.mul_le_mul_left ((Nat.minFac n)^2) hge1
        simpa using hle'
      have hgt : Nat.minFac n < (Nat.minFac n)^2 := by
        rw [pow_two]
        nlinarith [hp.one_lt]
      have hcontra : Nat.minFac n < (Nat.minFac n)^k := by
        exact lt_of_lt_of_le hgt hle
      have heq' : (Nat.minFac n)^k = Nat.minFac n := hkeq.trans h
      rw [heq'] at hcontra
      exact (lt_irrefl (Nat.minFac n)) hcontra
    exact ⟨hn, hn_min, ⟨k, hkpos, hkeq⟩⟩

/-- Λ vanishes on `n ≥ 2` that is neither prime nor a higher prime power. -/
lemma vonMangoldt_eq_zero (n : ℕ) (hn : 1 < n) (h₁ : ¬ n.Prime) (h₂ : ¬ isPrimePowerGE2 n) :
    vonMangoldt n = 0 := by
  unfold vonMangoldt
  have hnle : ¬ n ≤ 1 := not_le.mpr hn
  rw [if_neg hnle]
  dsimp
  rw [if_neg]
  intro hk
  have h := prime_or_isPrimePowerGE2_of_power n hn hk
  rcases h with hp | hp2
  · exact h₁ hp
  · exact h₂ hp2

/-- Unified case analysis for Λ: prime / higher prime power / zero. -/
lemma vonMangoldt_eq (n : ℕ) :
    vonMangoldt n =
      if n.Prime then Real.log (n : ℝ)
      else if isPrimePowerGE2 n then Real.log (Nat.minFac n : ℝ)
      else 0 := by
  by_cases hnle : n ≤ 1
  · have hnpr : ¬ n.Prime := fun h => by
      have : 2 ≤ n := h.two_le
      omega
    have hnge2 : ¬ isPrimePowerGE2 n := fun h => by
      have : 1 < n := h.1
      omega
    unfold vonMangoldt
    rw [if_pos hnle]
    rw [if_neg hnpr, if_neg hnge2]
  · have hn_gt1 : 1 < n := by omega
    by_cases hpr : n.Prime
    · rw [vonMangoldt_eq_prime n hpr, if_pos hpr]
    · by_cases hge2 : isPrimePowerGE2 n
      · rw [vonMangoldt_eq_ge2 n hge2, if_neg hpr, if_pos hge2]
      · rw [vonMangoldt_eq_zero n hn_gt1 hpr hge2, if_neg hpr, if_neg hge2]

/-- A higher prime power (exponent ≥ 2) is not a prime. -/
lemma vonMangoldt_eq_coe (n : ℕ) :
    (vonMangoldt n : ℂ) =
      (if n.Prime then (Real.log (n : ℝ) : ℂ)
       else if isPrimePowerGE2 n then (Real.log (Nat.minFac n : ℝ) : ℂ)
       else 0) := by
  by_cases hpr : n.Prime
  · rw [if_pos hpr]
    have h : vonMangoldt n = Real.log (n : ℝ) := vonMangoldt_eq_prime n hpr
    exact congrArg (fun x : ℝ => (x : ℂ)) h
  · rw [if_neg hpr]
    by_cases hge2 : isPrimePowerGE2 n
    · rw [if_pos hge2]
      have h : vonMangoldt n = Real.log (Nat.minFac n : ℝ) := vonMangoldt_eq_ge2 n hge2
      exact congrArg (fun x : ℝ => (x : ℂ)) h
    · rw [if_neg hge2]
      by_cases hnle : n ≤ 1
      · have h : vonMangoldt n = 0 := by
          unfold vonMangoldt
          rw [if_pos hnle]
        exact congrArg (fun x : ℝ => (x : ℂ)) h
      · have h : vonMangoldt n = 0 := vonMangoldt_eq_zero n (by omega : 1 < n) hpr hge2
        exact congrArg (fun x : ℝ => (x : ℂ)) h

lemma not_prime_of_isPrimePowerGE2 (n : ℕ) (hn : isPrimePowerGE2 n) : ¬ n.Prime := by
  intro hpr
  exact hn.2.1 (hpr.minFac_eq.symm)

/-- Filtering by `¬Prime` before `isPrimePowerGE2` is redundant (a higher prime power is not prime). -/
lemma filter_not_prime_GE2 (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun n => ¬ n.Prime)).filter isPrimePowerGE2
    = (Finset.range (N + 1)).filter isPrimePowerGE2 := by
  ext n
  simp only [Finset.mem_filter]
  constructor
  · intro h
    exact ⟨h.1.1, h.2⟩
  · intro hge2
    exact ⟨⟨hge2.1, not_prime_of_isPrimePowerGE2 n hge2.2⟩, hge2.2⟩

lemma F_eq_split (N : ℕ) (α : ℝ) :
    F N α =
      (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
        (Real.log (p : ℝ) : ℂ) * e (α * (p : ℝ)))
      + (∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
        (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))) := by
  unfold F
  calc
    ∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (α * (n : ℝ))
    = ∑ n ∈ Finset.range (N + 1),
        (if n.Prime then (Real.log (n : ℝ) : ℂ)
         else if isPrimePowerGE2 n then (Real.log (Nat.minFac n : ℝ) : ℂ)
         else 0) * e (α * (n : ℝ)) := by
          refine Finset.sum_congr rfl (fun n _ => by rw [vonMangoldt_eq_coe n])
    _ = (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
          (Real.log (p : ℝ) : ℂ) * e (α * (p : ℝ)))
        + (∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
          (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))) := by
          -- disjoint-union partition of range(N+1) into {prime} ⊔ {isPrimePowerGE2} ⊔ {zero}
          let g : ℕ → ℂ := fun n =>
            (if n.Prime then (Real.log (n : ℝ) : ℂ)
             else if isPrimePowerGE2 n then (Real.log (Nat.minFac n : ℝ) : ℂ)
             else 0) * e (α * (n : ℝ))
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (N + 1))
                (p := fun n => n.Prime) (f := g)]
          congr 1
          · -- prime part: g n = (log n)·e on primes
            refine Finset.sum_congr rfl (fun n hn => by
              have hpr : n.Prime := (Finset.mem_filter.mp hn).2
              simp [g, hpr])
          · -- non-prime part: equals the GE2 sum (the zero part vanishes)
            have hnp : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime), g n)
                = ∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
                    (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ)) := by
              rw [← Finset.sum_filter_add_sum_filter_not
                    (s := (Finset.range (N + 1)).filter (fun n => ¬ n.Prime))
                    (p := fun n => isPrimePowerGE2 n) (f := g)]
              have h1 : (∑ n ∈ ((Finset.range (N + 1)).filter (fun n => ¬ n.Prime)).filter isPrimePowerGE2, g n)
                  = ∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
                      (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ)) := by
                rw [filter_not_prime_GE2 N]
                refine Finset.sum_congr rfl (fun n hn => by
                  have hge2 : isPrimePowerGE2 n := (Finset.mem_filter.mp hn).2
                  have hnp' : ¬ n.Prime := not_prime_of_isPrimePowerGE2 n hge2
                  simp [g, hnp', hge2])
              have h2 : (∑ n ∈ ((Finset.range (N + 1)).filter (fun n => ¬ n.Prime)).filter (fun n => ¬ isPrimePowerGE2 n), g n) = 0 := by
                refine Finset.sum_eq_zero (fun n hn => by
                  have hnp' : ¬ n.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
                  have hnge2 : ¬ isPrimePowerGE2 n := (Finset.mem_filter.mp hn).2
                  simp [g, hnp', hnge2])
              rw [h1, h2, add_zero]
            exact hnp

/-- `logN · E₁ = logN · S₀ − Σ_p log p · e(pα)`. -/
lemma logN_mul_E1_eq (N : ℕ) (α : ℝ) (hN : 1 < N) :
    (logN N : ℂ) * E1 N α =
      (logN N : ℂ) * S0 N α
      - (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
        (Real.log (p : ℝ) : ℂ) * e (α * (p : ℝ))) := by
  unfold E1 S0
  rw [Finset.mul_sum]
  trans ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
      ((logN N : ℂ) - (Real.log (p : ℝ) : ℂ)) * e (α * (p : ℝ))
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    have hppos : 0 < p := (Nat.Prime.pos ((Finset.mem_filter.mp hp).2))
    rw [← mul_assoc, logN_mul_weight N p hN hppos]
  · simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    rw [← Finset.mul_sum]

/-- `logN · E₂ = Σ_{p^k, k≥2} log p · e(p^k α)`. -/
lemma logN_mul_E2_eq (N : ℕ) (α : ℝ) (hN : 1 < N) :
    (logN N : ℂ) * E2 N α =
      ∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
        (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ)) := by
  unfold E2
  calc
    (logN N : ℂ) * E2 N α
    = (logN N : ℂ) * ((1 / (logN N : ℂ)) *
        (∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
          (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ)))) := by rfl
    _ = ((logN N : ℂ) * (1 / (logN N : ℂ))) *
        (∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
          (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))) := by rw [mul_assoc]
    _ = 1 * (∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
          (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))) := by
          rw [one_div, mul_inv_cancel₀ (logN_ne_zero N hN)]
    _ = ∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
          (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ)) := by rw [one_mul]

/-- Weight decomposition identity (Lemma 5.4): `S₀(α) = F(α)/L + E_S(α)`. -/
theorem weight_decomposition_identity (N : ℕ) (α : ℝ) (hN : 1 < N) :
    S0 N α = F N α / (logN N : ℂ) + ES N α := by
  have hlogN := logN_ne_zero N hN
  have h1 : (logN N : ℂ) * S0 N α =
      (logN N : ℂ) * E1 N α + (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
        (Real.log (p : ℝ) : ℂ) * e (α * (p : ℝ))) := by
    rw [logN_mul_E1_eq N α hN]
    ring
  have h2 : (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
        (Real.log (p : ℝ) : ℂ) * e (α * (p : ℝ))) =
      F N α - (logN N : ℂ) * E2 N α := by
    rw [F_eq_split N α, logN_mul_E2_eq N α hN]
    ring
  rw [ES]
  field_simp [hlogN]
  calc
    S0 N α * (logN N : ℂ) = (logN N : ℂ) * S0 N α := by ring
    _ = (logN N : ℂ) * E1 N α + (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
          (Real.log (p : ℝ) : ℂ) * e (α * (p : ℝ))) := h1
    _ = F N α + (logN N : ℂ) * E1 N α - (logN N : ℂ) * E2 N α := by
          rw [h2]
          ring
    _ = F N α + (logN N : ℂ) * (E1 N α - E2 N α) := by ring

/-- Parseval: `∫₀¹ (∑ a_i e(ix))·(∑ b_j e(−jx)) = ∑_i a_i b_i` (orthogonality of finite exponential sums). -/
lemma integral01_parseval (s : Finset ℕ) (a b : ℕ → ℂ) :
    integral01 (fun x => (∑ i ∈ s, a i * e (x * (i : ℝ))) * (∑ j ∈ s, b j * e (-(x * (j : ℝ))))) = ∑ i ∈ s, a i * b i := by
  unfold integral01
  simp_rw [Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finset_sum (fun i hi => by
    have hcont : Continuous (fun x : ℝ => ∑ j ∈ s, a i * e (x * (i : ℝ)) * (b j * e (-(x * (j : ℝ))))) := by
      unfold e
      fun_prop
    exact hcont.intervalIntegrable 0 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finset_sum (fun j hj => by
    have hcont : Continuous (fun x : ℝ => a i * e (x * (i : ℝ)) * (b j * e (-(x * (j : ℝ))))) := by
      unfold e
      fun_prop
    exact hcont.intervalIntegrable 0 1)]
  have hdiag : (∑ j ∈ s, (a i * b j * if i = j then (1 : ℂ) else 0)) = a i * b i := by
    simp only [mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq', hi]
  rw [show (∑ j ∈ s, ∫ (x : ℝ) in (0 : ℝ)..1, a i * e (x * (i : ℝ)) * (b j * e (-(x * (j : ℝ))))) = ∑ j ∈ s, (a i * b j * if i = j then (1 : ℂ) else 0) from by
    apply Finset.sum_congr rfl
    intro j hj
    have hrewrite : ∀ x, a i * e (x * (i : ℝ)) * (b j * e (-(x * (j : ℝ)))) = a i * b j * e (x * ((i : ℤ) - (j : ℤ))) := by
      intro x
      calc
        a i * e (x * (i : ℝ)) * (b j * e (-(x * (j : ℝ)))) = a i * (b j * (e (x * (i : ℝ)) * e (-(x * (j : ℝ))))) := by ring
        _ = a i * b j * e (x * ((i : ℤ) - (j : ℤ))) := by rw [e_mul_e_sub]; ring
    rw [intervalIntegral.integral_congr (fun x hx => hrewrite x)]
    rw [intervalIntegral.integral_const_mul]
    have horth : (∫ x in (0 : ℝ)..1, e (x * ((i : ℤ) - (j : ℤ)))) = if (i : ℤ) - (j : ℤ) = 0 then 1 else 0 := by
      simpa [integral01, mul_comm] using integral01_orthogonality ((i : ℤ) - (j : ℤ))
    rw [horth]
    by_cases hij : i = j <;> simp [hij, sub_eq_zero]]
  exact hdiag

/-- Parseval instantiated: `‖E₁‖₂² = ∑_{p≤N prime} ρ_p²` (`L2normSq (E1 N)`). -/
lemma L2normSq_E1 (N : ℕ) :
    L2normSq (E1 N) = ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), (weight N p) ^ 2 := by
  unfold L2normSq E1
  let s := (Finset.range (N + 1)).filter (fun p => p.Prime)
  have hnorm : ∀ α, (‖(∑ p ∈ s, (weight N p : ℂ) * e (α * (p : ℝ)))‖ ^ 2 : ℂ) = (∑ p ∈ s, (weight N p : ℂ) * e (α * (p : ℝ))) * star (∑ q ∈ s, (weight N q : ℂ) * e (α * (q : ℝ))) := by
    intro α
    rw [← Complex.ofReal_pow]
    rw [← Complex.normSq_eq_norm_sq (∑ p ∈ s, (weight N p : ℂ) * e (α * (p : ℝ)))]
    rw [Complex.normSq_eq_conj_mul_self]
    rw [mul_comm]
    rfl
  have hstar : ∀ α, star (∑ q ∈ s, (weight N q : ℂ) * e (α * (q : ℝ))) = ∑ q ∈ s, (weight N q : ℂ) * e (-(α * (q : ℝ))) := by
    intro α
    simp [map_sum, map_mul, conj_e]
  have hmain : (∫ x in (0 : ℝ)..1, (‖(∑ p ∈ s, (weight N p : ℂ) * e (x * (p : ℝ)))‖ ^ 2 : ℂ)) = ∑ p ∈ s, ((weight N p : ℂ) * (weight N p : ℂ)) := by
    rw [show (∫ x in (0 : ℝ)..1, (‖(∑ p ∈ s, (weight N p : ℂ) * e (x * (p : ℝ)))‖ ^ 2 : ℂ)) = integral01 (fun x => (∑ p ∈ s, (weight N p : ℂ) * e (x * (p : ℝ))) * (∑ q ∈ s, (weight N q : ℂ) * e (-(x * (q : ℝ))))) from by
      rw [integral01]
      apply intervalIntegral.integral_congr (fun x hx => by rw [hnorm x, hstar x])]
    rw [integral01_parseval s (fun p => (weight N p : ℂ)) (fun q => (weight N q : ℂ))]
  rw [show (∫ x in (0 : ℝ)..1, (‖(∑ p ∈ s, (weight N p : ℂ) * e (x * (p : ℝ)))‖ ^ 2 : ℂ)).re = ∑ p ∈ s, (weight N p) ^ 2 from by
    rw [hmain]
    simp
    apply Finset.sum_congr rfl
    intro p hp
    norm_num
    ring]

/-- `∑ρ_p² = π(N) − 2θ(N)/L + ∑log²p/L²` (expansion of Theorem 5.7 Step 1, pure algebra). -/
lemma sum_weight_sq_expansion (N : ℕ) (hN : 1 < N) :
    (∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime), (weight N p) ^ 2)
      = (primeCount (N:ℝ) : ℝ) - 2 * chebyshevTheta (N:ℝ) / (logN N) + (∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime), (Real.log (p:ℝ)) ^ 2) / (logN N) ^ 2 := by
  unfold weight logN
  let s := (Finset.range (N+1)).filter (fun p => p.Prime)
  have hL : Real.log (N:ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hN : (1:ℝ) < (N:ℝ)))
  have hpc : (primeCount (N:ℝ) : ℝ) = ((Finset.range (N+1)).filter (fun p => p.Prime)).card := by
    unfold primeCount
    simp [Nat.floor_natCast]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hx; exact ⟨hx.1, hx.2.1⟩
    · intro hx; exact ⟨hx.1, hx.2, by omega⟩
  have htheta : chebyshevTheta (N:ℝ) = ∑ p ∈ s, Real.log (p:ℝ) := by
    unfold chebyshevTheta
    simp [s, Nat.floor_natCast]
  calc
    (∑ p ∈ s, (Real.log ((N:ℝ)/(p:ℝ)) / Real.log (N:ℝ)) ^ 2)
      = ∑ p ∈ s, ((Real.log (N:ℝ) - Real.log (p:ℝ)) / Real.log (N:ℝ)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro p hp
          congr 1
          rw [Real.log_div (by positivity : (N:ℝ) ≠ 0) (by
            have hp0 : 0 < p := lt_of_lt_of_le Nat.zero_lt_two (Nat.Prime.two_le (Finset.mem_filter.mp hp).2)
            positivity)]
    _ = ∑ p ∈ s, (1 - Real.log (p:ℝ) / Real.log (N:ℝ)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro p hp
          congr 1
          field_simp [hL]
    _ = ∑ p ∈ s, (1 - 2 * (Real.log (p:ℝ) / Real.log (N:ℝ)) + (Real.log (p:ℝ) / Real.log (N:ℝ)) ^ 2) := by
          apply Finset.sum_congr rfl
          intro p hp
          ring
    _ = ((Finset.range (N+1)).filter (fun p => p.Prime)).card - 2 * (∑ p ∈ s, Real.log (p:ℝ)) / Real.log (N:ℝ) + (∑ p ∈ s, (Real.log (p:ℝ)) ^ 2) / (Real.log (N:ℝ)) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [Finset.sum_const]
          rw [show (∑ p ∈ s, 2 * (Real.log (p:ℝ) / Real.log (N:ℝ))) = 2 * (∑ p ∈ s, Real.log (p:ℝ)) / Real.log (N:ℝ) from by
            rw [← Finset.mul_sum, ← Finset.sum_div]
            ring]
          rw [show (∑ p ∈ s, (Real.log (p:ℝ) / Real.log (N:ℝ)) ^ 2) = (∑ p ∈ s, (Real.log (p:ℝ)) ^ 2) / (Real.log (N:ℝ)) ^ 2 from by
            simp_rw [div_pow]
            rw [← Finset.sum_div]]
          ring
    _ = (primeCount (N:ℝ) : ℝ) - 2 * chebyshevTheta (N:ℝ) / (Real.log (N:ℝ)) + (∑ p ∈ s, (Real.log (p:ℝ)) ^ 2) / (Real.log (N:ℝ)) ^ 2 := by
          rw [hpc.symm]
          rw [htheta]

/-- `θ(x) = x + O(x (log x)⁻⁴)`: from the `pnt_effective` error `x e^{-c√log x}` via exponential decay. -/
lemma chebyshevTheta_error_isBigO :
    ∃ c : ℝ, 0 < c ∧ BigO (fun x => chebyshevTheta x - x) (fun x => x * (Real.log x) ^ (-4 : ℝ)) := by
  rcases pnt_effective with ⟨c, hc, hpsi, htheta, hmertens⟩
  have hexp : BigO (fun x => Real.exp (-c * Real.sqrt (Real.log x))) (fun x => (Real.log x) ^ (-4 : ℝ)) :=
    exp_neg_c_sqrt_log_isBigO c hc
  have hx : BigO (fun x => x * Real.exp (-c * Real.sqrt (Real.log x))) (fun x => x * (Real.log x) ^ (-4 : ℝ)) :=
    BigO_mul_left hexp
  have hx_abs : BigO (fun x => |x * Real.exp (-c * Real.sqrt (Real.log x))|) (fun x => x * (Real.log x) ^ (-4 : ℝ)) := by
    rcases hx with ⟨C, x₀, hC, hx⟩
    refine ⟨C, x₀, hC, ?_⟩
    intro x hx₀
    simpa [abs_abs] using (hx x hx₀)
  refine ⟨c, hc, BigO_trans htheta hx_abs⟩


/-- star(Complex.log(n:ℂ)) = Complex.log(n:ℂ) (real-valued complex log of n). -/
lemma star_Complex_log_nat (n : ℕ) : star (Complex.log (n : ℂ)) = Complex.log (n : ℂ) := by
  have hx : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  change star (Complex.log (↑(n : ℝ))) = Complex.log (↑(n : ℝ))
  rw [(Complex.ofReal_log hx).symm]
  rw [Complex.star_def]
  rw [Complex.conj_ofReal]

/-- (Complex.log(n:ℂ)·Complex.log(n:ℂ)).re = (Real.log(n:ℝ))². -/
lemma Complex_log_mul_self_re (n : ℕ) : (Complex.log (n : ℂ) * Complex.log (n : ℂ)).re = (Real.log (n : ℝ)) ^ 2 := by
  have hx : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  change (Complex.log (↑(n : ℝ)) * Complex.log (↑(n : ℝ))).re = (Real.log (n : ℝ)) ^ 2
  rw [(Complex.ofReal_log hx).symm]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- L² norm of the prime-power exponential sum (Complex.log form) (Parseval orthogonality). -/
lemma L2normSq_E2_unweighted (N : ℕ) :
    L2normSq (fun α => ∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
        Complex.log (Nat.minFac n : ℂ) * e (α * (n : ℝ))) =
      ∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2, (Real.log (Nat.minFac n : ℝ)) ^ 2 := by
  unfold L2normSq
  let s := (Finset.range (N + 1)).filter isPrimePowerGE2
  have hnorm : ∀ α, (‖(∑ n ∈ s, Complex.log (Nat.minFac n : ℂ) * e (α * (n : ℝ)))‖ ^ 2 : ℂ) = (∑ n ∈ s, Complex.log (Nat.minFac n : ℂ) * e (α * (n : ℝ))) * star (∑ m ∈ s, Complex.log (Nat.minFac m : ℂ) * e (α * (m : ℝ))) := by
    intro α
    rw [← Complex.ofReal_pow]
    rw [← Complex.normSq_eq_norm_sq (∑ n ∈ s, Complex.log (Nat.minFac n : ℂ) * e (α * (n : ℝ)))]
    rw [Complex.normSq_eq_conj_mul_self]
    rw [mul_comm]
    rfl
  have hstar : ∀ α, star (∑ m ∈ s, Complex.log (Nat.minFac m : ℂ) * e (α * (m : ℝ))) = ∑ m ∈ s, Complex.log (Nat.minFac m : ℂ) * e (-(α * (m : ℝ))) := by
    intro α
    simp [map_sum, map_mul, conj_e, star_Complex_log_nat]
  have hmain : (∫ x in (0 : ℝ)..1, (‖(∑ n ∈ s, Complex.log (Nat.minFac n : ℂ) * e (x * (n : ℝ)))‖ ^ 2 : ℂ)) = ∑ n ∈ s, (Complex.log (Nat.minFac n : ℂ) * Complex.log (Nat.minFac n : ℂ)) := by
    rw [show (∫ x in (0 : ℝ)..1, (‖(∑ n ∈ s, Complex.log (Nat.minFac n : ℂ) * e (x * (n : ℝ)))‖ ^ 2 : ℂ)) = integral01 (fun x => (∑ n ∈ s, Complex.log (Nat.minFac n : ℂ) * e (x * (n : ℝ))) * (∑ m ∈ s, Complex.log (Nat.minFac m : ℂ) * e (-(x * (m : ℝ))))) from by
      rw [integral01]
      apply intervalIntegral.integral_congr (fun x hx => by rw [hnorm x, hstar x])]
    rw [integral01_parseval s (fun n => Complex.log (Nat.minFac n : ℂ)) (fun m => Complex.log (Nat.minFac m : ℂ))]
  rw [show (∫ x in (0 : ℝ)..1, (‖(∑ n ∈ s, Complex.log (Nat.minFac n : ℂ) * e (x * (n : ℝ)))‖ ^ 2 : ℂ)).re = ∑ n ∈ s, (Real.log (Nat.minFac n : ℝ)) ^ 2 from by
    rw [hmain]
    rw [show (∑ n ∈ s, (Complex.log (Nat.minFac n : ℂ) * Complex.log (Nat.minFac n : ℂ))).re = ∑ n ∈ s, (Complex.log (Nat.minFac n : ℂ) * Complex.log (Nat.minFac n : ℂ)).re from by simp]
    apply Finset.sum_congr rfl
    intro n hn
    exact Complex_log_mul_self_re (Nat.minFac n)]


/-- L2normSq f = ∫₀¹ ‖f x‖² (ℝ integral, split ofReal + re). -/
lemma L2normSq_eq_integral_normSq (f : ℝ → ℂ) :
    L2normSq f = ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 := by
  unfold L2normSq
  rw [show (∫ x in (0 : ℝ)..1, (↑‖f x‖ : ℂ) ^ 2) = ∫ x in (0 : ℝ)..1, (↑(‖f x‖ ^ 2) : ℂ) from by
    apply intervalIntegral.integral_congr (fun x hx => by rw [← Complex.ofReal_pow])]
  rw [intervalIntegral.integral_ofReal (f := fun x => ‖f x‖ ^ 2)]
  rw [Complex.ofReal_re]

/-- L2normSq ((c:ℂ)·f) = c²·L2normSq f (scaling). -/
lemma L2normSq_smul (c : ℝ) (f : ℝ → ℂ) :
    L2normSq (fun α => (c : ℂ) * f α) = c ^ 2 * L2normSq f := by
  rw [L2normSq_eq_integral_normSq, L2normSq_eq_integral_normSq]
  have h : ∀ x, ‖(c : ℂ) * f x‖ ^ 2 = c ^ 2 * ‖f x‖ ^ 2 := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mul, Complex.normSq_ofReal, ← Complex.normSq_eq_norm_sq]
    ring
  rw [show (∫ x in (0 : ℝ)..1, ‖(c : ℂ) * f x‖ ^ 2) = c ^ 2 * (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) from by
    rw [show (∫ x in (0 : ℝ)..1, ‖(c : ℂ) * f x‖ ^ 2) = ∫ x in (0 : ℝ)..1, (c ^ 2 * ‖f x‖ ^ 2) from by
      apply intervalIntegral.integral_congr (fun x hx => h x)]
    rw [intervalIntegral.integral_const_mul]]


/-- L² norm of the prime-power sum in (Real.log:ℂ) form (connecting Complex.log). -/
lemma L2normSq_E2_unweighted_real (N : ℕ) :
    L2normSq (fun α => ∑ n ∈ (Finset.range (N+1)).filter isPrimePowerGE2, (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))) =
      ∑ n ∈ (Finset.range (N+1)).filter isPrimePowerGE2, (Real.log (Nat.minFac n : ℝ)) ^ 2 := by
  let s := (Finset.range (N+1)).filter isPrimePowerGE2
  change L2normSq (fun α => ∑ n ∈ s, (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))) = ∑ n ∈ s, (Real.log (Nat.minFac n : ℝ)) ^ 2
  have hcoef : ∀ n ∈ s, (Real.log (Nat.minFac n : ℝ) : ℂ) = Complex.log (Nat.minFac n : ℂ) := by
    intro n hn
    have hpos : 0 ≤ (Nat.minFac n : ℝ) := by exact_mod_cast (Nat.zero_le (Nat.minFac n))
    change (Real.log (Nat.minFac n : ℝ) : ℂ) = Complex.log (↑(Nat.minFac n : ℝ))
    exact Complex.ofReal_log hpos
  have hmain : L2normSq (fun α => ∑ n ∈ s, (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))) = L2normSq (fun α => ∑ n ∈ s, Complex.log (Nat.minFac n : ℂ) * e (α * (n : ℝ))) := by
    congr 1
    funext α
    apply Finset.sum_congr rfl
    intro n hn
    rw [hcoef n hn]
  rw [hmain]
  change L2normSq (fun α => ∑ n ∈ s, Complex.log (Nat.minFac n : ℂ) * e (α * (n : ℝ))) = ∑ n ∈ s, (Real.log (Nat.minFac n : ℝ)) ^ 2
  exact L2normSq_E2_unweighted N

/-- ‖E2‖₂² = (1/L²)·Σ_{prime powers} log²(minFac) (Theorem 5.7 Step 2). -/
lemma L2normSq_E2 (N : ℕ) (hN : 1 < N) :
    L2normSq (E2 N) = (1 / (logN N)^2) * ∑ n ∈ (Finset.range (N+1)).filter isPrimePowerGE2, (Real.log (Nat.minFac n : ℝ))^2 := by
  unfold E2
  have hfrac : 1 / (logN N : ℂ) = Complex.ofReal (1 / (logN N)) := by
    exact (Complex.ofReal_div 1 (logN N)).symm
  rw [hfrac]
  rw [L2normSq_smul (1 / (logN N)) (fun α => ∑ n ∈ (Finset.range (N+1)).filter isPrimePowerGE2, (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ)))]
  rw [L2normSq_E2_unweighted_real N]
  ring


/-- General Parseval: L2normSq (Σ_{s} a n·e(nα)) = Σ_{s} ‖a n‖². -/
lemma L2normSq_sum (s : Finset ℕ) (a : ℕ → ℂ) :
    L2normSq (fun α => ∑ n ∈ s, a n * e (α * (n:ℝ))) = ∑ n ∈ s, ‖a n‖ ^ 2 := by
  unfold L2normSq
  have hnorm : ∀ α, (‖(∑ n ∈ s, a n * e (α * (n:ℝ)))‖ ^ 2 : ℂ) = (∑ n ∈ s, a n * e (α * (n:ℝ))) * star (∑ m ∈ s, a m * e (α * (m:ℝ))) := by
    intro α
    rw [← Complex.ofReal_pow]
    rw [← Complex.normSq_eq_norm_sq (∑ n ∈ s, a n * e (α * (n:ℝ)))]
    rw [Complex.normSq_eq_conj_mul_self]
    rw [mul_comm]
    rfl
  have hstar : ∀ α, star (∑ m ∈ s, a m * e (α * (m:ℝ))) = ∑ m ∈ s, star (a m) * e (-(α * (m:ℝ))) := by
    intro α
    simp [map_sum, map_mul, conj_e]
  have hmain : (∫ x in (0:ℝ)..1, (‖(∑ n ∈ s, a n * e (x * (n:ℝ)))‖ ^ 2 : ℂ)) = ∑ n ∈ s, (a n * star (a n)) := by
    rw [show (∫ x in (0:ℝ)..1, (‖(∑ n ∈ s, a n * e (x * (n:ℝ)))‖ ^ 2 : ℂ)) = integral01 (fun x => (∑ n ∈ s, a n * e (x * (n:ℝ))) * (∑ m ∈ s, star (a m) * e (-(x * (m:ℝ))))) from by
      rw [integral01]
      apply intervalIntegral.integral_congr (fun x hx => by rw [hnorm x, hstar x])]
    rw [integral01_parseval s a (fun m => star (a m))]
  rw [show (∫ x in (0:ℝ)..1, (‖(∑ n ∈ s, a n * e (x * (n:ℝ)))‖ ^ 2 : ℂ)).re = ∑ n ∈ s, ‖a n‖ ^ 2 from by
    rw [hmain]
    rw [show (∑ n ∈ s, (a n * star (a n))).re = ∑ n ∈ s, (a n * star (a n)).re from by simp]
    apply Finset.sum_congr rfl
    intro n hn
    simp [Complex.normSq_eq_conj_mul_self]
    rw [show ‖a n‖ ^ 2 = (a n).re * (a n).re + (a n).im * (a n).im from by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]]]


/-- The L² norm is additive for two exponential sums with disjoint supports. -/
lemma L2normSq_add_of_disjoint (s t : Finset ℕ) (hdisj : Disjoint s t) (a b : ℕ → ℂ) :
    L2normSq (fun α => (∑ n ∈ s, a n * e (α * (n:ℝ))) + (∑ n ∈ t, b n * e (α * (n:ℝ)))) =
      L2normSq (fun α => ∑ n ∈ s, a n * e (α * (n:ℝ))) + L2normSq (fun α => ∑ n ∈ t, b n * e (α * (n:ℝ))) := by
  let c : ℕ → ℂ := fun n => if n ∈ s then a n else b n
  have hsum : (fun α => (∑ n ∈ s, a n * e (α * (n:ℝ))) + (∑ n ∈ t, b n * e (α * (n:ℝ)))) = (fun α => ∑ n ∈ (s ∪ t), c n * e (α * (n:ℝ))) := by
    funext α
    rw [Finset.sum_union hdisj]
    congr 1
    · apply Finset.sum_congr rfl; intro n hn; simp [c, hn]
    · apply Finset.sum_congr rfl; intro n hn
      have hn' : n ∉ s := by
        intro h
        exact Finset.disjoint_left.mp hdisj h hn
      simp [c, hn']
  rw [hsum]
  rw [L2normSq_sum (s ∪ t) c, L2normSq_sum s a, L2normSq_sum t b]
  rw [Finset.sum_union hdisj]
  congr 1
  · apply Finset.sum_congr rfl; intro n hn; simp [c, hn]
  · apply Finset.sum_congr rfl; intro n hn
    have hn' : n ∉ s := by
      intro h
      exact Finset.disjoint_left.mp hdisj h hn
    simp [c, hn']

/-- A prime is not a prime power (k≥2). -/
lemma prime_not_isPrimePowerGE2 (n : ℕ) (hn : n.Prime) : ¬ isPrimePowerGE2 n := by
  unfold isPrimePowerGE2
  intro h
  exact h.2.1 (Nat.Prime.minFac_eq hn).symm

/-- The set of primes is disjoint from the set of prime powers. -/
lemma prime_power_disjoint (N : ℕ) :
    Disjoint ((Finset.range (N+1)).filter (fun p => p.Prime)) ((Finset.range (N+1)).filter isPrimePowerGE2) := by
  rw [Finset.disjoint_left]
  intro n hnprime h
  exact prime_not_isPrimePowerGE2 n (Finset.mem_filter.mp hnprime).2 (Finset.mem_filter.mp h).2

/-- L2normSq (-f) = L2normSq f. -/
lemma L2normSq_neg (f : ℝ → ℂ) : L2normSq (fun α => -f α) = L2normSq f := by
  rw [L2normSq_eq_integral_normSq, L2normSq_eq_integral_normSq]
  apply intervalIntegral.integral_congr (fun x hx => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_neg, Complex.normSq_eq_norm_sq])


/-- Orthogonality: ‖E1−E2‖₂² = ‖E1‖₂² + ‖E2‖₂² (E1 primes, E2 prime powers, disjoint supports). -/
lemma L2normSq_E1_sub_E2 (N : ℕ) (hN : 1 < N) :
    L2normSq (ES N) = L2normSq (E1 N) + L2normSq (E2 N) := by
  unfold ES E1 E2
  rw [show (fun α => (∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime), (weight N p : ℂ) * e (α * (p:ℝ))) - ((1/(logN N : ℂ)) * ∑ n ∈ (Finset.range (N+1)).filter isPrimePowerGE2, (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n:ℝ)))) =
      (fun α => (∑ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime), (weight N p : ℂ) * e (α * (p:ℝ))) + (∑ n ∈ (Finset.range (N+1)).filter isPrimePowerGE2, (-(1/(logN N : ℂ)) * (Real.log (Nat.minFac n : ℝ) : ℂ)) * e (α * (n:ℝ)))) from by
    funext α
    simp [sub_eq_add_neg, Finset.mul_sum, mul_assoc]]
  rw [L2normSq_add_of_disjoint ((Finset.range (N+1)).filter (fun p => p.Prime)) ((Finset.range (N+1)).filter isPrimePowerGE2) (prime_power_disjoint N) (fun p => (weight N p : ℂ)) (fun n => -(1/(logN N : ℂ)) * (Real.log (Nat.minFac n : ℝ) : ℂ))]
  congr 1 <;> simp [L2normSq_neg, Finset.mul_sum, Finset.sum_neg_distrib, neg_mul, mul_assoc]


/-- Power comparison: x·L^(-a) = O(x·L^(-4)) (a ≥ 4, for lowering the θ/Σlog²p error term). -/
lemma log_pow_mul_isBigO_4 {a : ℝ} (ha : 4 ≤ a) :
    BigO (fun x => x * (Real.log x) ^ (-a)) (fun x => x * (Real.log x) ^ (-4 : ℝ)) := by
  refine ⟨1, Real.exp 1, by norm_num, ?_⟩
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog0 : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < Real.exp 1) hx)
  have hlog1 : 1 ≤ Real.log x := by
    have hle : Real.log (Real.exp 1) ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx
    simpa [Real.log_exp] using hle
  have hpow : (Real.log x) ^ (-a) ≤ (Real.log x) ^ (-4 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hlog1 ?_
    linarith
  have h1 : |x * (Real.log x)^(-a)| = x * (Real.log x)^(-a) := by
    rw [abs_mul, abs_of_nonneg (le_of_lt hx0), abs_of_nonneg (Real.rpow_nonneg (le_of_lt hlog0) (-a))]
  have h2 : |x * (Real.log x)^(-4 : ℝ)| = x * (Real.log x)^(-4 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (le_of_lt hx0), abs_of_nonneg (Real.rpow_nonneg (le_of_lt hlog0) (-4))]
  rw [h1, h2]
  nlinarith [mul_le_mul_of_nonneg_left hpow (le_of_lt hx0)]


/-- θ error term divided by L: (θ(x)−x)/L = O(x/L⁴). -/
lemma theta_div_L_isBigO :
    BigO (fun x => (chebyshevTheta x - x) / Real.log x) (fun x => x / (Real.log x)^4) := by
  rcases chebyshevTheta_error_isBigO with ⟨c, hc, hθ⟩
  rcases hθ with ⟨C, x₀, hC, hθ⟩
  refine ⟨C, max x₀ (Real.exp 1), hC, ?_⟩
  intro x hx
  have hx0 : x₀ ≤ x := le_of_max_le_left hx
  have hx1 : Real.exp 1 ≤ x := le_of_max_le_right hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
  have hlogpos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < Real.exp 1) hx1)
  have hlog1 : 1 ≤ Real.log x := by
    have hle : Real.log (Real.exp 1) ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx1
    simpa [Real.log_exp] using hle
  have hmain : |chebyshevTheta x - x| ≤ C * |x * (Real.log x)^(-4 : ℝ)| := hθ x hx0
  have hmain' : |chebyshevTheta x - x| ≤ C * (x / (Real.log x)^4) := by
    calc
      |chebyshevTheta x - x| ≤ C * |x * (Real.log x)^(-4 : ℝ)| := hmain
      _ = C * (x / (Real.log x)^4) := by
        apply congrArg (fun z => C * z)
        simp [abs_mul, abs_of_nonneg (le_of_lt hxpos), abs_of_nonneg (le_of_lt hlogpos), Real.rpow_nonneg (le_of_lt hlogpos), Real.rpow_neg (le_of_lt hlogpos), Real.rpow_natCast, div_eq_mul_inv]
  have hdiv : |chebyshevTheta x - x| / Real.log x ≤ |chebyshevTheta x - x| := by
    rw [div_eq_mul_inv]
    have h1L : (Real.log x)⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr hlog1)
    simpa using (mul_le_mul_of_nonneg_left h1L (abs_nonneg (chebyshevTheta x - x)))
  rw [abs_div, abs_of_nonneg (le_of_lt hlogpos)]
  rw [abs_div, abs_of_nonneg (le_of_lt hxpos)]
  have hL4 : 0 ≤ (Real.log x)^4 := by positivity
  rw [abs_of_nonneg hL4]
  exact le_trans hdiv hmain'


/-- Σlog²p error term divided by L²: (Σlog²p−(xL−x))/L² = O(x/L⁴). -/
lemma sum_log_sq_div_L2_isBigO :
    BigO (fun x => ((∑ p ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ))^2) - (x * Real.log x - x)) / (Real.log x)^2)
         (fun x => x / (Real.log x)^4) := by
  rcases (sum_log_sq_primes (6:ℝ) (by norm_num)) with ⟨C, x₀, hC, hsq⟩
  refine ⟨C, max x₀ (Real.exp 1), hC, ?_⟩
  intro x hx
  have hx0 : x₀ ≤ x := le_of_max_le_left hx
  have hx1 : Real.exp 1 ≤ x := le_of_max_le_right hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
  have hlogpos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < Real.exp 1) hx1)
  have hlog1 : 1 ≤ Real.log x := by
    have hle : Real.log (Real.exp 1) ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx1
    simpa [Real.log_exp] using hle
  have hmain : |(∑ p ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ))^2) - (x * Real.log x - x)| ≤ C * |x * (Real.log x)^(-6 : ℝ)| := hsq x hx0
  have hmain' : |(∑ p ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ))^2) - (x * Real.log x - x)| ≤ C * (x / (Real.log x)^4) := by
    calc
      |(∑ p ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ))^2) - (x * Real.log x - x)| ≤ C * |x * (Real.log x)^(-6 : ℝ)| := hmain
      _ ≤ C * (x / (Real.log x)^4) := by
        apply mul_le_mul_of_nonneg_left
        · calc
            |x * (Real.log x)^(-6 : ℝ)| = x * (Real.log x)^(-6 : ℝ) := by
              rw [abs_mul, abs_of_nonneg (le_of_lt hxpos), abs_of_nonneg (Real.rpow_nonneg (le_of_lt hlogpos) (-6))]
            _ ≤ x * (Real.log x)^(-4 : ℝ) := mul_le_mul_of_nonneg_left (by
              refine Real.rpow_le_rpow_of_exponent_le hlog1 ?_
              linarith) (le_of_lt hxpos)
            _ = x / (Real.log x)^4 := by
              simp [Real.rpow_neg (le_of_lt hlogpos), Real.rpow_natCast, div_eq_mul_inv]
        · exact le_of_lt hC
  have hdiv : |(∑ p ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ))^2) - (x * Real.log x - x)| / (Real.log x)^2 ≤ |(∑ p ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ))^2) - (x * Real.log x - x)| := by
    rw [div_eq_mul_inv]
    have h1L2 : ((Real.log x)^2)⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr (by nlinarith [hlog1, sq_nonneg (Real.log x - 1)] : 1 ≤ (Real.log x)^2))
    simpa using (mul_le_mul_of_nonneg_left h1L2 (abs_nonneg ((∑ p ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ))^2) - (x * Real.log x - x))))
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (Real.log x)^2)]
  rw [abs_div, abs_of_nonneg (le_of_lt hxpos), abs_of_nonneg (by positivity : 0 ≤ (Real.log x)^4)]
  exact le_trans hdiv hmain'


/-- Three-term PNT cancellation of the E1 norm: π(N)−2θ(N)/L+Σlog²p/L² = 2N/L³ + O(N/L⁴) (core of Theorem 5.7). -/
lemma E1_norm_expansion_BigO :
    BigO (fun N : ℝ => (primeCount N - 2 * chebyshevTheta N / Real.log N + (∑ p ∈ (Finset.range (⌈N⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ))^2) / (Real.log N)^2) - 2 * N / (Real.log N)^3)
         (fun N => N / (Real.log N)^4) := by
  have htheta2 : BigO (fun N => 2 * ((chebyshevTheta N - N) / Real.log N)) (fun N => N / (Real.log N)^4) :=
    BigO_const_mul_left 2 theta_div_L_isBigO
  have hsub : BigO (fun N => (primeCount N - (N / Real.log N + N / (Real.log N)^2 + 2 * N / (Real.log N)^3)) - 2 * ((chebyshevTheta N - N) / Real.log N)) (fun N => N / (Real.log N)^4) :=
    BigO_sub pnt_third_order htheta2
  have hmain : BigO (fun N => (primeCount N - (N / Real.log N + N / (Real.log N)^2 + 2 * N / (Real.log N)^3)) - 2 * ((chebyshevTheta N - N) / Real.log N) + ((∑ p ∈ (Finset.range (⌈N⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ))^2) - (N * Real.log N - N)) / (Real.log N)^2) (fun N => N / (Real.log N)^4) :=
    BigO_add hsub sum_log_sq_div_L2_isBigO
  rcases hmain with ⟨C, x₀, hC, hmain⟩
  refine ⟨C, max x₀ (Real.exp 1), hC, ?_⟩
  intro x hx
  have hx0 : x₀ ≤ x := le_of_max_le_left hx
  have hx1 : Real.exp 1 ≤ x := le_of_max_le_right hx
  have hlogpos : 0 < Real.log x := Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < Real.exp 1) hx1)
  have hff : (primeCount x - (x / Real.log x + x / (Real.log x)^2 + 2 * x / (Real.log x)^3)) - 2 * ((chebyshevTheta x - x) / Real.log x) + ((∑ p ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ))^2) - (x * Real.log x - x)) / (Real.log x)^2 = (primeCount x - 2 * chebyshevTheta x / Real.log x + (∑ p ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p : ℝ))^2) / (Real.log x)^2) - 2 * x / (Real.log x)^3 := by
    field_simp [ne_of_gt hlogpos]
    ring
  simpa [← hff] using (hmain x hx0)


/-- For a prime power n=p^k (k≥2), its least prime factor p ≤ √N (n≤N). -/
lemma minFac_le_sqrt {N n : ℕ} (hn : isPrimePowerGE2 n) (hN : n ≤ N) :
    (Nat.minFac n : ℝ) ≤ Real.sqrt (N : ℝ) := by
  rcases hn with ⟨hn1, hn2, k, hk, hk_eq⟩
  have hk2 : 2 ≤ k := by
    by_contra hk'
    have hk1 : k = 1 := by omega
    rw [hk1] at hk_eq
    have hmin : n = Nat.minFac n := by simpa using hk_eq.symm
    exact hn2 hmin
  have hsq : (Nat.minFac n)^2 ≤ N := by
    calc
      (Nat.minFac n)^2 ≤ (Nat.minFac n)^k := Nat.pow_le_pow_right (Nat.minFac_pos n) hk2
      _ = n := hk_eq
      _ ≤ N := hN
  have hsq' : ((Nat.minFac n : ℝ))^2 ≤ (N : ℝ) := by exact_mod_cast hsq
  have hsqrt : Real.sqrt ((Nat.minFac n : ℝ)^2) ≤ Real.sqrt (N : ℝ) :=
    Real.sqrt_le_sqrt hsq'
  have hsqrt2 : Real.sqrt ((Nat.minFac n : ℝ)^2) = (Nat.minFac n : ℝ) := by
    rw [Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg (by exact_mod_cast (Nat.zero_le (Nat.minFac n)))
  rwa [hsqrt2] at hsqrt


/-- For a prime power n=(minFac n)^k, the exponent k ≤ log₂N (2^k ≤ n ≤ N). -/
lemma exp_le_log2 {N n k : ℕ} (hn1 : 1 < n) (hk_eq : (Nat.minFac n)^k = n) (hN : n ≤ N) :
    k ≤ Nat.log 2 N := by
  have hmin2 : 2 ≤ Nat.minFac n := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hpow : 2^k ≤ n := by
    calc
      2^k ≤ (Nat.minFac n)^k := Nat.pow_le_pow_left hmin2 k
      _ = n := hk_eq
  have hpowN : 2^k ≤ N := le_trans hpow hN
  exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpowN


/-- For a prime power n=p^k (k≥2), its least prime factor p ≤ √N (Nat.sqrt version). -/
lemma minFac_le_sqrt_nat {N n : ℕ} (hn : isPrimePowerGE2 n) (hN : n ≤ N) :
    Nat.minFac n ≤ Nat.sqrt N := by
  rcases hn with ⟨hn1, hn2, k, hk, hk_eq⟩
  have hk2 : 2 ≤ k := by
    by_contra hk'
    have hk1 : k = 1 := by omega
    rw [hk1] at hk_eq
    have hmin : n = Nat.minFac n := by simpa using hk_eq.symm
    exact hn2 hmin
  have hsq : (Nat.minFac n)^2 ≤ N := by
    calc
      (Nat.minFac n)^2 ≤ (Nat.minFac n)^k := Nat.pow_le_pow_right (Nat.minFac_pos n) hk2
      _ = n := hk_eq
      _ ≤ N := hN
  exact Nat.le_sqrt.mpr (by simpa [pow_two] using hsq)

/-- Prime-power count: #prime powers ≤ (√N+1)·(log₂N+1). -/
lemma primePower_count_le (N : ℕ) :
    ((Finset.range (N + 1)).filter isPrimePowerGE2).card ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  have hle : ((Finset.range (N + 1)).filter isPrimePowerGE2).card ≤ ((Finset.range (Nat.sqrt N + 1)).product (Finset.range (Nat.log 2 N + 1))).card := by
    apply Finset.card_le_card_of_injOn (fun n => (Nat.minFac n, Nat.log (Nat.minFac n) n))
    · intro n hn
      simp at hn
      rcases hn with ⟨hnN, hnpp⟩
      rcases hnpp with ⟨hn1, hn2, k, hk, hk_eq⟩
      have hmin' : Nat.minFac n ≤ Nat.sqrt N := minFac_le_sqrt_nat ⟨hn1, hn2, k, hk, hk_eq⟩ hnN
      have hk_le : k ≤ Nat.log 2 N := exp_le_log2 hn1 hk_eq hnN
      have hb : 1 < Nat.minFac n := (Nat.minFac_prime (by omega : n ≠ 1)).one_lt
      have hlog : Nat.log (Nat.minFac n) n = k := by
        simpa [hk_eq] using (Nat.log_pow hb k)
      simp [Finset.mem_product, Finset.mem_range, Nat.lt_succ_of_le hmin', hlog, Nat.lt_succ_of_le hk_le]
    · intro a ha b hb hab
      rcases (Prod.mk.inj hab) with ⟨hmin, hlog⟩
      simp at ha hb
      rcases ha with ⟨haN, happ⟩
      rcases happ with ⟨ha1, ha2, ka, hka, hka_eq⟩
      rcases hb with ⟨hbN, hbpp⟩
      rcases hbpp with ⟨hb1, hb2, kb, hkb, hkb_eq⟩
      have hba : 1 < Nat.minFac a := (Nat.minFac_prime (by omega : a ≠ 1)).one_lt
      have hbb : 1 < Nat.minFac b := (Nat.minFac_prime (by omega : b ≠ 1)).one_lt
      have ha_log : Nat.log (Nat.minFac a) a = ka := by simpa [hka_eq] using (Nat.log_pow hba ka)
      have hb_log : Nat.log (Nat.minFac b) b = kb := by simpa [hkb_eq] using (Nat.log_pow hbb kb)
      calc
        a = (Nat.minFac a)^ka := hka_eq.symm
        _ = (Nat.minFac a)^(Nat.log (Nat.minFac a) a) := by rw [ha_log]
        _ = (Nat.minFac b)^(Nat.log (Nat.minFac b) b) := by rw [hlog, hmin]
        _ = (Nat.minFac b)^kb := by rw [hb_log]
        _ = b := hkb_eq
  simpa [Finset.card_product] using hle


/-- ‖E2‖² ≤ #prime powers ≤ (√N+1)(log₂N+1) (coarse E2 norm bound). -/
lemma L2normSq_E2_le (N : ℕ) (hN : 1 < N) :
    L2normSq (E2 N) ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  have hL : 0 < logN N := Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < (N : ℝ))
  let s := (Finset.range (N + 1)).filter isPrimePowerGE2
  have hterm : ∀ n ∈ s, (Real.log (Nat.minFac n : ℝ))^2 ≤ (logN N)^2 := by
    intro n hn
    simp [s] at hn
    rcases hn with ⟨hnN, hnpp⟩
    rcases hnpp with ⟨hn1, hn2, k, hk, hk_eq⟩
    have hmn : Nat.minFac n ≤ N := le_trans (Nat.minFac_le (by omega : 0 < n)) hnN
    have hpos : 0 < (Nat.minFac n : ℝ) := by exact_mod_cast (Nat.minFac_pos n)
    have hlogpos : 0 < Real.log (Nat.minFac n : ℝ) := Real.log_pos (by exact_mod_cast (Nat.minFac_prime (ne_of_gt hn1)).one_lt : (1 : ℝ) < (Nat.minFac n : ℝ))
    have hlog : Real.log (Nat.minFac n : ℝ) ≤ logN N := Real.log_le_log hpos (by exact_mod_cast hmn)
    nlinarith [mul_self_le_mul_self (le_of_lt hlogpos) hlog]
  have hsum : (∑ n ∈ s, (Real.log (Nat.minFac n : ℝ))^2) ≤ s.card * (logN N)^2 := by
    simpa using (Finset.sum_le_card_nsmul s (fun n => (Real.log (Nat.minFac n : ℝ))^2) ((logN N)^2) hterm)
  rw [L2normSq_E2 N hN]
  calc
    (1 / (logN N)^2) * (∑ n ∈ s, (Real.log (Nat.minFac n : ℝ))^2) ≤ (1 / (logN N)^2) * (s.card * (logN N)^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = s.card := by field_simp [ne_of_gt hL]
    _ ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by exact_mod_cast primePower_count_le N


/-- (√N+1)(log₂N+1) ≤ N/L⁴ (for large N, 36L¹⁰ ≤ N). -/
lemma sqrt_log_le_div {N : ℕ} (hN : 36 * (Real.log (N:ℝ))^10 ≤ (N:ℝ)) (hN2 : 3 ≤ N) :
    (Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) ≤ (N : ℝ) / (Real.log (N:ℝ))^4 := by
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num : (1:ℕ) < 3) hN2) : (1:ℝ) < (N:ℝ))
  have hL1 : 1 ≤ Real.log (N:ℝ) := by
    have h3 : Real.exp 1 ≤ (3 : ℝ) := le_of_lt Real.exp_one_lt_three
    have hN3 : Real.exp 1 ≤ (N:ℝ) := le_trans h3 (by exact_mod_cast hN2 : (3:ℝ) ≤ (N:ℝ))
    have hlog : Real.log (Real.exp 1) ≤ Real.log (N:ℝ) := Real.log_le_log (Real.exp_pos 1) hN3
    simpa [Real.log_exp] using hlog
  have hsqrt : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N:ℝ) := by
    have hsq : ((Nat.sqrt N : ℝ))^2 ≤ (N : ℝ) := by exact_mod_cast (Nat.sqrt_le' N)
    have h0 : 0 ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast (Nat.zero_le (Nat.sqrt N))
    rw [← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt1 : 1 ≤ Real.sqrt (N:ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (le_trans (by norm_num : (1:ℕ) ≤ 3) hN2) : (1:ℝ) ≤ (N:ℝ))
  have hlog : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N:ℝ) := by
    have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlogpow : Real.log ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ Real.log (N:ℝ) := by
      apply Real.log_le_log <;> try positivity
      exact_mod_cast hpow
    have hlogpow' : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N:ℝ) := by
      rw [Nat.cast_pow] at hlogpow
      rw [Real.log_pow] at hlogpow
      exact hlogpow
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have hle : (Nat.log 2 N : ℝ) ≤ Real.log (N:ℝ) / Real.log 2 := (le_div_iff₀ hlog2pos).mpr hlogpow'
    have hdiv : Real.log (N:ℝ) / Real.log 2 ≤ 2 * Real.log (N:ℝ) := by
      rw [div_le_iff₀ hlog2pos]
      nlinarith [Real.log_two_gt_d9]
    exact le_trans hle hdiv
  have hsq2 : (Nat.sqrt N + 1 : ℝ) ≤ 2 * Real.sqrt (N:ℝ) := by nlinarith [hsqrt, hsqrt1]
  have hlog2 : (Nat.log 2 N + 1 : ℝ) ≤ 3 * Real.log (N:ℝ) := by nlinarith [hlog, hL1]
  have hprod : (Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) ≤ (2 * Real.sqrt (N:ℝ)) * (3 * Real.log (N:ℝ)) := by
    have h1 : 0 ≤ (Nat.sqrt N + 1 : ℝ) := by positivity
    have h2 : 0 ≤ (Nat.log 2 N + 1 : ℝ) := by positivity
    nlinarith [mul_le_mul hsq2 hlog2 h2 (by positivity)]
  have hsix : (2 * Real.sqrt (N:ℝ)) * (3 * Real.log (N:ℝ)) ≤ (N:ℝ) / (Real.log (N:ℝ))^4 := by
    have hsqrtN : 6 * (Real.log (N:ℝ))^5 ≤ Real.sqrt (N:ℝ) := by
      have hsq : (6 * (Real.log (N:ℝ))^5)^2 ≤ (N:ℝ) := by nlinarith [hN]
      have h0 : 0 ≤ 6 * (Real.log (N:ℝ))^5 := by positivity
      rw [← Real.sqrt_sq h0]
      exact Real.sqrt_le_sqrt hsq
    have h6 : 6 * Real.sqrt (N:ℝ) * Real.log (N:ℝ) ≤ (N:ℝ) / (Real.log (N:ℝ))^4 := by
      rw [le_div_iff₀ (by positivity : 0 < (Real.log (N:ℝ))^4)]
      calc
        6 * Real.sqrt (N:ℝ) * Real.log (N:ℝ) * (Real.log (N:ℝ))^4 = 6 * Real.sqrt (N:ℝ) * (Real.log (N:ℝ))^5 := by ring
        _ = Real.sqrt (N:ℝ) * (6 * (Real.log (N:ℝ))^5) := by ring
        _ ≤ Real.sqrt (N:ℝ) * Real.sqrt (N:ℝ) := mul_le_mul_of_nonneg_left hsqrtN (Real.sqrt_nonneg (N:ℝ))
        _ = (N:ℝ) := by simpa [pow_two] using (Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ)))
    rwa [show (2 * Real.sqrt (N:ℝ)) * (3 * Real.log (N:ℝ)) = 6 * Real.sqrt (N:ℝ) * Real.log (N:ℝ) by ring]
  exact le_trans hprod hsix


/-- 36(log N)¹⁰ ≤ N (for large N, 1296·20²⁰ ≤ N). -/
lemma log_pow_le_self {N : ℕ} (hN : 1296 * 20^20 ≤ N) :
    36 * (Real.log (N:ℝ))^10 ≤ (N:ℝ) := by
  have hNpos : 0 < (N:ℝ) := by positivity
  have hlog : Real.log (N:ℝ) ≤ 20 * (N:ℝ)^(1/20 : ℝ) := by
    have h1 : Real.log ((N:ℝ)^(1/20 : ℝ)) ≤ (N:ℝ)^(1/20 : ℝ) :=
      Real.log_le_self (Real.rpow_nonneg (le_of_lt hNpos) (1/20 : ℝ))
    rw [Real.log_rpow hNpos (1/20 : ℝ)] at h1
    nlinarith [h1]
  have h0log : 0 ≤ Real.log (N:ℝ) := le_of_lt (Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num : (1:ℕ) < 2) (by omega : 2 ≤ N)) : (1:ℝ) < (N:ℝ)))
  have hpow : (Real.log (N:ℝ))^10 ≤ (20 * (N:ℝ)^(1/20 : ℝ))^10 := pow_le_pow_left₀ h0log hlog 10
  have h20 : 36 * (20 * (N:ℝ)^(1/20 : ℝ))^10 ≤ (N:ℝ) := by
    rw [mul_pow]
    have hrpow : ((N:ℝ)^(1/20 : ℝ))^10 = (N:ℝ)^(1/2 : ℝ) := by
      calc
        ((N:ℝ)^(1/20 : ℝ))^10 = ((N:ℝ)^(1/20 : ℝ))^(10 : ℝ) := (Real.rpow_natCast ((N:ℝ)^(1/20 : ℝ)) 10).symm
        _ = (N:ℝ)^((1/20 : ℝ) * (10 : ℝ)) := by rw [← Real.rpow_mul (le_of_lt hNpos) (1/20 : ℝ) (10 : ℝ)]
        _ = (N:ℝ)^(1/2 : ℝ) := by norm_num
    rw [hrpow]
    have hN' : (36 * 20^10 : ℝ) ≤ (N:ℝ)^(1/2 : ℝ) := by
      have hsq : (36 * 20^10 : ℝ)^2 ≤ (N:ℝ) := by
        exact_mod_cast hN
      have h0 : 0 ≤ (36 * 20^10 : ℝ) := by positivity
      rw [← Real.sqrt_sq h0]
      rw [show (N:ℝ)^(1/2 : ℝ) = Real.sqrt (N:ℝ) by rw [Real.sqrt_eq_rpow]]
      exact Real.sqrt_le_sqrt hsq
    have hsqrt_nonneg : 0 ≤ (N:ℝ)^(1/2 : ℝ) := Real.rpow_nonneg (le_of_lt hNpos) (1/2)
    have hsqN : (N:ℝ)^(1/2 : ℝ) * (N:ℝ)^(1/2 : ℝ) = (N:ℝ) := by
      calc
        (N:ℝ)^(1/2 : ℝ) * (N:ℝ)^(1/2 : ℝ) = ((N:ℝ)^(1/2 : ℝ))^2 := by ring
        _ = ((N:ℝ)^(1/2 : ℝ))^(2 : ℝ) := (Real.rpow_natCast ((N:ℝ)^(1/2 : ℝ)) 2).symm
        _ = (N:ℝ)^((1/2 : ℝ) * (2 : ℝ)) := by rw [← Real.rpow_mul (le_of_lt hNpos) (1/2 : ℝ) (2 : ℝ)]
        _ = (N:ℝ) := by norm_num [Real.rpow_one]
    have hN'' : (36 * 20^10 : ℝ) * (N:ℝ)^(1/2 : ℝ) ≤ (N:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hN' hsqrt_nonneg, hsqN]
    nlinarith [hN'']
  exact le_trans (mul_le_mul_of_nonneg_left hpow (by norm_num : 0 ≤ (36:ℝ))) h20


/-- L2normSq is nonnegative. -/
lemma L2normSq_nonneg (f : ℝ → ℂ) : 0 ≤ L2normSq f := by
  rw [L2normSq_eq_integral_normSq]
  exact intervalIntegral.integral_nonneg (by norm_num : (0:ℝ) ≤ 1) (by intro u hu; exact sq_nonneg (‖f u‖))

/-- E2 norm bound: ‖E2‖² = O(N/L⁴). -/
lemma E2_norm_bound : natBigO (fun N => L2normSq (E2 N)) (fun N => (N:ℝ)/(logN N)^4) := by
  unfold natBigO
  refine ⟨1, (1296 * 20^20 : ℝ), by norm_num, ?_⟩
  intro x hx
  let N := ⌊x⌋₊
  have hN20 : 1296 * 20^20 ≤ N := Nat.le_floor (by exact_mod_cast hx : ((1296 * 20^20 : ℕ) : ℝ) ≤ x)
  have hN3 : 3 ≤ N := by
    have hx3 : (3 : ℝ) ≤ x := le_trans (by norm_num : (3:ℝ) ≤ (1296 * 20^20 : ℝ)) hx
    exact Nat.le_floor (by exact_mod_cast hx3 : ((3 : ℕ) : ℝ) ≤ x)
  have hN1 : 1 < N := by omega
  have hN10 : 36 * (Real.log (N:ℝ))^10 ≤ (N:ℝ) := log_pow_le_self hN20
  have hle : L2normSq (E2 N) ≤ (N:ℝ)/(logN N)^4 := by
    calc
      L2normSq (E2 N) ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
        exact_mod_cast (L2normSq_E2_le N hN1)
      _ ≤ (N:ℝ)/(logN N)^4 := sqrt_log_le_div hN10 hN3
  have hle' : |L2normSq (E2 N)| ≤ |(N:ℝ)/(logN N)^4| := by
    rw [abs_of_nonneg (L2normSq_nonneg (E2 N)), abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/(logN N)^4)]
    exact hle
  simpa [N] using hle'


/-- natBigO version of the E1 norm bound (ℕ/ℝ bridge: ⌈N⌉₊=N aligns sum_weight_sq_expansion). -/
lemma E1_norm_bound_nat : natBigO (fun N => |L2normSq (E1 N) - 2*(N:ℝ)/(logN N)^3|) (fun N => (N:ℝ)/(logN N)^4) := by
  unfold natBigO
  rcases E1_norm_expansion_BigO with ⟨C, x₀, hC, hmain⟩
  refine ⟨C, max (x₀ + 1) 3, by positivity, ?_⟩
  intro x hx
  let N := ⌊x⌋₊
  have hN1 : 1 < N := by
    have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num : (2:ℝ) ≤ 3) (le_trans (le_max_right (x₀ + 1) 3) hx)
    have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx2 : ((2 : ℕ) : ℝ) ≤ x)
    exact lt_of_lt_of_le (by norm_num : 1 < 2) hN2
  have hxN : x₀ ≤ (N:ℝ) := by
    have hNgt : (N:ℝ) > x - 1 := by linarith [Nat.lt_floor_add_one x]
    have hx0 : x₀ + 1 ≤ x := le_trans (le_max_left (x₀ + 1) 3) hx
    linarith [hNgt, hx0]
  have hE1 : L2normSq (E1 N) - 2*(N:ℝ)/(logN N)^3 = (primeCount (N:ℝ) - 2 * chebyshevTheta (N:ℝ) / Real.log (N:ℝ) + (∑ p ∈ (Finset.range (⌈(N:ℝ)⌉₊ + 1)).filter (fun p => p.Prime), (Real.log (p:ℝ))^2) / (Real.log (N:ℝ))^2) - 2*(N:ℝ)/(Real.log (N:ℝ))^3 := by
    rw [L2normSq_E1 N]
    rw [sum_weight_sq_expansion N hN1]
    simp [logN, Nat.ceil_natCast]
  have hgoal : |L2normSq (E1 N) - 2*(N:ℝ)/(logN N)^3| ≤ C * |(N:ℝ)/(logN N)^4| := by
    rw [hE1]
    simpa [logN] using (hmain (N:ℝ) hxN)
  simpa [N] using hgoal


/-- ‖S0‖² = π(N) (Parseval, L² norm of S0 = prime count). -/
lemma L2normSq_S0 (N : ℕ) :
    L2normSq (S0 N) = ((Finset.range (N + 1)).filter (fun p => p.Prime)).card := by
  unfold L2normSq S0
  let s := (Finset.range (N + 1)).filter (fun p => p.Prime)
  have hnorm : ∀ α, (‖(∑ p ∈ s, e (α * (p : ℝ)))‖ ^ 2 : ℂ) = (∑ p ∈ s, e (α * (p : ℝ))) * star (∑ q ∈ s, e (α * (q : ℝ))) := by
    intro α
    rw [← Complex.ofReal_pow]
    rw [← Complex.normSq_eq_norm_sq (∑ p ∈ s, e (α * (p : ℝ)))]
    rw [Complex.normSq_eq_conj_mul_self]
    rw [mul_comm]
    rfl
  have hstar : ∀ α, star (∑ q ∈ s, e (α * (q : ℝ))) = ∑ q ∈ s, e (-(α * (q : ℝ))) := by
    intro α
    simp [map_sum, map_mul, conj_e]
  have hmain : (∫ x in (0 : ℝ)..1, (‖(∑ p ∈ s, e (x * (p : ℝ)))‖ ^ 2 : ℂ)) = ∑ p ∈ s, ((1 : ℂ) * (1 : ℂ)) := by
    rw [show (∫ x in (0 : ℝ)..1, (‖(∑ p ∈ s, e (x * (p : ℝ)))‖ ^ 2 : ℂ)) = integral01 (fun x => (∑ p ∈ s, e (x * (p : ℝ))) * (∑ q ∈ s, e (-(x * (q : ℝ))))) from by
      rw [integral01]
      apply intervalIntegral.integral_congr (fun x hx => by rw [hnorm x, hstar x])]
    simpa [one_mul] using (integral01_parseval s (fun p => (1 : ℂ)) (fun q => (1 : ℂ)))
  rw [show (∫ x in (0 : ℝ)..1, (‖(∑ p ∈ s, e (x * (p : ℝ)))‖ ^ 2 : ℂ)).re = ∑ p ∈ s, (1 : ℝ) from by
    rw [hmain]
    simp]
  simp [s]

/-- Cancellation of the first two orders (Theorem 5.7): `‖E_S‖₂² = 2N/L³ + O(N/L⁴)`. -/
theorem cancellation_first_two_orders (N : ℕ) :
    natBigO (fun N : ℕ => |L2normSq (ES N) - 2 * (N : ℝ) / (logN N) ^ 3|)
         (fun N : ℕ => (N : ℝ) / (logN N) ^ 4) := by
  unfold natBigO
  rcases E1_norm_bound_nat with ⟨C1, x1, hC1, h1⟩
  rcases E2_norm_bound with ⟨C2, x2, hC2, h2⟩
  let x₀ := max (max x1 x2) 2
  refine ⟨C1 + C2, x₀, by positivity, ?_⟩
  intro x hx
  have hx1 : x1 ≤ x := le_trans (le_max_left x1 x2) (le_trans (le_max_left (max x1 x2) 2) hx)
  have hx2 : x2 ≤ x := le_trans (le_max_right x1 x2) (le_trans (le_max_left (max x1 x2) 2) hx)
  have hx2' : (2 : ℝ) ≤ x := le_trans (le_max_right (max x1 x2) 2) hx
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx2' : ((2 : ℕ) : ℝ) ≤ x)
  have hN1 : 1 < ⌊x⌋₊ := lt_of_lt_of_le (by norm_num : 1 < 2) hN2
  have hortho : L2normSq (ES ⌊x⌋₊) = L2normSq (E1 ⌊x⌋₊) + L2normSq (E2 ⌊x⌋₊) := L2normSq_E1_sub_E2 ⌊x⌋₊ hN1
  have htri : |L2normSq (ES ⌊x⌋₊) - 2*(⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^3| ≤ |L2normSq (E1 ⌊x⌋₊) - 2*(⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^3| + L2normSq (E2 ⌊x⌋₊) := by
    rw [hortho]
    have hb : 0 ≤ L2normSq (E2 ⌊x⌋₊) := L2normSq_nonneg (E2 ⌊x⌋₊)
    have hle : |(L2normSq (E1 ⌊x⌋₊) - 2*(⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^3) + L2normSq (E2 ⌊x⌋₊)| ≤ |L2normSq (E1 ⌊x⌋₊) - 2*(⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^3| + L2normSq (E2 ⌊x⌋₊) := by
      simpa [abs_of_nonneg hb] using (abs_add_le (L2normSq (E1 ⌊x⌋₊) - 2*(⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^3) (L2normSq (E2 ⌊x⌋₊)))
    convert hle using 1
    ring
  have hg : 0 ≤ (⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^4 := by positivity
  have h1' : |L2normSq (E1 ⌊x⌋₊) - 2*(⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^3| ≤ C1 * ((⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^4) := by
    simpa [abs_of_nonneg hg] using (h1 x hx1)
  have h2' : L2normSq (E2 ⌊x⌋₊) ≤ C2 * ((⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^4) := by
    simpa [abs_of_nonneg hg, abs_of_nonneg (L2normSq_nonneg (E2 ⌊x⌋₊))] using (h2 x hx2)
  have hsum : |L2normSq (E1 ⌊x⌋₊) - 2*(⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^3| + L2normSq (E2 ⌊x⌋₊) ≤ (C1 + C2) * ((⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^4) := by
    calc
      |L2normSq (E1 ⌊x⌋₊) - 2*(⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^3| + L2normSq (E2 ⌊x⌋₊) ≤ C1 * ((⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^4) + C2 * ((⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^4) := add_le_add h1' h2'
      _ = (C1 + C2) * ((⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^4) := by ring
  have hmain : |L2normSq (ES ⌊x⌋₊) - 2*(⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^3| ≤ (C1 + C2) * ((⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^4) := le_trans htri hsum
  have hmain' : |L2normSq (ES ⌊x⌋₊) - 2*(⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^3| ≤ (C1 + C2) * |(⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^4| := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (⌊x⌋₊:ℝ)/(logN ⌊x⌋₊)^4)]
    exact hmain
  simpa [x₀] using hmain'

/-- Magnitude comparison (Proposition 5.9): `‖E_S‖₂²/‖S₀‖₂² ≍ L⁻²` and `‖E_S‖₂²/‖F‖₂² ≍ L⁻⁴`. -/
theorem magnitude_comparison (N : ℕ) :
    natBigO (fun N : ℕ => L2normSq (ES N) / L2normSq (S0 N))
         (fun N : ℕ => 1 / (logN N) ^ 2) := by
  unfold natBigO
  rcases (cancellation_first_two_orders 0) with ⟨C1, x1, hC1, h1⟩
  rcases pnt_third_order with ⟨C2, x2, hC2, h2⟩
  let x₀ := max (max (x1 + 1) (x2 + 1)) (Real.exp (2 * C2 + C1 + 1) + 2)
  refine ⟨6, x₀, by norm_num, ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_trans (by linarith [Real.exp_pos (2*C2+C1+1)] : (2:ℝ) ≤ Real.exp (2*C2+C1+1) + 2) (le_trans (le_max_right (max (x1+1) (x2+1)) (Real.exp (2*C2+C1+1)+2)) hx))
  have hfloor_gt : (⌊x⌋₊ : ℝ) > x - 1 := by linarith [Nat.lt_floor_add_one x]
  have hx1' : x1 ≤ (⌊x⌋₊ : ℝ) := by
    have h : x1 + 1 ≤ x := le_trans (le_max_left (x1+1) (x2+1)) (le_trans (le_max_left (max (x1+1) (x2+1)) (Real.exp (2*C2+C1+1)+2)) hx)
    linarith [hfloor_gt, h]
  have hx2' : x2 ≤ (⌊x⌋₊ : ℝ) := by
    have h : x2 + 1 ≤ x := le_trans (le_max_right (x1+1) (x2+1)) (le_trans (le_max_left (max (x1+1) (x2+1)) (Real.exp (2*C2+C1+1)+2)) hx)
    linarith [hfloor_gt, h]
  have hN3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by
    have he : (1 : ℝ) ≤ Real.exp (2*C2+C1+1) := Real.one_le_exp (by linarith [hC1, hC2] : (0:ℝ) ≤ 2*C2+C1+1)
    have h3 : (3 : ℝ) ≤ Real.exp (2*C2+C1+1) + 2 := by linarith [he]
    have hx3 : Real.exp (2*C2+C1+1) + 2 ≤ x := le_trans (le_max_right (max (x1+1) (x2+1)) (Real.exp (2*C2+C1+1)+2)) hx
    exact_mod_cast (le_trans h3 hx3) : ((3 : ℕ) : ℝ) ≤ x)
  have hN1 : 1 < ⌊x⌋₊ := lt_of_lt_of_le (by norm_num : 1 < 3) hN3
  have hL : 0 < logN ⌊x⌋₊ := Real.log_pos (by exact_mod_cast hN1 : (1:ℝ) < (⌊x⌋₊:ℝ))
  have hL1 : 1 ≤ logN ⌊x⌋₊ := by
    have h3 : Real.exp 1 < (3 : ℝ) := Real.exp_one_lt_three
    have hN3' : Real.exp 1 < (⌊x⌋₊:ℝ) := lt_of_lt_of_le h3 (by exact_mod_cast hN3 : (3:ℝ) ≤ (⌊x⌋₊:ℝ))
    have hlog : Real.log (Real.exp 1) < Real.log (⌊x⌋₊:ℝ) := Real.log_lt_log (Real.exp_pos 1) hN3'
    rw [Real.log_exp] at hlog
    exact le_of_lt (by simpa [logN] using hlog)
  have hNgt : Real.exp (2 * C2 + C1 + 1) < (⌊x⌋₊ : ℝ) := by
    have hx3 : Real.exp (2*C2+C1+1) + 2 ≤ x := le_trans (le_max_right (max (x1+1) (x2+1)) (Real.exp (2*C2+C1+1)+2)) hx
    linarith [hfloor_gt, hx3]
  have hLbig : 2 * C2 + C1 + 1 < logN ⌊x⌋₊ := by
    have hlog : Real.log (Real.exp (2*C2+C1+1)) < Real.log (⌊x⌋₊:ℝ) := Real.log_lt_log (Real.exp_pos (2*C2+C1+1)) hNgt
    simpa [Real.log_exp, logN] using hlog
  have hLC1 : C1 ≤ logN ⌊x⌋₊ := le_of_lt (by linarith [hLbig])
  have hL3 : 2 * C2 ≤ (logN ⌊x⌋₊)^3 := by
    have h2C : 2 * C2 ≤ logN ⌊x⌋₊ := le_of_lt (by linarith [hLbig])
    have hpow : logN ⌊x⌋₊ ≤ (logN ⌊x⌋₊)^3 := by
      simpa [pow_succ, mul_assoc] using (mul_le_mul_of_nonneg_left (one_le_pow₀ hL1 (n := 2)) (le_of_lt hL))
    exact le_trans h2C hpow
  have hg4 : 0 ≤ ↑⌊x⌋₊/logN ⌊x⌋₊^4 := div_nonneg (by exact_mod_cast (Nat.zero_le ⌊x⌋₊) : (0:ℝ) ≤ ↑⌊x⌋₊) (by positivity : 0 ≤ (logN ⌊x⌋₊)^4)
  have h1' : |L2normSq (ES ⌊x⌋₊) - 2*↑⌊x⌋₊/logN ⌊x⌋₊^3| ≤ C1 * (↑⌊x⌋₊/logN ⌊x⌋₊^4) := by
    simpa [abs_of_nonneg hg4] using (h1 x (le_trans hx1' (Nat.floor_le (le_of_lt hxpos))))
  have hES : L2normSq (ES ⌊x⌋₊) ≤ 3 * (↑⌊x⌋₊/logN ⌊x⌋₊^3) := by
    have hle : L2normSq (ES ⌊x⌋₊) ≤ 2*↑⌊x⌋₊/logN ⌊x⌋₊^3 + C1 * (↑⌊x⌋₊/logN ⌊x⌋₊^4) := by
      nlinarith [h1', le_abs_self (L2normSq (ES ⌊x⌋₊) - 2*↑⌊x⌋₊/logN ⌊x⌋₊^3)]
    have hC1N : C1 * (↑⌊x⌋₊/logN ⌊x⌋₊^4) ≤ ↑⌊x⌋₊/logN ⌊x⌋₊^3 := by
      field_simp [ne_of_gt hL]
      nlinarith [mul_le_mul_of_nonneg_left hLC1 (by exact_mod_cast (Nat.zero_le ⌊x⌋₊) : (0:ℝ) ≤ ↑⌊x⌋₊)]
    calc
      L2normSq (ES ⌊x⌋₊) ≤ 2*↑⌊x⌋₊/logN ⌊x⌋₊^3 + C1 * (↑⌊x⌋₊/logN ⌊x⌋₊^4) := hle
      _ ≤ 2*↑⌊x⌋₊/logN ⌊x⌋₊^3 + ↑⌊x⌋₊/logN ⌊x⌋₊^3 := by nlinarith [hC1N]
      _ = 3 * (↑⌊x⌋₊/logN ⌊x⌋₊^3) := by ring
  have h2' : |primeCount ↑⌊x⌋₊ - (↑⌊x⌋₊/logN ⌊x⌋₊ + ↑⌊x⌋₊/(logN ⌊x⌋₊)^2 + 2*↑⌊x⌋₊/(logN ⌊x⌋₊)^3)| ≤ C2 * (↑⌊x⌋₊/logN ⌊x⌋₊^4) := by
    have hg : 0 ≤ ↑⌊x⌋₊/Real.log ↑⌊x⌋₊^4 := by simpa [logN] using hg4
    simpa [logN, abs_of_nonneg hg] using (h2 (↑⌊x⌋₊) hx2')
  have hS0 : ↑⌊x⌋₊/(2 * logN ⌊x⌋₊) ≤ L2normSq (S0 ⌊x⌋₊) := by
    have hcard : primeCount (⌊x⌋₊:ℝ) = L2normSq (S0 ⌊x⌋₊) := by
      rw [L2normSq_S0]
      unfold primeCount
      simp
      congr 1
      apply Finset.ext
      intro n
      by_cases h : n ∈ Finset.range (⌊x⌋₊ + 1)
      · have hn : n ≤ ⌊x⌋₊ := Nat.le_of_lt_succ (by simpa using h)
        simp [h, hn]
      · simp [h]
    rw [← hcard]
    have hπ : ↑⌊x⌋₊/logN ⌊x⌋₊ - C2 * (↑⌊x⌋₊/logN ⌊x⌋₊^4) ≤ primeCount ↑⌊x⌋₊ := by
      have hgt : primeCount ↑⌊x⌋₊ - (↑⌊x⌋₊/logN ⌊x⌋₊ + ↑⌊x⌋₊/(logN ⌊x⌋₊)^2 + 2*↑⌊x⌋₊/(logN ⌊x⌋₊)^3) ≥ - (C2 * (↑⌊x⌋₊/logN ⌊x⌋₊^4)) := by
        exact (abs_le.mp h2').1
      have hnonneg : 0 ≤ ↑⌊x⌋₊/(logN ⌊x⌋₊)^2 + 2*↑⌊x⌋₊/(logN ⌊x⌋₊)^3 := by positivity
      nlinarith [hgt, hnonneg]
    have hle : ↑⌊x⌋₊/(2 * logN ⌊x⌋₊) ≤ ↑⌊x⌋₊/logN ⌊x⌋₊ - C2 * (↑⌊x⌋₊/logN ⌊x⌋₊^4) := by
      field_simp [ne_of_gt hL]
      nlinarith [mul_le_mul_of_nonneg_left hL3 (by exact_mod_cast (Nat.zero_le ⌊x⌋₊) : (0:ℝ) ≤ ↑⌊x⌋₊)]
    exact le_trans hle hπ
  have hle : L2normSq (ES ⌊x⌋₊) / L2normSq (S0 ⌊x⌋₊) ≤ 6 / (logN ⌊x⌋₊)^2 := by
    have hdiv : (3 * (↑⌊x⌋₊/logN ⌊x⌋₊^3)) / (↑⌊x⌋₊/(2 * logN ⌊x⌋₊)) = 6 / (logN ⌊x⌋₊)^2 := by
      field_simp [ne_of_gt hL]
      ring
    calc
      L2normSq (ES ⌊x⌋₊) / L2normSq (S0 ⌊x⌋₊) ≤ (3 * (↑⌊x⌋₊/logN ⌊x⌋₊^3)) / (↑⌊x⌋₊/(2 * logN ⌊x⌋₊)) := by
        exact div_le_div₀ (by positivity : 0 ≤ 3 * (↑⌊x⌋₊/logN ⌊x⌋₊^3)) hES (by positivity : 0 < ↑⌊x⌋₊/(2 * logN ⌊x⌋₊)) hS0
      _ = 6 / (logN ⌊x⌋₊)^2 := hdiv
  have hle' : |L2normSq (ES ⌊x⌋₊) / L2normSq (S0 ⌊x⌋₊)| ≤ 6 * |1 / (logN ⌊x⌋₊)^2| := by
    have hS0pos : 0 < ↑⌊x⌋₊/(2 * logN ⌊x⌋₊) := div_pos (by exact_mod_cast (by omega : 0 < ⌊x⌋₊) : (0:ℝ) < ↑⌊x⌋₊) (by positivity : 0 < 2 * logN ⌊x⌋₊)
    have hpos1 : 0 ≤ L2normSq (ES ⌊x⌋₊) / L2normSq (S0 ⌊x⌋₊) := div_nonneg (L2normSq_nonneg (ES ⌊x⌋₊)) (le_of_lt (by nlinarith [hS0, hS0pos] : 0 < L2normSq (S0 ⌊x⌋₊)))
    have hpos2 : 0 ≤ 1 / (logN ⌊x⌋₊)^2 := by positivity
    rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
    simpa [one_mul, div_eq_mul_inv] using hle
  simpa [x₀] using hle'

/-- Uniqueness of the weight design (Proposition 5.10): for the weight `c_p = 1 − α·log p/L`,
    the vanishing of the first two orders forces `α = 1`. -/
theorem weight_design_uniqueness (α : ℝ) (h : (α - 1) ^ 2 = 0) : α = 1 := by
  have h0 : α - 1 = 0 := sq_eq_zero_iff.mp h
  linarith

/-- `isPrimePowerGE2 n` (a prime power `p^k` with `k ≥ 2`) implies `IsPrimePow n`. -/
lemma isPrimePowerGE2_isPrimePow (n : ℕ) (h : isPrimePowerGE2 n) : IsPrimePow n := by
  rw [isPrimePow_def]
  rcases h.2.2 with ⟨k, hkpos, hkeq⟩
  exact ⟨Nat.minFac n, k, (Nat.minFac_prime (ne_of_gt h.1)).prime, hkpos, hkeq⟩

/-- If `n` is neither prime nor a higher prime power, then `¬ IsPrimePow n`. -/
lemma not_isPrimePow_of_not_prime_not_GE2 (n : ℕ) (hpr : ¬n.Prime) (hge2 : ¬isPrimePowerGE2 n) : ¬IsPrimePow n := by
  intro h
  rw [isPrimePow_def] at h
  rcases h with ⟨p, k, hp, hkpos, hkeq⟩
  have hpnat : Nat.Prime p := hp.nat_prime
  have hn_gt1 : 1 < n := by
    rw [← hkeq]
    exact Nat.one_lt_pow (ne_of_gt hkpos) hpnat.one_lt
  have hmin_eq_p : Nat.minFac n = p := by
    have hmin_dvd : Nat.minFac n ∣ p ^ k := by
      rw [hkeq]
      exact Nat.minFac_dvd n
    have hmin_dvd_p : Nat.minFac n ∣ p := (Nat.minFac_prime (ne_of_gt hn_gt1)).dvd_of_dvd_pow hmin_dvd
    exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime (ne_of_gt hn_gt1)) hpnat).mp hmin_dvd_p
  have hkeq' : (Nat.minFac n) ^ k = n := by
    rw [hmin_eq_p, hkeq]
  have hsplit := prime_or_isPrimePowerGE2_of_power n hn_gt1 ⟨k, hkpos, hkeq'⟩
  rcases hsplit with hp' | hp2'
  · exact hpr hp'
  · exact hge2 hp2'

/-- Our `vonMangoldt` agrees with mathlib's `ArithmeticFunction.vonMangoldt` (`Λ`). -/
lemma vonMangoldt_eq_arithmetic (n : ℕ) :
    vonMangoldt n = (ArithmeticFunction.vonMangoldt n : ℝ) := by
  rw [ArithmeticFunction.vonMangoldt_apply, vonMangoldt_eq]
  by_cases hpr : n.Prime
  · rw [if_pos hpr, if_pos (hpr.prime.isPrimePow)]
    have hmin : Nat.minFac n = n := hpr.minFac_eq
    simp [hmin]
  · rw [if_neg hpr]
    by_cases hge2 : isPrimePowerGE2 n
    · rw [if_pos hge2, if_pos (isPrimePowerGE2_isPrimePow n hge2)]
    · rw [if_neg hge2, if_neg (not_isPrimePow_of_not_prime_not_GE2 n hpr hge2)]

end
