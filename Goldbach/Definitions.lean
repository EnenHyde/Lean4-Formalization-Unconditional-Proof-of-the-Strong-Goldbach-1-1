import Mathlib

/-!
# Core objects of the Strong Goldbach Conjecture

Objects of Chapters 2, 4, 5 and 7 of *An Unconditional Proof of the Strong
Goldbach Conjecture 1+1*. Definitions only; proofs live in later files.

All objects that have a concrete construction in the paper are *defined*
(`def`); any object still awaiting formalization is left as a `def` placeholder
(not an axiom, so `#print axioms` stays clean).
-/

open scoped BigOperators
open Complex
open Classical

noncomputable section

/-- The number of representations of `N` as a sum of two primes (ordered pairs `(p,q)`). -/
def goldbachReps (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter fun p => p.Prime ∧ (N - p).Prime).card

/-- `L = log N`, as a real number. -/
def logN (N : ℕ) : ℝ := Real.log (N : ℝ)

/-- `e(x) = e^{2π i x}`. -/
def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- The von Mangoldt function: `Λ n = log p` if `n = p^k` for a prime `p`, `k ≥ 1`, else `0`. -/
def vonMangoldt (n : ℕ) : ℝ :=
  if n ≤ 1 then 0
  else
    let p := Nat.minFac n
    if ∃ k : ℕ, 0 < k ∧ p ^ k = n then Real.log (p : ℝ) else 0
/-- Λ(1) = 0. -/
lemma vonMangoldt_one : vonMangoldt 1 = 0 := by
  unfold vonMangoldt
  simp

/-- Λ(0) = 0. -/
lemma vonMangoldt_zero : vonMangoldt 0 = 0 := by
  unfold vonMangoldt
  simp

/-- Λ(p) = log p (prime). -/
lemma vonMangoldt_prime (p : ℕ) (hp : p.Prime) : vonMangoldt p = Real.log (p : ℝ) := by
  unfold vonMangoldt
  have hp1 : ¬ p ≤ 1 := by have h2 : 2 ≤ p := hp.two_le; omega
  simp [hp1]
  have hmin : Nat.minFac p = p := by
    have hdvd : Nat.minFac p ∣ p := Nat.minFac_dvd p
    have hmp := (Nat.prime_def.mp hp).2 (Nat.minFac p) hdvd
    rcases hmp with h1 | hp_eq
    · have hprime := Nat.minFac_prime (by omega : p ≠ 1)
      have hge2 : 2 ≤ Nat.minFac p := hprime.two_le
      omega
    · exact hp_eq
  rw [hmin]
  have hk : ∃ k : ℕ, 0 < k ∧ p ^ k = p := ⟨1, by omega, by simp⟩
  simp [hk]

/-- Not a prime power ⟹ Λ(n) = 0 (n > 1). -/



lemma vonMangoldt_eq_zero_of_not_prime_pow {n : ℕ} (hn : 1 < n) (h : ¬ ∃ k : ℕ, 0 < k ∧ (Nat.minFac n) ^ k = n) : vonMangoldt n = 0 := by
  unfold vonMangoldt
  simp [show ¬ n ≤ 1 from by omega, h]

/-- Λ(p^k) = log p (p prime, k ≥ 1, von Mangoldt prime-power value). -/
lemma vonMangoldt_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    vonMangoldt (p^k) = Real.log (p : ℝ) := by
  unfold vonMangoldt
  have hpk1 : ¬ p ^ k ≤ 1 := by
    intro h
    have hgt : 1 < p ^ k := Nat.one_lt_pow (Nat.ne_of_gt hk) hp.one_lt
    omega
  simp [hpk1]
  have hmin : Nat.minFac (p^k) = p := by
    have hprime : (Nat.minFac (p^k)).Prime := Nat.minFac_prime (by
      intro h1
      have hgt : 1 < p ^ k := Nat.one_lt_pow (Nat.ne_of_gt hk) hp.one_lt
      omega)
    have hdvd : Nat.minFac (p^k) ∣ p^k := Nat.minFac_dvd (p^k)
    have hdp : Nat.minFac (p^k) ∣ p := Nat.Prime.dvd_of_dvd_pow hprime hdvd
    rcases (Nat.dvd_prime hp).mp hdp with h1 | hp'
    · exfalso; exact hprime.ne_one h1
    · exact hp'
  rw [hmin]
  have hk' : ∃ k' : ℕ, 0 < k' ∧ p ^ k' = p ^ k := ⟨k, hk, rfl⟩
  simp [hk']
/-- Nat.log p N · log p ≤ log N (p ≥ 2, N > 0, prime-power count bound). -/
lemma natLog_mul_log_le (p N : ℕ) (hp : 2 ≤ p) (hN : 0 < N) :
    (Nat.log p N : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
  have hpow : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega : N ≠ 0)
  have hlog : Real.log ((p : ℝ) ^ Nat.log p N) ≤ Real.log (N : ℝ) := by
    rw [show (p : ℝ) ^ Nat.log p N = (p ^ Nat.log p N : ℕ) from by rw [Nat.cast_pow]]
    apply Real.log_le_log
    · positivity
    · exact_mod_cast hpow
  rw [Real.log_pow (p : ℝ) (Nat.log p N)] at hlog
  exact hlog

/-- Λ(n) ≤ log n (von Mangoldt upper bound). -/
lemma vonMangoldt_le_log (n : ℕ) : vonMangoldt n ≤ Real.log (n : ℝ) := by
  unfold vonMangoldt
  by_cases hn : n ≤ 1
  · have hn0 : n = 0 ∨ n = 1 := by omega
    rcases hn0 with rfl | rfl
    · simp
    · simp
  · simp [hn]
    split_ifs with hk
    · have hp_le : Nat.minFac n ≤ n := Nat.minFac_le (by omega : 0 < n)
      exact Real.log_le_log (by exact_mod_cast (Nat.minFac_pos n) : 0 < (Nat.minFac n : ℝ)) (by exact_mod_cast hp_le : (Nat.minFac n : ℝ) ≤ (n : ℝ))
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))

/-- 0 ≤ Λ(n) (von Mangoldt nonnegative). -/
lemma vonMangoldt_nonneg (n : ℕ) : 0 ≤ vonMangoldt n := by
  unfold vonMangoldt
  by_cases hn : n ≤ 1
  · simp [hn]
  · simp [hn]
    split_ifs with hk
    · have hp : 1 ≤ Nat.minFac n := Nat.succ_le_iff.mpr (Nat.minFac_pos n)
      exact Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ (Nat.minFac n : ℝ))
    · simp




/-- The prime exponential sum `S₀(α) = ∑_{p ≤ N} e(pα)`. -/
def S0 (N : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), e (α * (p : ℝ))

/-- The von Mangoldt exponential sum `F(α) = ∑_{n ≤ N} Λ(n) e(nα)`. -/
def F (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (α * (n : ℝ))

/-- The weight `ρ_p = log(N/p)/log N` (Chapter 5). -/
def weight (N : ℕ) (p : ℕ) : ℝ :=
  Real.log ((N : ℝ) / (p : ℝ)) / Real.log (N : ℝ)
/-- weight N N = 0 (log(N/N) = log 1 = 0). -/
lemma weight_self (N : ℕ) (hN : 1 < N) : weight N N = 0 := by
  unfold weight
  rw [div_self (show (N : ℝ) ≠ 0 from by positivity)]
  simp

/-- weight N p = 1 − log p/log N (log-difference form). -/
lemma weight_alt (N p : ℕ) (hN : 1 < N) (hp : 0 < p) : weight N p = 1 - Real.log (p : ℝ) / Real.log (N : ℝ) := by
  unfold weight
  rw [Real.log_div (show (N : ℝ) ≠ 0 from by positivity) (show (p : ℝ) ≠ 0 from by exact_mod_cast (ne_of_gt hp))]
  field_simp [ne_of_gt (Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N))]

/-- weight N 1 = 1 (log(N/1)/log N = 1). -/
lemma weight_one (N : ℕ) (hN : 1 < N) : weight N 1 = 1 := by
  unfold weight
  push_cast
  rw [div_one]
  rw [div_self (ne_of_gt (Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)))]

/-- p ≤ q → weight N q ≤ weight N p (weight is antitone). -/
lemma weight_antitone (N p q : ℕ) (hN : 1 < N) (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) : weight N q ≤ weight N p := by
  unfold weight
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)
  have hNq : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) / (p : ℝ) := by
    exact div_le_div_of_nonneg_left (by positivity : 0 ≤ (N : ℝ)) (by exact_mod_cast hp : 0 < (p : ℝ)) (by exact_mod_cast hpq : (p : ℝ) ≤ (q : ℝ))
  have hlog : Real.log ((N : ℝ) / (q : ℝ)) ≤ Real.log ((N : ℝ) / (p : ℝ)) := Real.log_le_log (by positivity : 0 < (N : ℝ) / (q : ℝ)) hNq
  exact div_le_div_of_nonneg_right hlog (le_of_lt hlogN)

/-- weight N p ≤ 1 (log(N/p) ≤ log N). -/
lemma weight_le_one (N p : ℕ) (hN : 1 < N) (hp : 0 < p) : weight N p ≤ 1 := by
  unfold weight
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)
  have hNp : (N : ℝ) / (p : ℝ) ≤ (N : ℝ) := by
    exact div_le_self (by positivity : 0 ≤ (N : ℝ)) (by exact_mod_cast hp : (1 : ℝ) ≤ (p : ℝ))
  have hlog : Real.log ((N : ℝ) / (p : ℝ)) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity : 0 < (N : ℝ) / (p : ℝ)) hNp
  rw [div_le_one hlogN]
  exact hlog

/-- 0 ≤ weight N p (p ≤ N, N > 1). -/
lemma weight_nonneg (N p : ℕ) (hN : 1 < N) (hp : 0 < p) (hpN : p ≤ N) : 0 ≤ weight N p := by
  unfold weight
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)
  have hNp : 1 ≤ (N : ℝ) / (p : ℝ) := by
    rw [one_le_div (by exact_mod_cast hp : 0 < (p : ℝ))]
    exact_mod_cast hpN
  have hlogNp : 0 ≤ Real.log ((N : ℝ) / (p : ℝ)) := Real.log_nonneg hNp
  exact div_nonneg hlogNp (le_of_lt hlogN)




/-- `E₁(α) = ∑_{p ≤ N} ρ_p e(pα)`. -/
def E1 (N : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), (weight N p : ℂ) * e (α * (p : ℝ))

/-- Predicate: `n` is a prime power `p^k` with `k ≥ 2` (i.e. a prime power but not a prime). -/
def isPrimePowerGE2 (n : ℕ) : Prop :=
  1 < n ∧ n ≠ Nat.minFac n ∧ ∃ k : ℕ, 0 < k ∧ (Nat.minFac n) ^ k = n

/-- `E₂(α) = (1/L) ∑_{k≥2} ∑_{p^k≤N} log p · e(p^k α)` (Chapter 5). -/
def E2 (N : ℕ) (α : ℝ) : ℂ :=
  (1 / (logN N : ℂ)) *
    ∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
      (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))

/-- `E_S = E₁ - E₂`. -/
def ES (N : ℕ) (α : ℝ) : ℂ := E1 N α - E2 N α

/-- The twin prime constant `C₂ = ∏_{p > 2} (1 - 1/(p-1)²)`. (Infinite product; to be formalized.) -/
def twinPrimeConst : ℝ :=
  tprod (fun p : Nat.Primes => if 2 < (p : ℕ) then (1 - 1 / (((p : ℕ) : ℝ) - 1)^2) else 1)

/-- The singular series `𝔖(N) = 2 C₂ ∏_{p | N, p > 2} (p-1)/(p-2)` (Definition 10.1; the Euler-product form). -/
def singularSeries (N : ℕ) : ℝ :=
  2 * twinPrimeConst *
    (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), ((p - 1) / (p - 2) : ℝ))
    * (if 2 ∣ N then (1 : ℝ) else 0)

/-- The major-arc cutoff `P = e^{L^{1/4}}` (Chapter 7, Definition 7.1). -/
def arcCutoff (N : ℕ) : ℝ := Real.exp ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4))

/-- `Q = N / P` (Chapter 7, Definition 7.1). -/
def arcScale (N : ℕ) : ℝ := (N : ℝ) / arcCutoff N

/-- The arc half-width `Δ_q = 1/(q Q)` (Chapter 7, Definition 7.1). -/
def arcHalfWidth (N : ℕ) (q : ℕ) : ℝ := 1 / ((q : ℝ) * arcScale N)

/-- Distance from `x` to the nearest integer (`‖x‖`). -/
def distToInteger (x : ℝ) : ℝ :=
  min (x - (Int.floor x : ℝ)) ((Int.ceil x : ℝ) - x)

lemma distToInteger_zero : distToInteger 0 = 0 := by
  unfold distToInteger
  simp

lemma distToInteger_eq_self (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : distToInteger x = x := by
  unfold distToInteger
  by_cases hx : x = 0
  · subst hx; simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    have hf : Int.floor x = 0 := by
      rw [Int.floor_eq_iff]
      constructor
      · norm_num; exact hx0
      · norm_num; linarith
    have hc : Int.ceil x = 1 := by
      rw [Int.ceil_eq_iff]
      constructor
      · norm_num; linarith
      · norm_num; linarith
    rw [show (Int.floor x : ℝ) = 0 from by exact_mod_cast hf]
    rw [show (Int.ceil x : ℝ) = 1 from by exact_mod_cast hc]
    norm_num
    linarith

/-- The major arcs `𝔐 = ⋃_{1≤q≤P} ⋃_{0≤a<q, (a,q)=1} ([a/q - Δ_q, a/q + Δ_q] ∩ [0,1])` (Definition 7.2, on the circle [0,1]). -/
def majorArcs (N : ℕ) : Set ℝ :=
  {x | 0 ≤ x ∧ x ≤ 1 ∧ ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ arcCutoff N ∧
      ∃ a : ℕ, a < q ∧ Nat.Coprime a q ∧
        distToInteger (x - (a : ℝ) / (q : ℝ)) ≤ arcHalfWidth N q}

/-- The minor arcs `𝔪 = [0,1] \ 𝔐` (Definition 7.2). -/
def minorArcs (N : ℕ) : Set ℝ :=
  {x | 0 ≤ x ∧ x ≤ 1} \ majorArcs N

/-- The Möbius function `μ(n)` (= 0 unless n is squarefree, `(−1)^k` for k distinct primes). -/
def moebius (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ)
/-- μ(ab) = μ(a)μ(b) (gcd(a,b)=1, Möbius multiplicativity, Hölder input). -/
lemma moebius_mul (a b : ℕ) (h : Nat.Coprime a b) : moebius (a*b) = moebius a * moebius b := by
  unfold moebius
  by_cases ha : a = 0
  · subst a; simp
  by_cases hb : b = 0
  · subst b; simp
  simp [ArithmeticFunction.moebius, Nat.squarefree_mul h]
  by_cases hsa : Squarefree a
  · by_cases hsb : Squarefree b
    · simp [hsa, hsb, ArithmeticFunction.cardFactors_mul ha hb]
      rw [pow_add]
    · simp [hsb]
  · simp [hsa]

/-- μ(1) = 1. -/
lemma moebius_one : moebius 1 = 1 := by
  unfold moebius
  exact_mod_cast ArithmeticFunction.moebius_apply_one

/-- μ(p) = −1 (prime). -/
lemma moebius_prime (p : ℕ) (hp : p.Prime) : moebius p = -1 := by
  unfold moebius
  exact_mod_cast (ArithmeticFunction.moebius_apply_prime hp)

/-- |μ(n)| ≤ 1 (Möbius function bounded). -/


lemma moebius_abs_le_one (n : ℕ) : |moebius n| ≤ 1 := by
  unfold moebius
  by_cases hsq : Squarefree n
  · simp [ArithmeticFunction.moebius, hsq]
  · simp [ArithmeticFunction.moebius, hsq]
/-- Not squarefree ⟹ μ(n) = 0. -/
lemma moebius_eq_zero_of_not_squarefree {n : ℕ} (h : ¬ Squarefree n) : moebius n = 0 := by
  unfold moebius
  simp [ArithmeticFunction.moebius, h]

/-- μ(p·e) = −μ(e) (p prime, p∤e, Möbius prime elimination). -/
lemma moebius_mul_prime {p e : ℕ} (hp : p.Prime) (h : ¬ p ∣ e) : moebius (p * e) = -moebius e := by
  have hc : p.Coprime e := (hp.coprime_iff_not_dvd).mpr h
  rw [moebius_mul p e hc, moebius_prime p hp]
  ring

/-- μ(p·e) = 0 (p prime, p∣e, squarefree elimination). -/
lemma moebius_dvd_prime {p e : ℕ} (hp : p.Prime) (h : p ∣ e) : moebius (p * e) = 0 := by
  rcases h with ⟨f, rfl⟩
  apply moebius_eq_zero_of_not_squarefree
  intro hsq
  have hpx : p * p ∣ p * (p * f) := by
    rw [← mul_assoc]
    exact dvd_mul_right (p * p) f
  have hunit : IsUnit p := hsq p hpx
  have hp1 : p = 1 := Nat.isUnit_iff.mp hunit
  exact hp.ne_one hp1

/-- Divisors of p·m decompose into the (p∤·) part ∪ the (p·) part (p prime, disjoint). -/
lemma divisors_p_mul (p m : ℕ) (hp : p.Prime) :
    (p*m).divisors = (m.divisors.filter (fun d => ¬ p ∣ d)) ∪ (m.divisors.image (fun e => p * e)) := by
  ext d
  constructor
  · intro hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_union]
    by_cases hpd : p ∣ d
    · right
      rcases hpd with ⟨e, rfl⟩
      rw [Finset.mem_image]
      refine ⟨e, ?_, rfl⟩
      rw [Nat.mem_divisors]
      refine ⟨?_, ?_⟩
      · exact Nat.dvd_of_mul_dvd_mul_left hp.pos hd.1
      · intro hm0
        exact hd.2 (by rw [hm0, mul_zero])
    · left
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, ?_⟩, hpd⟩
      · exact Nat.Coprime.dvd_of_dvd_mul_left ((hp.coprime_iff_not_dvd).mpr hpd).symm hd.1
      · intro hm0
        exact hd.2 (by rw [hm0, mul_zero])
  · intro hd
    rw [Nat.mem_divisors]
    rw [Finset.mem_union] at hd
    rcases hd with hd | hd
    · rw [Finset.mem_filter] at hd
      rcases hd with ⟨hdm, hpd⟩
      rw [Nat.mem_divisors] at hdm
      refine ⟨?_, ?_⟩
      · exact Nat.dvd_trans hdm.1 (dvd_mul_left m p)
      · exact mul_ne_zero hp.ne_zero hdm.2
    · rw [Finset.mem_image] at hd
      rcases hd with ⟨e, hem, hde⟩
      rw [Nat.mem_divisors] at hem
      refine ⟨?_, ?_⟩
      · rw [← hde]
        exact Nat.mul_dvd_mul_left p hem.1
      · exact mul_ne_zero hp.ne_zero hem.2

/-- Möbius sum: ∑_{d|n} μ(d) = [n=1]. -/
lemma sum_moebius (n : ℕ) : ∑ d ∈ n.divisors, moebius d = (if n = 1 then 1 else 0 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 1
    · subst n; simp [moebius_one]
    · by_cases hn0 : n = 0
      · subst n; simp
      · rcases Nat.exists_prime_and_dvd hn with ⟨p, hp, hpdvd⟩
        rcases hpdvd with ⟨m, rfl⟩
        have hmpos : 0 < m := Nat.pos_of_ne_zero (by
          intro hm0
          have : p * m = 0 := by rw [hm0, mul_zero]
          exact hn0 this)
        have hnm : p * m ≠ 1 := by
          have hpge : 2 ≤ p := hp.two_le
          have hmge : 1 ≤ m := Nat.succ_le_iff.mpr hmpos
          omega
        simp [hnm]
        have hdisj : Disjoint (m.divisors.filter (fun d => ¬ p ∣ d)) (m.divisors.image (fun e => p * e)) := by
          rw [Finset.disjoint_left]
          intro d hd1 hd2
          rw [Finset.mem_filter] at hd1
          rw [Finset.mem_image] at hd2
          rcases hd2 with ⟨e, he, hde⟩
          rw [← hde] at hd1
          exact hd1.2 (dvd_mul_right p e)
        rw [divisors_p_mul p m hp]
        rw [Finset.sum_union hdisj]
        rw [Finset.sum_image (by intro e₁ he₁ e₂ he₂ h; exact Nat.mul_left_cancel hp.pos h)]
        have hsum2 : (∑ e ∈ m.divisors, moebius (p * e)) = - (∑ e ∈ (m.divisors.filter (fun d => ¬ p ∣ d)), moebius e) := by
          calc
            ∑ e ∈ m.divisors, moebius (p * e)
              = ∑ e ∈ m.divisors, (if p ∣ e then 0 else -moebius e) := by
                  refine Finset.sum_congr rfl (fun e he => ?_)
                  by_cases hpe : p ∣ e
                  · rw [moebius_dvd_prime hp hpe, if_pos hpe]
                  · rw [moebius_mul_prime hp hpe, if_neg hpe]
            _ = ∑ e ∈ m.divisors, -(if ¬ p ∣ e then moebius e else 0) := by
                  refine Finset.sum_congr rfl (fun e he => ?_)
                  by_cases hpe : p ∣ e
                  · simp [hpe]
                  · simp [hpe]
            _ = -(∑ e ∈ m.divisors, (if ¬ p ∣ e then moebius e else 0)) := by
                  rw [Finset.sum_neg_distrib]
            _ = -(∑ e ∈ (m.divisors.filter (fun d => ¬ p ∣ d)), moebius e) := by
                  rw [Finset.sum_filter (fun d => ¬ p ∣ d) (fun e => moebius e)]
        rw [hsum2]
        ring

/-- μ(n)² = 1 ↔ Squarefree n (Möbius squarefree characterization). -/
lemma moebius_sq_eq_one_iff_squarefree (n : ℕ) : moebius n ^ 2 = 1 ↔ Squarefree n := by
  constructor
  · intro h
    by_contra hsq
    have h0 : moebius n = 0 := moebius_eq_zero_of_not_squarefree hsq
    rw [h0] at h
    norm_num at h
  · intro hsq
    unfold moebius
    simp [ArithmeticFunction.moebius, hsq]
    by_cases hk : Even (ArithmeticFunction.cardFactors n)
    · exact Or.inl (Even.neg_one_pow hk)
    · exact Or.inr (Odd.neg_one_pow (Nat.not_even_iff_odd.mp hk))

/-- μ(n)² ≤ 1 (Möbius square bounded). -/
lemma moebius_sq_le_one (n : ℕ) : moebius n ^ 2 ≤ 1 := by
  have h := moebius_abs_le_one n
  rw [← sq_abs]
  have h2 : |moebius n| ^ 2 ≤ 1 ^ 2 := by
    exact pow_le_pow_left₀ (abs_nonneg (moebius n)) h 2
  nlinarith [h2]

/-- 0 ≤ μ(n)². -/
lemma moebius_sq_nonneg (n : ℕ) : 0 ≤ moebius n ^ 2 := by
  positivity





/-- Abstract integral over `ℝ` (placeholder, deferred to the Lebesgue-integral layer). -/
noncomputable def realIntegral (f : ℝ → ℂ) : ℂ := ∫ x in (0 : ℝ)..1, f x

/-- The L² norm squared `‖f‖₂² = ∫₀¹ |f|²` (L² norm on the circle, via interval integral). -/
def L2normSq (f : ℝ → ℂ) : ℝ := (∫ x in (0 : ℝ)..1, (‖f x‖ ^ 2 : ℂ)).re

/-- `∫₀¹ f` (unit-interval integral of the circle method). -/
def integral01 : (ℝ → ℂ) → ℂ := fun f => ∫ x in (0 : ℝ)..1, f x

/-- Exponential orthogonality: `∫₀¹ e(kα) dα = 1_{k=0}` (circle-method orthogonality). -/
theorem integral01_orthogonality (k : ℤ) :
    integral01 (fun α => e ((k : ℝ) * α)) = if k = 0 then 1 else 0 := by
  unfold integral01 e
  by_cases hk : k = 0
  · subst hk; simp
  · let c : ℂ := 2 * Real.pi * Complex.I * (k : ℝ)
    have hc_ne : c ≠ 0 := by simp [c]; exact hk
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => c⁻¹ * Complex.exp (c * (x : ℂ))) (Complex.exp (c * (x : ℂ))) x := by
      intro x hx
      have hofReal : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) x := by
        exact Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c x := by
        change HasDerivAt ((fun y : ℂ => c * y) ∘ (fun x : ℝ => (x : ℂ))) c x
        simpa [mul_one] using (hasDerivAt_const_mul c (x := (x : ℂ))).comp x hofReal
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ))) (Complex.exp (c * (x : ℂ)) * c) x :=
        (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x hlin
      have hconst : HasDerivAt (fun x : ℝ => c⁻¹ * Complex.exp (c * (x : ℂ))) (c⁻¹ * (Complex.exp (c * (x : ℂ)) * c)) x :=
        hexp.const_mul c⁻¹
      convert hconst using 1 <;> (try field_simp [hc_ne]; try ring)
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ))) MeasureTheory.volume 0 1 := by
      exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (c * (x : ℂ)))).intervalIntegrable 0 1
    have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => c⁻¹ * Complex.exp (c * (x : ℂ))) (f' := fun x : ℝ => Complex.exp (c * (x : ℂ))) hderiv hint
    have hexp_c : Complex.exp c = 1 := by
      rw [show c = ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) from by simp [c]; ring]
      simpa using (Complex.exp_int_mul_two_pi_mul_I k)
    have hfinal : ∫ x in (0 : ℝ)..1, Complex.exp (c * (x : ℂ)) = 0 := by
      rw [hmain]
      simp [hexp_c]
    convert hfinal using 1
    · congr 1
      funext y
      simp [c]
      ring_nf
    · rw [if_neg hk]

/-- `e(x·i)·e(−(x·j)) = e(x·((i:ℤ)−(j:ℤ)))` (exponential multiplication, Parseval input). -/
lemma e_mul_e_sub (x : ℝ) (i j : ℕ) :
    e (x * (i : ℝ)) * e (-(x * (j : ℝ))) = e (x * ((i : ℤ) - (j : ℤ))) := by
  rw [e, e, e]
  rw [← Complex.exp_add]
  congr 1
  norm_num
  ring

end
