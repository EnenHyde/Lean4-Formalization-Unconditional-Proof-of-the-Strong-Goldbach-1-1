import Goldbach.Definitions

/-!
# Chapter 8: Character Decomposition

Objects of Chapter 8: the orthogonality of Dirichlet characters
(Theorem 8.1), Gauss sums (Definition 8.2, Theorem 8.3), the character
expansion of additive characters (Theorem 8.4), and the decomposition of
F, S0 and E_S on the major arcs (Proposition 8.5, Lemma 8.6).

The elementary arithmetic inputs mu (Moebius) and phi (Euler totient) are
declared here because they first enter through tau(chi0) = mu(q) and the
orthogonality denominator phi(q); later files (Chapter 10, Chapter 14)
import this module to use them.
-/

open scoped BigOperators

noncomputable section

/-! ## Elementary arithmetic inputs -/

/-- Euler's totient `φ(n) = # {1 ≤ a ≤ n | (a,n) = 1}`. -/
def eulerPhi (n : ℕ) : ℝ := (Nat.totient n : ℝ)
/-- φ(0) = 0 (base). -/


lemma eulerPhi_zero : eulerPhi 0 = 0 := by
  unfold eulerPhi
  norm_num [Nat.totient_zero]

/-- φ(1) = 1 (Euler-product base). -/
lemma eulerPhi_one : eulerPhi 1 = 1 := by
  unfold eulerPhi
  norm_num [Nat.totient_one]

/-- 0 < φ(q) (q > 0). -/
lemma eulerPhi_pos (q : ℕ) (hq : 0 < q) : 0 < eulerPhi q := by
  unfold eulerPhi
  exact_mod_cast (Nat.totient_pos.mpr hq)
/-- φ(q) ≤ q (trivial bound). -/
lemma eulerPhi_le_self (q : ℕ) : eulerPhi q ≤ (q : ℝ) := by
  unfold eulerPhi
  exact_mod_cast (Nat.totient_le q)
/-- φ(p) = p−1 (prime). -/
lemma eulerPhi_prime (p : ℕ) (hp : p.Prime) : eulerPhi p = (p - 1 : ℝ) := by
  unfold eulerPhi
  rw [Nat.totient_prime hp]
  have hp1 : 1 ≤ p := le_of_lt (Nat.Prime.one_lt hp)
  rw [Nat.cast_sub hp1]
  norm_num
/-- 1 ≤ φ(q) (q > 0). -/
lemma eulerPhi_ge_one (q : ℕ) (hq : 0 < q) : 1 ≤ eulerPhi q := by
  unfold eulerPhi
  exact_mod_cast (Nat.succ_le_iff.mpr (Nat.totient_pos.mpr hq))
/-- φ(p^k) = p^(k−1)·(p−1) (prime power). -/
lemma eulerPhi_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : eulerPhi (p ^ k) = (p ^ (k - 1) * (p - 1) : ℝ) := by
  unfold eulerPhi
  rw [Nat.totient_prime_pow hp hk]
  push_cast
  rw [Nat.cast_sub (le_of_lt hp.one_lt)]
  norm_num
/-- φ(2) = 1. -/
lemma eulerPhi_two : eulerPhi 2 = 1 := by
  rw [eulerPhi_prime 2 (by norm_num : (2 : ℕ).Prime)]
  norm_num
/-- φ(p)/(p−1) = 1 (prime, normalization of the Euler-product local factor). -/
lemma eulerPhi_prime_div (p : ℕ) (hp : p.Prime) : eulerPhi p / ((p - 1 : ℕ) : ℝ) = 1 := by
  rw [eulerPhi_prime p hp]
  rw [Nat.cast_sub (le_of_lt hp.one_lt)]
  have hpne : (↑p : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    nlinarith
  simpa [Nat.cast_one] using (div_self hpne)





/-- φ(ab) = φ(a)φ(b) (gcd(a,b)=1, multiplicative). -/
lemma eulerPhi_mul (a b : ℕ) (h : Nat.Coprime a b) : eulerPhi (a * b) = eulerPhi a * eulerPhi b := by
  unfold eulerPhi
  exact_mod_cast (Nat.totient_mul h)
















/-! ## Dirichlet characters -/

/-- The value chi_i(n) of the i-th Dirichlet character modulo q, indexed by natural labels. -/
noncomputable def chiValue (q : ℕ) (i : ℕ) (n : ℕ) : ℂ :=
  if hq : q = 0 then 0
  else ((Fintype.equivFin (MulChar (ZMod q) ℂ)).symm ⟨i % Fintype.card (MulChar (ZMod q) ℂ),
    Nat.mod_lt _ (Fintype.card_pos)⟩) (n : ZMod q)

/-- The finite label set of Dirichlet characters modulo q (of size phi(q)). -/
def charIndexSet (q : ℕ) : Finset ℕ := Finset.range (Nat.totient q)

/-- The label of the principal character chi0 modulo q. -/
noncomputable def principalCharLabel (q : ℕ) : ℕ :=
  if hq : q = 0 then 0
  else ((Fintype.equivFin (MulChar (ZMod q) ℂ)) (1 : MulChar (ZMod q) ℂ)).val

/-- The Gauss sum `τ(χᵢ) = ∑_{n mod q} χᵢ(n) e(n/q)` (Definition 8.2). -/
def gaussSumVal (q : ℕ) (i : ℕ) : ℂ :=
  ∑ n ∈ Finset.range q, chiValue q i n * e ((n : ℝ) / (q : ℝ))

/-- τ(χ̄) = ∑_{n<q} χ̄(n) e(n/q) (paper Prop 8.5's τ(χ̄)). -/
def gaussSumValConj (q i : ℕ) : ℂ :=
  ∑ n ∈ Finset.range q, star (chiValue q i n) * e (((n:ℝ)/(q:ℝ)))

/-- T_chi(beta) = sum_{(n,q)=1} chi(n) Lambda(n) e(n beta) (Proposition 8.5), for the character with label i. -/
def Tchi (N : ℕ) (q : ℕ) (i : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ (Finset.range (N + 1)).filter (fun n => Nat.Coprime n q),
    chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))

/-- T_chi^{(0)}(beta) = sum_{(n,q)=1, n prime} chi(n) e(n beta) (Theorem 11.2), the prime version of T_chi. -/
def Tchi0 (N : ℕ) (q : ℕ) (i : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ ((Finset.range (N + 1)).filter (fun n => n.Prime)).filter (fun n => Nat.Coprime n q),
    chiValue q i n * e (β * (n : ℝ))

/-- The non-coprime remainder R_np of Proposition 8.5 (|R_np| ≤ omega(q) log N ≪ L^{5/4}). -/
def charRemainder (N : ℕ) (q : ℕ) (a : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
    (vonMangoldt n : ℂ) * (e ((a : ℝ) / (q : ℝ) * (n : ℝ)) * e (β * (n : ℝ)))

/-- The non-coprime remainder `R_np^{(0)}` of §8.4 (primes `p | q`), for the `S₀` decomposition. -/
def charRemainder0 (N : ℕ) (q : ℕ) (a : ℕ) (β : ℝ) : ℂ :=
  ∑ p ∈ ((Finset.range (N + 1)).filter (fun p => p.Prime)).filter (fun p => ¬ Nat.Coprime p q),
    e ((a : ℝ) / (q : ℝ) * (p : ℝ)) * e (β * (p : ℝ))

/-- `star (e x) = e (-x)` (conjugation negates the additive character). -/
lemma conj_e (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  change (starRingEnd ℂ) (Complex.exp (2 * ↑Real.pi * Complex.I * ↑x)) = Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-x))
  rw [← Complex.exp_conj]
  congr 1
  change star (2 * ↑Real.pi * Complex.I * ↑x) = 2 * ↑Real.pi * Complex.I * ↑(-x)
  simp [Complex.conj_I, Complex.conj_ofReal]
/-- e(x)·e(y) = e(x+y). -/
lemma e_add (x y : ℝ) : e x * e y = e (x + y) := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- `e 1 = 1` (additive character is 1 at integers). -/
lemma e_one : e (1 : ℝ) = 1 := by
  unfold e
  simp [Complex.exp_two_pi_mul_I]

/-- `e (k : ℝ) = 1` for integer `k` (integer periodicity of the additive character). -/
lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  refine ⟨k, ?_⟩
  push_cast
  ring

/-- `e (x + k) = e x` for integer `k` (period 1). -/
lemma e_periodic (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [← e_add]
  rw [e_int k]
  simp

/-! ### Intermediate lemmas for the Ramanujan sum Möbius expansion -/

/-- `e(nα) = e(α)^n` (power of the additive character). -/
lemma e_nat_mul (n : ℕ) (α : ℝ) : e ((n : ℝ) * α) = e α ^ n := by
  induction n with
  | zero => simp [e]
  | succ n ih =>
      rw [show e (↑(n + 1) * α) = e ((n : ℝ) * α + α) from by congr 1; push_cast; ring]
      rw [← e_add]
      rw [ih, pow_succ]

/-- Modulo periodicity of `e`: `e(x/d) = e((x % d)/d)` (`x,d : ℕ`, `e_int` + `e_add`). -/
lemma e_nat_mod (x d : ℕ) (hd : 0 < d) :
    e ((x : ℝ) / d) = e (((x % d : ℕ) : ℝ) / d) := by
  have hcast : (x : ℝ) = (d : ℝ) * ((x / d : ℕ) : ℝ) + ((x % d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod x d).symm
  have hsum : ((x : ℝ) / d) = ((x / d : ℕ) : ℝ) + ((x % d : ℕ) : ℝ) / d := by
    rw [hcast]
    field_simp [show (d : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hd)]
  rw [hsum]
  rw [show e (((x / d : ℕ) : ℝ) + ((x % d : ℕ) : ℝ) / d) = e (((x % d : ℕ) : ℝ) / d) from by
    rw [(e_add ((x / d : ℕ) : ℝ) (((x % d : ℕ) : ℝ) / d)).symm]
    have he1 : e ((x / d : ℕ) : ℝ) = 1 := by
      exact_mod_cast (e_int (Nat.div x d : ℤ))
    rw [he1]
    simp]

/-- The geometric sum `∑_{k<N} e(mk/N) = if N ∣ m then N else 0` (key for the Ramanujan sum Möbius expansion). -/
lemma geom_sum_e (N m : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range N, e ((m : ℝ) * (k : ℝ) / (N : ℝ))) = if N ∣ m then (N : ℂ) else 0 := by
  by_cases hd : N ∣ m
  · rcases hd with ⟨t, rfl⟩
    rw [if_pos (Nat.dvd_mul_right N t)]
    have hsum : (∑ k ∈ Finset.range N, e (↑(N*t) * ↑k / ↑N)) = ∑ k ∈ Finset.range N, (1 : ℂ) :=
      Finset.sum_congr rfl (fun k hk => by
        have harg : (↑(N*t) * ↑k / ↑N : ℝ) = ↑(t*k) := by
          field_simp [show (N:ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hN)]
          push_cast
          ring
        rw [harg]
        simpa using e_int (t*k))
    rw [hsum]
    simp
  · have hz : e ((m : ℝ) / (N : ℝ)) ≠ 1 := by
      intro hz
      apply hd
      rw [e, Complex.exp_eq_one_iff] at hz
      rcases hz with ⟨n, hn⟩
      have hmn : (m : ℝ) / (N : ℝ) = (n : ℝ) := by
        apply Complex.ofReal_injective
        have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          norm_num [Complex.I_ne_zero, Real.pi_ne_zero]
        exact mul_right_cancel₀ h2pi (by simpa [mul_comm] using hn)
      have hmnN : (m : ℝ) = (N : ℝ) * (n : ℝ) := by
        have h := congrArg (fun x : ℝ => (N : ℝ) * x) hmn
        rwa [show (N : ℝ) * ((m : ℝ) / (N : ℝ)) = (m : ℝ) from by
          field_simp [show (N : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hN)]] at h
      have hn_nonneg : 0 ≤ n := by
        have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
        have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
        have hmN_nonneg : 0 ≤ (m : ℝ) / (N : ℝ) := div_nonneg hm_nonneg (le_of_lt hNpos)
        have hnℝ : (0 : ℝ) ≤ (n : ℝ) := by linarith [hmn.symm, hmN_nonneg]
        exact_mod_cast hnℝ
      refine ⟨n.toNat, ?_⟩
      have hn_toNat : (n : ℝ) = (n.toNat : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hn_nonneg).symm
      have hm_final : (m : ℝ) = ((N * n.toNat : ℕ) : ℝ) := by
        rw [hmnN, hn_toNat]
        norm_num
      exact_mod_cast hm_final
    rw [if_neg hd]
    have hpow : (∑ k ∈ Finset.range N, e ((m:ℝ)*(k:ℝ)/(N:ℝ))) = ∑ k ∈ Finset.range N, (e ((m:ℝ)/(N:ℝ)))^k :=
      Finset.sum_congr rfl (fun k hk => by
        rw [show e ((m:ℝ)*(k:ℝ)/(N:ℝ)) = e ((k:ℝ) * ((m:ℝ)/(N:ℝ))) from by
          congr 1
          ring]
        exact e_nat_mul k ((m:ℝ)/(N:ℝ)))
    rw [hpow]
    rw [geom_sum_eq hz N]
    have hpowN : (e ((m:ℝ)/(N:ℝ)))^N = 1 := by
      rw [(e_nat_mul N ((m:ℝ)/(N:ℝ))).symm]
      rw [show e ((N:ℝ) * ((m:ℝ)/(N:ℝ))) = e (m:ℝ) from by
        congr 1
        field_simp [show (N:ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hN)]]
      rw [show e (m:ℝ) = (1:ℂ) from e_int (m : ℤ)]
    rw [hpowN]
    simp

/-- Möbius inversion identity: `∑_{d | n} μ(d) = [n = 1]`. -/
lemma sum_moebius_eq_indicator (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ)) = if n = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius) (x := n)]
  rw [ArithmeticFunction.moebius_mul_coe_zeta]
  rw [ArithmeticFunction.one_apply]

/-- Coprime indicator = Möbius inversion: `[Coprime n q] = ∑_{d | gcd(n,q)} μ(d)`. -/
lemma coprime_indicator_eq_moebius_sum (n q : ℕ) :
    (if Nat.Coprime n q then (1 : ℂ) else 0) = ∑ d ∈ (Nat.gcd n q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
  rw [show (if Nat.Coprime n q then (1 : ℂ) else 0) = (if Nat.gcd n q = 1 then (1 : ℂ) else 0) from by
    by_cases h : Nat.gcd n q = 1 <;> simp [h, Nat.coprime_iff_gcd_eq_one]]
  exact_mod_cast (sum_moebius_eq_indicator (Nat.gcd n q)).symm

/-- `(gcd n q).divisors = q.divisors.filter (· | n)` (for exchanging the summation order). -/
lemma divisors_gcd_eq_filter (n q : ℕ) (hq : q ≠ 0) :
    (Nat.gcd n q).divisors = q.divisors.filter (fun d => d ∣ n) := by
  ext d
  constructor
  · intro hd
    have hdgcd := (Nat.mem_divisors.mp hd).1
    rw [Nat.dvd_gcd_iff] at hdgcd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdgcd.2, hq⟩, hdgcd.1⟩
  · intro hd
    have hdqf := Finset.mem_filter.mp hd
    have hdq := (Nat.mem_divisors.mp hdqf.1).1
    have hdn := hdqf.2
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdn hdq, by
      intro h
      have h0 : 0 ∣ q := by simpa [h] using (Nat.gcd_dvd_right n q)
      exact hq (Nat.eq_zero_of_zero_dvd h0)⟩

/-- Summation-order exchange of the Möbius inversion (for the Ramanujan sum Möbius expansion). -/
lemma sum_reorder_gcd (f : ℕ → ℕ → ℂ) (q : ℕ) (hq : q ≠ 0) :
    (∑ n ∈ Finset.range q, ∑ d ∈ (Nat.gcd n q).divisors, f n d) =
    ∑ d ∈ q.divisors, ∑ n ∈ (Finset.range q).filter (fun n => d ∣ n), f n d := by
  rw [Finset.sum_congr rfl (fun n hn => by rw [divisors_gcd_eq_filter n q hq])]
  rw [Finset.sum_congr rfl (fun n hn => by rw [Finset.sum_filter])]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun d hd => by rw [← Finset.sum_filter])]

/-- Inner-sum change of variable: `∑_{n:d|n, n<q} e(mn/q) = ∑_{k<q/d} e(mk/(q/d))` (for the Ramanujan sum Möbius expansion). -/
lemma inner_sum_eq_geom_sum (q m d : ℕ) (hd : d ∣ q) (hq : 0 < q) :
    (∑ n ∈ (Finset.range q).filter (fun n => d ∣ n), e ((m:ℝ)*(n:ℝ)/q)) =
    (∑ k ∈ Finset.range (q/d), e ((m:ℝ)*(k:ℝ)/((q/d : ℕ) : ℝ))) := by
  refine Finset.sum_bij (fun n hn => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range]
    have hnlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hdn := (Finset.mem_filter.mp hn).2
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
    have h1 : d * (n/d) < d * (q/d) := by
      rw [Nat.mul_div_cancel' hdn, Nat.mul_div_cancel' hd]
      exact hnlt
    exact (Nat.mul_lt_mul_left hdpos).mp h1
  · intro n₁ hn₁ n₂ hn₂ h
    have hd₁ := (Finset.mem_filter.mp hn₁).2
    have hd₂ := (Finset.mem_filter.mp hn₂).2
    rw [← Nat.mul_div_cancel' hd₁, h, Nat.mul_div_cancel' hd₂]
  · intro k hk
    refine ⟨d * k, ?_, ?_⟩
    · rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_range]
        have hklt := Finset.mem_range.mp hk
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
        have hmul := (Nat.mul_lt_mul_left hdpos).mpr hklt
        have hqd : d * (q / d) = q := Nat.mul_div_cancel' hd
        nlinarith [hmul, hqd]
      · exact dvd_mul_right d k
    · have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
      simpa [mul_comm] using Nat.mul_div_right k hdpos
  · intro n hn
    have hdn := (Finset.mem_filter.mp hn).2
    rw [show e ((m:ℝ)*(n:ℝ)/q) = e ((m:ℝ)*((n/d : ℕ):ℝ)/((q/d : ℕ) : ℝ)) from by
      congr 1
      have hqd : (q : ℝ) = (d : ℝ) * ((q/d : ℕ) : ℝ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
      have hnd : (n : ℝ) = (d : ℝ) * ((n/d : ℕ) : ℝ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdn]
      rw [hnd, hqd]
      field_simp [show ((q/d : ℕ) : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hq hd) (Nat.pos_of_dvd_of_pos hd hq))),
        show (d:ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd hq))]]

/-- The double-sum expansion of the Gauss sum's norm: `τ(χ)·τ̄(χ) = ∑_{n,m} χ(n) χ̄(m) e((n−m)/q)`. -/
lemma gaussSumVal_mul_conj (q i : ℕ) :
    gaussSumVal q i * star (gaussSumVal q i) =
      ∑ n ∈ Finset.range q, ∑ m ∈ Finset.range q,
        chiValue q i n * star (chiValue q i m) * e (((n : ℝ) - (m : ℝ)) / (q : ℝ)) := by
  unfold gaussSumVal
  simp_rw [star_sum, star_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun n hn => by
    rw [Finset.sum_congr rfl (fun m hm => by
      show chiValue q i n * e (↑n / ↑q) * (star (e (↑m / ↑q)) * star (chiValue q i m)) = chiValue q i n * star (chiValue q i m) * e ((↑n - ↑m) / ↑q)
      rw [conj_e]
      calc
        chiValue q i n * e (↑n / ↑q) * (e (-(↑m / ↑q)) * star (chiValue q i m)) = chiValue q i n * (e (↑n / ↑q) * e (-(↑m / ↑q))) * star (chiValue q i m) := by ring_nf
        _ = chiValue q i n * e ((↑n - ↑m) / ↑q) * star (chiValue q i m) := by rw [e_add]; congr 1; ring_nf
        _ = chiValue q i n * star (chiValue q i m) * e ((↑n - ↑m) / ↑q) := by ring_nf
    )]
  )]
/-- The geometric Ramanujan sum `c_q(m) = ∑_{(n,q)=1} e(mn/q)` (paper Thm 8.3(i); ℂ geometric form). -/
def ramanujanSumGeo (q : ℕ) (m : ℤ) : ℂ :=
  ∑ n ∈ (Finset.range q).filter (fun n => Nat.Coprime n q), e ((m : ℝ) * (n : ℝ) / (q : ℝ))

/-- Periodicity reduction of the Ramanujan sum: `c_q(m) = c_q(m mod q)` (`m : ℤ`). -/
lemma ramanujanSumGeo_emod (q : ℕ) (m : ℤ) (hq : 0 < q) :
    ramanujanSumGeo q m = ramanujanSumGeo q (m % q) := by
  unfold ramanujanSumGeo
  rw [Finset.sum_congr rfl (fun n hn => by
    rw [show e (((m : ℤ) : ℝ) * (n : ℝ) / q) = e ((m % q : ℤ) * (n : ℝ) / q) from by
      have h1 : e (((m : ℤ) : ℝ) * (n : ℝ) / q) = e ((m % q : ℤ) * (n : ℝ) / q + (m / q : ℤ) * (n : ℝ)) := by
        congr 1
        have hdecomp : ((m : ℤ) : ℝ) = (q : ℝ) * (m / q : ℤ) + (m % q : ℤ) := by
          exact_mod_cast (Int.mul_ediv_add_emod m (q : ℤ)).symm
        rw [hdecomp]
        field_simp [show (q : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hq)]
        ring
      rw [h1]
      rw [show ((m / q : ℤ) : ℝ) * (n : ℝ) = (((m / q : ℤ) * (n : ℤ) : ℤ) : ℝ) from by
        push_cast
        ring]
      exact e_periodic ((m % q : ℤ) * (n : ℝ) / q) ((m / q : ℤ) * (n : ℤ))
    ]
  )]


/-- Theorem 8.1 (orthogonality of characters): `(1/φ(q))∑_χ χ(n) conj(χ(m))` is
    `1` if `n ≡ m (mod q)` with `(nm,q)=1`, else `0`. -/
lemma natCoprime_of_isUnit {q n : ℕ} (h : IsUnit (n : ZMod q)) : Nat.Coprime n q := by
  have h1 : (n : ZMod q) = ((n : ℤ) : ZMod q) := by norm_num
  rw [h1] at h
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one] at h
  norm_num at h
  exact (by simpa [Nat.Coprime, Nat.gcd_comm] using h)

theorem char_orthogonality (q : ℕ) (n : ℕ) (m : ℕ) (hq : 0 < q) :
    (1 / (eulerPhi q : ℂ)) * (∑ i ∈ charIndexSet q, chiValue q i n * star (chiValue q i m)) =
      if n ≡ m [MOD q] ∧ Nat.Coprime (n * m) q then 1 else 0 := by
  by_cases hq1 : q = 1
  · subst hq1
    have hchar : (Fintype.equivFin (MulChar (ZMod 1) ℂ)).symm 0 = 1 := Subsingleton.elim _ _
    simp [charIndexSet, chiValue, eulerPhi, Nat.totient_one, hchar, Nat.ModEq, Nat.mod_one,
      show (n : ZMod 1) = 1 from Subsingleton.elim _ _, show (m : ZMod 1) = 1 from Subsingleton.elim _ _]
  · have hq_ne : q ≠ 0 := Nat.ne_of_gt hq
    have hq2 : 1 < q := by omega
    have hφ_pos : 0 < Nat.totient q := Nat.totient_pos.mpr hq
    have hcard : Fintype.card (MulChar (ZMod q) ℂ) = Nat.totient q := by
      letI : NeZero q := ⟨hq_ne⟩
      simpa using (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q)
    have hsum : (∑ i ∈ charIndexSet q, chiValue q i n * star (chiValue q i m)) =
        ∑ χ : MulChar (ZMod q) ℂ, χ (n : ZMod q) * star (χ (m : ZMod q)) := by
      rw [charIndexSet, ← hcard, Finset.sum_range]
      refine Fintype.sum_equiv (Fintype.equivFin (MulChar (ZMod q) ℂ)).symm _ _ ?_
      intro i
      simp [chiValue, hq_ne, Nat.mod_eq_of_lt i.isLt]
    rw [hsum]
    rw [Finset.sum_congr rfl (fun χ hχ => by rw [MulChar.star_apply'])]
    haveI : Fact (1 < q) := ⟨hq2⟩
    haveI : Nontrivial (ZMod q) := ZMod.nontrivial q
    by_cases hnm : n ≡ m [MOD q] ∧ Nat.Coprime (n * m) q
    · have hcop : Nat.Coprime m q := by
        rw [Nat.Coprime]
        apply Nat.dvd_one.mp
        rw [← Nat.Coprime.gcd_eq_one hnm.2]
        exact Nat.dvd_gcd ((Nat.gcd_dvd_left m q).trans (Nat.dvd_mul_left m n)) (Nat.gcd_dvd_right m q)
      have hunit : IsUnit (m : ZMod q) := by
        have h1 : (m : ZMod q) = ((m : ℤ) : ZMod q) := by norm_num
        rw [h1, ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one]
        norm_num
        exact_mod_cast (by simpa [Nat.Coprime, Nat.gcd_comm] using hcop)
      have hnm_z : (n : ZMod q) = (m : ZMod q) := by
        exact (ZMod.natCast_eq_natCast_iff n m q).mpr hnm.1
      rw [Finset.sum_congr rfl (fun χ hχ => by
        show χ (n : ZMod q) * χ⁻¹ (m : ZMod q) = χ ((n : ZMod q) * Ring.inverse (m : ZMod q))
        rw [MulChar.inv_apply]
        exact (χ.toMonoidWithZeroHom.map_mul (n : ZMod q) (Ring.inverse (m : ZMod q))).symm
      )]
      rw [DirichletCharacter.sum_characters_eq (R := ℂ) ((n : ZMod q) * Ring.inverse (m : ZMod q))]
      have h1 : (n : ZMod q) * Ring.inverse (m : ZMod q) = 1 := by
        rw [hnm_z, ← hunit.unit_spec]
        rw [Ring.inverse_unit hunit.unit]
        simpa [← Units.val_mul] using congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hunit.unit.mul_inv
      rw [if_pos h1]
      rw [if_pos hnm]
      rw [eulerPhi]
      have hφ_ne : ((Nat.totient q : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hφ_pos))
      field_simp [hφ_ne, Complex.ofReal_natCast]
      rw [Complex.ofReal_natCast]
    · rw [if_neg hnm]
      rw [Finset.sum_congr rfl (fun χ hχ => by
        show χ (n : ZMod q) * χ⁻¹ (m : ZMod q) = χ ((n : ZMod q) * Ring.inverse (m : ZMod q))
        rw [MulChar.inv_apply]
        exact (χ.toMonoidWithZeroHom.map_mul (n : ZMod q) (Ring.inverse (m : ZMod q))).symm
      )]
      rw [DirichletCharacter.sum_characters_eq (R := ℂ) ((n : ZMod q) * Ring.inverse (m : ZMod q))]
      have hne : (n : ZMod q) * Ring.inverse (m : ZMod q) ≠ 1 := by
        intro h
        apply hnm
        constructor
        · by_cases hunit_m : IsUnit (m : ZMod q)
          · rw [← hunit_m.unit_spec] at h
            rw [Ring.inverse_unit hunit_m.unit] at h
            have hinv : (↑hunit_m.unit⁻¹ : ZMod q) * (↑hunit_m.unit : ZMod q) = 1 := by
              simpa [← Units.val_mul] using congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hunit_m.unit.inv_mul
            have hnm_z : (n : ZMod q) = (m : ZMod q) := by
              calc (n : ZMod q) = ((n : ZMod q) * (↑hunit_m.unit⁻¹ : ZMod q)) * (↑hunit_m.unit : ZMod q) := by rw [mul_assoc, hinv, mul_one]
                _ = 1 * (↑hunit_m.unit : ZMod q) := by rw [h]
                _ = (m : ZMod q) := by simp [hunit_m.unit_spec]
            exact (ZMod.natCast_eq_natCast_iff n m q).mp hnm_z
          · rw [Ring.inverse_non_unit (m : ZMod q) hunit_m, mul_zero] at h
            exact (one_ne_zero h.symm).elim
        · have hunit_m : IsUnit (m : ZMod q) := by
            by_contra hm
            rw [Ring.inverse_non_unit (m : ZMod q) hm, mul_zero] at h
            exact (one_ne_zero h.symm).elim
          rw [← hunit_m.unit_spec] at h
          rw [Ring.inverse_unit hunit_m.unit] at h
          have hinv : (↑hunit_m.unit⁻¹ : ZMod q) * (↑hunit_m.unit : ZMod q) = 1 := by
            simpa [← Units.val_mul] using congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) hunit_m.unit.inv_mul
          have hnm_z : (n : ZMod q) = (m : ZMod q) := by
            calc (n : ZMod q) = ((n : ZMod q) * (↑hunit_m.unit⁻¹ : ZMod q)) * (↑hunit_m.unit : ZMod q) := by rw [mul_assoc, hinv, mul_one]
              _ = 1 * (↑hunit_m.unit : ZMod q) := by rw [h]
              _ = (m : ZMod q) := by simp [hunit_m.unit_spec]
          have hcop_m : Nat.Coprime m q := natCoprime_of_isUnit hunit_m
          have hunit_n : IsUnit (n : ZMod q) := by simpa [hnm_z] using hunit_m
          have hcop_n : Nat.Coprime n q := natCoprime_of_isUnit hunit_n
          exact Nat.Coprime.mul_left hcop_n hcop_m
      rw [if_neg hne]
      simp

/-- Möbius expansion of the Ramanujan sum: `c_q(m) = ∑_{d | q} (q/d)·μ(d)·[(q/d) | m]`. -/
lemma ramanujanSumGeo_moebius (q m : ℕ) (hq : 0 < q) :
    ramanujanSumGeo q (m : ℤ) = ∑ d ∈ q.divisors, ((q / d : ℕ) : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if (q / d) ∣ m then 1 else 0) := by
  calc
    ramanujanSumGeo q (m : ℤ)
      = ∑ n ∈ (Finset.range q).filter (fun n => Nat.Coprime n q), e (((m : ℤ) : ℝ) * (n : ℝ) / q) := rfl
    _ = ∑ n ∈ Finset.range q, (if Nat.Coprime n q then e (((m : ℤ) : ℝ) * (n : ℝ) / q) else 0) := by
        rw [Finset.sum_filter (s := Finset.range q) (p := fun n => Nat.Coprime n q) (f := fun n => e (((m : ℤ) : ℝ) * (n : ℝ) / q))]
    _ = ∑ n ∈ Finset.range q, e (((m : ℤ) : ℝ) * (n : ℝ) / q) * (if Nat.Coprime n q then (1 : ℂ) else 0) := by
        exact Finset.sum_congr rfl (fun n hn => by by_cases h : Nat.Coprime n q <;> simp [h])
    _ = ∑ n ∈ Finset.range q, e (((m : ℤ) : ℝ) * (n : ℝ) / q) * (∑ d ∈ (Nat.gcd n q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) := by
        exact Finset.sum_congr rfl (fun n hn => by rw [coprime_indicator_eq_moebius_sum n q])
    _ = ∑ n ∈ Finset.range q, ∑ d ∈ (Nat.gcd n q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * e (((m : ℤ) : ℝ) * (n : ℝ) / q) := by
        exact Finset.sum_congr rfl (fun n hn => by
          rw [Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun d hd => by rw [mul_comm])])
    _ = ∑ d ∈ q.divisors, ∑ n ∈ (Finset.range q).filter (fun n => d ∣ n), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * e (((m : ℤ) : ℝ) * (n : ℝ) / q) := by
        rw [sum_reorder_gcd (fun n d => ((ArithmeticFunction.moebius d : ℤ) : ℂ) * e (((m : ℤ) : ℝ) * (n : ℝ) / q)) q (Nat.ne_of_gt hq)]
    _ = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (∑ k ∈ Finset.range (q/d), e ((m : ℝ) * (k : ℝ) / ((q/d : ℕ) : ℝ))) := by
        exact Finset.sum_congr rfl (fun d hd => by
          rw [← Finset.mul_sum]
          exact congrArg (fun x : ℂ => ((ArithmeticFunction.moebius d : ℤ) : ℂ) * x) (by
            simpa [Int.ofNat_eq_natCast] using (inner_sum_eq_geom_sum q m d (Nat.mem_divisors.mp hd).1 hq)))
    _ = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if (q/d) ∣ m then ((q/d : ℕ) : ℂ) else 0) := by
        exact Finset.sum_congr rfl (fun d hd => by
          rw [show (∑ k ∈ Finset.range (q/d), e ((m:ℝ)*(k:ℝ)/((q/d : ℕ) : ℝ))) = (if (q/d) ∣ m then ((q/d : ℕ) : ℂ) else 0) from by
            exact geom_sum_e (q/d) m (Nat.div_pos (Nat.le_of_dvd hq (Nat.mem_divisors.mp hd).1) (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq))])
    _ = ∑ d ∈ q.divisors, ((q / d : ℕ) : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if (q / d) ∣ m then 1 else 0) := by
        exact Finset.sum_congr rfl (fun d hd => by
          by_cases h : (q/d) ∣ m <;> simp [h]; ring)

/-- Möbius expansion of the Ramanujan sum (`ℤ` version): `c_q(m) = ∑_{d | q} (q/d)·μ(d)·[(q/d : ℤ) | m]`. -/
lemma ramanujanSumGeo_moebius_z (q : ℕ) (m : ℤ) (hq : 0 < q) :
    ramanujanSumGeo q m = ∑ d ∈ q.divisors, ((q/d : ℕ) : ℂ) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if ((q/d : ℕ) : ℤ) ∣ m then 1 else 0) := by
  rw [ramanujanSumGeo_emod q m hq]
  have htoNat : (m % q : ℤ) = ((m % q).toNat : ℤ) := by
    exact (Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num [Nat.ne_of_gt hq]))).symm
  rw [htoNat]
  rw [ramanujanSumGeo_moebius q (m % q).toNat hq]
  exact Finset.sum_congr rfl (fun d hd => by
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hdiv : ((q/d) ∣ (m % q).toNat) ↔ (((q/d : ℕ) : ℤ) ∣ m) := by
      rw [← Int.ofNat_dvd]
      rw [show ((m % q).toNat : ℤ) = (m % q : ℤ) from (Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num [Nat.ne_of_gt hq])))]
      rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
      rw [show (m % q : ℤ) % ((q/d : ℕ) : ℤ) = m % ((q/d : ℕ) : ℤ) from by
        have hq0 : (q : ℤ) % ((q/d : ℕ) : ℤ) = 0 := by
          have hdiv_q : ((q/d : ℕ) : ℤ) ∣ (q : ℤ) := by
            refine ⟨(d : ℤ), ?_⟩
            rw [show (q : ℤ) = ((q/d : ℕ) : ℤ) * (d : ℤ) from by
              rw [← Nat.cast_mul, mul_comm, Nat.mul_div_cancel' hdvd]]
          exact (Int.dvd_iff_emod_eq_zero).mp hdiv_q
        have h0 : (↑q * (m / ↑q)) % ↑(q/d) = 0 := by
          rw [Int.mul_emod, hq0]
          norm_num
        calc
          (m % ↑q) % ↑(q/d) = (0 + m % ↑q % ↑(q/d)) % ↑(q/d) := by norm_num
          _ = ((↑q * (m / ↑q)) % ↑(q/d) + m % ↑q % ↑(q/d)) % ↑(q/d) := by rw [h0.symm]
          _ = (↑q * (m / ↑q) + m % ↑q) % ↑(q/d) := (Int.add_emod _ _ _).symm
          _ = m % ↑(q/d) := congrArg (fun x : ℤ => x % ((q/d : ℕ) : ℤ)) (Int.mul_ediv_add_emod m (q : ℤ))]
    congr 2
    by_cases h : ((q/d : ℕ) : ℤ) ∣ m <;> simp [hdiv])

/-- Theorem 8.3(i): |tau(chi)| ≤ sqrt q for chi ≠ chi0. -/
lemma chiValue_principal (q n : ℕ) (hq : 0 < q) :
    chiValue q (principalCharLabel q) n = (1 : MulChar (ZMod q) ℂ) (n : ZMod q) := by
  unfold chiValue principalCharLabel
  simp only [dif_neg hq.ne']
  congr 1
  -- ((Fintype.equivFin ...).symm ⟨((Fintype.equivFin ...) 1).val % card, ...⟩) = 1
  -- ⟨...⟩ = (Fintype.equivFin ...) 1(Fin eta + mod_eq_of_lt)
  -- symm (toFun 1) = 1(left_inv)
  have hfin : ⟨((Fintype.equivFin (MulChar (ZMod q) ℂ)) 1).val % Fintype.card (MulChar (ZMod q) ℂ),
      Nat.mod_lt _ (Fintype.card_pos)⟩ = (Fintype.equivFin (MulChar (ZMod q) ℂ)) 1 := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt ((Fintype.equivFin (MulChar (ZMod q) ℂ)) 1).isLt
  rw [hfin]
  exact (Fintype.equivFin (MulChar (ZMod q) ℂ)).left_inv 1

/-- Special value of the Ramanujan sum: `c_q(1) = μ(q)` (Möbius evaluation of the geometric sum `ramanujanSumGeo q 1`, key identity via the user's hint). -/
lemma ramanujanSumGeo_one_eq_moebius (q : ℕ) (hq : 0 < q) :
    ramanujanSumGeo q (1 : ℕ) = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  rw [ramanujanSumGeo_moebius q 1 hq]
  rw [Finset.sum_eq_single q]
  · simp [Nat.div_self hq]
  · intro d hd hdq
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hnot : ¬ (q / d) ∣ 1 := by
      intro h
      have h1 : q / d = 1 := Nat.eq_one_of_dvd_one h
      have hdeq : d = q := by
        have hmul := Nat.mul_div_cancel' hdvd
        rw [h1] at hmul
        simpa using hmul
      exact hdq hdeq
    simp [hnot]
  · intro hqin
    exfalso
    exact hqin (Nat.mem_divisors.mpr ⟨dvd_refl q, Nat.ne_of_gt hq⟩)

lemma moebius_sum_eq_indicator (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n) (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  change (∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℂ) * (ArithmeticFunction.zeta x.2 : ℂ)) = if n = 1 then 1 else 0 at h
  rw [Nat.sum_divisorsAntidiagonal (fun d m => (ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.zeta m : ℂ))] at h
  simp [ArithmeticFunction.zeta_apply] at h
  have hsum : (∑ x ∈ n.divisors, (if x = 0 ∨ n < x then (0 : ℂ) else ↑(ArithmeticFunction.moebius x))) =
      ∑ x ∈ n.divisors, ↑(ArithmeticFunction.moebius x) := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hx' : ¬ (x = 0 ∨ n < x) := by
      rw [Nat.mem_divisors] at hx
      rcases hx with ⟨hxdiv, hn⟩
      have hxle : x ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hxdiv
      have hxne : x ≠ 0 := by intro hx0; subst hx0; exact hn (Nat.eq_zero_of_zero_dvd hxdiv)
      omega
    simp [hx']
  rw [hsum] at h
  exact h

/-- General special value of the Ramanujan sum: `c_q(a) = μ(q)` (`(a,q)=1`; Möbius evaluation of the geometric sum `ramanujanSumGeo q a`). -/
lemma ramanujanSumGeo_coprime_eq_moebius (q a : ℕ) (h : Nat.Coprime a q) (hq : 0 < q) :
    ramanujanSumGeo q (a : ℕ) = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  rw [ramanujanSumGeo_moebius q a hq]
  rw [Finset.sum_eq_single q]
  · simp [Nat.div_self hq]
  · intro d hd hdq
    have hdvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hndn : q / d ∣ q := by
      have hne : q = (q / d) * d := by
        simpa [mul_comm] using (Nat.mul_div_cancel' hdvd).symm
      nth_rewrite 2 [hne]
      exact dvd_mul_right (q / d) d
    have hnot : ¬ (q / d) ∣ a := by
      intro hda
      have hgcd : q / d ∣ Nat.gcd a q := Nat.dvd_gcd hda hndn
      have hgcd1 : Nat.gcd a q = 1 := Nat.coprime_iff_gcd_eq_one.mp h
      rw [hgcd1] at hgcd
      have h1 : q / d = 1 := Nat.eq_one_of_dvd_one hgcd
      have hdeq : d = q := by
        have hmul := Nat.mul_div_cancel' hdvd
        rw [h1] at hmul
        simpa using hmul
      exact hdq hdeq
    simp [hnot]
  · intro hqin
    exfalso
    exact hqin (Nat.mem_divisors.mpr ⟨dvd_refl q, Nat.ne_of_gt hq⟩)

lemma exp_ne_one_of_lt (k : ℕ) (hk : 1 < k) :
    Complex.exp (Complex.I * (2 * Real.pi / (k : ℝ))) ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [Complex.exp_re] at hre
  simp at hre
  rw [Real.cos_eq_one_iff] at hre
  rcases hre with ⟨n, hn⟩
  have hnk : (n : ℝ) * (k : ℝ) = 1 := by
    field_simp [Real.pi_ne_zero, show (k : ℝ) ≠ 0 from by exact_mod_cast (by omega : k ≠ 0)] at hn
    nlinarith [hn]
  have hk_eq_one : k = 1 := by
    have hnkz : n * (k : ℤ) = 1 := by exact_mod_cast hnk
    have hkpos : 0 ≤ (k : ℤ) := by exact_mod_cast (Nat.zero_le k)
    have hkz_eq_one : (k : ℤ) = 1 := Int.eq_one_of_mul_eq_one_left hkpos hnkz
    exact_mod_cast hkz_eq_one
  omega

/-- Core of the change of variable `h` (ZMod inverse): `q₁⁻¹·(((a+q₁t)%d) − a) = t` in `ZMod d`. -/
lemma innerSum_changeVar_hcong (q₁ d a t : ℕ) (hq₁d : Nat.Coprime q₁ d) (hd : 0 < d) :
    (((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d) * ((((a + q₁ * t) % d : ℕ) : ZMod d) - (a : ZMod d))) = (t : ZMod d) := by
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have h1 : (((a + q₁ * t) % d : ℕ) : ZMod d) = (a : ZMod d) + (q₁ : ZMod d) * (t : ZMod d) := by
    rw [show (((a + q₁ * t) % d : ℕ) : ZMod d) = ((a + q₁ * t : ℕ) : ZMod d) from by
      exact (ZMod.natCast_eq_natCast_iff' ((a + q₁ * t) % d) (a + q₁ * t) d).mpr (Nat.mod_mod (a + q₁ * t) d)]
    push_cast
    rfl
  calc
    ((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d) * ((((a + q₁ * t) % d : ℕ) : ZMod d) - (a : ZMod d))
        = ((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d) * (((a : ZMod d) + (q₁ : ZMod d) * (t : ZMod d)) - (a : ZMod d)) := by rw [h1]
    _ = ((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d) * ((q₁ : ZMod d) * (t : ZMod d)) := by abel
    _ = (((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d) * (q₁ : ZMod d)) * (t : ZMod d) := by rw [← mul_assoc]
    _ = 1 * (t : ZMod d) := by
          rw [show (((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d) * (q₁ : ZMod d)) = 1 from by
            rw [← ZMod.coe_unitOfCoprime]
            exact Units.inv_mul (ZMod.unitOfCoprime q₁ hq₁d)]
    _ = (t : ZMod d) := by rw [one_mul]

/-- `ℤ` periodicity of `e`: `e(x/d) = e((x%d)/d)` (`x : ℤ`). Classical trivial, Lean cast friction placeholder. -/
lemma e_int_mod (x : ℤ) (d : ℕ) (hd : 0 < d) :
    e ((x : ℝ)/d) = e (((Int.emod x (d : ℤ)) : ℝ)/d) := by
  have hxℝ : (x : ℝ) = (d : ℝ) * ((Int.ediv x (d : ℤ) : ℝ)) + ((Int.emod x (d : ℤ) : ℝ)) := by
    norm_num [Int.cast_add, Int.cast_mul]
    exact_mod_cast (Int.mul_ediv_add_emod x (d : ℤ)).symm
  have hsum : ((Int.emod x (d : ℤ) : ℝ)/d) + ((Int.ediv x (d : ℤ) : ℝ)) = (x : ℝ)/d := by
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    apply mul_right_cancel₀ hd'
    rw [add_mul, div_mul_cancel₀ _ hd', div_mul_cancel₀ _ hd']
    simpa [mul_comm, add_comm] using hxℝ.symm
  rw [← e_periodic (((Int.emod x (d : ℤ) : ℝ)/d)) (Int.ediv x (d : ℤ))]
  rw [hsum]

/-- `e` version of the change of variable `h`: `e(t/d) = e(q₁inv·(((a+q₁t)%d)−a)/d)` (bijection ② of `sum_bij`). ③ tail `e_int_mod`+cast bridge placeholder. -/
lemma innerSum_changeVar_h_e (q₁ d a t : ℕ) (hq₁d : Nat.Coprime q₁ d) (hd : 0 < d) :
    e ((t : ℝ)/d) = e ((((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d).val : ℝ) * ((Nat.mod (a + q₁ * t) d : ℝ) - (a : ℝ)) / d) := by
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let q₁inv : ℕ := ((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d).val
  have hcong := innerSum_changeVar_hcong q₁ d a t hq₁d hd
  have hq₁inv_cast : (((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d)) = (q₁inv : ZMod d) := by
    simp only [q₁inv, ZMod.natCast_zmod_val]
  have hz : (((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d) * ((((a + q₁ * t) % d : ℕ) : ZMod d) - (a : ZMod d))) = 
      (((q₁inv : ℤ) * (((a + q₁ * t) % d : ℤ) - (a : ℤ)) : ZMod d)) := by
    rw [hq₁inv_cast]
    norm_num
  have hval : ((((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d) * ((((a + q₁ * t) % d : ℕ) : ZMod d) - (a : ZMod d))).val : ℤ) =
      (q₁inv : ℤ) * (((a + q₁ * t) % d : ℤ) - (a : ℤ)) % (d : ℤ) := by
    haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
    rw [hz]
    simpa using (ZMod.val_intCast (n := d) ((q₁inv : ℤ) * (((a + q₁ * t) % d : ℤ) - (a : ℤ))))
  calc
    e ((t : ℝ)/d) = e ((((t : ZMod d).val : ℕ) : ℝ)/d) := by
        rw [ZMod.val_natCast d t]
        rw [e_nat_mod t d hd]
    _ = e (((((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d) * ((((a + q₁ * t) % d : ℕ) : ZMod d) - (a : ZMod d))).val : ℝ)/d) := by
        rw [hcong.symm]
    _ = e (((q₁inv : ℝ) * ((Nat.mod (a + q₁ * t) d : ℝ) - (a : ℝ)) / d)) := by
        rw [← Int.cast_natCast]
        rw [hval]
        change e ((Int.emod ((q₁inv : ℤ) * (((a + q₁ * t) % d : ℤ) - (a : ℤ))) (d : ℤ) : ℝ) / (d : ℝ)) = e (((q₁inv : ℝ) * ((Nat.mod (a + q₁ * t) d : ℝ) - (a : ℝ)) / (d : ℝ)))
        rw [← e_int_mod ((q₁inv : ℤ) * (((a + q₁ * t) % d : ℤ) - (a : ℤ))) d hd]
        norm_num [Int.cast_natCast]
        rw [← Int.natCast_mul, ← Int.natCast_add]
        rw [← Int.natCast_mod]
        rfl

/-- Change of variable (Ramanujan sum inner layer of the induced decomposition): `∑_{t,(a+q₁t,d)=1} e(t/d) = ∑_{u,(u,d)=1} e(q₁inv(u−a)/d)`.
`sum_bij` bijection `t ↦ (a+q₁t)%d`. `hi`/i_inj/i_surj and the `h` tail `ℕ%↔ℤ%` cast bridge placeholder. -/
lemma innerSum_changeVar (q₁ d a : ℕ) (hq₁d : Nat.Coprime q₁ d) (hd : 0 < d) :
    (∑ t ∈ (Finset.range d).filter (fun t => (a + q₁ * t).Coprime d), e ((t : ℝ)/d)) =
      (∑ u ∈ (Finset.range d).filter (fun u => u.Coprime d),
        e (((((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d).val : ℝ) * ((u : ℝ) - (a : ℝ)) / d))) := by
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  refine Finset.sum_bij (fun t _ => (a + q₁ * t) % d) ?hi ?i_inj ?i_surj ?h
  · intro t ht
    have ht_cop := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    rw [← Nat.gcd_rec d (a + q₁ * t), Nat.gcd_comm]
    exact (Nat.coprime_iff_gcd_eq_one.mp ht_cop)
  · intro t₁ ht₁ t₂ ht₂ h
    have ht₁_lt := (Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1)
    have ht₂_lt := (Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1)
    have hz : ((a + q₁ * t₁ : ℕ) : ZMod d) = ((a + q₁ * t₂ : ℕ) : ZMod d) := by
      exact (ZMod.natCast_eq_natCast_iff' (a + q₁ * t₁) (a + q₁ * t₂) d).mpr h
    have hq : (q₁ : ZMod d) * (t₁ : ZMod d) = (q₁ : ZMod d) * (t₂ : ZMod d) := by
      apply add_left_cancel (a := (a : ZMod d))
      simpa [Nat.cast_add, Nat.cast_mul] using hz
    have hq₁unit : IsUnit (q₁ : ZMod d) := (ZMod.isUnit_iff_coprime q₁ d).mpr hq₁d
    have ht_eq : (t₁ : ZMod d) = (t₂ : ZMod d) := hq₁unit.mul_right_injective hq
    have hval : t₁ % d = t₂ % d := by
      have h' := congrArg (fun x : ZMod d => x.val) ht_eq
      simpa [ZMod.val_natCast] using h'
    rw [Nat.mod_eq_of_lt ht₁_lt, Nat.mod_eq_of_lt ht₂_lt] at hval
    exact hval
  · intro u hu
    have hu_lt := (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
    have hu_cop := (Finset.mem_filter.mp hu).2
    let x : ZMod d := ((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d) * ((u : ZMod d) - (a : ZMod d))
    refine ⟨x.val, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt (((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d) * ((u : ZMod d) - (a : ZMod d)))), ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      have hgcd : Nat.gcd (a + q₁ * x.val) d = Nat.gcd u d := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
        have hmod' : (a + q₁ * x.val) % d = u := by
          have hz' : ((a + q₁ * x.val : ℕ) : ZMod d) = (u : ZMod d) := by
            dsimp [x]
            push_cast
            rw [ZMod.natCast_zmod_val]
            calc
              (a : ZMod d) + (q₁ : ZMod d) * ((q₁ : ZMod d)⁻¹ * ((u : ZMod d) - (a : ZMod d)))
                  = (a : ZMod d) + ((q₁ : ZMod d) * (q₁ : ZMod d)⁻¹) * ((u : ZMod d) - (a : ZMod d)) := by ring
              _ = (a : ZMod d) + 1 * ((u : ZMod d) - (a : ZMod d)) := by
                  rw [show (q₁ : ZMod d) * (q₁ : ZMod d)⁻¹ = 1 from by
                    rw [← ZMod.coe_unitOfCoprime]
                    exact Units.mul_inv (ZMod.unitOfCoprime q₁ hq₁d)]
              _ = (u : ZMod d) := by ring
          have h' := (ZMod.natCast_eq_natCast_iff' (a + q₁ * x.val) u d).mp hz'
          simpa [Nat.mod_eq_of_lt hu_lt] using h'
        rw [hmod']
      rw [hgcd]
      exact (Nat.coprime_iff_gcd_eq_one.mp hu_cop)
    · have hz : ((a + q₁ * x.val : ℕ) : ZMod d) = (u : ZMod d) := by
        dsimp [x]
        push_cast
        rw [ZMod.natCast_zmod_val]
        calc
          (a : ZMod d) + (q₁ : ZMod d) * ((q₁ : ZMod d)⁻¹ * ((u : ZMod d) - (a : ZMod d)))
              = (a : ZMod d) + ((q₁ : ZMod d) * (q₁ : ZMod d)⁻¹) * ((u : ZMod d) - (a : ZMod d)) := by ring
          _ = (a : ZMod d) + 1 * ((u : ZMod d) - (a : ZMod d)) := by
              rw [show (q₁ : ZMod d) * (q₁ : ZMod d)⁻¹ = 1 from by
                rw [← ZMod.coe_unitOfCoprime]
                exact Units.mul_inv (ZMod.unitOfCoprime q₁ hq₁d)]
          _ = (u : ZMod d) := by ring
      have hmod : (a + q₁ * x.val) % d = u := by
        have h' := (ZMod.natCast_eq_natCast_iff' (a + q₁ * x.val) u d).mp hz
        simpa [Nat.mod_eq_of_lt hu_lt] using h'
      exact hmod
  · intro t ht
    exact innerSum_changeVar_h_e q₁ d a t hq₁d hd

/-- Inner-layer evaluation (Ramanujan sum part of the induced decomposition): `∑_{u,(u,d)=1} e(q₁⁻¹(u−a)/d) = e(−a·q₁⁻¹/d)·μ(d)` (`d=q/q₁`). -/
lemma innerSum_eval (q₁ d a : ℕ) (hq₁d : Nat.Coprime q₁ d) (hd : 0 < d) :
    (∑ u ∈ (Finset.range d).filter (fun u => u.Coprime d),
      e (((((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d).val : ℝ) * ((u : ℝ) - (a : ℝ)) / d))) =
      e (-((a : ℝ) * (((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d).val : ℝ) / d)) *
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let q₁inv : ℕ := ((ZMod.unitOfCoprime q₁ hq₁d)⁻¹ : ZMod d).val
  have hq₁inv_cop : Nat.Coprime q₁inv d := by
    have hunit : IsUnit (q₁inv : ZMod d) := by
      simp only [q₁inv, ZMod.natCast_zmod_val]
      exact Units.isUnit ((ZMod.unitOfCoprime q₁ hq₁d)⁻¹)
    exact (ZMod.isUnit_iff_coprime q₁inv d).mp hunit
  have hsum : (∑ u ∈ (Finset.range d).filter (fun u => u.Coprime d),
      e ((q₁inv : ℝ) * (u : ℝ) / d)) = ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    simpa [ramanujanSumGeo, q₁inv] using (ramanujanSumGeo_coprime_eq_moebius d q₁inv hq₁inv_cop hd)
  have hinner (u : ℕ) :
      e ((q₁inv : ℝ) * ((u : ℝ) - (a : ℝ)) / d) = e ((q₁inv : ℝ) * (u : ℝ) / d) * e (-(q₁inv : ℝ) * (a : ℝ) / d) := by
    have h1 := e_add ((q₁inv : ℝ) * (u : ℝ) / d) (-((q₁inv : ℝ) * (a : ℝ) / d))
    rw [show (q₁inv : ℝ) * (u : ℝ) / d + (-((q₁inv : ℝ) * (a : ℝ) / d)) = (q₁inv : ℝ) * ((u : ℝ) - (a : ℝ)) / d from by ring] at h1
    convert h1.symm using 1
    ring_nf
  rw [Finset.sum_congr rfl (fun u hu => hinner u)]
  rw [← Finset.sum_mul]
  rw [hsum]
  dsimp [q₁inv]
  ring_nf

lemma exp_sum_eq_zero (k : ℕ) (hk : 1 < k) :
    (∑ m ∈ Finset.range k, e ((m : ℝ) / (k : ℝ))) = 0 := by
  let r : ℂ := Complex.exp (Complex.I * (2 * Real.pi / (k : ℝ)))
  have hsum : (∑ m ∈ Finset.range k, e ((m : ℝ) / (k : ℝ))) = ∑ m ∈ Finset.range k, r ^ m := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    show e ((m : ℝ) / (k : ℝ)) = r ^ m
    rw [e]
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp [show (k : ℂ) ≠ 0 from by exact_mod_cast (by omega : k ≠ 0)]
  rw [hsum]
  -- ∑ r^m = (r^k - 1)/(r - 1)(geom_sum_eq)
  have hr_ne_one : r ≠ 1 := by
    dsimp [r]
    exact exp_ne_one_of_lt k hk
  rw [geom_sum_eq hr_ne_one k]
  -- (r^k - 1)/(r - 1) = 0(r^k = 1)
  have hpow : r ^ k = 1 := by
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp [show (k : ℂ) ≠ 0 from by exact_mod_cast (by omega : k ≠ 0)]
    ring
    -- Complex.exp (Complex.I * π * 2) = 1 = Complex.exp (2πI)
    rw [show Complex.I * ↑Real.pi * 2 = 2 * ↑Real.pi * Complex.I from by ring]
    simpa using (Complex.exp_int_mul_two_pi_mul_I (1 : ℤ))
  rw [hpow]
  simp

lemma isUnit_of_natCoprime {q n : ℕ} (h : Nat.Coprime n q) : IsUnit (n : ZMod q) := by
  have h1 : (n : ZMod q) = ((n : ℤ) : ZMod q) := by norm_num
  rw [h1, ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one]
  norm_num
  exact_mod_cast (by simpa [Nat.Coprime, Nat.gcd_comm] using h)

lemma trivial_char_eq_indicator (q n : ℕ) :
    (1 : MulChar (ZMod q) ℂ) (n : ZMod q) = if Nat.Coprime n q then 1 else 0 := by
  by_cases hcop : Nat.Coprime n q
  · rw [MulChar.one_apply (isUnit_of_natCoprime hcop)]
    simp [hcop]
  · have hnu : ¬ IsUnit (n : ZMod q) := by
      intro hu
      exact hcop (natCoprime_of_isUnit hu)
    rw [MulChar.map_nonunit (1 : MulChar (ZMod q) ℂ) hnu]
    simp [hcop]

lemma sum_gcd_swap {M : Type*} [AddCommMonoid M] (q : ℕ) (f : ℕ → ℕ → M) :
    (∑ n ∈ Finset.range q, ∑ d ∈ (Nat.gcd n q).divisors, f d (n / d)) =
    (∑ d ∈ q.divisors, ∑ m ∈ Finset.range (q / d), f d m) := by
  classical
  rw [Finset.sum_sigma' (Finset.range q) (fun n => (Nat.gcd n q).divisors) (fun n d => f d (n / d))]
  rw [Finset.sum_sigma' q.divisors (fun d => Finset.range (q / d)) (fun d m => f d m)]
  refine Finset.sum_bij (fun x hx => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨n, d⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    rcases hx with ⟨hn, hd⟩
    have hdvd_gcd : d ∣ Nat.gcd n q := Nat.dvd_of_mem_divisors hd
    have hdvd_n : d ∣ n := hdvd_gcd.trans (Nat.gcd_dvd_left n q)
    have hdvd_q : d ∣ q := hdvd_gcd.trans (Nat.gcd_dvd_right n q)
    have hq_ne : q ≠ 0 := by
      intro hq0; subst hq0; omega
    constructor
    · rw [Nat.mem_divisors]
      constructor
      · exact hdvd_q
      · exact hq_ne
    · exact Nat.div_lt_div_of_lt_of_dvd hdvd_q hn
  · intro x hx y hy hxy
    rcases x with ⟨n, d⟩; rcases y with ⟨n', d'⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hx hy
    rcases (Sigma.mk.inj_iff.mp hxy) with ⟨hd, hnd⟩
    subst hd
    have hdvd : d ∣ n := (Nat.dvd_of_mem_divisors hx.2).trans (Nat.gcd_dvd_left n q)
    have hdvd' : d ∣ n' := (Nat.dvd_of_mem_divisors hy.2).trans (Nat.gcd_dvd_left n' q)
    refine Sigma.ext ?_ ?_
    · have hnd' : n / d = n' / d := eq_of_heq hnd
      calc n = (n / d) * d := (Nat.div_mul_cancel hdvd).symm
        _ = (n' / d) * d := by rw [hnd']
        _ = n' := Nat.div_mul_cancel hdvd'
    · exact HEq.rfl
  · intro b hb
    rcases b with ⟨d, m⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hb
    rcases hb with ⟨hd, hm⟩
    have hdvd_q : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hq_ne : q ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_ne
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd_q hq_pos
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      constructor
      · have hmul : d * m < d * (q / d) := Nat.mul_lt_mul_of_pos_left hm hd_pos
        have hle : d * (q / d) ≤ q := Nat.mul_div_le q d
        exact lt_of_lt_of_le hmul hle
      · rw [Nat.mem_divisors]
        constructor
        · exact Nat.dvd_gcd (Nat.dvd_mul_right d m) hdvd_q
        · exact Nat.ne_of_gt (by simpa [Nat.gcd_comm] using (Nat.gcd_pos_of_pos_left (d * m) hq_pos))
    · simp only [Sigma.mk.inj_iff]
      constructor
      · trivial
      · exact heq_of_eq (Nat.mul_div_right m hd_pos)
  · intro x hx
    rfl

noncomputable def chiChar (q i : ℕ) : MulChar (ZMod q) ℂ :=
  if hq : q = 0 then 1 else ((Fintype.equivFin (MulChar (ZMod q) ℂ)).symm ⟨i % Fintype.card (MulChar (ZMod q) ℂ), Nat.mod_lt _ (Fintype.card_pos)⟩)

lemma chiValue_eq_chiChar (q i n : ℕ) (hq : 0 < q) :
    chiValue q i n = chiChar q i (n : ZMod q) := by
  unfold chiValue chiChar
  simp [dif_neg hq.ne']

/-- The norm of `chiValue` is ≤ 1. -/
lemma chiValue_norm_le_one (q i n : ℕ) : ‖chiValue q i n‖ ≤ 1 := by
  by_cases hq0 : q = 0
  · rw [chiValue, dif_pos hq0]; norm_num
  · have hq : 0 < q := Nat.pos_of_ne_zero hq0
    rw [chiValue_eq_chiChar q i n hq]
    exact DirichletCharacter.norm_le_one (chiChar q i) (n : ZMod q)

/-- Multiplicativity of `chiValue` on natural inputs: `χ(n·m) = χ(n)·χ(m)`. -/
lemma chiValue_mul (q i n m : ℕ) : chiValue q i (n * m) = chiValue q i n * chiValue q i m := by
  unfold chiValue
  by_cases hq : q = 0 <;> simp [hq]
lemma e_eq_stdAddChar (q n : ℕ) [NeZero q] :
    e ((n : ℝ)/(q : ℝ)) = ZMod.stdAddChar (N := q) (n : ZMod q) := by
  unfold e
  rw [show ZMod.stdAddChar (N := q) (n : ZMod q) = ZMod.stdAddChar (N := q) (((n : ℕ) : ℤ) : ZMod q) from by
    congr 1
    exact (Int.cast_natCast (R := ZMod q) n).symm
  ]
  rw [ZMod.stdAddChar_coe ((n : ℕ) : ℤ)]
  congr 1
  push_cast
  ring_nf

/-- For a unit `n` (i.e. `Nat.Coprime n q`), `χ(n)·χ̄(n) = 1` (the character has unit modulus). -/
lemma chiValue_normSq_eq_one (q i n : ℕ) (hq : 0 < q) (hn : Nat.Coprime n q) :
    chiValue q i n * star (chiValue q i n) = 1 := by
  rw [chiValue_eq_chiChar q i n hq]
  have hunit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  have hnorm : ‖chiChar q i (n : ZMod q)‖ = 1 := by
    exact DirichletCharacter.unit_norm_eq_one (χ := chiChar q i) hunit.unit
  have hsq : chiChar q i (n : ZMod q) * star (chiChar q i (n : ZMod q)) = (‖chiChar q i (n : ZMod q)‖ : ℂ) ^ 2 := by
    change chiChar q i (n : ZMod q) * (starRingEnd ℂ) (chiChar q i (n : ZMod q)) = (‖chiChar q i (n : ZMod q)‖ : ℂ) ^ 2
    rw [Complex.mul_conj]
    rw [Complex.normSq_eq_norm_sq]
    norm_num
  rw [hsq, hnorm]
  norm_num
lemma gaussSumVal_eq_gaussSum (q i₀ : ℕ) [NeZero q] (hq : 0 < q) :
    gaussSumVal q i₀ = gaussSum (chiChar q i₀) (ZMod.stdAddChar (N := q)) := by
  unfold gaussSumVal gaussSum
  rw [Finset.sum_congr rfl (fun n hn => by rw [chiValue_eq_chiChar q i₀ n hq])]
  rw [Finset.sum_congr rfl (fun n hn => by rw [e_eq_stdAddChar q n])]
  refine Finset.sum_bij (fun n hn => (n : ZMod q)) ?_ ?_ ?_ ?_
  · intro n hn
    simp
  · intro n hn m hm hnm
    have hmod : n ≡ m [MOD q] := (ZMod.natCast_eq_natCast_iff n m q).mp hnm
    rw [← Nat.mod_eq_of_lt (Finset.mem_range.mp hn), ← Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]
    exact hmod
  · intro x hx
    refine ⟨x.val, ?_, ?_⟩
    · exact Finset.mem_range.mpr (ZMod.val_lt x)
    · exact ZMod.natCast_zmod_val x
  · intro n hn
    rfl

/-- Inverse of a unitary character = conjugate: `χ⁻¹ m = star(χ m)` (modulus 1 at units, 0 at non-units). -/
lemma chi_inv_eq_star (χ : DirichletCharacter ℂ q) (m : ZMod q) :
    χ⁻¹ m = star (χ m) := by
  rw [MulChar.inv_apply_eq_inv]
  by_cases h : IsUnit m
  · have hnorm : ‖χ m‖ = 1 := DirichletCharacter.unit_norm_eq_one (χ := χ) h.unit
    rw [Ring.inverse_eq_inv]
    have hmul : χ m * star (χ m) = 1 := by
      have hms : χ m * star (χ m) = ↑(Complex.normSq (χ m)) := by
        simpa only [starRingEnd_apply] using (Complex.mul_conj (χ m))
      rw [hms]
      rw [Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    exact inv_eq_of_mul_eq_one_left (by simpa [mul_comm] using hmul)
  · have hzero : χ m = 0 := MulChar.map_nonunit χ h
    simp [hzero]

/-- `gaussSum χ⁻¹ stdAddChar = χ(-1)·star(gaussSum χ stdAddChar)`(τ(χ⁻¹) = χ(−1)τ̄(χ)). -/
lemma gaussSum_inv_eq_conj (χ : DirichletCharacter ℂ q) [NeZero q] :
    gaussSum χ⁻¹ (ZMod.stdAddChar) = χ (-1) * star (gaussSum χ (ZMod.stdAddChar)) := by
  unfold gaussSum
  calc
    (∑ m : ZMod q, χ⁻¹ m * ZMod.stdAddChar m)
        = ∑ m : ZMod q, χ⁻¹ (-m) * ZMod.stdAddChar (-m) := by
            rw [Fintype.sum_equiv (Equiv.neg (ZMod q)) (fun m => χ⁻¹ (-m) * ZMod.stdAddChar (-m)) (fun m => χ⁻¹ m * ZMod.stdAddChar m) (fun m => by simp)]
    _ = ∑ m : ZMod q, (χ (-1) * star (χ m)) * star (ZMod.stdAddChar m) := by
            rw [Finset.sum_congr rfl (fun m hm => by
              have hneg : χ⁻¹ (-1 : ZMod q) = χ (-1 : ZMod q) := by
                rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]
                have hsq : χ (-1 : ZMod q) * χ (-1 : ZMod q) = 1 := by
                  rw [← map_mul]
                  simp
                exact inv_eq_of_mul_eq_one_left hsq
              have h1 : χ⁻¹ (-m) = χ (-1) * star (χ m) := by
                rw [show χ⁻¹ (-m) = χ⁻¹ (-1 : ZMod q) * χ⁻¹ m from by
                  rw [show (-m : ZMod q) = (-1 : ZMod q) * m from by simp]
                  rw [map_mul]]
                rw [hneg, chi_inv_eq_star χ m]
              have h2 : ZMod.stdAddChar (-m) = star (ZMod.stdAddChar m) := by
                rw [← AddChar.inv_apply (ZMod.stdAddChar (N := q)) m]
                rw [← congrArg (fun f : AddChar (ZMod q) ℂ => f m) (AddChar.starComp_eq_inv (by rw [ZMod.ringChar_zmod_n]; exact_mod_cast (NeZero.pos q)) (φ := ZMod.stdAddChar (N := q)))]
                rfl
              rw [h1, h2])]
    _ = χ (-1) * star (∑ m : ZMod q, χ m * ZMod.stdAddChar m) := by
            have hsum : star (∑ m : ZMod q, χ m * ZMod.stdAddChar m) = ∑ m : ZMod q, star (χ m * ZMod.stdAddChar m) := by
              simpa only [starRingEnd_apply] using (map_sum (starRingEnd ℂ) (fun m => χ m * ZMod.stdAddChar m) Finset.univ)
            rw [hsum]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun m hm => by
              rw [star_mul]
              ring)

/-- Squared modulus of the Gauss sum of a primitive Dirichlet character: `‖τ(χ)‖² = q` (Fourier inversion `dft_dft` + `fourierTransform_eq_inv_mul_gaussSum`). -/
lemma gaussSum_normSq_eq_card_of_isPrimitive (χ : DirichletCharacter ℂ q) [NeZero q] (hχ : χ.IsPrimitive) :
    gaussSum χ (ZMod.stdAddChar) * star (gaussSum χ (ZMod.stdAddChar)) = (q : ℂ) := by
  have hkey : (q : ℂ) * χ (-1) = gaussSum χ (ZMod.stdAddChar) * gaussSum χ⁻¹ (ZMod.stdAddChar) := by
    calc
      (q : ℂ) * χ (-1) = ZMod.dft (ZMod.dft χ) 1 := by
        rw [ZMod.dft_dft]
        simp
      _ = ∑ k : ZMod q, ZMod.stdAddChar (-k) * ZMod.dft χ k := by
        rw [ZMod.dft_apply]
        simp
      _ = ∑ k : ZMod q, ZMod.stdAddChar (-k) * (χ⁻¹ (-k) * gaussSum χ (ZMod.stdAddChar)) := by
        rw [Finset.sum_congr rfl (fun k hk => by rw [DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum hχ k])]
      _ = gaussSum χ (ZMod.stdAddChar) * ∑ k : ZMod q, χ⁻¹ (-k) * ZMod.stdAddChar (-k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k hk => by ring_nf)
      _ = gaussSum χ (ZMod.stdAddChar) * gaussSum χ⁻¹ (ZMod.stdAddChar) := by
        rw [show (∑ k : ZMod q, χ⁻¹ (-k) * ZMod.stdAddChar (-k)) = gaussSum χ⁻¹ (ZMod.stdAddChar) from by
          unfold gaussSum
          rw [Fintype.sum_equiv (Equiv.neg (ZMod q)) (fun k => χ⁻¹ k * ZMod.stdAddChar k) (fun k => χ⁻¹ (-k) * ZMod.stdAddChar (-k)) (fun k => by simp)]]
  rw [gaussSum_inv_eq_conj χ] at hkey
  have hmul : (q : ℂ) * χ (-1) = χ (-1) * (gaussSum χ (ZMod.stdAddChar) * star (gaussSum χ (ZMod.stdAddChar))) := by
    rw [hkey]
    ring
  have hne : χ (-1 : ZMod q) ≠ 0 := by
    have hsq : χ (-1 : ZMod q) * χ (-1 : ZMod q) = 1 := by
      rw [← map_mul]
      simp
    intro hz
    rw [hz] at hsq
    norm_num at hsq
  exact mul_left_cancel₀ hne (by
    rw [← hmul]
    ring)

/-- Change of variable ①(iii): decomposition `n = n%q₁ + q₁·((n−n%q₁)/q₁)`. -/
lemma decomp_eq (q₁ n : ℕ) (hq₁ : q₁ ≠ 0) : n = (n % q₁) + q₁ * ((n - n % q₁) / q₁) := by
  rw [show (n - n % q₁) / q₁ = n / q₁ from by
    rw [show n - n % q₁ = q₁ * (n / q₁) from by
      rw [Nat.sub_eq_iff_eq_add (Nat.mod_le n q₁)]
      exact (Nat.div_add_mod n q₁).symm]
    rw [Nat.mul_div_right (n / q₁) (Nat.pos_of_ne_zero hq₁)]]
  exact (Nat.mod_add_div n q₁).symm

/-- Change of variable ①(i): Coprime split `n.Coprime q ⟹ (n%q₁).Coprime q₁ ∧ (n%q₁+q₁·m).Coprime(q/q₁)`. -/
lemma coprime_split (q₁ q n : ℕ) (hq₁d : q₁ ∣ q) (hq₁ : q₁ ≠ 0) :
    n.Coprime q → (n % q₁).Coprime q₁ ∧ (n % q₁ + q₁ * ((n - n % q₁) / q₁)).Coprime (q / q₁) := by
  intro hnq
  constructor
  · have hnq₁ : n.Coprime q₁ := Nat.Coprime.coprime_dvd_right hq₁d hnq
    rw [Nat.coprime_iff_gcd_eq_one] at hnq₁ ⊢
    rw [← Nat.gcd_rec q₁ n, Nat.gcd_comm]
    exact hnq₁
  · have hdiv : (q / q₁) ∣ q := Nat.div_dvd_of_dvd hq₁d
    have hnq₂ : n.Coprime (q / q₁) := Nat.Coprime.coprime_dvd_right hdiv hnq
    rw [Nat.coprime_iff_gcd_eq_one] at hnq₂ ⊢
    rw [← decomp_eq q₁ n hq₁]
    exact hnq₂

/-- Periodicity of χ₁: `χ₁(a + q₁·m) = χ₁(a)` (ZMod reduction). -/
lemma chi_periodic (q₁ : ℕ) (χ₁ : DirichletCharacter ℂ q₁) (a m : ℕ) :
    χ₁ (a + q₁ * m) = χ₁ a := by
  congr 1
  simp [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]

/-- Value of the induced character changeLevel: `changeLevel χ₁ (n) = χ₁ (n mod q₁)` (unit case, `unitsMap` reduction). -/
lemma changeLevel_apply (q₁ q : ℕ) (χ₁ : DirichletCharacter ℂ q₁) (hm : q₁ ∣ q)
    (n : ZMod q) (hn : IsUnit n) :
    DirichletCharacter.changeLevel hm χ₁ n = χ₁ (ZMod.unitsMap hm hn.unit) := by
  rw [DirichletCharacter.toUnitHom_eq_char' (χ := DirichletCharacter.changeLevel hm χ₁) hn]
  rw [DirichletCharacter.changeLevel_toUnitHom]
  rw [MonoidHom.comp_apply]
  rw [MulChar.coe_toUnitHom]

/-- normSq arithmetic: `‖μ(q/q₁)·χ₁(q/q₁)·τ(χ₁)‖² ≤ q₁` (`|μ|≤1`, `|χ₁|≤1`, primitive `‖τ‖²=q₁`). -/
lemma normSq_moebius_mul_char_mul_gaussSum_le (q₁ q : ℕ) (χ₁ : DirichletCharacter ℂ q₁) [NeZero q₁] (hprim : χ₁.IsPrimitive) :
    Complex.normSq ((moebius (q / q₁) : ℂ) * χ₁ (q / q₁) * gaussSum χ₁ (ZMod.stdAddChar)) ≤ (q₁ : ℝ) := by
  have hτ : Complex.normSq (gaussSum χ₁ (ZMod.stdAddChar)) = (q₁ : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self]
    simpa [mul_comm] using (gaussSum_normSq_eq_card_of_isPrimitive χ₁ hprim)
  have hμsq : Complex.normSq (moebius (q / q₁) : ℂ) ≤ 1 := by
    rw [Complex.normSq_ofReal]
    rw [← sq]
    rw [sq_le_one_iff_abs_le_one]
    rw [moebius]
    norm_num [Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q / q₁))
  have hχsq : Complex.normSq (χ₁ (q / q₁)) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [DirichletCharacter.norm_le_one χ₁ (q / q₁), norm_nonneg (χ₁ (q / q₁))]
  have hμχ : Complex.normSq (moebius (q / q₁) : ℂ) * Complex.normSq (χ₁ (q / q₁)) ≤ 1 := by
    have h := mul_le_mul hμsq hχsq (Complex.normSq_nonneg (χ₁ (q / q₁))) (by norm_num : (0 : ℝ) ≤ 1)
    simpa using h
  rw [map_mul, map_mul]
  rw [hτ]
  nlinarith [hμχ]


/-- Bridge between `gaussSum χ (stdAddChar)` (ZMod form) and `∑_{n<q} χ↑n·e(n/q)` (ℕ form). -/
lemma gaussSum_eq_sum_range (q : ℕ) (χ : DirichletCharacter ℂ q) [NeZero q] :
    gaussSum χ (ZMod.stdAddChar) = ∑ n ∈ Finset.range q, χ ↑n * e ((n : ℝ)/q) := by
  simp [gaussSum, ZMod.stdAddChar_apply]
  refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a ha; exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro a₁ ha₁ a₂ ha₂ h; exact ZMod.val_injective q h
  · intro b hb
    refine ⟨(b : ZMod q), Finset.mem_univ _, ?_⟩
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
  · intro a ha
    rw [ZMod.toCircle_apply]
    congr 1
    · exact congrArg χ (ZMod.natCast_zmod_val a).symm
    · rw [show e (↑(a.val)/↑q) = Complex.exp (2*↑Real.pi*Complex.I * ↑((↑(a.val) : ℝ)/(↑q : ℝ))) from rfl]
      congr 1
      rw [Complex.ofReal_div]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
      ring

/-- Bridge between `gaussSum (changeLevel χ₁) (stdAddChar)` and `∑_{(n,q)=1} χ₁(n%q₁)e(n/q)` (changeLevel takes the χ₁ reduction at units, 0 at non-units). -/
lemma gaussSum_changeLevel_eq_sum (q₁ q : ℕ) (χ₁ : DirichletCharacter ℂ q₁) [NeZero q₁] [NeZero q] (hm : q₁ ∣ q) :
    gaussSum (DirichletCharacter.changeLevel hm χ₁) (ZMod.stdAddChar) =
      ∑ n ∈ (Finset.range q).filter (fun n => n.Coprime q), χ₁ (n % q₁) * e ((n : ℝ)/q) := by
  rw [gaussSum_eq_sum_range q (DirichletCharacter.changeLevel hm χ₁)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hcop : n.Coprime q
  · simp [if_pos hcop, changeLevel_apply q₁ q χ₁ hm (↑n : ZMod q) ((ZMod.isUnit_iff_coprime n q).mpr hcop), ZMod.unitsMap_val]
    left
    exact congrArg χ₁ (ZMod.cast_natCast hm n)
  · simp [if_neg hcop, MulChar.map_nonunit (DirichletCharacter.changeLevel hm χ₁) ((ZMod.isUnit_iff_coprime n q).not.mpr hcop)]

/-- Inner `∧` split: `x.Coprime q₁` extracted from the filter predicate (`Finset.filter_filter` + `sum_filter`). -/
lemma hinner_split (q₁ q : ℕ) (χ₁ : DirichletCharacter ℂ q₁) (x : ℕ) :
    (∑ a ∈ (Finset.range (q/q₁)).filter (fun a => x.Coprime q₁ ∧ (x+q₁*a).Coprime (q/q₁)), χ₁ ↑x * e (↑x/↑q) * e (↑a/(↑q/↑q₁))) =
      (if x.Coprime q₁ then ∑ a ∈ (Finset.range (q/q₁)).filter (fun a => (x+q₁*a).Coprime (q/q₁)), χ₁ ↑x * e (↑x/↑q) * e (↑a/(↑q/↑q₁)) else 0) := by
  rw [← Finset.filter_filter]
  rw [Finset.sum_filter]
  rw [Finset.sum_filter]
  by_cases hx : x.Coprime q₁ <;> simp [hx, Finset.sum_filter]

/-- Inner Ramanujan sum evaluation: `∑_{i,(x+q₁i,d)=1} e(i/d) = e(−x·q₁⁻¹/d)·μ(d)` (`d=q/q₁`). -/
lemma hinner_eval (q₁ q : ℕ) (hm : q₁ ∣ q) (hcop : Nat.Coprime (q / q₁) q₁) [NeZero q₁] [NeZero q] (x : ℕ) :
    (∑ i ∈ (Finset.range (q/q₁)).filter (fun i => (x+q₁*i).Coprime (q/q₁)), e (↑i/↑(q/q₁))) =
    e (-(↑x * (↑(ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop)) : ZMod (q/q₁))⁻¹.val / ↑(q/q₁))) * ↑(ArithmeticFunction.moebius (q/q₁)) := by
  have hd : 0 < q / q₁ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hm) (Nat.pos_of_ne_zero (NeZero.ne q₁))
  rw [innerSum_changeVar q₁ (q/q₁) x (Nat.coprime_comm.mp hcop) hd]
  rw [innerSum_eval q₁ (q/q₁) x (Nat.coprime_comm.mp hcop) hd]

/-- Multiplicative-shift CRT identity: `e(x/q)·e(−x·q₁⁻¹/(q/q₁)) = e((q/q₁)⁻¹·x/q₁)`. -/
lemma hshift (q₁ q : ℕ) [NeZero q₁] [NeZero q] (hm : q₁ ∣ q) (hcop : Nat.Coprime (q/q₁) q₁)
    (hq₁gt1 : 1 < q₁) (hdgt1 : 1 < q/q₁) (x : ℕ) :
    e (↑x/↑q) * e (-(↑x * (↑(ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop)) : ZMod (q/q₁))⁻¹.val / ↑(q/q₁))) =
    e ((((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ : ZMod q₁).val * ↑x) / ↑q₁) := by
  haveI : NeZero (q/q₁) := ⟨Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hdgt1)⟩
  haveI : Fact (1 < q/q₁) := ⟨hdgt1⟩
  haveI : Fact (1 < q₁) := ⟨hq₁gt1⟩
  rw [e_add]
  set u : ℕ := (↑(ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop)) : ZMod (q/q₁))⁻¹.val with hu_def
  set v : ℕ := ((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ : ZMod q₁).val with hv_def
  have hvinv : ((↑v : ZMod q₁) * (q/q₁ : ZMod q₁)) = 1 := by
    rw [hv_def]
    rw [show (↑(((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ : ZMod q₁).val) : ZMod q₁) = ((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ : ZMod q₁) from ZMod.natCast_zmod_val ((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ : ZMod q₁)]
    rw [← ZMod.coe_unitOfCoprime]
    exact Units.inv_mul (ZMod.unitOfCoprime (q/q₁) hcop)
  have huinv : ((↑u : ZMod (q/q₁)) * (q₁ : ZMod (q/q₁))) = 1 := by
    rw [hu_def]
    rw [show (↑(((ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop))⁻¹ : ZMod (q/q₁)).val) : ZMod (q/q₁)) = ((ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop))⁻¹ : ZMod (q/q₁)) from ZMod.natCast_zmod_val ((ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop))⁻¹ : ZMod (q/q₁))]
    rw [← ZMod.coe_unitOfCoprime]
    exact Units.inv_mul (ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop))
  have hu1 : 1 ≤ u := by
    rw [hu_def]
    apply Nat.succ_le_of_lt
    apply Nat.pos_of_ne_zero
    exact (ZMod.val_ne_zero ((↑(ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop)) : ZMod (q/q₁))⁻¹)).mpr (by
      intro h
      have h1 : (↑(ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop)) : ZMod (q/q₁))⁻¹ * (↑(ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop)) : ZMod (q/q₁)) = 1 := Units.inv_mul (ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop))
      rw [h] at h1
      have h0 : (0 : ZMod (q/q₁)) * (↑(ZMod.unitOfCoprime q₁ (Nat.coprime_comm.mp hcop)) : ZMod (q/q₁)) = 0 := zero_mul _
      have hbad : (1 : ZMod (q/q₁)) = 0 := h1.symm.trans h0
      have hval : (1 : ZMod (q/q₁)).val = (0 : ZMod (q/q₁)).val := congrArg ZMod.val hbad
      rw [ZMod.val_one (q/q₁), ZMod.val_zero] at hval
      norm_num at hval)
  have hv1 : 1 ≤ v := by
    rw [hv_def]
    apply Nat.succ_le_of_lt
    apply Nat.pos_of_ne_zero
    exact (ZMod.val_ne_zero ((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ : ZMod q₁)).mpr (by
      intro h
      have h1 : ((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ : ZMod q₁) * (↑(ZMod.unitOfCoprime (q/q₁) hcop) : ZMod q₁) = 1 := Units.inv_mul (ZMod.unitOfCoprime (q/q₁) hcop)
      rw [h] at h1
      have h0 : (0 : ZMod q₁) * (↑(ZMod.unitOfCoprime (q/q₁) hcop) : ZMod q₁) = 0 := zero_mul _
      have hbad : (1 : ZMod q₁) = 0 := h1.symm.trans h0
      have hval : (1 : ZMod q₁).val = (0 : ZMod q₁).val := congrArg ZMod.val hbad
      rw [ZMod.val_one q₁, ZMod.val_zero] at hval
      norm_num at hval)
  have hge : 1 ≤ u * q₁ + v * (q/q₁) := by
    have hu_pos : 0 < u := by omega
    have hq_pos : 0 < q₁ := by omega
    have hmul_pos : 0 < u * q₁ := Nat.mul_pos hu_pos hq_pos
    exact Nat.le_trans (Nat.succ_le_of_lt hmul_pos) (Nat.le_add_right (u * q₁) (v * (q/q₁)))
  have hdvd : q ∣ (u * q₁ + v * (q/q₁) - 1) := by
    have hcop' : q₁.Coprime (q/q₁) := Nat.coprime_comm.mp hcop
    have h₁ : q₁ ∣ (u * q₁ + v * (q/q₁) - 1) := by
      have hcong : ((u * q₁ + v * (q/q₁) : ℕ) : ZMod q₁) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
        rw [ZMod.natCast_self]
        rw [hvinv]
        ring
      rw [Nat.dvd_iff_mod_eq_zero]
      have hsub : ((u * q₁ + v * (q/q₁) - 1 : ℕ) : ZMod q₁) = 0 := by
        rw [Nat.cast_sub hge, hcong]
        ring
      have hval := congrArg ZMod.val hsub
      simpa [ZMod.val_natCast, Nat.zero_mod] using hval
    have h₂ : (q/q₁) ∣ (u * q₁ + v * (q/q₁) - 1) := by
      have hcong : ((u * q₁ + v * (q/q₁) : ℕ) : ZMod (q/q₁)) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
        rw [ZMod.natCast_self]
        rw [huinv]
        ring
      rw [Nat.dvd_iff_mod_eq_zero]
      have hsub : ((u * q₁ + v * (q/q₁) - 1 : ℕ) : ZMod (q/q₁)) = 0 := by
        rw [Nat.cast_sub hge, hcong]
        ring
      have hval := congrArg ZMod.val hsub
      simpa [ZMod.val_natCast, Nat.zero_mod] using hval
    conv_lhs => rw [← show q₁ * (q/q₁) = q from by rw [Nat.mul_comm]; exact Nat.div_mul_cancel hm]
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop' h₁ h₂
  rcases hdvd with ⟨k, hk⟩
  have hq : (↑q : ℝ) = (↑q₁ : ℝ) * (↑(q/q₁) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hm]
  have hkℝ : ((↑u : ℝ) * (↑q₁ : ℝ) + (↑v : ℝ) * (↑(q/q₁) : ℝ) - 1 : ℝ) = (↑q : ℝ) * (↑k : ℝ) := by
    have hk' : (↑(u * q₁ + v * (q/q₁) - 1) : ℝ) = (↑(q * k) : ℝ) := by exact_mod_cast hk
    rw [Nat.cast_sub hge] at hk'
    norm_num at hk'
    exact hk'
  have hreal : (↑x : ℝ) / (↑q : ℝ) - (↑x : ℝ) * (↑u : ℝ) / (↑(q/q₁) : ℝ) = (↑v : ℝ) * (↑x : ℝ) / (↑q₁ : ℝ) - (↑x : ℝ) * (↑k : ℝ) := by
    rw [Nat.cast_div hm (show (↑q₁ : ℝ) ≠ 0 from by exact_mod_cast (NeZero.ne q₁))]
    field_simp [show (↑q : ℝ) ≠ 0 from by exact_mod_cast (NeZero.ne q), show (↑q₁ : ℝ) ≠ 0 from by exact_mod_cast (NeZero.ne q₁)]
    ring_nf
    rw [hq]
    rw [hq] at hkℝ
    ring_nf
    have hv : (↑v : ℝ) * (↑(q/q₁) : ℝ) = (↑q₁ : ℝ) * (↑(q/q₁) : ℝ) * (↑k : ℝ) - (↑u : ℝ) * (↑q₁ : ℝ) + 1 := by linarith [hkℝ]
    rw [show (↑x : ℝ) * ↑q₁ * ↑(q/q₁) * ↑v = ↑x * ↑q₁ * (↑v * ↑(q/q₁)) from by ring]
    rw [hv]
    ring
  change e ((↑x : ℝ) / (↑q : ℝ) - (↑x : ℝ) * (↑u : ℝ) / (↑(q/q₁) : ℝ)) = e ((↑v : ℝ) * (↑x : ℝ) / (↑q₁ : ℝ))
  rw [hreal]
  rw [show (↑v : ℝ) * (↑x : ℝ) / (↑q₁ : ℝ) - (↑x : ℝ) * (↑k : ℝ) = (↑v : ℝ) * (↑x : ℝ) / (↑q₁ : ℝ) + ↑(-(↑(x * k) : ℤ)) from by
    simp [Int.cast_neg, Nat.cast_mul]
    ring]
  exact e_periodic ((↑v : ℝ) * (↑x : ℝ) / (↑q₁ : ℝ)) (-(↑(x * k) : ℤ))

lemma chiValue_mul_star_eq (q i n m : ℕ) (hq : 0 < q) (hn : Nat.Coprime n q) :
    chiValue q i n * star (chiValue q i (n * m)) = star (chiValue q i m) := by
  rw [chiValue_mul q i n m]
  rw [star_mul]
  rw [show chiValue q i n * (star (chiValue q i m) * star (chiValue q i n)) = (chiValue q i n * star (chiValue q i n)) * star (chiValue q i m) from by ring]
  rw [chiValue_normSq_eq_one q i n hq hn]
  simp

/-- `% q`-periodic version: `χ(n)·χ̄((n·m) % q) = χ̄(m)` for a unit `n` (for the change of variable `m↦nm mod q`). -/
lemma chiValue_mul_star_eq_mod (q i n m : ℕ) (hq : 0 < q) (hn : Nat.Coprime n q) :
    chiValue q i n * star (chiValue q i ((n * m) % q)) = star (chiValue q i m) := by
  have hmod : chiValue q i ((n * m) % q) = chiValue q i (n * m) := by
    rw [chiValue_eq_chiChar q i ((n * m) % q) hq, chiValue_eq_chiChar q i (n * m) hq]
    congr 1
    simp
  rw [hmod]
  exact chiValue_mul_star_eq q i n m hq hn

lemma hfrac_lemma (q d m : ℕ) (hdvd_q : d ∣ q) (hq_pos : 0 < q) :
    ((d*m : ℕ) : ℝ)/(q : ℝ) = (m : ℝ)/((q/d : ℕ) : ℝ) := by
  have hdq : (d : ℝ) * ((q/d : ℕ) : ℝ) = (q : ℝ) := by
    rw [← Nat.cast_mul]; congr 1; rw [Nat.mul_comm]; exact (Nat.div_mul_cancel hdvd_q)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd_q hq_pos
  have hqd_pos : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq_pos hdvd_q) hd_pos
  rw [Nat.cast_mul]
  field_simp [show (q : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hq_pos),
    show ((q/d : ℕ) : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hqd_pos)]
  ring_nf
  nlinarith

/-- Change of variable ③: e exponent split `e((a+q₁m)/q) = e(a/q)·e(m/(q/q₁))` (`hfrac_lemma` + `e_add` + `Nat.cast_div`). -/
lemma e_split_add (q₁ q a m : ℕ) (hq₁d : q₁ ∣ q) (hq₁ : 0 < q₁) (hq : 0 < q) :
    e ((a + q₁ * m : ℝ) / q) = e ((a : ℝ)/q) * e ((m : ℝ)/(q/q₁)) := by
  rw [add_div]
  rw [e_add]
  congr 1
  rw [← Nat.cast_mul]
  rw [hfrac_lemma q q₁ m hq₁d hq]
  congr 1
  rw [Nat.cast_div hq₁d (by exact_mod_cast (Nat.ne_of_gt hq₁))]

/-- Double-sum change of variable (prod form sum_bij): rearrange `∑_{(n,q)=1} χ₁(n%q₁)e(n/q)` as `∑_{a,(a,q₁)=1} χ₁(a)e(a/q)·∑_{m,(a+q₁m,q/q₁)=1} e(m/(q/q₁))` (classical rearrangement, paper §8.2 does not expand). -/
lemma hdouble_prod (q₁ q : ℕ) (χ₁ : DirichletCharacter ℂ q₁) (hm : q₁ ∣ q) (hq₁ : q₁ ≠ 0) (hq : 0 < q) :
    (∑ n ∈ (Finset.range q).filter (fun n => n.Coprime q), χ₁ (n % q₁) * e ((n : ℝ)/q)) =
      ∑ p ∈ ((Finset.range q₁).product (Finset.range (q/q₁))).filter (fun p => p.1.Coprime q₁ ∧ (p.1 + q₁*p.2).Coprime (q/q₁)),
        χ₁ p.1 * e ((p.1 : ℝ)/q) * e ((p.2 : ℝ)/(q/q₁)) := by
  refine Finset.sum_bij (fun n _ => (n % q₁, (n - n % q₁) / q₁)) ?_ ?_ ?_ ?_
  · intro n hn
    have hn_cop : n.Coprime q := (Finset.mem_filter.mp hn).2
    have hn_lt : n < q := Finset.mem_range.mp (Finset.mem_of_mem_filter n hn)
    have hsplit := coprime_split q₁ q n hm hq₁ hn_cop
    have hm_lt : (n - n % q₁) / q₁ < q / q₁ := by
      rw [show (n - n % q₁) / q₁ = n / q₁ from by
        rw [show n - n % q₁ = q₁ * (n / q₁) from by
          rw [Nat.sub_eq_iff_eq_add (Nat.mod_le n q₁)]
          exact (Nat.div_add_mod n q₁).symm]
        rw [Nat.mul_div_right (n / q₁) (Nat.pos_of_ne_zero hq₁)]]
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hq₁)]
      rw [Nat.div_mul_cancel hm]
      exact hn_lt
    change (n % q₁, (n - n % q₁) / q₁) ∈ ((Finset.range q₁) ×ˢ (Finset.range (q/q₁))).filter (fun p => p.1.Coprime q₁ ∧ (p.1 + q₁*p.2).Coprime (q/q₁))
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_product]
      constructor
      · exact Finset.mem_range.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero hq₁))
      · exact Finset.mem_range.mpr hm_lt
    · constructor
      · exact hsplit.1
      · simpa using hsplit.2
  · intro n₁ hn₁ n₂ hn₂ h
    have h₁ : n₁ % q₁ = n₂ % q₁ := congrArg Prod.fst h
    have h₂ : (n₁ - n₁ % q₁) / q₁ = (n₂ - n₂ % q₁) / q₁ := congrArg Prod.snd h
    rw [decomp_eq q₁ n₁ hq₁, decomp_eq q₁ n₂ hq₁]
    rw [h₂, h₁]
  · intro b hb
    have hb_filt := Finset.mem_filter.mp hb
    have hb_mem := Finset.mem_product.mp hb_filt.1
    have hb_cond : b.1.Coprime q₁ ∧ (b.1 + q₁*b.2).Coprime (q/q₁) := hb_filt.2
    have hb₁ : b.1 < q₁ := Finset.mem_range.mp hb_mem.1
    have hb₂ : b.2 < q / q₁ := Finset.mem_range.mp hb_mem.2
    have hqdecomp : q₁ * (q / q₁) = q := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel hm
    refine ⟨b.1 + q₁ * b.2, ?_, ?_⟩
    · rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_range]
        have hb₁' : b.1 ≤ q₁ - 1 := Nat.le_pred_of_lt hb₁
        have hb₂' : b.2 ≤ q / q₁ - 1 := Nat.le_pred_of_lt hb₂
        nlinarith [hqdecomp]
      · rw [show q = q₁ * (q / q₁) from hqdecomp.symm]
        refine Nat.Coprime.mul_right ?_ hb_cond.2
        rw [Nat.coprime_iff_gcd_eq_one]
        rw [Nat.gcd_comm]
        rw [Nat.gcd_rec q₁ (b.1 + q₁ * b.2)]
        simpa [Nat.add_mul_mod_self_left b.1 q₁ b.2, Nat.mod_eq_of_lt hb₁] using (Nat.coprime_iff_gcd_eq_one.mp hb_cond.1)
    · ext <;> simp
      · exact Nat.mod_eq_of_lt hb₁
      · rw [show b.1 % q₁ = b.1 from Nat.mod_eq_of_lt hb₁]
        rw [Nat.add_sub_cancel_left]
        rw [Nat.mul_div_right b.2 (Nat.pos_of_ne_zero hq₁)]
  · intro n hn
    rw [decomp_eq q₁ n hq₁]
    rw [Nat.cast_add, Nat.cast_mul]
    rw [e_split_add q₁ q (n % q₁) ((n - n % q₁) / q₁) hm (Nat.pos_of_ne_zero hq₁) hq]
    simpa [Nat.add_mul_mod_self_left, Nat.mod_mod, mul_div_cancel₀, show (q₁ : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt (Nat.pos_of_ne_zero hq₁)), mul_assoc]

/-- Injectivity of `m ↦ (n·m) % q` on `range q` for a unit `n` (injectivity of the change of variable `sum_bij`). -/
lemma mul_mod_inj (q n : ℕ) (hq : 0 < q) (hn : Nat.Coprime n q) {m₁ m₂ : ℕ}
    (h₁ : m₁ < q) (h₂ : m₂ < q) (h : (n * m₁) % q = (n * m₂) % q) : m₁ = m₂ := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hmod : (n * m₁ : ZMod q) = (n * m₂ : ZMod q) := by
    apply ZMod.val_injective
    simp [ZMod.val_mul, ZMod.val_natCast, h]
  have hunit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  have hcancel : (m₁ : ZMod q) = (m₂ : ZMod q) := by
    have h' : (n : ZMod q) * (m₁ : ZMod q) = (n : ZMod q) * (m₂ : ZMod q) := by
      simpa [Nat.cast_mul] using hmod
    exact hunit.mul_left_cancel h'
  simpa [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using (congrArg ZMod.val hcancel)
/-- Star-conjugate orthogonality: (1/φ(q)) ∑_χ χ̄(n) χ(m) = indicator(n ≡ m). -/
lemma char_orthogonality_conj (q : ℕ) (n : ℕ) (m : ℕ) (hq : 0 < q) :
    (1 / (eulerPhi q : ℂ)) * (∑ i ∈ charIndexSet q, star (chiValue q i n) * chiValue q i m) =
      (if n ≡ m [MOD q] ∧ Nat.Coprime (n*m) q then 1 else 0) := by
  rw [Finset.sum_congr rfl (fun i hi => mul_comm (star (chiValue q i n)) (chiValue q i m))]
  rw [char_orthogonality q m n hq]
  simpa [show (m ≡ n [MOD q] ∧ (m*n).Coprime q) = (n ≡ m [MOD q] ∧ (n*m).Coprime q) from by
    apply propext
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨Nat.ModEq.symm h1, by simpa [Nat.mul_comm] using h2⟩]

/-- Surjectivity of `m ↦ (n·m) % q` on `range q` for a unit `n` (surjectivity of the change of variable `sum_bij`). -/
lemma mul_mod_surj (q n : ℕ) (hq : 0 < q) (hn : Nat.Coprime n q) :
    ∀ b ∈ Finset.range q, ∃ m ∈ Finset.range q, (n * m) % q = b := by
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hunit : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hn
  intro b hb
  let m := ((hunit.unit⁻¹ : (ZMod q)ˣ) * (b : ZMod q)).val
  refine ⟨m, ?_, ?_⟩
  · rw [Finset.mem_range]
    simpa [m] using (ZMod.val_lt (((hunit.unit⁻¹ : (ZMod q)ˣ) * (b : ZMod q) : ZMod q)))
  · have hval : (m : ZMod q) = (hunit.unit⁻¹ : (ZMod q)ˣ) * (b : ZMod q) := by
      simpa [m] using (ZMod.natCast_zmod_val (((hunit.unit⁻¹ : (ZMod q)ˣ) * (b : ZMod q) : ZMod q)))
    have hb' : (b : ZMod q) = (n : ZMod q) * (m : ZMod q) := by
      rw [hval]
      change (b : ZMod q) = (n : ZMod q) * ((hunit.unit⁻¹ : (ZMod q)ˣ).val * (b : ZMod q))
      rw [← mul_assoc]
      rw [show (n : ZMod q) * (hunit.unit⁻¹ : (ZMod q)ˣ).val = 1 from by
        simpa using congrArg (fun u : (ZMod q)ˣ => (u : ZMod q)) (Units.mul_inv hunit.unit)]
      rw [one_mul]
    have hz : (n * m : ZMod q) = (b : ZMod q) := by
      simpa [Nat.cast_mul] using hb'.symm
    have hval' : (n * m) % q = b % q := by
      simpa [ZMod.val_mul, ZMod.val_natCast] using (congrArg ZMod.val hz)
    have hbmod : b % q = b := Nat.mod_eq_of_lt (by simpa [Finset.mem_range] using hb)
    simpa [hbmod] using hval'

/-- Change of variable `m ↦ nm` (inner sum): `∑_m χ̄(m)e((1−m)n/q) = ∑_m χ(n)χ̄(m)e((n−m)/q)` (change of variable `sum_bij`, `gauss_sum_bound` step 2). -/
lemma inner_sum_changeVar (q i n : ℕ) (hq : 0 < q) (hn : Nat.Coprime n q) :
    (∑ m ∈ Finset.range q, star (chiValue q i m) * e (((1:ℝ)-(m:ℝ))*(n:ℝ)/q)) =
    ∑ m ∈ Finset.range q, chiValue q i n * star (chiValue q i m) * e (((n:ℝ)-(m:ℝ))/q) := by
  refine Finset.sum_bij (fun m hm => (n*m)%q) ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  · intro m₁ hm₁ m₂ hm₂ h
    exact mul_mod_inj q n hq hn (Finset.mem_range.mp hm₁) (Finset.mem_range.mp hm₂) h
  · intro b hb
    simpa using mul_mod_surj q n hq hn b hb
  · intro m hm
    rw [← chiValue_mul_star_eq_mod q i n m hq hn]
    congr 1
    symm
    have hmod : (n*m) % q = (n*m) - q * ((n*m) / q) := by
      have h := Nat.mod_add_div (n*m) q
      omega
    have hle : q * ((n*m) / q) ≤ n*m := by
      have h := Nat.mod_add_div (n*m) q
      omega
    have hℝ : (((n*m) % q : ℕ) : ℝ) = (n*m : ℝ) - (q : ℝ) * (((n*m) / q : ℕ) : ℝ) := by
      rw [hmod]
      rw [Nat.cast_sub hle]
      rw [Nat.cast_mul]
      norm_num
    have harg : ((n:ℝ)-((n*m)%q : ℕ))/q = (((1:ℝ)-(m:ℝ))*(n:ℝ)/q) + (((n*m)/q : ℕ) : ℝ) := by
      field_simp [show (q : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hq)]
      nlinarith [hℝ]
    rw [harg]
    apply e_periodic (((1:ℝ)-(m:ℝ))*(n:ℝ)/q) ((n*m)/q : ℕ)

/-- Primitive-free shift lemma: `∑_{a,(a,q)=1} χ(a) e(ba/q) = χ(b⁻¹) gaussSumVal` (for any coprime `b`, no primitivity needed). -/
lemma gaussSum_mulShift_general (q i b : ℕ) [NeZero q] (hb : Nat.Coprime b q) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), chiValue q i a * e ((b * a : ℝ) / q))
  = (chiValue q i (((ZMod.unitOfCoprime b hb)⁻¹ : ZMod q).val) : ℂ) * gaussSumVal q i := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [gaussSumVal]
  rw [show (∑ n ∈ Finset.range q, chiValue q i n * e ((n : ℝ) / q)) = (∑ n ∈ (Finset.range q).filter (fun n => n.Coprime q), chiValue q i n * e ((n : ℝ) / q)) from by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hcop : n.Coprime q
    · simp [hcop]
    · have hzero : chiValue q i n = 0 := by
        rw [chiValue_eq_chiChar q i n hq]
        exact MulChar.map_nonunit (chiChar q i) (by intro hunit; exact hcop ((ZMod.isUnit_iff_coprime n q).mp hunit))
      simp [hzero, hcop]
  ]
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun a _ => (b*a) % q) ?hi ?inj ?surj ?h
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    constructor
    · exact Nat.mod_lt _ hq
    · rw [← ZMod.isUnit_iff_coprime]
      have hcast : (((b*a) % q : ℕ) : ZMod q) = (b : ZMod q) * (a : ZMod q) := by
        rw [← ZMod.natCast_zmod_val ((b*a : ZMod q))]
        simp
      rw [hcast]
      exact ((ZMod.isUnit_iff_coprime b q).mpr hb).mul ((ZMod.isUnit_iff_coprime a q).mpr ha.2)
  · intro a₁ ha₁ a₂ ha₂ h
    exact mul_mod_inj q b hq hb (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1) (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1) h
  · intro b' hb'
    rcases mul_mod_surj q b hq hb b' (Finset.mem_filter.mp hb').1 with ⟨m, hm, hmb⟩
    refine ⟨m, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hb' ⊢
      constructor
      · exact Finset.mem_range.mp hm
      · rw [← ZMod.isUnit_iff_coprime]
        have hcast : (b' : ZMod q) = (b : ZMod q) * (m : ZMod q) := by
          rw [show (b' : ZMod q) = (((b*m) % q : ℕ) : ZMod q) from by rw [hmb]]
          rw [← ZMod.natCast_zmod_val ((b*m : ZMod q))]
          simp
        have hunit_m : IsUnit (m : ZMod q) := by
          have hb'unit : IsUnit (b' : ZMod q) := (ZMod.isUnit_iff_coprime b' q).mpr hb'.2
          have hb_unit : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hb
          rw [hcast] at hb'unit
          rw [mul_comm] at hb'unit
          exact (IsUnit.mul_right_iff hb_unit).mp hb'unit
        exact hunit_m
    · exact hmb
  · intro a ha
    rw [show (↑b : ℝ) * (↑a : ℝ) = ↑(b * a) from by norm_num]
    rw [e_nat_mod (b*a) q hq]
    have hstar : star (chiValue q i b) * chiValue q i ((b*a) % q) = chiValue q i a := by
      have hmul : chiValue q i b * star (chiValue q i ((b*a) % q)) = star (chiValue q i a) := chiValue_mul_star_eq_mod q i b a hq hb
      have hconj : chiValue q i ((b*a) % q) * star (chiValue q i b) = chiValue q i a := by
        simpa [star_mul, star_star] using (congrArg star hmul)
      simpa [mul_comm] using hconj
    have hbinv : star (chiValue q i b) = (chiValue q i (((ZMod.unitOfCoprime b hb)⁻¹ : ZMod q).val) : ℂ) := by
      have hnorm : chiValue q i b * star (chiValue q i b) = 1 := chiValue_normSq_eq_one q i b hq hb
      have hstar_inv : star (chiValue q i b) = (chiValue q i b)⁻¹ := by
        exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hnorm)
      rw [hstar_inv]
      rw [chiValue_eq_chiChar q i b hq]
      rw [chiValue_eq_chiChar q i (((ZMod.unitOfCoprime b hb)⁻¹ : ZMod q).val) hq]
      rw [ZMod.natCast_zmod_val ((ZMod.unitOfCoprime b hb)⁻¹ : ZMod q)]
      rw [show (↑(ZMod.unitOfCoprime b hb))⁻¹ = (b : ZMod q)⁻¹ from by
        rw [← ZMod.coe_unitOfCoprime]]
      have hb_unit : IsUnit (↑b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hb
      have h_mul : (chiChar q i) (↑b)⁻¹ * (chiChar q i) ↑b = 1 := by
        rw [← map_mul (chiChar q i) ((↑b : ZMod q)⁻¹) (↑b : ZMod q)]
        rw [show (↑b : ZMod q)⁻¹ * (↑b : ZMod q) = 1 from by
          rw [mul_comm]
          rw [ZMod.mul_inv_eq_gcd (↑b : ZMod q)]
          rw [ZMod.val_natCast]
          have hgcd : (b % q).gcd q = 1 := by
            rw [← Nat.gcd_rec q b, Nat.gcd_comm]
            exact Nat.coprime_iff_gcd_eq_one.mp hb
          rw [hgcd]
          norm_num]
        rw [MulChar.map_one]
      have hb_ne : (chiChar q i) ↑b ≠ 0 := by
        rw [← chiValue_eq_chiChar q i b hq]
        intro hzero
        have hnorm' := chiValue_normSq_eq_one q i b hq hb
        rw [hzero] at hnorm'
        norm_num at hnorm'
      exact ((mul_eq_one_iff_eq_inv₀ hb_ne).mp h_mul).symm
    rw [← hstar]
    rw [hbinv]
    ring



/-- Primitive-free shift lemma (Dirichlet/MulChar version): `∑_{a,(a,q)=1} χ(a) e(ba/q) = χ(b⁻¹) τ(χ)`. -/
lemma gaussSum_mulShift_char (q : ℕ) (χ : DirichletCharacter ℂ q) (b : ℕ) [NeZero q] (hb : Nat.Coprime b q) :
    (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), χ (a : ZMod q) * e ((b * a : ℝ) / q))
  = χ (((ZMod.unitOfCoprime b hb)⁻¹ : ZMod q)) * gaussSum χ (ZMod.stdAddChar) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [gaussSum_eq_sum_range q χ]
  rw [show (∑ n ∈ Finset.range q, χ (n : ZMod q) * e ((n : ℝ) / q)) = (∑ n ∈ (Finset.range q).filter (fun n => n.Coprime q), χ (n : ZMod q) * e ((n : ℝ) / q)) from by
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hcop : n.Coprime q
    · simp [hcop]
    · have hz : χ (n : ZMod q) = 0 := MulChar.map_nonunit χ (by intro hunit; exact hcop ((ZMod.isUnit_iff_coprime n q).mp hunit))
      simp [hz, hcop]
  ]
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun a _ => (b*a) % q) ?hi ?inj ?surj ?h
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    constructor
    · exact Nat.mod_lt _ hq
    · rw [← ZMod.isUnit_iff_coprime]
      have hcast : (((b*a) % q : ℕ) : ZMod q) = (b : ZMod q) * (a : ZMod q) := by
        rw [← ZMod.natCast_zmod_val ((b*a : ZMod q))]
        simp
      rw [hcast]
      exact ((ZMod.isUnit_iff_coprime b q).mpr hb).mul ((ZMod.isUnit_iff_coprime a q).mpr ha.2)
  · intro a₁ ha₁ a₂ ha₂ h
    exact mul_mod_inj q b hq hb (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1) (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1) h
  · intro b' hb'
    rcases mul_mod_surj q b hq hb b' (Finset.mem_filter.mp hb').1 with ⟨m, hm, hmb⟩
    refine ⟨m, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hb' ⊢
      constructor
      · exact Finset.mem_range.mp hm
      · rw [← ZMod.isUnit_iff_coprime]
        have hcast : (b' : ZMod q) = (b : ZMod q) * (m : ZMod q) := by
          rw [show (b' : ZMod q) = (((b*m) % q : ℕ) : ZMod q) from by rw [hmb]]
          rw [← ZMod.natCast_zmod_val ((b*m : ZMod q))]
          simp
        have hunit_m : IsUnit (m : ZMod q) := by
          have hb'unit : IsUnit (b' : ZMod q) := (ZMod.isUnit_iff_coprime b' q).mpr hb'.2
          have hb_unit : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hb
          rw [hcast] at hb'unit
          rw [mul_comm] at hb'unit
          exact (IsUnit.mul_right_iff hb_unit).mp hb'unit
        exact hunit_m
    · exact hmb
  · intro a ha
    rw [show (↑b : ℝ) * (↑a : ℝ) = ↑(b * a) from by norm_num]
    rw [e_nat_mod (b*a) q hq]
    have hstar : star (χ (b : ZMod q)) * χ ((b*a)%q : ZMod q) = χ (a : ZMod q) := by
      have hcast : (((b*a)%q : ℕ) : ZMod q) = (b : ZMod q) * (a : ZMod q) := by
        rw [← ZMod.natCast_zmod_val ((b*a : ZMod q))]
        simp
      rw [hcast]
      rw [map_mul χ (b : ZMod q) (a : ZMod q)]
      rw [← mul_assoc]
      have hnorm : star (χ (b : ZMod q)) * χ (b : ZMod q) = 1 := by
        rw [show star (χ (b : ZMod q)) = χ⁻¹ (b : ZMod q) from (chi_inv_eq_star χ (b : ZMod q)).symm]
        rw [MulChar.inv_apply_eq_inv χ (b : ZMod q)]
        rw [Ring.inverse_eq_inv]
        have hunit : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).mpr hb
        have hnorm1 : ‖χ (b : ZMod q)‖ = 1 := DirichletCharacter.unit_norm_eq_one (χ := χ) hunit.unit
        have hbne : χ (b : ZMod q) ≠ 0 := by
          intro hz
          rw [hz] at hnorm1
          norm_num at hnorm1
        exact inv_mul_cancel₀ hbne
      rw [hnorm]
      ring
    have hbinv : star (χ (b : ZMod q)) = χ (((ZMod.unitOfCoprime b hb)⁻¹ : ZMod q)) := by
      rw [show star (χ (b : ZMod q)) = χ⁻¹ (b : ZMod q) from (chi_inv_eq_star χ (b : ZMod q)).symm]
      rw [MulChar.inv_apply χ (b : ZMod q)]
      congr 1
      rw [show (b : ZMod q) = ↑(ZMod.unitOfCoprime b hb) from (ZMod.coe_unitOfCoprime b hb).symm]
      rw [Ring.inverse_unit]
      rfl
    rw [← hstar]
    rw [hbinv]
    ring


theorem gauss_sum_principal (q : ℕ) :
    gaussSumVal q (principalCharLabel q) = (moebius q : ℂ) := by
  by_cases hq : q = 0
  · subst hq
    simp [gaussSumVal, chiValue]
    have hm0 : (moebius 0 : ℂ) = 0 := by
      change (ArithmeticFunction.moebius.toFun 0 : ℂ) = 0
      rw [ArithmeticFunction.moebius.map_zero']; norm_num
    exact hm0.symm
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    unfold gaussSumVal
    rw [Finset.sum_congr rfl (fun n hn => by rw [chiValue_principal q n hq_pos])]
    rw [Finset.sum_congr rfl (fun n hn => by rw [trivial_char_eq_indicator q n])]
    rw [Finset.sum_congr rfl (fun n hn => by rw [← moebius_sum_eq_indicator (Nat.gcd n q)])]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun n hn => by
      rw [Finset.sum_congr rfl (fun d hd => by
        have hdvd_n : d ∣ n := (Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left n q)
        have hn_eq : n = d * (n / d) := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel hdvd_n).symm
        rw [hn_eq]
      )]
    )]
    rw [sum_gcd_swap q (fun d m => (ArithmeticFunction.moebius d : ℂ) * e (((d * m : ℕ) : ℝ) / (q : ℝ)))]
    rw [Finset.sum_congr rfl (fun d hd => by
      rw [Finset.sum_congr rfl (fun m hm => by rw [hfrac_lemma q d m (Nat.dvd_of_mem_divisors hd) hq_pos])]
    )]
    rw [Finset.sum_congr rfl (fun d hd => by rw [← Finset.mul_sum])]
    rw [Finset.sum_congr rfl (fun d hd => by
      have hsum_e : (∑ m ∈ Finset.range (q/d), e ((m : ℝ)/((q/d : ℕ) : ℝ))) = if q/d = 1 then 1 else 0 := by
        by_cases hqd1 : q/d = 1
        · rw [hqd1]
          simp [e]
        · have hqd_pos : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hq_pos)
          have hqd_gt : 1 < q/d := Nat.lt_of_le_of_ne (Nat.succ_le_iff.mpr hqd_pos) (by intro h; exact hqd1 h.symm)
          rw [exp_sum_eq_zero (q/d) hqd_gt]
          simp [hqd1]
      rw [hsum_e]
    )]
    rw [Finset.sum_eq_single q]
    · simp [Nat.div_self hq_pos]
      rfl
    · intro b hb hbq
      have hqb_ne : q/b ≠ 1 := by
        intro hqb1
        apply hbq
        have hq_eq : q = b * (q/b) := by
          rw [Nat.mul_comm]
          exact (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hb)).symm
        rw [hqb1] at hq_eq
        simpa using hq_eq.symm
      simp [hqb_ne]
    · intro hq_not_mem
      exfalso
      exact hq_not_mem (Nat.mem_divisors.mpr ⟨dvd_refl q, hq⟩)


lemma gaussSum_changeLevel_factorization (q₁ q : ℕ) (χ₁ : DirichletCharacter ℂ q₁) [NeZero q₁] [NeZero q]
    (hm : q₁ ∣ q) (hcop : Nat.Coprime (q / q₁) q₁) :
    gaussSum (DirichletCharacter.changeLevel hm χ₁) (ZMod.stdAddChar) =
      (moebius (q / q₁) : ℂ) * χ₁ (q / q₁) * gaussSum χ₁ (ZMod.stdAddChar) := by
  have hq₁pos : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  by_cases hq₁1 : q₁ = 1
  · -- q₁ = 1: principal character, ZMod 1 trivial
    subst q₁
    have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    rw [gaussSum_changeLevel_eq_sum 1 q χ₁ hm]
    have hchi : ∀ n : ℕ, χ₁ ↑(n % 1) = 1 := by
      intro n
      rw [Nat.mod_one]
      change χ₁ (0 : ZMod 1) = 1
      rw [show (0 : ZMod 1) = 1 from Subsingleton.elim 0 1]
      exact MulChar.map_one χ₁
    simp_rw [hchi]
    simp only [one_mul]
    have hχq : χ₁ (q : ZMod 1) = 1 := by
      rw [show (q : ZMod 1) = 1 from Subsingleton.elim (q : ZMod 1) 1]
      exact MulChar.map_one χ₁
    simp only [Nat.div_one]
    rw [hχq]
    have hgauss : gaussSum χ₁ (ZMod.stdAddChar (N := 1)) = 1 := by
      unfold gaussSum
      have hx : ∀ x : ZMod 1, x = 0 := fun x => Subsingleton.elim x 0
      simp [hx]
      rw [show (0 : ZMod 1) = 1 from Subsingleton.elim 0 1]
      simp [MulChar.map_one]
    rw [hgauss]
    have hRamanujan : (∑ n ∈ (Finset.range q).filter (fun n => n.Coprime q), e (↑n/↑q)) = (moebius q : ℂ) := by
      rw [← gauss_sum_principal q]
      rw [gaussSumVal]
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      rw [chiValue_principal q n hqpos, trivial_char_eq_indicator q n]
      by_cases hcop : n.Coprime q <;> simp [hcop]
    rw [hRamanujan]
    simp [moebius]
  · have hq₁gt1 : 1 < q₁ := by omega
    by_cases hqq₁1 : q/q₁ = 1
    · -- q = q₁: changeLevel identity
      have hq : q = q₁ := by
        calc
          q = q₁ * (q/q₁) := (Nat.mul_div_cancel' hm).symm
          _ = q₁ * 1 := by rw [hqq₁1]
          _ = q₁ := by rw [Nat.mul_one]
      subst hq
      rw [hqq₁1]
      simp [moebius, MulChar.map_one]
    · have hdgt1 : 1 < q/q₁ := by
        have hdpos : 0 < q/q₁ := Nat.div_pos (Nat.le_of_dvd hqpos hm) hq₁pos
        omega
      rw [gaussSum_changeLevel_eq_sum q₁ q χ₁ hm]
      rw [hdouble_prod q₁ q χ₁ hm (Nat.ne_of_gt hq₁pos) hqpos]
      rw [Finset.sum_filter]
      change (∑ a ∈ (Finset.range q₁) ×ˢ (Finset.range (q/q₁)), if a.1.Coprime q₁ ∧ (a.1 + q₁*a.2).Coprime (q/q₁) then χ₁ ↑a.1 * e (↑a.1 / ↑q) * e (↑a.2 / (↑q / ↑q₁)) else 0) = ↑(moebius (q/q₁)) * χ₁ ↑(q/q₁) * gaussSum χ₁ ZMod.stdAddChar
      rw [Finset.sum_product]
      simp
      simp_rw [← Finset.sum_filter]
      simp_rw [hinner_split q₁ q χ₁]
      simp_rw [← Finset.sum_filter]
      simp_rw [← Finset.mul_sum]
      have hcastdiv : (↑q : ℝ)/(↑q₁ : ℝ) = ↑(q/q₁) := by
        exact (Nat.cast_div hm (by exact_mod_cast (Nat.ne_of_gt hq₁pos))).symm
      simp_rw [hcastdiv]
      simp_rw [hinner_eval q₁ q hm hcop]
      simp_rw [← mul_assoc]
      simp_rw [mul_assoc]
      conv_lhs =>
        enter [2]
        intro x
        enter [2]
        rw [← mul_assoc]
        rw [hshift q₁ q hm hcop hq₁gt1 hdgt1 x]
      simp_rw [← mul_assoc]
      simp_rw [← Finset.sum_mul]
      set v : ℕ := ((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ : ZMod q₁).val with hv_def
      have hb : Nat.Coprime v q₁ := by
        rw [hv_def]
        exact (ZMod.isUnit_iff_coprime ((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ : ZMod q₁).val q₁).mp (by
          rw [ZMod.natCast_zmod_val ((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ : ZMod q₁)]
          exact ((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹).isUnit)
      rw [gaussSum_mulShift_char q₁ χ₁ v hb]
      have hv_inv : ((ZMod.unitOfCoprime v hb)⁻¹ : ZMod q₁) = (q/q₁ : ZMod q₁) := by
        have h1 : ZMod.unitOfCoprime v hb = (ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ := by
          apply Units.ext
          rw [ZMod.coe_unitOfCoprime v hb]
          rw [hv_def]
          rw [ZMod.natCast_zmod_val ((ZMod.unitOfCoprime (q/q₁) hcop)⁻¹ : ZMod q₁)]
          rfl
        rw [h1]
        simp [ZMod.coe_unitOfCoprime]
      rw [hv_inv]
      simp [moebius, mul_comm, mul_left_comm]

lemma innerSum_zero_noncoprime (q₁ d a : ℕ) (hnotcop : ¬ Nat.Coprime q₁ d) (hd : 0 < d) :
    (∑ t ∈ (Finset.range d).filter (fun t => (a + q₁ * t).Coprime d), e ((t : ℝ)/d)) = 0 := by
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  set g : ℕ := Nat.gcd q₁ d with hg_def
  have hg_dvd_d : g ∣ d := by rw [hg_def]; exact Nat.gcd_dvd_right q₁ d
  have hg_dvd_q₁ : g ∣ q₁ := by rw [hg_def]; exact Nat.gcd_dvd_left q₁ d
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_d hd
  have hg_gt1 : 1 < g := by
    rw [Nat.coprime_iff_gcd_eq_one] at hnotcop
    exact Nat.lt_of_le_of_ne (Nat.succ_le_iff.mpr hg_pos) (by intro hg1; exact hnotcop (Eq.trans hg1 hg_def).symm)
  set h : ℕ := d / g with hh_def
  have hq₁h : q₁ * h = (q₁ / g) * d := by
    rw [hh_def, ← Nat.mul_div_assoc q₁ hg_dvd_d, Nat.mul_comm q₁ d, Nat.mul_div_assoc d hg_dvd_q₁, Nat.mul_comm]
  have hq₁h_z : (q₁ : ZMod d) * (h : ZMod d) = 0 := by
    rw [← Nat.cast_mul, hq₁h, Nat.cast_mul, ZMod.natCast_self, mul_zero]
  have hshift : e ((1 : ℝ)/(g : ℝ)) * (∑ t ∈ (Finset.range d).filter (fun t => (a + q₁ * t).Coprime d), e ((t : ℝ)/d)) =
      (∑ t ∈ (Finset.range d).filter (fun t => (a + q₁ * t).Coprime d), e ((t : ℝ)/d)) := by
    calc
      e ((1 : ℝ)/(g : ℝ)) * (∑ t ∈ (Finset.range d).filter (fun t => (a + q₁ * t).Coprime d), e ((t : ℝ)/d))
          = ∑ t ∈ (Finset.range d).filter (fun t => (a + q₁ * t).Coprime d), e ((1 : ℝ)/(g : ℝ)) * e ((t : ℝ)/d) := by rw [Finset.mul_sum]
      _ = ∑ t ∈ (Finset.range d).filter (fun t => (a + q₁ * t).Coprime d), e (((t + h : ℕ) : ℝ)/d) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [e_add]
        congr 1
        rw [hh_def, Nat.cast_add, Nat.cast_div hg_dvd_d (by exact_mod_cast (Nat.ne_of_gt hg_pos))]
        field_simp [show (d : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hd), show (g : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hg_pos)]
        ring
      _ = ∑ t ∈ (Finset.range d).filter (fun t => (a + q₁ * t).Coprime d), e ((((t + h) % d : ℕ) : ℝ)/d) := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [e_nat_mod (t+h) d hd]
      _ = ∑ t ∈ (Finset.range d).filter (fun t => (a + q₁ * t).Coprime d), e ((t : ℝ)/d) := by
        refine Finset.sum_bij (fun t _ => (t+h) % d) ?hi ?inj ?surj ?hh
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
          constructor
          · exact Nat.mod_lt _ hd
          · rw [← ZMod.isUnit_iff_coprime]
            have hcast : ((a + q₁ * ((t + h) % d) : ℕ) : ZMod d) = ((a + q₁ * t : ℕ) : ZMod d) := by
              calc
                ((a + q₁ * ((t + h) % d) : ℕ) : ZMod d)
                  = (a : ZMod d) + (q₁ : ZMod d) * ((t + h : ℕ) : ZMod d) := by
                    simp [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
                _ = (a : ZMod d) + (q₁ : ZMod d) * ((t : ZMod d) + (h : ZMod d)) := by rw [Nat.cast_add]
                _ = (a : ZMod d) + (q₁ : ZMod d) * (t : ZMod d) + (q₁ : ZMod d) * (h : ZMod d) := by ring
                _ = (a : ZMod d) + (q₁ : ZMod d) * (t : ZMod d) := by rw [hq₁h_z, add_zero]
                _ = ((a + q₁ * t : ℕ) : ZMod d) := by rw [Nat.cast_add, Nat.cast_mul]
            rw [hcast]
            exact (ZMod.isUnit_iff_coprime (a + q₁ * t) d).mpr ht.2
        · intro t₁ ht₁ t₂ ht₂ hh
          have ht₁_lt := (Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1)
          have ht₂_lt := (Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1)
          have hcong : ((t₁ + h : ℕ) : ZMod d) = ((t₂ + h : ℕ) : ZMod d) := (ZMod.natCast_eq_natCast_iff' (t₁+h) (t₂+h) d).mpr hh
          have ht : (t₁ : ZMod d) = (t₂ : ZMod d) := by
            rw [Nat.cast_add, Nat.cast_add] at hcong
            exact add_right_cancel hcong
          have hval : t₁ % d = t₂ % d := by
            have h' := congrArg (fun x : ZMod d => x.val) ht
            simpa [ZMod.val_natCast] using h'
          rw [Nat.mod_eq_of_lt ht₁_lt, Nat.mod_eq_of_lt ht₂_lt] at hval
          exact hval
        · intro u hu
          have hu_lt := (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
          let t : ℕ := (u + d - h % d) % d
          refine ⟨t, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · exact Nat.mod_lt _ hd
            · rw [← ZMod.isUnit_iff_coprime]
              have hcast : ((a + q₁ * t : ℕ) : ZMod d) = ((a + q₁ * u : ℕ) : ZMod d) := by
                dsimp [t]
                calc
                  ((a + q₁ * ((u + d - h % d) % d) : ℕ) : ZMod d)
                    = (a : ZMod d) + (q₁ : ZMod d) * ((u + d - h % d : ℕ) : ZMod d) := by
                      simp [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
                  _ = (a : ZMod d) + (q₁ : ZMod d) * ((u : ZMod d) - (h : ZMod d)) := by
                      rw [show ((u + d - h % d : ℕ) : ZMod d) = (u : ZMod d) - (h : ZMod d) from by
                        rw [Nat.cast_sub, Nat.cast_add]
                        · simp [ZMod.natCast_self, ZMod.natCast_zmod_val]
                        · exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt h hd)) (Nat.le_add_left d u)]
                  _ = (a : ZMod d) + (q₁ : ZMod d) * (u : ZMod d) := by
                      rw [mul_sub, hq₁h_z]
                      ring
                  _ = ((a + q₁ * u : ℕ) : ZMod d) := by rw [Nat.cast_add, Nat.cast_mul]
              rw [hcast]
              exact (ZMod.isUnit_iff_coprime (a + q₁ * u) d).mpr (Finset.mem_filter.mp hu).2
          · dsimp [t]
            conv_rhs => rw [← Nat.mod_eq_of_lt hu_lt]
            apply (ZMod.natCast_eq_natCast_iff' ((u + d - h % d) % d + h) u d).mp
            rw [Nat.cast_add]
            rw [show (((u + d - h % d) % d : ℕ) : ZMod d) = ((u + d - h % d : ℕ) : ZMod d) from by
              simpa using (ZMod.natCast_zmod_val (u + d - h % d : ZMod d))]
            rw [Nat.cast_sub]
            · simp [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
            · exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt h hd)) (Nat.le_add_left d u)
        · intro t ht
          rfl
  have hne : e ((1 : ℝ)/(g : ℝ)) ≠ 1 := by
    intro h1
    rw [e, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have h2πi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero, Real.pi_ne_zero]
    have h1g : ((1 : ℝ)/(g : ℝ) : ℂ) = (n : ℂ) := by
      have h' := congrArg (fun z : ℂ => z / (2 * Real.pi * Complex.I)) hn
      field_simp [h2πi] at h'
      simpa using h'
    have h1gℝ : (1 : ℝ)/(g : ℝ) = (n : ℝ) := by exact_mod_cast h1g
    have hlt : (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 := by
      rw [← h1gℝ]
      constructor
      · positivity
      · rw [div_lt_one (by positivity)]
        exact_mod_cast hg_gt1
    have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast (le_of_lt hlt.1)
    have hn1 : n < 1 := by exact_mod_cast hlt.2
    have hnz : n = 0 := by omega
    rw [hnz] at h1gℝ
    have hpos : (0 : ℝ) < (1 : ℝ)/(g : ℝ) := by positivity
    linarith
  have hlinear : (∑ t ∈ (Finset.range d).filter (fun t => (a + q₁ * t).Coprime d), e ((t : ℝ)/d)) = 0 := by
    have hzero : (1 - e ((1 : ℝ)/(g : ℝ))) * (∑ t ∈ (Finset.range d).filter (fun t => (a + q₁ * t).Coprime d), e ((t : ℝ)/d)) = 0 := by
      rw [sub_mul, one_mul]
      rw [hshift]
      ring
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (by intro h1; exact hne h1.symm))
  exact hlinear

/-- Induced decomposition (non-coprime case, τ(χ)=0). -/
lemma gaussSum_changeLevel_zero (q₁ q : ℕ) (χ₁ : DirichletCharacter ℂ q₁) [NeZero q₁] [NeZero q]
    (hm : q₁ ∣ q) (hnotcop : ¬ Nat.Coprime (q / q₁) q₁) :
    gaussSum (DirichletCharacter.changeLevel hm χ₁) (ZMod.stdAddChar) = 0 := by
  have hq₁pos : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hdpos : 0 < q / q₁ := Nat.div_pos (Nat.le_of_dvd hqpos hm) hq₁pos
  have hnotcop' : ¬ Nat.Coprime q₁ (q / q₁) := by
    intro h; exact hnotcop (Nat.coprime_comm.mp h)
  rw [gaussSum_changeLevel_eq_sum q₁ q χ₁ hm]
  rw [hdouble_prod q₁ q χ₁ hm (Nat.ne_of_gt hq₁pos) hqpos]
  rw [Finset.sum_filter]
  change (∑ a ∈ (Finset.range q₁) ×ˢ (Finset.range (q/q₁)), if a.1.Coprime q₁ ∧ (a.1 + q₁*a.2).Coprime (q/q₁) then χ₁ a.1 * e (↑a.1 / ↑q) * e (↑a.2 / (↑q / ↑q₁)) else 0) = 0
  rw [Finset.sum_product]
  simp
  simp_rw [← Finset.sum_filter]
  simp_rw [hinner_split q₁ q χ₁]
  simp_rw [← Finset.sum_filter]
  simp_rw [← Finset.mul_sum]
  have hcastdiv : (↑q : ℝ)/(↑q₁ : ℝ) = ↑(q/q₁) := (Nat.cast_div hm (by exact_mod_cast (Nat.ne_of_gt hq₁pos))).symm
  simp_rw [hcastdiv]
  conv_lhs =>
    enter [2]
    intro x
    enter [2]
    rw [innerSum_zero_noncoprime q₁ (q/q₁) x hnotcop' hdpos]
  simp


/-- Bound of the induced-character Gauss-sum decomposition: `‖τ(χ)‖² ≤ conductor(χ)` (classical: `τ(χ)=μ(q/q₁)χ₁(q/q₁)τ(χ₁)` or `0`, equality when primitive). -/
lemma gaussSum_normSq_le_conductor (χ : DirichletCharacter ℂ q) [NeZero q] :
    Complex.normSq (gaussSum χ (ZMod.stdAddChar)) ≤ (χ.conductor : ℝ) := by
  by_cases hprim : χ.IsPrimitive
  · -- primitive: conductor = q, normSq τ = q
    have hcond : χ.conductor = q := hprim
    have hsq : gaussSum χ (ZMod.stdAddChar) * star (gaussSum χ (ZMod.stdAddChar)) = (q : ℂ) := gaussSum_normSq_eq_card_of_isPrimitive χ hprim
    have hnorm : Complex.normSq (gaussSum χ (ZMod.stdAddChar)) = (q : ℝ) := by
      apply Complex.ofReal_injective
      rw [Complex.normSq_eq_conj_mul_self]
      simpa [mul_comm] using hsq
    rw [hnorm, hcond]
  · -- non-primitive: χ = changeLevel χ.primitiveCharacter (q₁ = conductor)
    have hχ : DirichletCharacter.changeLevel (DirichletCharacter.conductor_dvd_level χ) χ.primitiveCharacter = χ :=
      DirichletCharacter.changeLevel_primitiveCharacter χ
    haveI : NeZero χ.conductor := ⟨by
      intro hz
      have hq0 : q = 0 := DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mp hz
      exact (NeZero.ne q) hq0⟩
    by_cases hcop : Nat.Coprime (q / χ.conductor) χ.conductor
    · -- coprime: τ(χ) = μ(q/q₁)·χ₁(q/q₁)·τ(χ₁), ‖τ‖² ≤ q₁ = conductor
      conv_lhs => rw [← hχ]
      rw [gaussSum_changeLevel_factorization χ.conductor q χ.primitiveCharacter (DirichletCharacter.conductor_dvd_level χ) hcop]
      exact normSq_moebius_mul_char_mul_gaussSum_le χ.conductor q χ.primitiveCharacter (DirichletCharacter.primitiveCharacter_isPrimitive χ)
    · -- non-coprime: τ(χ) = 0
      conv_lhs => rw [← hχ]
      rw [gaussSum_changeLevel_zero χ.conductor q χ.primitiveCharacter (DirichletCharacter.conductor_dvd_level χ) hcop]
      norm_num

theorem gauss_sum_bound (q : ℕ) (i : ℕ) (hi : i ≠ principalCharLabel q) :
    ‖gaussSumVal q i‖ ≤ Real.sqrt (q : ℝ) := by
  by_cases hq : q = 0
  · subst hq
    simp [gaussSumVal]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    haveI : NeZero q := ⟨hq⟩
    have hbridge : gaussSumVal q i = gaussSum (chiChar q i) (ZMod.stdAddChar) := by
      exact gaussSumVal_eq_gaussSum q i hqpos
    have hsq : ‖gaussSumVal q i‖ ^ 2 ≤ (q : ℝ) := by
      rw [hbridge]
      rw [← Complex.normSq_eq_norm_sq]
      have hle : Complex.normSq (gaussSum (chiChar q i) (ZMod.stdAddChar)) ≤ (DirichletCharacter.conductor (chiChar q i) : ℝ) := by
        exact gaussSum_normSq_le_conductor (chiChar q i)
      have hcond : DirichletCharacter.conductor (chiChar q i) ≤ q := by
        exact Nat.le_of_dvd hqpos (DirichletCharacter.conductor_dvd_level (chiChar q i))
      have hcondℝ : (DirichletCharacter.conductor (chiChar q i) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast hcond
      nlinarith [hle, hcondℝ]
    have hsqrt : Real.sqrt (‖gaussSumVal q i‖ ^ 2) ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hsqrt
    exact hsqrt

/-- `chiValue` vanishes on non-units(`χ(n)=0` for `¬ Coprime n q`). -/
lemma chiValue_eq_zero_of_not_coprime (q i n : ℕ) (hq : 0 < q) (h : ¬ Nat.Coprime n q) :
    chiValue q i n = 0 := by
  rw [chiValue_eq_chiChar q i n hq]
  exact MulChar.map_nonunit (chiChar q i) (by
    intro hunit
    exact h ((ZMod.isUnit_iff_coprime n q).mp hunit))

/-- Change of variable (step 2): `τ(χ)·τ̄(χ) = ∑_m χ̄(m) c_q(1−m)` (outer-sum change of variable, paper Thm 8.3(i)). -/
lemma gaussSumVal_norm_changeVar (q i : ℕ) (hq : 0 < q) :
    gaussSumVal q i * star (gaussSumVal q i) =
      ∑ m ∈ Finset.range q, star (chiValue q i m) * ramanujanSumGeo q (1 - (m : ℤ)) := by
  rw [gaussSumVal_mul_conj]
  have hrestrict : (∑ n ∈ Finset.range q, ∑ m ∈ Finset.range q, chiValue q i n * star (chiValue q i m) * e (((n:ℝ)-(m:ℝ))/q)) =
      ∑ n ∈ (Finset.range q).filter (fun n => Nat.Coprime n q), ∑ m ∈ Finset.range q, chiValue q i n * star (chiValue q i m) * e (((n:ℝ)-(m:ℝ))/q) := by
    symm
    exact Finset.sum_subset (by intro n hn; exact (Finset.mem_filter.mp hn).1) (by
      intro n hn hnin
      have hcop : ¬ Nat.Coprime n q := by
        intro hc
        exact hnin (Finset.mem_filter.mpr ⟨hn, hc⟩)
      have hchi : chiValue q i n = 0 := chiValue_eq_zero_of_not_coprime q i n hq hcop
      simp [hchi])
  rw [hrestrict]
  rw [Finset.sum_congr rfl (fun n hn => by
    have hcop : Nat.Coprime n q := (Finset.mem_filter.mp hn).2
    exact (inner_sum_changeVar q i n hq hcop).symm)]
  rw [Finset.sum_comm]
  simp [ramanujanSumGeo, Finset.mul_sum, Int.cast_sub, Int.cast_ofNat]
lemma e_sub_int (x : ℝ) (k : ℤ) : e (x - (k : ℝ)) = e x := by
  unfold e
  push_cast
  rw [show 2 * ↑Real.pi * Complex.I * (↑x - ↑k) = 2 * ↑Real.pi * Complex.I * ↑x + (-(↑k : ℂ)) * (2 * ↑Real.pi * Complex.I) from by ring_nf]
  rw [Complex.exp_add]
  rw [show Complex.exp (-(↑k : ℂ) * (2 * ↑Real.pi * Complex.I)) = 1 from by
    simpa [Int.cast_neg] using (Complex.exp_int_mul_two_pi_mul_I (-k))]
  ring

/-- Theorem 8.4 (character expansion): for (a,q) = (n,q) = 1, e(an/q) = (1/phi(q)) sum_chi tau(chi) conj(chi(an)). -/
theorem char_expansion (q : ℕ) (a : ℕ) (n : ℕ) (ha : Nat.Coprime a q) (hn : Nat.Coprime n q) (hq : 0 < q) :
    e (((a : ℝ) * (n : ℝ)) / (q : ℝ)) =
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ charIndexSet q, gaussSumVal q i * star (chiValue q i (a * n))) := by
  haveI : NeZero q := ⟨hq.ne'⟩
  rw [Finset.mul_sum]
  simp_rw [gaussSumVal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun m hm => by
    show (∑ i ∈ charIndexSet q, 1 / ↑(eulerPhi q) * (chiValue q i m * e (↑m * (↑q)⁻¹) * star (chiValue q i (a * n)))) =
      e (↑m * (↑q)⁻¹) * (∑ i ∈ charIndexSet q, 1 / ↑(eulerPhi q) * (chiValue q i m * star (chiValue q i (a * n))))
    rw [Finset.sum_congr rfl (fun i hi => by
      show 1 / ↑(eulerPhi q) * (chiValue q i m * e (↑m * (↑q)⁻¹) * star (chiValue q i (a * n))) =
        e (↑m * (↑q)⁻¹) * (1 / ↑(eulerPhi q) * (chiValue q i m * star (chiValue q i (a * n))))
      ring
    )]
    rw [← Finset.mul_sum]
  )]
  rw [Finset.sum_congr rfl (fun m hm => by
    have hsum : (∑ i ∈ charIndexSet q, (1 / (eulerPhi q : ℂ)) * (chiValue q i m * star (chiValue q i (a*n)))) =
        (if m ≡ a*n [MOD q] ∧ Nat.Coprime (m * (a*n)) q then 1 else 0) := by
      rw [← Finset.mul_sum]
      rw [char_orthogonality q m (a*n) hq]
    rw [hsum]
  )]
  rw [Finset.sum_eq_single (a*n % q)]
  · have hmod : a*n % q ≡ a*n [MOD q] := by
      rw [Nat.ModEq]
      exact (Nat.mod_mod (a*n) q)
    have hcop_an : Nat.Coprime (a*n) q := Nat.Coprime.mul ha hn
    have hcop : Nat.Coprime ((a*n % q) * (a*n)) q := by
      have hcop_mod : Nat.Coprime (a*n % q) q := by
        have hz : (a*n % q : ZMod q) = ((a : ZMod q) * (n : ZMod q)) := by
          rw [← Nat.cast_mul]
          exact (ZMod.natCast_eq_natCast_iff (a*n % q) (a*n) q).mpr hmod
        have hu : IsUnit ((a : ZMod q) * (n : ZMod q)) := by
          simpa [Nat.cast_mul] using (isUnit_of_natCoprime hcop_an)
        exact natCoprime_of_isUnit (by simpa [hz] using hu)
      exact Nat.Coprime.mul hcop_mod hcop_an
    simp [hmod]
    rw [if_pos hcop]
    have hperiod : e (((a*n % q : ℕ) : ℝ) / (q : ℝ)) = e (((a : ℝ)*(n : ℝ))/(q : ℝ)) := by
      have hmod_real : ((a*n % q : ℕ) : ℝ) = (a*n : ℝ) - (q : ℝ) * ((a*n/q : ℕ) : ℝ) := by
        rw [Nat.mod_eq_sub_mul_div (x := a*n) (k := q)]
        rw [Nat.cast_sub (Nat.mul_div_le (a*n) q), Nat.cast_mul (q) (a*n/q), Nat.cast_mul (a) (n)]
      rw [hmod_real]
      field_simp [show (q : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hq)]
      rw [show ((↑a * ↑n - ↑q * ↑(a*n/q)) : ℝ) / (↑q : ℝ) = (↑a * ↑n) / (↑q : ℝ) - (↑(a*n/q) : ℝ) from by
        field_simp [show (q : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hq)]]
      exact e_sub_int ((↑a * ↑n) / (↑q : ℝ)) ((a*n/q : ℕ) : ℤ)
    exact hperiod.symm
  · intro b hb hbq
    have hb_ne_mod : ¬ b ≡ a*n [MOD q] := by
      intro hbmod
      apply hbq
      change b % q = a*n % q at hbmod
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] at hbmod
      exact hbmod
    simp [hb_ne_mod]
  · intro h
    exfalso
    exact h (Finset.mem_range.mpr (Nat.mod_lt (a*n) hq))


/-- Paper (8.2) via conjugation: e(an/q) = (1/φ(q)) ∑_χ τ(χ̄) χ(a) χ(n). -/
lemma char_expansion_conj (q : ℕ) (a : ℕ) (n : ℕ) (ha : Nat.Coprime a q) (hn : Nat.Coprime n q) (hq : 0 < q) :
    e (((a : ℝ) * (n : ℝ)) / (q : ℝ)) =
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ charIndexSet q, gaussSumValConj q i * chiValue q i (a*n)) := by
  haveI : NeZero q := ⟨hq.ne'⟩
  rw [Finset.mul_sum]
  simp_rw [gaussSumValConj, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun m hm => by
    show (∑ i ∈ charIndexSet q, 1 / ↑(eulerPhi q) * (star (chiValue q i m) * e (↑m * (↑q)⁻¹) * chiValue q i (a*n))) =
      e (↑m * (↑q)⁻¹) * (∑ i ∈ charIndexSet q, 1 / ↑(eulerPhi q) * (star (chiValue q i m) * chiValue q i (a*n)))
    rw [Finset.sum_congr rfl (fun i hi => by
      show 1 / ↑(eulerPhi q) * (star (chiValue q i m) * e (↑m * (↑q)⁻¹) * chiValue q i (a*n)) =
        e (↑m * (↑q)⁻¹) * (1 / ↑(eulerPhi q) * (star (chiValue q i m) * chiValue q i (a*n)))
      ring
    )]
    rw [← Finset.mul_sum]
  )]
  rw [Finset.sum_congr rfl (fun m hm => by
    have hsum : (∑ i ∈ charIndexSet q, (1 / (eulerPhi q : ℂ)) * (star (chiValue q i m) * chiValue q i (a*n))) =
        (if m ≡ a*n [MOD q] ∧ Nat.Coprime (m * (a*n)) q then 1 else 0) := by
      rw [← Finset.mul_sum]
      exact char_orthogonality_conj q m (a*n) hq
    rw [hsum]
  )]
  rw [Finset.sum_eq_single (a*n % q)]
  · have hmod : a*n % q ≡ a*n [MOD q] := by
      rw [Nat.ModEq]
      exact (Nat.mod_mod (a*n) q)
    have hcop_an : Nat.Coprime (a*n) q := Nat.Coprime.mul ha hn
    have hcop : Nat.Coprime ((a*n % q) * (a*n)) q := by
      have hcop_mod : Nat.Coprime (a*n % q) q := by
        have hz : (a*n % q : ZMod q) = ((a : ZMod q) * (n : ZMod q)) := by
          rw [← Nat.cast_mul]
          exact (ZMod.natCast_eq_natCast_iff (a*n % q) (a*n) q).mpr hmod
        have hu : IsUnit ((a : ZMod q) * (n : ZMod q)) := by
          simpa [Nat.cast_mul] using (isUnit_of_natCoprime hcop_an)
        exact natCoprime_of_isUnit (by simpa [hz] using hu)
      exact Nat.Coprime.mul hcop_mod hcop_an
    simp [hmod]
    rw [if_pos hcop]
    have hperiod : e (((a*n % q : ℕ) : ℝ) / (q : ℝ)) = e (((a : ℝ)*(n : ℝ))/(q : ℝ)) := by
      have hmod_real : ((a*n % q : ℕ) : ℝ) = (a*n : ℝ) - (q : ℝ) * ((a*n/q : ℕ) : ℝ) := by
        rw [Nat.mod_eq_sub_mul_div (x := a*n) (k := q)]
        rw [Nat.cast_sub (Nat.mul_div_le (a*n) q), Nat.cast_mul (q) (a*n/q), Nat.cast_mul (a) (n)]
      rw [hmod_real]
      field_simp [show (q : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hq)]
      rw [show ((↑a * ↑n - ↑q * ↑(a*n/q)) : ℝ) / (↑q : ℝ) = (↑a * ↑n) / (↑q : ℝ) - (↑(a*n/q) : ℝ) from by
        field_simp [show (q : ℝ) ≠ 0 from by exact_mod_cast (Nat.ne_of_gt hq)]]
      exact e_sub_int ((↑a * ↑n) / (↑q : ℝ)) ((a*n/q : ℕ) : ℤ)
    exact hperiod.symm
  · intro b hb hbq
    have hb_ne_mod : ¬ b ≡ a*n [MOD q] := by
      intro hbmod
      apply hbq
      change b % q = a*n % q at hbmod
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hb)] at hbmod
      exact hbmod
    simp [hb_ne_mod]
  · intro h
    exfalso
    exact h (Finset.mem_range.mpr (Nat.mod_lt (a*n) hq))

/-- Proposition 8.5 (decomposition of F): for (a,q)=1, |beta| ≤ Delta_q, F(a/q+beta) equals the principal-character term plus the non-principal character sum plus the non-coprime remainder. -/


lemma gaussSumValConj_principal (q : ℕ) (hq : 0 < q) :
    gaussSumValConj q (principalCharLabel q) = (moebius q : ℂ) := by
  unfold gaussSumValConj
  rw [← gauss_sum_principal q]
  unfold gaussSumVal
  rw [Finset.sum_congr rfl (fun n hn => by
    show star (chiValue q (principalCharLabel q) n) * e (↑n / ↑q) = chiValue q (principalCharLabel q) n * e (↑n / ↑q)
    rw [chiValue_principal q n hq]
    by_cases hn1 : IsUnit (n : ZMod q)
    · rw [MulChar.one_apply hn1]
      simp
    · rw [MulChar.map_nonunit (χ := (1 : MulChar (ZMod q) ℂ)) hn1]
      simp
  )]


lemma card_mulChar_eq_totient (q : ℕ) [NeZero q] : Nat.card (MulChar (ZMod q) ℂ) = Nat.totient q := by
  simpa [DirichletCharacter] using (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q)

lemma principalCharLabel_mem (q : ℕ) (hq : 0 < q) : principalCharLabel q ∈ charIndexSet q := by
  haveI : NeZero q := ⟨hq.ne'⟩
  simp [charIndexSet, principalCharLabel, hq.ne']
  change ((Fintype.equivFin (MulChar (ZMod q) ℂ)) (1 : MulChar (ZMod q) ℂ)).val < q.totient
  rw [← card_mulChar_eq_totient q]
  rw [Nat.card_eq_fintype_card]
  exact Fin.isLt _

theorem F_char_decomposition

 (N : ℕ) (q : ℕ) (a : ℕ) (β : ℝ) (ha : Nat.Coprime a q) (hq : 0 < q) :
    F N ((a : ℝ) / (q : ℝ) + β) =
      ((moebius q : ℂ) / (eulerPhi q : ℂ)) * Tchi N q (principalCharLabel q) β +
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi N q i β) +
      charRemainder N q a β := by
  unfold F
  rw [Finset.sum_congr rfl (fun n hn => by
    have h1 : e ((↑a / ↑q + β) * ↑n) = e ((↑a / ↑q) * ↑n + β * ↑n) := by
      congr 1; push_cast; ring_nf
    have h2 : e ((↑a / ↑q) * ↑n + β * ↑n) = e ((↑a / ↑q) * ↑n) * e (β * ↑n) := by
      rw [← e_add]
    rw [h1, h2]
  )]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun n => Nat.Coprime n q) (fun n => (vonMangoldt n : ℂ) * (e ((↑a / ↑q) * ↑n) * e (β * ↑n)))]
  congr 1
  · rw [Finset.sum_congr rfl (fun n hn => by
      have hn_cop : Nat.Coprime n q := (Finset.mem_filter.mp hn).2
      have h3 : e ((↑a / ↑q) * ↑n) = e ((↑a * ↑n) / ↑q) := by
        congr 1; ring
      show (vonMangoldt n : ℂ) * (e ((↑a / ↑q) * ↑n) * e (β * ↑n)) =
        (vonMangoldt n : ℂ) * ((1 / (eulerPhi q : ℂ)) * (∑ i ∈ charIndexSet q, gaussSumValConj q i * chiValue q i (a*n))) * e (β * ↑n)
      rw [h3]
      rw [char_expansion_conj q a n ha hn_cop hq]
      ring
    )]
    rw [Finset.sum_congr rfl (fun n hn => by
      rw [Finset.sum_congr rfl (fun i hi => by
        rw [chiValue_eq_chiChar q i (a*n) hq, Nat.cast_mul, map_mul (chiChar q i) (a : ZMod q) (n : ZMod q)]
      )]
    )]
    rw [Finset.sum_congr rfl (fun n hn => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    )]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun i hi => by
      show (∑ n ∈ (Finset.range (N+1)).filter (fun n => Nat.Coprime n q), (vonMangoldt n : ℂ) * ((1/(eulerPhi q : ℂ)) * (gaussSumValConj q i * ((chiChar q i) ↑a * (chiChar q i) ↑n))) * e (β * ↑n)) =
        (1/(eulerPhi q : ℂ)) * (gaussSumValConj q i * (chiChar q i) ↑a) * (∑ n ∈ (Finset.range (N+1)).filter (fun n => Nat.Coprime n q), (vonMangoldt n : ℂ) * ((chiChar q i) ↑n * e (β * ↑n)))
      rw [Finset.sum_congr rfl (fun n hn => by
        show (vonMangoldt n : ℂ) * ((1/(eulerPhi q : ℂ)) * (gaussSumValConj q i * ((chiChar q i) ↑a * (chiChar q i) ↑n))) * e (β * ↑n) =
          (1/(eulerPhi q : ℂ)) * (gaussSumValConj q i * (chiChar q i) ↑a) * ((vonMangoldt n : ℂ) * ((chiChar q i) ↑n * e (β * ↑n)))
        ring
      )]
      rw [← Finset.mul_sum (s := (Finset.range (N+1)).filter (fun n => Nat.Coprime n q)) (f := fun n => (vonMangoldt n : ℂ) * ((chiChar q i) ↑n * e (β * ↑n)))]
    )]
    rw [← Finset.sum_filter_add_sum_filter_not (s := charIndexSet q) (p := fun i => i = principalCharLabel q)]
    congr 1
    · rw [Finset.sum_eq_single (principalCharLabel q)]
      · rw [gaussSumValConj_principal q hq]
        rw [← chiValue_eq_chiChar q (principalCharLabel q) a hq]
        rw [chiValue_principal q a hq]
        rw [MulChar.one_apply (by exact isUnit_of_natCoprime ha)]
        rw [Finset.sum_congr rfl (fun n hn => by
          rw [← chiValue_eq_chiChar q (principalCharLabel q) n hq]
        )]
        rw [Finset.sum_congr rfl (fun n hn => by
          show (vonMangoldt n : ℂ) * (chiValue q (principalCharLabel q) n * e (β * ↑n)) = chiValue q (principalCharLabel q) n * (vonMangoldt n : ℂ) * e (β * ↑n)
          ring
        )]
        rw [← Tchi]
        ring
      · intro i hi hine
        exact (hine (Finset.mem_filter.mp hi).2).elim
      · intro hnot
        exact (hnot (by simp [principalCharLabel_mem q hq])).elim
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x hx => by
        rw [← chiValue_eq_chiChar q x a hq]
        simp only [mul_assoc]
        congr 1; congr 1; congr 1
        exact Finset.sum_congr rfl (fun n hn => by
          rw [← chiValue_eq_chiChar q x n hq]
          ring
        )
      )

/-- Proposition 8.5 (decomposition of `S₀`): the analogue of the `F` decomposition with
    `Λ` replaced by the prime indicator; the principal term is `T_{χ₀}^{(0)}`. -/
theorem S0_char_decomposition (N : ℕ) (q : ℕ) (a : ℕ) (β : ℝ) (ha : Nat.Coprime a q) (hq : 0 < q) :
    S0 N ((a : ℝ) / (q : ℝ) + β) =
      ((moebius q : ℂ) / (eulerPhi q : ℂ)) * Tchi0 N q (principalCharLabel q) β +
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi0 N q i β) +
      charRemainder0 N q a β := by
  unfold S0
  rw [Finset.sum_congr rfl (fun p hp => by
    have h1 : e ((↑a / ↑q + β) * ↑p) = e ((↑a / ↑q) * ↑p + β * ↑p) := by
      congr 1; ring_nf
    have h2 : e ((↑a / ↑q) * ↑p + β * ↑p) = e ((↑a / ↑q) * ↑p) * e (β * ↑p) := by
      rw [← e_add]
    rw [h1, h2]
  )]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (N + 1)).filter (fun p => p.Prime)) (fun p => Nat.Coprime p q) (fun p => e ((↑a / ↑q) * ↑p) * e (β * ↑p))]
  congr 1
  · rw [Finset.sum_congr rfl (fun p hp => by
      have hp_cop : Nat.Coprime p q := (Finset.mem_filter.mp hp).2
      have h3 : e ((↑a / ↑q) * ↑p) = e ((↑a * ↑p) / ↑q) := by
        congr 1; ring_nf
      show e ((↑a / ↑q) * ↑p) * e (β * ↑p) =
        ((1 / (eulerPhi q : ℂ)) * (∑ i ∈ charIndexSet q, gaussSumValConj q i * chiValue q i (a*p))) * e (β * ↑p)
      rw [h3]
      rw [char_expansion_conj q a p ha hp_cop hq]
    )]
    rw [Finset.sum_congr rfl (fun p hp => by
      rw [Finset.sum_congr rfl (fun i hi => by
        rw [chiValue_eq_chiChar q i (a*p) hq, Nat.cast_mul, map_mul (chiChar q i) (a : ZMod q) (p : ZMod q)]
      )]
    )]
    rw [Finset.sum_congr rfl (fun p hp => by
      rw [Finset.mul_sum, Finset.sum_mul]
    )]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun i hi => by
      show (∑ p ∈ ((Finset.range (N+1)).filter (fun p => p.Prime)).filter (fun p => Nat.Coprime p q), ((1 / ↑(eulerPhi q)) * (gaussSumValConj q i * ((chiChar q i) ↑a * (chiChar q i) ↑p))) * e (β * ↑p)) =
        (1 / ↑(eulerPhi q)) * (gaussSumValConj q i * (chiChar q i) ↑a) * (∑ p ∈ ((Finset.range (N+1)).filter (fun p => p.Prime)).filter (fun p => Nat.Coprime p q), ((chiChar q i) ↑p * e (β * ↑p)))
      rw [Finset.sum_congr rfl (fun p hp => by
        show ((1 / ↑(eulerPhi q)) * (gaussSumValConj q i * ((chiChar q i) ↑a * (chiChar q i) ↑p))) * e (β * ↑p) =
          (1 / ↑(eulerPhi q)) * (gaussSumValConj q i * (chiChar q i) ↑a) * ((chiChar q i) ↑p * e (β * ↑p))
        ring
      )]
      rw [← Finset.mul_sum (s := ((Finset.range (N+1)).filter (fun p => p.Prime)).filter (fun p => Nat.Coprime p q)) (f := fun p => (chiChar q i) ↑p * e (β * ↑p))]
    )]
    rw [← Finset.sum_filter_add_sum_filter_not (s := charIndexSet q) (p := fun i => i = principalCharLabel q)]
    congr 1
    · rw [Finset.sum_eq_single (principalCharLabel q)]
      · rw [gaussSumValConj_principal q hq]
        rw [← chiValue_eq_chiChar q (principalCharLabel q) a hq]
        rw [chiValue_principal q a hq]
        rw [MulChar.one_apply (by exact isUnit_of_natCoprime ha)]
        rw [Finset.sum_congr rfl (fun p hp => by
          rw [← chiValue_eq_chiChar q (principalCharLabel q) p hq]
        )]
        rw [Tchi0]
        ring
      · intro i hi hine
        exact (hine (Finset.mem_filter.mp hi).2).elim
      · intro hnot
        exact (hnot (by simp [principalCharLabel_mem q hq])).elim
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x hx => by
        rw [← chiValue_eq_chiChar q x a hq]
        simp only [mul_assoc]
        congr 1; congr 1; congr 1
        exact Finset.sum_congr rfl (fun p hp => by
          rw [← chiValue_eq_chiChar q x p hq]
        )
      )

/-- Lemma 8.6 (upper bound for the non-principal character sum):
    `|(1/φ(q))∑_{χ≠χ₀} τ(χ̄)χ(a)T_χ(β)| ≤ √q · max_χ |T_χ(β)|`. -/
theorem nonprincipal_char_sum_bound (N : ℕ) (q : ℕ) (a : ℕ) (β : ℝ) :
    ∃ M : ℝ, (∀ i ∈ charIndexSet q, i ≠ principalCharLabel q → ‖Tchi N q i β‖ ≤ M) ∧
      ‖(1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumVal q i * chiValue q i a * Tchi N q i β)‖ ≤
        Real.sqrt (q : ℝ) * M := by
  let M : ℝ := ∑ i ∈ charIndexSet q, ‖Tchi N q i β‖
  refine ⟨M, ?_, ?_⟩
  · intro i hi hine
    exact Finset.single_le_sum (s := charIndexSet q) (f := fun j => ‖Tchi N q j β‖) (fun j _ => norm_nonneg _) hi
  · have hnormχ (i : ℕ) : ‖chiValue q i a‖ ≤ 1 := by
      by_cases hq0 : q = 0
      · rw [chiValue, dif_pos hq0]; norm_num
      · have hq : 0 < q := Nat.pos_of_ne_zero hq0
        rw [chiValue_eq_chiChar q i a hq]
        exact DirichletCharacter.norm_le_one (chiChar q i) (a : ZMod q)
    have h1φ : ‖(1 / (eulerPhi q : ℂ))‖ ≤ 1 := by
      by_cases hq0 : q = 0
      · rw [eulerPhi, hq0]; norm_num
      · have hφpos : 1 ≤ Nat.totient q := Nat.succ_le_of_lt ((Nat.totient_pos).2 (Nat.pos_of_ne_zero hq0))
        have hφR : (1 : ℝ) ≤ eulerPhi q := by
          change (1 : ℝ) ≤ (Nat.totient q : ℝ)
          exact_mod_cast hφpos
        rw [norm_div, norm_one]
        rw [eulerPhi]
        norm_cast
        exact (div_le_one (by positivity : 0 < eulerPhi q)).2 hφR
    calc
      ‖(1 / (eulerPhi q : ℂ)) * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q), gaussSumVal q i * chiValue q i a * Tchi N q i β)‖
        ≤ ‖(1 / (eulerPhi q : ℂ))‖ * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q), ‖gaussSumVal q i * chiValue q i a * Tchi N q i β‖) := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
        _ ≤ 1 * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q), Real.sqrt (q : ℝ) * ‖Tchi N q i β‖) := by
            refine mul_le_mul h1φ ?_ (by positivity) (by positivity)
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hτ : ‖gaussSumVal q i‖ ≤ Real.sqrt (q : ℝ) := gauss_sum_bound q i (by intro h; exact (Finset.mem_filter.mp hi).2 h)
            have hχ : ‖chiValue q i a‖ ≤ 1 := hnormχ i
            have h1 : ‖gaussSumVal q i‖ * ‖chiValue q i a‖ ≤ Real.sqrt (q : ℝ) * 1 :=
              mul_le_mul hτ hχ (norm_nonneg _) (by positivity)
            have h2 : ‖gaussSumVal q i‖ * ‖chiValue q i a‖ * ‖Tchi N q i β‖ ≤ (Real.sqrt (q : ℝ) * 1) * ‖Tchi N q i β‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            simpa [norm_mul] using h2
        _ ≤ Real.sqrt (q : ℝ) * M := by
            have hsum : (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q), Real.sqrt (q : ℝ) * ‖Tchi N q i β‖) ≤ Real.sqrt (q : ℝ) * M := by
              rw [← Finset.mul_sum]
              have hle : (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q), ‖Tchi N q i β‖) ≤ M := by
                exact Finset.sum_le_sum_of_subset_of_nonneg (by intro x hx; exact (Finset.mem_filter.mp hx).1) (by intro x hx hx'; exact norm_nonneg _)
              exact mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
            nlinarith

end
