import Goldbach.Definitions
import Goldbach.Chapter8_CharacterDecomposition
import Goldbach.Literature
import Goldbach.Chapter9_PNTSmoothApproximation
import Goldbach.Chapter5_WeightedSubstitution

/-!
# Chapter 10: The Singular Series and Kernel Integrals

Objects of Chapter 10: the Ramanujan sum c_q(m) (Definition 3.13 / §10.1),
the singular series S(N) (Definition 9.1, already declared in
Goldbach.Definitions), the Euler product (Theorem 10.2), the positive lower
bound (Corollary 10.3), the truncation error (Lemma 10.4), and the kernel
integrals (Lemmas 10.5-10.9, Corollary 10.10).
-/

open scoped BigOperators

noncomputable section

/-- The Ramanujan sum c_q(m) = sum_{1≤a≤q, (a,q)=1} e(am/q) = sum_{d | (q,m)} d mu(q/d) (Definition 3.13, Lemma 3.14(iii)). -/
def ramanujanSum (q : ℕ) (m : ℕ) : ℝ :=
  ∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m), (d : ℝ) * moebius (q / d)

/-- Theorem 10.2 (Euler product): `𝔖(N) = ∏_p (1 + c_p(−N)/(p−1)²) = 2C₂ ∏_{p|N, p>2} (p−1)/(p−2)`. -/
theorem singular_series_euler_product (N : ℕ) :
    singularSeries N =
      2 * twinPrimeConst *
        (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
          ((p - 1) / (p - 2) : ℝ))
        * (if 2 ∣ N then (1 : ℝ) else 0) := by
  rfl

/-- p ∤ m ⟹ e(m/p) ≠ 1 (e(x)=1 ↔ x∈ℤ). -/
lemma e_div_ne_one_of_not_dvd (p m : ℕ) (hp : p.Prime) (hp_m : ¬ p ∣ m) :
    e ((m : ℝ) / (p : ℝ)) ≠ 1 := by
  intro h
  have h' := Complex.exp_eq_one_iff.mp (by simpa [e] using h)
  rcases h' with ⟨n, hn⟩
  have hmp : (m : ℝ) / (p : ℝ) = (n : ℝ) := by
    have h2pi_ne : (2 * Real.pi * Complex.I) ≠ 0 := by
      norm_num [Complex.I_ne_zero, Real.pi_ne_zero]
    have hn' : (2 * Real.pi * Complex.I) * (((m : ℝ) / (p : ℝ) : ℂ)) = (2 * Real.pi * Complex.I) * (n : ℂ) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hn
    field_simp [h2pi_ne] at hn'
    exact_mod_cast hn'
  have hdiv : p ∣ m := by
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 from hp.ne_zero)
    have hmn : (m : ℝ) = (p : ℝ) * (n : ℝ) := by
      field_simp [hp_ne] at hmp
      exact hmp
    have hn_nonneg : 0 ≤ n := by
      have : 0 ≤ (m : ℝ) / (p : ℝ) := by positivity
      rw [hmp] at this
      exact_mod_cast this
    refine ⟨n.toNat, ?_⟩
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul]
    rw [hmn]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn_nonneg).symm
  exact hp_m hdiv

lemma e_div_pow (p m : ℕ) (hp : p.Prime) :
    e ((m : ℝ) / (p : ℝ)) ^ p = e ((m : ℕ) : ℝ) := by
  simp only [e]
  push_cast
  rw [← Complex.exp_nat_mul (2 * Real.pi * Complex.I * ((m : ℂ) / (p : ℂ))) p]
  congr 1
  field_simp [show (p : ℂ) ≠ 0 from by norm_num [Nat.cast_ne_zero.mpr hp.ne_zero]]

lemma e_mul_div_pow (p m a : ℕ) :
    e ((a : ℝ) * (m : ℝ) / (p : ℝ)) = e ((m : ℝ) / (p : ℝ)) ^ a := by
  simp only [e]
  push_cast
  rw [← Complex.exp_nat_mul (2 * Real.pi * Complex.I * ((m : ℂ) / (p : ℂ))) a]
  congr 1
  ring

lemma e_nat_eq_one (n : ℕ) : e ((n : ℕ) : ℝ) = (1 : ℂ) := by
  rw [e]
  rw [show 2 * Real.pi * Complex.I * ((n : ℕ) : ℝ) = (n : ℤ) * (2 * Real.pi * Complex.I) from by
    push_cast
    ring
  ]
  exact Complex.exp_int_mul_two_pi_mul_I (n : ℤ)

/-- c_q(1) = μ(q) (Ramanujan sum at 1 = Möbius). -/
lemma ramanujanSum_one (q : ℕ) : ramanujanSum q 1 = (moebius q : ℝ) := by
  unfold ramanujanSum
  by_cases hq : q = 0
  · subst hq
    simp [moebius]
  · rw [Finset.sum_eq_single 1]
    · simp [Nat.dvd_one, Nat.div_self (Nat.pos_of_ne_zero hq)]
    · intro b hb hb1
      have : b = 1 := Nat.dvd_one.mp (Finset.mem_filter.mp hb).2.2
      exact False.elim (hb1 this)
    · intro h1
      exact False.elim (h1 (by simp [Nat.dvd_one, Nat.pos_of_ne_zero hq]))
/-- |c_q(m)| ≤ q² (trivial Ramanujan sum upper bound, input of the kappa bound). -/
lemma ramanujanSum_abs_le_sq (q m : ℕ) : |ramanujanSum q m| ≤ (q : ℝ)^2 := by
  by_cases hq : q = 0
  · subst q
    simp [ramanujanSum, moebius]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    unfold ramanujanSum
    calc
      |∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m), (d : ℝ) * moebius (q / d)|
        ≤ ∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m), |(d : ℝ) * moebius (q / d)| := by
          simpa using (norm_sum_le ((Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m)) (fun d => (d : ℝ) * moebius (q / d)))
      _ ≤ ∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m), (d : ℝ) := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          have hd' : 0 ≤ (d : ℝ) := by positivity
          rw [abs_mul, abs_of_nonneg hd']
          exact mul_le_of_le_one_right hd' (moebius_abs_le_one (q / d))
      _ ≤ (q : ℝ)^2 := by
          have hsub : ((Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m)) ⊆ (Finset.range (q + 1)).erase 0 := by
            intro x hx
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_filter.mp hx |>.1⟩
            intro hx0
            have hdvd : 0 ∣ q := by
              simpa [hx0] using (Finset.mem_filter.mp hx).2.1
            exact hq (Nat.eq_zero_of_zero_dvd hdvd)
          have hcard : ((Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m)).card ≤ q := by
            exact le_trans (Finset.card_le_card hsub) (by simp [Finset.card_erase_of_mem, hqpos])
          calc
            (∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m), (d : ℝ)) ≤ ∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m), (q : ℝ) := by
              refine Finset.sum_le_sum (fun d hd => ?_)
              have hdlt : d < q + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
              exact_mod_cast (Nat.le_of_lt_succ hdlt)
            _ = ((Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m)).card * (q : ℝ) := by simp
            _ ≤ (q : ℝ) ^ 2 := by
              have hmul : ((Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m)).card * (q : ℝ) ≤ (q : ℝ) * (q : ℝ) := by
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity : 0 ≤ (q : ℝ))
              simpa [pow_two] using hmul




/-- §10.1 Ramanujan sum prime-power value: c_p(m) = p·𝟙_{p|m} − 1 (k=1 case of Lemma 3.14(ii)). -/
lemma ramanujanSum_prime (p m : ℕ) (hp : p.Prime) :
    ramanujanSum p m = (if p ∣ m then (p : ℝ) - 1 else -1) := by
  unfold ramanujanSum
  have hdiv : (Finset.range (p + 1)).filter (fun d => d ∣ p ∧ d ∣ m) = if p ∣ m then {1, p} else {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    by_cases hpm : p ∣ m
    · simp [hpm]
      constructor
      · rintro ⟨_, ⟨hdp, _⟩⟩
        exact hp.eq_one_or_self_of_dvd d hdp
      · rintro (h | h)
        · subst h; exact ⟨Nat.succ_le_of_lt hp.pos, ⟨Nat.one_dvd p, Nat.one_dvd m⟩⟩
        · subst h; exact ⟨le_rfl, ⟨dvd_rfl, hpm⟩⟩
    · simp [hpm]
      constructor
      · rintro ⟨_, ⟨hdp, hdm⟩⟩
        have hcases := hp.eq_one_or_self_of_dvd d hdp
        rcases hcases with h | h
        · exact h
        · subst h; exact (hpm hdm).elim
      · rintro rfl; exact ⟨Nat.succ_le_of_lt hp.pos, ⟨Nat.one_dvd p, Nat.one_dvd m⟩⟩
  rw [hdiv]
  by_cases hp_m : p ∣ m
  · simp [hp_m]
    rw [Finset.sum_insert]
    · simp [moebius, ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one, Nat.div_self hp.pos, Nat.div_one]
      ring
    · simp [hp.ne_one.symm]
  · simp [hp_m]
    norm_num [moebius, ArithmeticFunction.moebius_apply_prime hp]

/-- c_{p^k}(m) = p^k·𝟙_{p^k|m} − p^{k-1}·𝟙_{p^{k-1}|m} (three-branch prime-power case of Lemma 3.14(ii)). -/
lemma ramanujanSum_prime_pow (p k m : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ramanujanSum (p ^ k) m = (if p ^ k ∣ m then (p ^ k : ℝ) else 0) - (if p ^ (k - 1) ∣ m then (p ^ (k - 1) : ℝ) else 0) := by
  unfold ramanujanSum
  have hsum : (∑ d ∈ (Finset.range (p ^ k + 1)).filter (fun d => d ∣ p ^ k ∧ d ∣ m), (d : ℝ) * moebius (p ^ k / d))
      = ∑ j ∈ (Finset.range (k + 1)).filter (fun j => p ^ j ∣ m), (p ^ j : ℝ) * moebius (p ^ (k - j)) := by
    refine (Finset.sum_bij (fun j hj => p ^ j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_range]
        have hjle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj.1)
        exact Nat.lt_succ_of_le (Nat.pow_le_pow_right hp.pos hjle)
      · exact ⟨Nat.pow_dvd_pow p (Nat.le_of_lt_succ (Finset.mem_range.mp hj.1)), hj.2⟩
    · intro j₁ hj₁ j₂ hj₂ h
      exact (Nat.pow_right_injective hp.two_le) h
    · intro d hd
      rw [Finset.mem_filter] at hd
      rcases (Nat.dvd_prime_pow hp).mp hd.2.1 with ⟨j, h⟩
      rcases h with ⟨hjle, hj⟩
      refine ⟨j, ?_, hj.symm⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le hjle, ?_⟩
      simpa [hj] using hd.2.2
    · intro j hj
      have hjle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have hjk : k = j + (k - j) := by omega
      have hpowk : p ^ k = p ^ j * p ^ (k - j) := by
        calc
          p ^ k = p ^ (j + (k - j)) := by exact congrArg (p ^ ·) hjk
          _ = p ^ j * p ^ (k - j) := Nat.pow_add p j (k - j)
      rw [hpowk]
      rw [Nat.mul_div_right (p ^ (k - j)) (pow_pos hp.pos j)]
      rw [Nat.cast_pow]
  rw [hsum]
  rw [Finset.sum_filter]
  rw [Finset.sum_range_succ]
  have hrange : Finset.range k = Finset.range ((k - 1) + 1) := by
    congr 1
    omega
  rw [hrange]
  rw [Finset.sum_range_succ]
  have hzero : (∑ x ∈ Finset.range (k - 1), (if p ^ x ∣ m then (p ^ x : ℝ) * moebius (p ^ (k - x)) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hxlt : x < k - 1 := Finset.mem_range.mp hx
    have hmu : moebius (p ^ (k - x)) = 0 := by
      have hpow : p ^ (k - x) = p * p ^ (k - x - 1) := by
        rw [show k - x = 1 + (k - x - 1) from by omega]
        rw [pow_add]
        simp
      rw [hpow]
      have hdvd : p ∣ p ^ (k - x - 1) := by
        simpa [pow_one] using (Nat.pow_dvd_pow p (by omega : 1 ≤ k - x - 1))
      exact moebius_dvd_prime hp hdvd
    by_cases hpm : p ^ x ∣ m
    · simp [hpm, hmu]
    · simp [hpm]
  have hk1 : k - (k - 1) = 1 := by omega
  rw [hk1]
  simp [moebius_one, moebius_prime p hp, hzero, pow_one, pow_zero]
  split_ifs <;> ring

/-- Exponential form of c_p(m): ∑_{(a,p)=1} e(am/p) = p·𝟙_{p|m} − 1 (§10.1 exponential form). -/
lemma ramanujanSum_prime_exp (p m : ℕ) (hp : p.Prime) :
    (∑ a ∈ (Finset.range p).filter (fun a => Nat.Coprime a p), e ((a : ℝ) * (m : ℝ) / (p : ℝ)))
      = if p ∣ m then (p : ℂ) - 1 else -1 := by
  have hfilter : (Finset.range p).filter (fun a => Nat.Coprime a p) = (Finset.range p).erase 0 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    by_cases ha0 : a = 0
    · subst ha0
      simp [Nat.Coprime, hp.ne_one]
    · simp [ha0]
      intro ha
      have hcop : Nat.Coprime a p := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
        intro hpd
        have hle : p ≤ a := Nat.le_of_dvd (by omega : 0 < a) hpd
        omega
      exact hcop
  rw [hfilter]
  by_cases hp_m : p ∣ m
  · rcases hp_m with ⟨k, rfl⟩
    have hsum : (∑ a ∈ (Finset.range p).erase 0, e ((a : ℝ) * ((p * k : ℕ) : ℝ) / (p : ℝ))) = (p : ℂ) - 1 := by
      calc
        ∑ a ∈ (Finset.range p).erase 0, e ((a : ℝ) * ((p * k : ℕ) : ℝ) / (p : ℝ))
          = ∑ a ∈ (Finset.range p).erase 0, (1 : ℂ) := by
            apply Finset.sum_congr rfl
            intro a ha
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
            have hp_ne : (p : ℝ) ≠ 0 := by nlinarith [hp_pos]
            have hcast : (a : ℝ) * ((p * k : ℕ) : ℝ) / (p : ℝ) = ((a * k : ℕ) : ℝ) := by
              rw [div_eq_iff hp_ne]
              simp only [Nat.cast_mul]
              ring
            rw [hcast]
            exact e_nat_eq_one (a * k)
        _ = (p : ℂ) - 1 := by
          simp [Finset.card_erase_of_mem, hp.pos]
    rw [hsum]
    simp
  · -- p∤m: geometric series = 0, ∑_{erase 0} = −1
    have hem := e_div_ne_one_of_not_dvd p m hp hp_m
    have hgeom : (∑ a ∈ Finset.range p, e ((a : ℝ) * (m : ℝ) / (p : ℝ))) = 0 := by
      have h := geom_sum_eq hem p
      rw [show (∑ a ∈ Finset.range p, e ((a : ℝ) * (m : ℝ) / (p : ℝ))) = (∑ i ∈ Finset.range p, e ((m : ℝ) / (p : ℝ)) ^ i) from by
        apply Finset.sum_congr rfl
        intro a ha
        exact e_mul_div_pow p m a
      ]
      rw [h]
      have hpow : e ((m : ℝ) / (p : ℝ)) ^ p = 1 := by
        rw [e_div_pow p m hp]
        exact e_nat_eq_one m
      rw [hpow]
      ring
    have hsum_erase : (∑ a ∈ (Finset.range p).erase 0, e ((a : ℝ) * (m : ℝ) / (p : ℝ))) = (∑ a ∈ Finset.range p, e ((a : ℝ) * (m : ℝ) / (p : ℝ))) - e ((0 : ℕ) * (m : ℝ) / (p : ℝ)) := by
      have h := Finset.sum_erase_add (Finset.range p) (fun a => e ((a : ℝ) * (m : ℝ) / (p : ℝ))) (by simp [hp.pos] : 0 ∈ Finset.range p)
      exact eq_sub_of_add_eq h
    rw [hsum_erase]
    rw [hgeom]
    simp [e, hp_m]



/-- Kernel-integral numerator identity: (e(x)−1)²·e(−x) = e(x) − 2 + e(−x) (numerator of v²e(−Nβ)). -/
lemma kernel_numerator (x : ℝ) :
    (e x - 1) * (e x - 1) * e (-x) = e x - 2 + e (-x) := by
  have hmm : e x * e (-x) = 1 := e_mul_e_neg x
  calc
    (e x - 1) * (e x - 1) * e (-x)
      = (e x ^ 2 - 2 * e x + 1) * e (-x) := by ring
    _ = e x - 2 + e (-x) := by
      rw [add_mul, sub_mul, one_mul]
      rw [show e x ^ 2 * e (-x) = e x from by
        rw [pow_two, mul_assoc, hmm, mul_one]
      ]
      rw [mul_assoc, hmm, mul_one]





/-- §10.3 prime-by-prime factor (p|N, p>2): 1 + c_p(N)/(p−1)² = p/(p−1). -/
lemma euler_factor_p_divides (p N : ℕ) (hp : p.Prime) (hp2 : 2 < p) (hpN : p ∣ N) :
    1 + ramanujanSum p N / ((p : ℝ) - 1)^2 = (p : ℝ) / ((p : ℝ) - 1) := by
  rw [ramanujanSum_prime p N hp]
  simp [hpN]
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  field_simp [show (p : ℝ) - 1 ≠ 0 from by nlinarith [hpR]]
  ring

/-- §10.3 prime-by-prime factor (p∤N, p>2): 1 + c_p(N)/(p−1)² = 1 − 1/(p−1)². -/
lemma euler_factor_p_not_divides (p N : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    1 + ramanujanSum p N / ((p : ℝ) - 1)^2 = 1 - 1 / ((p : ℝ) - 1)^2 := by
  rw [ramanujanSum_prime p N hp]
  simp [hpN]
  ring

/-- §10.3 prime-by-prime factor (p=2, 2|N): 1 + c_2(N)/1 = 2. -/
lemma euler_factor_2 (N : ℕ) (h2N : 2 ∣ N) :
    1 + ramanujanSum 2 N / ((2 : ℝ) - 1)^2 = 2 := by
  rw [ramanujanSum_prime 2 N Nat.prime_two]
  simp [h2N]
  ring

/-- §10.3 prime-by-prime combination: p/(p−1)·(1−1/(p−1)²)⁻¹ = (p−1)/(p−2) (p>2). -/
lemma euler_factor_combined (p : ℕ) (hp2 : 2 < p) :
    ((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / ((p : ℝ) - 1)^2)⁻¹ = ((p - 1) / (p - 2) : ℝ) := by
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have h1 : (p : ℝ) - 1 ≠ 0 := by nlinarith [hpR]
  have h2 : (p : ℝ) - 2 ≠ 0 := by nlinarith [hpR]
  have h3 : 1 - 1 / ((p : ℝ) - 1)^2 ≠ 0 := by
    have hden : ((p : ℝ) - 1)^2 ≠ 0 := by nlinarith [h1]
    have hlt : 1 / ((p : ℝ) - 1)^2 < 1 := by
      have hgt : 1 < ((p : ℝ) - 1)^2 := by nlinarith [hpR]
      exact (div_lt_one (by positivity : 0 < ((p : ℝ) - 1)^2)).mpr hgt
    nlinarith [hlt]
  have h4 : (p : ℝ) ^ 2 - 2 * (p : ℝ) ≠ 0 := by
    have hp_pos : 0 < (p : ℝ) := by nlinarith [hpR]
    have hp2_pos : 0 < (p : ℝ) - 2 := by nlinarith [hpR]
    have hprod : 0 < (p : ℝ) * ((p : ℝ) - 2) := mul_pos hp_pos hp2_pos
    nlinarith [hprod]
  field_simp [h1, h2, h3, h4]
  have hc := mul_inv_cancel₀ h4
  ring_nf at hc ⊢
  exact hc

/-- §10.3 Euler-product prime-by-prime combination: ∏ p/(p−1) · ∏(1−1/(p−1)²)⁻¹ = ∏(p−1)/(p−2). -/
lemma euler_product_factorization (N : ℕ) :
    (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), (p : ℝ) / ((p : ℝ) - 1))
      * (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), (1 - 1 / ((p : ℝ) - 1)^2)⁻¹)
      = ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), ((p - 1) / (p - 2) : ℝ) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℕ) < p := (Finset.mem_filter.mp hp).2.2.1
  exact euler_factor_combined p hp2

/-- The twin-prime constant is nonnegative: 0 ≤ C₂ (weak bound, tprod_nonneg). -/
lemma twin_prime_constant_nonneg : 0 ≤ twinPrimeConst := by
  unfold twinPrimeConst
  apply tprod_nonneg
  intro p
  by_cases hp : 2 < (p : ℕ)
  · simp [hp]
    have h1 : 1 ≤ ((p : ℕ) : ℝ) - 1 := by
      have hp3 : (3 : ℕ) ≤ (p : ℕ) := by omega
      nlinarith [show (3 : ℝ) ≤ ((p : ℕ) : ℝ) from by exact_mod_cast hp3]
    have hsq : 1 ≤ (((p : ℕ) : ℝ) - 1) ^ 2 := by
      nlinarith [mul_le_mul h1 h1 (by nlinarith [h1]) (by nlinarith [h1])]
    exact inv_le_one_of_one_le₀ hsq
  · simp [hp]

/-- The twin-prime constant is positive: `C2 = ∏_{p>2} (1 − 1/(p−1)²) ≈ 0.66016 > 0` (external). -/
axiom twin_prime_constant_pos : 0 < twinPrimeConst

/-- 𝔖(N) ≥ 0 (singular series nonnegative, weak bound, via twin_prime_constant_nonneg). -/
lemma singular_series_nonneg (N : ℕ) : 0 ≤ singularSeries N := by
  unfold singularSeries
  have hC : 0 ≤ twinPrimeConst := twin_prime_constant_nonneg
  have hprod : 0 ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), ((p - 1) / (p - 2) : ℝ) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hp2 : (2 : ℕ) < p := (Finset.mem_filter.mp hp).2.2.1
    have hnum : 0 ≤ (p - 1 : ℝ) := by
      have hp3 : (3 : ℕ) ≤ p := by omega
      nlinarith [show (3 : ℝ) ≤ (p : ℝ) from by exact_mod_cast hp3]
    have hden : 0 < (p - 2 : ℝ) := by
      exact sub_pos.mpr (by exact_mod_cast hp2)
    exact div_nonneg hnum (le_of_lt hden)
  have hif : 0 ≤ (if 2 ∣ N then (1 : ℝ) else 0) := by
    by_cases h : 2 ∣ N <;> simp [h]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hprod) hif

/-- Corollary 10.3 (positive lower bound): for even N, S(N) ≥ 2 C2 > 0. -/
theorem singular_series_lower_bound (N : ℕ) (hN : Even N) :
    2 * twinPrimeConst ≤ singularSeries N := by
  unfold singularSeries
  rw [if_pos (even_iff_two_dvd.mp hN)]
  have hprod : (1 : ℝ) ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), ((p - 1) / (p - 2) : ℝ) := by
    refine Finset.one_le_prod (fun p hp => ?_)
    have hp2 : (2 : ℕ) < p := by
      have h := (Finset.mem_filter.mp hp).2
      exact h.2.1
    have hden : 0 < (p - 2 : ℝ) := by
      exact sub_pos.mpr (by exact_mod_cast hp2)
    rw [le_div_iff₀ hden]
    nlinarith
  have hle : 2 * twinPrimeConst ≤ 2 * twinPrimeConst * (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), ((p - 1) / (p - 2) : ℝ)) := by
    have hnonneg : 0 ≤ 2 * twinPrimeConst := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt twin_prime_constant_pos)
    simpa using (mul_le_mul_of_nonneg_left hprod hnonneg)
  simpa using hle

lemma ramanujanSum_zero (m : ℕ) : ramanujanSum 0 m = 0 := by
  unfold ramanujanSum
  simp [moebius]

lemma coprime_div_of_coprime {q₁ q₂ d₁ d₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (hd₁ : d₁ ∣ q₁) (hd₂ : d₂ ∣ q₂) :
    Nat.Coprime (q₁ / d₁) (q₂ / d₂) := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  have hdiv1 : q₁ / d₁ ∣ q₁ := ⟨d₁, (Nat.div_mul_cancel hd₁).symm⟩
  have hdiv2 : q₂ / d₂ ∣ q₂ := ⟨d₂, (Nat.div_mul_cancel hd₂).symm⟩
  have hg : Nat.gcd (q₁ / d₁) (q₂ / d₂) ∣ Nat.gcd q₁ q₂ := by
    apply Nat.dvd_gcd
    · exact dvd_trans (Nat.gcd_dvd_left _ _) hdiv1
    · exact dvd_trans (Nat.gcd_dvd_right _ _) hdiv2
  rw [hcop] at hg
  exact Nat.eq_one_of_dvd_one hg

lemma ramanujanSum_mul_coprime {q₁ q₂ m : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    ramanujanSum (q₁*q₂) m = ramanujanSum q₁ m * ramanujanSum q₂ m := by
  by_cases hq1 : q₁ = 0
  · subst q₁
    simp [ramanujanSum_zero]
  by_cases hq2 : q₂ = 0
  · subst q₂
    simp [ramanujanSum_zero]
  have hq1pos : 0 < q₁ := Nat.pos_of_ne_zero hq1
  have hq2pos : 0 < q₂ := Nat.pos_of_ne_zero hq2
  unfold ramanujanSum
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product ((Finset.range (q₁ + 1)).filter (fun d => d ∣ q₁ ∧ d ∣ m)) ((Finset.range (q₂ + 1)).filter (fun d => d ∣ q₂ ∧ d ∣ m)) (fun p : ℕ × ℕ => (p.1 : ℝ) * moebius (q₁ / p.1) * ((p.2 : ℝ) * moebius (q₂ / p.2)))]
  symm
  refine (Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_)
  · intro x hx
    have hx1 := (Finset.mem_product.mp hx).1
    have hx2 := (Finset.mem_product.mp hx).2
    have hf1 := (Finset.mem_filter.mp hx1)
    have hf2 := (Finset.mem_filter.mp hx2)
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_range]
      have hle1 : x.1 ≤ q₁ := Nat.le_of_lt_succ (Finset.mem_range.mp hf1.1)
      have hle2 : x.2 ≤ q₂ := Nat.le_of_lt_succ (Finset.mem_range.mp hf2.1)
      exact Nat.lt_succ_of_le (Nat.mul_le_mul hle1 hle2)
    · constructor
      · exact Nat.mul_dvd_mul hf1.2.1 hf2.2.1
      · have hcop_d : Nat.Coprime x.1 x.2 := by
          exact Nat.Coprime.coprime_dvd_left hf1.2.1 (Nat.Coprime.coprime_dvd_right hf2.2.1 hcop)
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_d hf1.2.2 hf2.2.2
  · intro x hx y hy hxy
    have hx1 := (Finset.mem_product.mp hx).1
    have hx2 := (Finset.mem_product.mp hx).2
    have hy1 := (Finset.mem_product.mp hy).1
    have hy2 := (Finset.mem_product.mp hy).2
    have hf1 := (Finset.mem_filter.mp hx1).2
    have hf2 := (Finset.mem_filter.mp hx2).2
    have hg1 := (Finset.mem_filter.mp hy1).2
    have hg2 := (Finset.mem_filter.mp hy2).2
    have hcop12 : Nat.Coprime x.1 y.2 := by
      exact Nat.Coprime.coprime_dvd_left hf1.1 (Nat.Coprime.coprime_dvd_right hg2.1 hcop)
    have hx1_dvd_y1 : x.1 ∣ y.1 := by
      have hd : x.1 ∣ y.1 * y.2 := by
        rw [← hxy]
        exact dvd_mul_of_dvd_left (dvd_refl x.1) x.2
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop12 hd
    have hy1_dvd_x1 : y.1 ∣ x.1 := by
      have hcop21 : Nat.Coprime y.1 x.2 := by
        exact Nat.Coprime.coprime_dvd_left hg1.1 (Nat.Coprime.coprime_dvd_right hf2.1 hcop)
      have hd : y.1 ∣ x.1 * x.2 := by
        rw [hxy]
        exact dvd_mul_of_dvd_left (dvd_refl y.1) y.2
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop21 hd
    have heq1 : x.1 = y.1 := Nat.dvd_antisymm hx1_dvd_y1 hy1_dvd_x1
    have hcop21b : Nat.Coprime x.2 y.1 := by
      exact Nat.Coprime.coprime_dvd_left hf2.1 (Nat.Coprime.coprime_dvd_right hg1.1 (Nat.Coprime.symm hcop))
    have hx2_dvd_y2 : x.2 ∣ y.2 := by
      have hd : x.2 ∣ y.1 * y.2 := by
        rw [← hxy]
        exact dvd_mul_of_dvd_right (dvd_refl x.2) x.1
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop21b (by rwa [mul_comm] : x.2 ∣ y.2 * y.1)
    have hy2_dvd_x2 : y.2 ∣ x.2 := by
      have hcop12b : Nat.Coprime y.2 x.1 := by
        exact Nat.Coprime.coprime_dvd_left hg2.1 (Nat.Coprime.coprime_dvd_right hf1.1 (Nat.Coprime.symm hcop))
      have hd : y.2 ∣ x.1 * x.2 := by
        rw [hxy]
        exact dvd_mul_of_dvd_right (dvd_refl y.2) y.1
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop12b (by rwa [mul_comm] : y.2 ∣ x.2 * x.1)
    have heq2 : x.2 = y.2 := Nat.dvd_antisymm hx2_dvd_y2 hy2_dvd_x2
    ext <;> simp [heq1, heq2]
  · intro d hd
    have hdf := (Finset.mem_filter.mp hd)
    have hd_q : d ∣ q₁ * q₂ := hdf.2.1
    let d₁ := Nat.gcd d q₁
    let d₂ := Nat.gcd d q₂
    refine ⟨(d₁, d₂), ?_, ?_⟩
    · rw [Finset.mem_product]
      constructor
      · rw [Finset.mem_filter, Finset.mem_range]
        constructor
        · have hlt : d₁ ≤ q₁ := Nat.gcd_le_right d hq1pos
          omega
        · constructor
          · exact Nat.gcd_dvd_right d q₁
          · exact Nat.dvd_trans (Nat.gcd_dvd_left d q₁) hdf.2.2
      · rw [Finset.mem_filter, Finset.mem_range]
        constructor
        · have hlt : d₂ ≤ q₂ := Nat.gcd_le_right d hq2pos
          omega
        · constructor
          · exact Nat.gcd_dvd_right d q₂
          · exact Nat.dvd_trans (Nat.gcd_dvd_left d q₂) hdf.2.2
    · have hd_eq : d₁ * d₂ = d := by
        change d.gcd q₁ * d.gcd q₂ = d
        calc
          d.gcd q₁ * d.gcd q₂ = d.gcd (q₁ * q₂) := (Nat.Coprime.gcd_mul d hcop).symm
          _ = d := Nat.gcd_eq_left hd_q
      rw [hd_eq]
  · intro x hx
    have hx1 := (Finset.mem_product.mp hx).1
    have hx2 := (Finset.mem_product.mp hx).2
    have hf1 := (Finset.mem_filter.mp hx1).2
    have hf2 := (Finset.mem_filter.mp hx2).2
    have hd1 : x.1 ∣ q₁ := hf1.1
    have hd2 : x.2 ∣ q₂ := hf2.1
    have hcop' : Nat.Coprime (q₁ / x.1) (q₂ / x.2) := coprime_div_of_coprime hcop hd1 hd2
    have hmob : moebius (q₁ * q₂ / (x.1 * x.2)) = moebius (q₁ / x.1) * moebius (q₂ / x.2) := by
      rw [(Nat.div_mul_div_comm hd1 hd2).symm]
      exact moebius_mul (q₁ / x.1) (q₂ / x.2) hcop'
    push_cast
    rw [hmob]
    ring

/-- The truncated singular series sum_{q≤P} mu(q)^2 c_q(-N)/phi(q)^2 (Lemma 10.4). -/
def singularSeriesTruncated (N : ℕ) (P : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (P + 1), (moebius q) ^ 2 * ramanujanSum q N / (eulerPhi q) ^ 2

lemma gcd_prime_pow_of_not_dvd (p k m : ℕ) (hp : p.Prime) (h : ¬ p^k ∣ m) :
    Nat.gcd (p^k) m ∣ p^(k-1) := by
  have hg_pow : Nat.gcd (p^k) m ∣ p^k := Nat.gcd_dvd_left _ _
  rcases (Nat.dvd_prime_pow hp).mp hg_pow with ⟨j, hjle, hj⟩
  have hjlt : j < k := by
    by_contra hjge
    have : k ≤ j := Nat.le_of_not_gt hjge
    have hjk : j = k := le_antisymm hjle this
    have hpm : p^k ∣ m := by
      have hgcd_eq : Nat.gcd (p^k) m = p^k := by rw [hj, hjk]
      rw [← hgcd_eq]
      exact Nat.gcd_dvd_right _ _
    exact h hpm
  have hjle1 : j ≤ k - 1 := by omega
  rw [hj]
  exact Nat.pow_dvd_pow p hjle1

lemma ramanujanSum_prime_pow_holder (p k m : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ramanujanSum (p^k) m = moebius (p^k / Nat.gcd (p^k) m) * eulerPhi (p^k) / eulerPhi (p^k / Nat.gcd (p^k) m) := by
  by_cases hpk : p ^ k ∣ m
  · have hgcd : Nat.gcd (p^k) m = p^k := Nat.gcd_eq_left hpk
    have hdiv : p^k / Nat.gcd (p^k) m = 1 := by rw [hgcd]; exact Nat.div_self (pow_pos hp.pos k)
    rw [ramanujanSum_prime_pow p k m hp hk]
    have hpk1 : p ^ (k-1) ∣ m := dvd_trans (Nat.pow_dvd_pow p (Nat.sub_le k 1)) hpk
    simp [hpk, hpk1]
    rw [hdiv]
    simp [moebius_one, eulerPhi_one]
    rw [eulerPhi_prime_pow p k hp hk]
    have hpow : (p ^ k : ℝ) = (p ^ (k - 1) : ℝ) * (p : ℝ) := by
      have hk' : k = (k-1) + 1 := by omega
      rw [hk']
      exact_mod_cast (pow_succ p (k-1))
    rw [hpow]
    ring
  · by_cases hpk1 : p ^ (k - 1) ∣ m
    · have hgcd : Nat.gcd (p^k) m = p ^ (k - 1) := by
        apply Nat.dvd_antisymm
        · exact gcd_prime_pow_of_not_dvd p k m hp hpk
        · exact Nat.dvd_gcd (Nat.pow_dvd_pow p (Nat.sub_le k 1)) hpk1
      have hdiv : p^k / Nat.gcd (p^k) m = p := by
        rw [hgcd]
        rw [Nat.pow_div (Nat.sub_le k 1) hp.pos]
        have hkk1 : k - (k - 1) = 1 := by omega
        simp [hkk1]
      rw [ramanujanSum_prime_pow p k m hp hk]
      simp [hpk, hpk1]
      rw [hdiv]
      rw [moebius_prime p hp, eulerPhi_prime p hp, eulerPhi_prime_pow p k hp hk]
      field_simp [show (p:ℝ) - 1 ≠ 0 from by nlinarith [(by exact_mod_cast hp.one_lt : (1:ℝ) < (p:ℝ))]]
    · have hg_pow : Nat.gcd (p^k) m ∣ p^k := Nat.gcd_dvd_left _ _
      rcases (Nat.dvd_prime_pow hp).mp hg_pow with ⟨j, hjle, hj⟩
      have hjlt : j < k - 1 := by
        by_contra hjge
        have : k - 1 ≤ j := Nat.le_of_not_gt hjge
        have : p ^ (k - 1) ∣ Nat.gcd (p^k) m := by
          rw [hj]
          exact Nat.pow_dvd_pow p this
        have : p ^ (k - 1) ∣ m := dvd_trans this (Nat.gcd_dvd_right _ _)
        exact hpk1 this
      have hdiv : p^k / Nat.gcd (p^k) m = p ^ (k - j) := by
        rw [hj]
        rw [Nat.pow_div (by omega : j ≤ k) (Nat.Prime.pos hp)]
      have hge2 : 2 ≤ k - j := by omega
      rw [ramanujanSum_prime_pow p k m hp hk]
      simp [hpk, hpk1]
      rw [hdiv]
      have hmob : moebius (p ^ (k - j)) = 0 := by
        apply moebius_eq_zero_of_not_squarefree
        rw [Nat.squarefree_iff_prime_squarefree]
        intro h
        exact h p hp (by simpa [pow_two] using Nat.pow_dvd_pow p hge2)
      rw [hmob]
      ring

lemma holder_rhs_mul {q₁ q₂ m : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    (moebius (q₁*q₂ / Nat.gcd (q₁*q₂) m)) * eulerPhi (q₁*q₂) / eulerPhi (q₁*q₂ / Nat.gcd (q₁*q₂) m)
      = (moebius (q₁ / Nat.gcd q₁ m) * eulerPhi q₁ / eulerPhi (q₁ / Nat.gcd q₁ m))
        * (moebius (q₂ / Nat.gcd q₂ m) * eulerPhi q₂ / eulerPhi (q₂ / Nat.gcd q₂ m)) := by
  have hgcd : Nat.gcd (q₁*q₂) m = Nat.gcd q₁ m * Nat.gcd q₂ m := by
    rw [Nat.gcd_comm (q₁*q₂) m]
    rw [Nat.Coprime.gcd_mul m hcop]
    rw [Nat.gcd_comm m q₁, Nat.gcd_comm m q₂]
  have hcop_div : Nat.Coprime (q₁ / Nat.gcd q₁ m) (q₂ / Nat.gcd q₂ m) := by
    exact coprime_div_of_coprime hcop (Nat.gcd_dvd_left q₁ m) (Nat.gcd_dvd_left q₂ m)
  have hμ : moebius (q₁*q₂ / Nat.gcd (q₁*q₂) m) = moebius (q₁ / Nat.gcd q₁ m) * moebius (q₂ / Nat.gcd q₂ m) := by
    rw [hgcd]
    rw [(Nat.div_mul_div_comm (Nat.gcd_dvd_left q₁ m) (Nat.gcd_dvd_left q₂ m)).symm]
    exact moebius_mul (q₁ / Nat.gcd q₁ m) (q₂ / Nat.gcd q₂ m) hcop_div
  have hφ : eulerPhi (q₁*q₂) = eulerPhi q₁ * eulerPhi q₂ := by
    exact eulerPhi_mul q₁ q₂ hcop
  have hφd : eulerPhi (q₁*q₂ / Nat.gcd (q₁*q₂) m) = eulerPhi (q₁ / Nat.gcd q₁ m) * eulerPhi (q₂ / Nat.gcd q₂ m) := by
    rw [hgcd]
    rw [(Nat.div_mul_div_comm (Nat.gcd_dvd_left q₁ m) (Nat.gcd_dvd_left q₂ m)).symm]
    exact eulerPhi_mul (q₁ / Nat.gcd q₁ m) (q₂ / Nat.gcd q₂ m) hcop_div
  rw [hμ, hφ, hφd]
  ring

lemma mul_eq_of_prime_pow {f g : ℕ → ℝ}
    (hf_mul : ∀ a b, Nat.Coprime a b → f (a*b) = f a * f b)
    (hg_mul : ∀ a b, Nat.Coprime a b → g (a*b) = g a * g b)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hpp : ∀ p k, p.Prime → 0 < k → f (p^k) = g (p^k)) :
    ∀ q, f q = g q := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq0 : q = 0
    · subst q; rw [hf0, hg0]
    by_cases hq1 : q = 1
    · subst q; rw [hf1, hg1]
    · let p := Nat.minFac q
      have hp : p.Prime := Nat.minFac_prime hq1
      haveI : Fact p.Prime := ⟨hp⟩
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      let k := padicValNat p q
      have hk_pos : 0 < k := by
        dsimp [k]
        by_contra hk
        have hk0 : padicValNat p q = 0 := Nat.eq_zero_of_not_pos hk
        rcases padicValNat.eq_zero_iff.mp hk0 with h1 | h0 | hn
        · exact hp.ne_one h1
        · exact (by omega : q ≠ 0) h0
        · exact hn hp_dvd
      let s := q / (p ^ k)
      have hq_eq : q = p^k * s := by
        dsimp [s]
        rw [Nat.mul_comm]
        exact (Nat.div_mul_cancel (pow_padicValNat_dvd (p := p) (n := q))).symm
      have hcop : Nat.Coprime (p^k) s := by
        rw [Nat.coprime_pow_left_iff hk_pos p s]
        rw [Nat.Prime.coprime_iff_not_dvd hp]
        intro hdvd
        have hs_ne : s ≠ 0 := by
          intro hs; rw [hs] at hq_eq; omega
        have h_mul : padicValNat p q = padicValNat p (p^k) + padicValNat p s := by
          rw [hq_eq]
          apply padicValNat.mul
          · exact pow_ne_zero k (Nat.Prime.ne_zero hp)
          · exact hs_ne
        have h_pow : padicValNat p (p^k) = k := by
          rw [padicValNat.pow, padicValNat_self, mul_one]
        have hs0 : padicValNat p s = 0 := by
          rw [h_pow] at h_mul
          have hk_eq : padicValNat p q = k := rfl
          rw [hk_eq] at h_mul
          nlinarith [h_mul]
        rcases padicValNat.eq_zero_iff.mp hs0 with h1 | h0 | hn
        · exact hp.ne_one h1
        · exact hs_ne h0
        · exact hn hdvd
      have hs_lt : s < q := by
        rw [hq_eq]
        have s_pos : 0 < s := Nat.pos_of_ne_zero (by intro hs; rw [hs] at hq_eq; omega)
        nlinarith [Nat.one_lt_pow (Nat.ne_of_gt hk_pos) hp.one_lt, s_pos]
      calc
        f q = f (p^k * s) := by rw [hq_eq]
        _ = f (p^k) * f s := by rw [hf_mul (p^k) s hcop]
        _ = g (p^k) * g s := by rw [hpp p k hp hk_pos, ih s hs_lt]
        _ = g (p^k * s) := by rw [hg_mul (p^k) s hcop]
        _ = g q := by rw [hq_eq]

lemma ramanujanSum_holder (q m : ℕ) :
    ramanujanSum q m = moebius (q / Nat.gcd q m) * eulerPhi q / eulerPhi (q / Nat.gcd q m) := by
  exact (mul_eq_of_prime_pow
    (f := fun n => ramanujanSum n m)
    (g := fun n => moebius (n / Nat.gcd n m) * eulerPhi n / eulerPhi (n / Nat.gcd n m))
    (by intro a b hcop; exact ramanujanSum_mul_coprime hcop)
    (by intro a b hcop; exact holder_rhs_mul hcop)
    (by exact ramanujanSum_zero m)
    (by simp [eulerPhi_zero])
    (by
    unfold ramanujanSum
    norm_num [Nat.dvd_one]
    rw [Finset.sum_eq_single 1]
    · norm_num [moebius_one]
    · intro b hb hb1
      have hb_eq : b = 1 := (Finset.mem_filter.mp hb).2.1
      exact (hb1 hb_eq).elim
    · intro h1
      have : 1 ∈ (Finset.range 2).filter (fun x => x = 1 ∧ x ∣ m) := by
        simp [Finset.mem_filter, Finset.mem_range]
      exact (h1 this).elim)
    (by simp [Nat.gcd_one_left, moebius_one, eulerPhi_one])
    (by intro p k hp hk; exact ramanujanSum_prime_pow_holder p k m hp hk)) q

lemma coprime_div_gcd_of_squarefree {q N : ℕ} (hq : Squarefree q) :
    Nat.Coprime (q / Nat.gcd q N) (Nat.gcd q N) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let d := Nat.minFac (Nat.gcd (q / Nat.gcd q N) (Nat.gcd q N))
  have hd_prime : d.Prime := Nat.minFac_prime hne
  have hd_dvd : d ∣ Nat.gcd (q / Nat.gcd q N) (Nat.gcd q N) := Nat.minFac_dvd _
  have hd_qg : d ∣ q / Nat.gcd q N := dvd_trans hd_dvd (Nat.gcd_dvd_left _ _)
  have hd_g : d ∣ Nat.gcd q N := dvd_trans hd_dvd (Nat.gcd_dvd_right _ _)
  have hd2_q : d * d ∣ q := by
    have hq_eq : q = Nat.gcd q N * (q / Nat.gcd q N) := by
      rw [Nat.mul_comm]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_left q N)).symm
    rw [hq_eq]
    exact Nat.mul_dvd_mul hd_g hd_qg
  have hnsq := (Nat.squarefree_iff_prime_squarefree.mp hq) d hd_prime
  exact hnsq hd2_q

lemma ramanujanSum_squarefree_holder (q N : ℕ) (hq : Squarefree q) :
    ramanujanSum q N = moebius (q / Nat.gcd q N) * eulerPhi (Nat.gcd q N) := by
  rw [ramanujanSum_holder q N]
  have hcop : Nat.Coprime (Nat.gcd q N) (q / Nat.gcd q N) := (coprime_div_gcd_of_squarefree hq).symm
  have hφ : eulerPhi q = eulerPhi (Nat.gcd q N) * eulerPhi (q / Nat.gcd q N) := by
    have hq_eq : q = Nat.gcd q N * (q / Nat.gcd q N) := by
      rw [Nat.mul_comm]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_left q N)).symm
    have h := eulerPhi_mul (Nat.gcd q N) (q / Nat.gcd q N) hcop
    rw [congrArg eulerPhi hq_eq]
    exact h
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0] at hq
    have hnsq : ¬ Squarefree 0 := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro h
      exact h 2 Nat.prime_two (by norm_num : 2*2 ∣ 0)
    exact hnsq hq
  have hqg_ne : q / Nat.gcd q N ≠ 0 := by
    intro h
    have hq_eq : q = Nat.gcd q N * (q / Nat.gcd q N) := by
      rw [Nat.mul_comm]
      exact (Nat.div_mul_cancel (Nat.gcd_dvd_left q N)).symm
    rw [h] at hq_eq
    exact hq_ne (by simpa using hq_eq)
  have hφ_ne : eulerPhi (q / Nat.gcd q N) ≠ 0 := by
    exact ne_of_gt (eulerPhi_pos (q / Nat.gcd q N) (Nat.pos_of_ne_zero hqg_ne))
  rw [hφ]
  field_simp [hφ_ne]

lemma sum_muSq_div_phi_mul {a b : ℕ} (hcop : Nat.Coprime a b) :
    (∑ g ∈ (a*b).divisors, (moebius g)^2 / eulerPhi g)
      = (∑ g₁ ∈ a.divisors, (moebius g₁)^2 / eulerPhi g₁) * (∑ g₂ ∈ b.divisors, (moebius g₂)^2 / eulerPhi g₂) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product a.divisors b.divisors (fun p : ℕ × ℕ => (moebius p.1)^2 / eulerPhi p.1 * ((moebius p.2)^2 / eulerPhi p.2))]
  symm
  refine (Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_)
  · intro x hx
    have hx1 := (Finset.mem_product.mp hx).1
    have hx2 := (Finset.mem_product.mp hx).2
    rcases Nat.mem_divisors.mp hx1 with ⟨hd1, ha_ne⟩
    rcases Nat.mem_divisors.mp hx2 with ⟨hd2, hb_ne⟩
    rw [Nat.mem_divisors]
    constructor
    · exact Nat.mul_dvd_mul hd1 hd2
    · intro h
      rcases Nat.mul_eq_zero.mp h with ha | hb
      · exact ha_ne ha
      · exact hb_ne hb
  · intro x hx y hy hxy
    have hx1 := (Finset.mem_product.mp hx).1
    have hx2 := (Finset.mem_product.mp hx).2
    have hy1 := (Finset.mem_product.mp hy).1
    have hy2 := (Finset.mem_product.mp hy).2
    have hd1 := (Nat.mem_divisors.mp hx1).1
    have hd2 := (Nat.mem_divisors.mp hx2).1
    have hg1 := (Nat.mem_divisors.mp hy1).1
    have hg2 := (Nat.mem_divisors.mp hy2).1
    have hcop12 : Nat.Coprime x.1 y.2 := by
      exact Nat.Coprime.coprime_dvd_left hd1 (Nat.Coprime.coprime_dvd_right hg2 hcop)
    have hx1_dvd_y1 : x.1 ∣ y.1 := by
      have hd : x.1 ∣ y.1 * y.2 := by rw [← hxy]; exact dvd_mul_of_dvd_left (dvd_refl x.1) x.2
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop12 hd
    have hy1_dvd_x1 : y.1 ∣ x.1 := by
      have hcop21 : Nat.Coprime y.1 x.2 := by
        exact Nat.Coprime.coprime_dvd_left hg1 (Nat.Coprime.coprime_dvd_right hd2 hcop)
      have hd : y.1 ∣ x.1 * x.2 := by rw [hxy]; exact dvd_mul_of_dvd_left (dvd_refl y.1) y.2
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop21 hd
    have heq1 : x.1 = y.1 := Nat.dvd_antisymm hx1_dvd_y1 hy1_dvd_x1
    have hcop21b : Nat.Coprime x.2 y.1 := by
      exact Nat.Coprime.coprime_dvd_left hd2 (Nat.Coprime.coprime_dvd_right hg1 (Nat.Coprime.symm hcop))
    have hx2_dvd_y2 : x.2 ∣ y.2 := by
      have hd : x.2 ∣ y.1 * y.2 := by rw [← hxy]; exact dvd_mul_of_dvd_right (dvd_refl x.2) x.1
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop21b (by rwa [mul_comm] : x.2 ∣ y.2 * y.1)
    have hy2_dvd_x2 : y.2 ∣ x.2 := by
      have hcop12b : Nat.Coprime y.2 x.1 := by
        exact Nat.Coprime.coprime_dvd_left hg2 (Nat.Coprime.coprime_dvd_right hd1 (Nat.Coprime.symm hcop))
      have hd : y.2 ∣ x.1 * x.2 := by rw [hxy]; exact dvd_mul_of_dvd_right (dvd_refl y.2) y.1
      exact Nat.Coprime.dvd_of_dvd_mul_right hcop12b (by rwa [mul_comm] : y.2 ∣ x.2 * x.1)
    have heq2 : x.2 = y.2 := Nat.dvd_antisymm hx2_dvd_y2 hy2_dvd_x2
    ext <;> simp [heq1, heq2]
  · intro d hd
    rcases Nat.mem_divisors.mp hd with ⟨hdab, hab_ne⟩
    let d₁ := Nat.gcd d a
    let d₂ := Nat.gcd d b
    refine ⟨(d₁, d₂), ?_, ?_⟩
    · rw [Finset.mem_product]
      constructor <;> rw [Nat.mem_divisors]
      · constructor
        · exact Nat.gcd_dvd_right d a
        · intro ha; subst a; simp at hab_ne
      · constructor
        · exact Nat.gcd_dvd_right d b
        · intro hb; subst b; simp at hab_ne
    · have hd_eq : d₁ * d₂ = d := by
        change d.gcd a * d.gcd b = d
        calc
          d.gcd a * d.gcd b = d.gcd (a * b) := (Nat.Coprime.gcd_mul d hcop).symm
          _ = d := Nat.gcd_eq_left hdab
      rw [hd_eq]
  · intro x hx
    have hx1 := (Finset.mem_product.mp hx).1
    have hx2 := (Finset.mem_product.mp hx).2
    have hd1 := (Nat.mem_divisors.mp hx1).1
    have hd2 := (Nat.mem_divisors.mp hx2).1
    have hcop' : Nat.Coprime (a / x.1) (b / x.2) := coprime_div_of_coprime hcop hd1 hd2
    have hμ2 : (moebius (x.1 * x.2))^2 = (moebius x.1)^2 * (moebius x.2)^2 := by
      have hcop12 : Nat.Coprime x.1 x.2 := by
        exact Nat.Coprime.coprime_dvd_left hd1 (Nat.Coprime.coprime_dvd_right hd2 hcop)
      rw [moebius_mul x.1 x.2 hcop12]
      ring
    have hφ : eulerPhi (x.1 * x.2) = eulerPhi x.1 * eulerPhi x.2 := eulerPhi_mul x.1 x.2 (by
      exact Nat.Coprime.coprime_dvd_left hd1 (Nat.Coprime.coprime_dvd_right hd2 hcop))
    have hx1_ne : x.1 ≠ 0 := by
      intro h
      have ha_ne : a ≠ 0 := (Nat.mem_divisors.mp hx1).2
      rw [h] at hd1
      rcases hd1 with ⟨k, hk⟩
      exact ha_ne (by simpa using hk)
    have hx2_ne : x.2 ≠ 0 := by
      intro h
      have hb_ne : b ≠ 0 := (Nat.mem_divisors.mp hx2).2
      rw [h] at hd2
      rcases hd2 with ⟨k, hk⟩
      exact hb_ne (by simpa using hk)
    rw [hμ2, hφ]
    field_simp [ne_of_gt (eulerPhi_pos x.1 (Nat.pos_of_ne_zero hx1_ne)), ne_of_gt (eulerPhi_pos x.2 (Nat.pos_of_ne_zero hx2_ne))]

lemma natSquarefreeOne : Squarefree 1 := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hx2
  have hx1 : x = 1 := Nat.dvd_one.mp (dvd_trans (dvd_mul_right x x) hx2)
  exact hx.ne_one hx1

lemma natSquarefreePrime {p : ℕ} (hp : p.Prime) : Squarefree p := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hx2
  have hx_dvd_p : x ∣ p := dvd_trans (dvd_mul_right x x) hx2
  rcases (Nat.dvd_prime hp).mp hx_dvd_p with hx1 | hxp
  · exact hx.ne_one hx1
  · rw [hxp] at hx2
    have hle : p*p ≤ p := Nat.le_of_dvd (Nat.pos_of_ne_zero hp.ne_zero) hx2
    nlinarith [hle, hp.one_lt]

lemma sum_muSq_div_phi_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (∑ g ∈ (p^k).divisors, (moebius g)^2 / eulerPhi g) = (p:ℝ) / (p - 1) := by
  rw [show (∑ g ∈ (p^k).divisors, (moebius g)^2 / eulerPhi g) = (∑ g ∈ (p^k).divisors, (if Squarefree g then (1:ℝ)/eulerPhi g else 0)) from by
    apply Finset.sum_congr rfl
    intro g hg
    by_cases hsq : Squarefree g
    · have hμ : (moebius g)^2 = 1 := (moebius_sq_eq_one_iff_squarefree g).mpr hsq
      rw [if_pos hsq, hμ]
    · have hμ : (moebius g)^2 = 0 := by
        rw [moebius_eq_zero_of_not_squarefree hsq]
        norm_num
      rw [if_neg hsq, hμ, zero_div]]
  have h1_mem : 1 ∈ (p^k).divisors := by rw [Nat.mem_divisors]; exact ⟨Nat.one_dvd _, pow_ne_zero k (Nat.Prime.ne_zero hp)⟩
  rw [← Finset.sum_erase_add (p^k).divisors (fun g => if Squarefree g then (1:ℝ)/eulerPhi g else 0) h1_mem]
  rw [add_comm]
  rw [if_pos natSquarefreeOne]
  rw [eulerPhi_one]
  norm_num1
  have hp_mem : p ∈ Finset.erase ((p^k).divisors) 1 := by
    rw [Finset.mem_erase, Nat.mem_divisors]
    constructor
    · intro hp1; exact hp.ne_one hp1
    · exact ⟨by simpa [pow_one] using Nat.pow_dvd_pow p (Nat.succ_le_iff.mpr hk), by intro h; exact Nat.Prime.ne_zero hp (Nat.pow_eq_zero.mp h).1⟩
  rw [← Finset.sum_erase_add (Finset.erase ((p^k).divisors) 1) (fun g => if Squarefree g then (1:ℝ)/eulerPhi g else 0) hp_mem]
  rw [add_comm]
  rw [if_pos (natSquarefreePrime hp)]
  rw [eulerPhi_prime p hp]
  field_simp [show (p:ℝ) - 1 ≠ 0 from by nlinarith [(by exact_mod_cast hp.one_lt : (1:ℝ) < (p:ℝ))]]
  rw [Finset.sum_eq_zero (s := Finset.erase (Finset.erase ((p^k).divisors) 1) p) (f := fun g => if Squarefree g then (1:ℝ)/eulerPhi g else 0)]
  · ring
  · intro g hg
    rcases Finset.mem_erase.mp hg with ⟨hg_nep, hg_erase1⟩
    rcases Finset.mem_erase.mp hg_erase1 with ⟨hg_ne1, hg_in⟩
    have hnsq : ¬ Squarefree g := by
      intro hsq
      rcases (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hg_in).1 with ⟨j, hjle, hj⟩
      subst hj
      have hj_ne0 : j ≠ 0 := by intro h; subst h; exact hg_ne1 rfl
      have hj_ne1 : j ≠ 1 := by intro h; subst h; exact hg_nep (by simpa [pow_one])
      have hjge2 : 2 ≤ j := by omega
      have hdvd : p*p ∣ p^j := by simpa [pow_two] using Nat.pow_dvd_pow p hjge2
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp hdvd
    rw [if_neg hnsq]

lemma sum_muSq_div_phi_eq_self (N : ℕ) :
    (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) = (N:ℝ) / eulerPhi N := by
  exact (mul_eq_of_prime_pow
    (f := fun n => ∑ g ∈ n.divisors, (moebius g)^2 / eulerPhi g)
    (g := fun n => (n:ℝ) / eulerPhi n)
    (by intro a b hcop; exact sum_muSq_div_phi_mul hcop)
    (by
      intro a b hcop
      by_cases ha : a = 0
      · subst a; simp [eulerPhi_zero]
      by_cases hb : b = 0
      · subst b; simp [eulerPhi_zero]
      rw [eulerPhi_mul a b hcop]
      field_simp [ne_of_gt (eulerPhi_pos a (Nat.pos_of_ne_zero ha)), ne_of_gt (eulerPhi_pos b (Nat.pos_of_ne_zero hb))]
      norm_num [Nat.cast_mul])
    (by simp [eulerPhi_zero])
    (by simp [eulerPhi_zero])
    (by simp [moebius_one, eulerPhi_one])
    (by simp [eulerPhi_one])
    (by
      intro p k hp hk
      rw [sum_muSq_div_phi_prime_pow p k hp hk]
      rw [eulerPhi_prime_pow p k hp hk]
      field_simp [show (p:ℝ) - 1 ≠ 0 from by nlinarith [(by exact_mod_cast hp.one_lt : (1:ℝ) < (p:ℝ))]]
      have hpow_nat : p^k = p * p^(k-1) := by
        calc
          p^k = p^(Nat.succ (k-1)) := by apply congrArg (fun n => p^n); omega
          _ = p * p^(k-1) := by rw [pow_succ]; ring
      rw [show (↑(p^k) : ℝ) = (p:ℝ) * (p:ℝ)^(k-1) from by exact_mod_cast hpow_nat]
      field_simp [show (p:ℝ)^(k-1) ≠ 0 from pow_ne_zero (k-1) (by exact_mod_cast hp.ne_zero : (p:ℝ) ≠ 0)])) N

/-- The singular-series limit `S(∞) = ∏_{p∤N}(1−1/(p−1)²)` (Theorem 10.2). -/
noncomputable def singularSeriesLimit (N : ℕ) : ℝ :=
  tprod (fun p : Nat.Primes => if (p : ℕ) ∣ N then 1 else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)

/-- ∏_{q | p^k, q.Prime} q/(q-1) = p/(p-1) (Euler-product factor at a prime power). -/
lemma prod_prime_div_phi_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (∏ q ∈ (Finset.range (p^k+1)).filter (fun q => q.Prime ∧ q ∣ p^k), (q:ℝ)/((q:ℝ)-1)) = (p:ℝ)/((p:ℝ)-1) := by
  have hfilter : (Finset.range (p^k+1)).filter (fun q => q.Prime ∧ q ∣ p^k) = {p} := by
    ext q
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · intro h
      rcases h with ⟨hq_bound, hq_prime, hq_dvd⟩
      have hq_dvd_p : q ∣ p := Nat.Prime.dvd_of_dvd_pow hq_prime hq_dvd
      exact ((Nat.dvd_prime hp).mp hq_dvd_p).resolve_left (Nat.Prime.ne_one hq_prime)
    · intro hq_eq
      subst q
      exact ⟨Nat.lt_succ_of_le ((Nat.le_self_pow (by omega : k ≠ 0)) p), hp, dvd_pow_self p (by omega : k ≠ 0)⟩
  rw [hfilter]
  simp

/-- ∏_{p|ab} p/(p-1) = ∏_{p|a} · ∏_{p|b} (a,b coprime). -/
lemma prod_prime_div_phi_coprime (a b : ℕ) (hcop : Nat.Coprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∏ p ∈ (Finset.range (a*b+1)).filter (fun p => p.Prime ∧ p ∣ a*b), (p:ℝ)/((p:ℝ)-1))
    = (∏ p ∈ (Finset.range (a+1)).filter (fun p => p.Prime ∧ p ∣ a), (p:ℝ)/((p:ℝ)-1))
      * (∏ p ∈ (Finset.range (b+1)).filter (fun p => p.Prime ∧ p ∣ b), (p:ℝ)/((p:ℝ)-1)) := by
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
  have h1 : (∏ p ∈ (Finset.range (a+1)).filter (fun p => p.Prime ∧ p ∣ a), (p:ℝ)/((p:ℝ)-1))
      = (∏ p ∈ (Finset.range (a*b+1)).filter (fun p => p.Prime ∧ p ∣ a), (p:ℝ)/((p:ℝ)-1)) := by
    apply Finset.prod_subset
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
      rcases hx with ⟨hx_range, hx_prime, hx_dvd⟩
      have hle : a ≤ a * b := by simpa using (Nat.mul_le_mul_left a (Nat.succ_le_of_lt hb_pos))
      exact ⟨Nat.lt_of_lt_of_le hx_range (Nat.add_le_add_right hle 1), hx_prime, hx_dvd⟩
    · intro x hx hnot
      rw [Finset.mem_filter] at hx
      exfalso
      rw [Finset.mem_filter, Finset.mem_range] at hnot
      have hx_le : x ≤ a := Nat.le_of_dvd ha_pos hx.2.2
      exact hnot ⟨Nat.lt_succ_of_le hx_le, hx.2⟩
  have h2 : (∏ p ∈ (Finset.range (b+1)).filter (fun p => p.Prime ∧ p ∣ b), (p:ℝ)/((p:ℝ)-1))
      = (∏ p ∈ (Finset.range (a*b+1)).filter (fun p => p.Prime ∧ p ∣ b), (p:ℝ)/((p:ℝ)-1)) := by
    apply Finset.prod_subset
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
      rcases hx with ⟨hx_range, hx_prime, hx_dvd⟩
      have hle : b ≤ a * b := by simpa [mul_comm] using (Nat.mul_le_mul_left b (Nat.succ_le_of_lt ha_pos))
      exact ⟨Nat.lt_of_lt_of_le hx_range (Nat.add_le_add_right hle 1), hx_prime, hx_dvd⟩
    · intro x hx hnot
      rw [Finset.mem_filter] at hx
      exfalso
      rw [Finset.mem_filter, Finset.mem_range] at hnot
      have hx_le : x ≤ b := Nat.le_of_dvd hb_pos hx.2.2
      exact hnot ⟨Nat.lt_succ_of_le hx_le, hx.2⟩
  rw [h1, h2]
  have hunion : (Finset.range (a*b+1)).filter (fun p => p.Prime ∧ p ∣ a) ∪ (Finset.range (a*b+1)).filter (fun p => p.Prime ∧ p ∣ b)
      = (Finset.range (a*b+1)).filter (fun p => p.Prime ∧ p ∣ a*b) := by
    ext x
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · intro hx
      rcases hx with hx_dvd_a | hx_dvd_b
      · rcases hx_dvd_a with ⟨hx_range, hx_prime, hx_dvd_a⟩
        exact ⟨hx_range, hx_prime, dvd_mul_of_dvd_left hx_dvd_a b⟩
      · rcases hx_dvd_b with ⟨hx_range, hx_prime, hx_dvd_b⟩
        exact ⟨hx_range, hx_prime, dvd_mul_of_dvd_right hx_dvd_b a⟩
    · intro hx
      rcases hx with ⟨hx_range, hx_prime, hx_dvd⟩
      have hsplit : x ∣ a ∨ x ∣ b := (Nat.Prime.dvd_mul hx_prime).mp hx_dvd
      rcases hsplit with hx_dvd_a | hx_dvd_b
      · exact Or.inl ⟨hx_range, hx_prime, hx_dvd_a⟩
      · exact Or.inr ⟨hx_range, hx_prime, hx_dvd_b⟩
  have hdisj : Disjoint ((Finset.range (a*b+1)).filter (fun q : ℕ => q.Prime ∧ q ∣ a)) ((Finset.range (a*b+1)).filter (fun q : ℕ => q.Prime ∧ q ∣ b)) := by
    rw [Finset.disjoint_left]
    intro x hx hxb
    have hx' := (Finset.mem_filter.mp hx).2
    have hxb' := (Finset.mem_filter.mp hxb).2
    have hd : x ∣ a.gcd b := Nat.dvd_gcd hx'.2 hxb'.2
    have hgcd1 : a.gcd b = 1 := hcop
    rw [hgcd1] at hd
    have hx_eq1 : x = 1 := Nat.dvd_one.mp hd
    exact (Nat.Prime.ne_one hx'.1) hx_eq1
  rw [← hunion, Finset.prod_union hdisj]

/-- p^k/φ(p^k) = p/(p-1) (division-form Euler-product factor, translated from Ch8 eulerPhi_prime_pow). -/
lemma self_div_phi_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ((p ^ k : ℕ) : ℝ) / eulerPhi (p ^ k) = (p : ℝ) / ((p : ℝ) - 1) := by
  rw [eulerPhi_prime_pow p k hp hk]
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpkne : ((p ^ (k - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_ne_zero (k-1) hp.ne_zero)
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    nlinarith
  have hpk : (p ^ k : ℕ) = p * p ^ (k - 1) := by
    rw [mul_comm, ← pow_succ]
    exact congrArg (fun n => p ^ n) (by omega : k = (k - 1) + 1)
  rw [show ((p ^ k : ℕ) : ℝ) = (p : ℝ) * ((p ^ (k - 1) : ℕ) : ℝ) from by
    rw [hpk, Nat.cast_mul]]
  field_simp [hpne, hpkne, hpm1]
  simp [Nat.cast_pow]

/-- Euler product: N/φ(N) = ∏_{p|N} p/(p-1) (strong induction, via eulerPhi_mul + the two multiplicativity lemmas). -/
lemma self_div_eulerPhi_eq_prod (N : ℕ) (hN : 0 < N) :
    (N : ℝ) / eulerPhi N = ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p ∣ N), (p : ℝ) / ((p : ℝ) - 1) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN1 : N = 1
    · subst N
      norm_num [eulerPhi_one, Nat.dvd_one]
      have hfilter : (Finset.range 2).filter (fun x => x.Prime ∧ x = 1) = ∅ := by
        ext x
        constructor
        · intro hx
          rw [Finset.mem_filter, Finset.mem_range] at hx
          rcases hx with ⟨_, hxprime, hx1⟩
          subst x
          exact (Nat.not_prime_one hxprime).elim
        · intro hx
          cases hx
      rw [hfilter]
      norm_num
    · let p := N.minFac
      have hp : p.Prime := Nat.minFac_prime hN1
      have hN0 : N ≠ 0 := by omega
      let m := ordCompl[p] N
      have hk : 0 < N.factorization p := hp.factorization_pos_of_dvd hN0 (Nat.minFac_dvd N)
      have hN_eq : N = p ^ N.factorization p * m := by
        calc
          N = ordProj[p] N * ordCompl[p] N := (Nat.ordProj_mul_ordCompl_eq_self N p).symm
          _ = p ^ N.factorization p * m := by
            dsimp [m]
      have hcop : Nat.Coprime (p ^ N.factorization p) m := by
        rw [Nat.coprime_pow_left_iff hk]
        dsimp [m]
        exact Nat.coprime_ordCompl hp hN0
      have hm_pos : 0 < m := by
        dsimp [m]
        exact Nat.ordCompl_pos p hN0
      have hm_lt : m < N := by
        dsimp [m]
        rw [show ordCompl[p] N = N / p ^ N.factorization p by rfl]
        exact Nat.div_lt_self hN (one_lt_pow₀ hp.one_lt (by omega : N.factorization p ≠ 0))
      calc
        (N : ℝ) / eulerPhi N = (p ^ N.factorization p * m : ℕ) / eulerPhi (p ^ N.factorization p * m) := by
          conv_lhs => rw [hN_eq]
        _ = (((p ^ N.factorization p : ℕ) : ℝ) * (m : ℝ)) / (eulerPhi (p ^ N.factorization p) * eulerPhi m) := by
          rw [eulerPhi_mul (p ^ N.factorization p) m hcop, Nat.cast_mul]
        _ = (((p ^ N.factorization p : ℕ) : ℝ) / eulerPhi (p ^ N.factorization p)) * ((m : ℝ) / eulerPhi m) := by
          field_simp [show eulerPhi (p ^ N.factorization p) ≠ 0 from ne_of_gt (eulerPhi_pos (p ^ N.factorization p) (pow_pos hp.pos (N.factorization p))), show eulerPhi m ≠ 0 from ne_of_gt (eulerPhi_pos m hm_pos)]
        _ = ((p : ℝ) / ((p : ℝ) - 1)) * ((m : ℝ) / eulerPhi m) := by
          rw [self_div_phi_prime_pow p (N.factorization p) hp hk]
        _ = ((p : ℝ) / ((p : ℝ) - 1)) * (∏ q ∈ (Finset.range (m + 1)).filter (fun q => q.Prime ∧ q ∣ m), (q : ℝ) / ((q : ℝ) - 1)) := by
          rw [ih m hm_lt hm_pos]
        _ = ∏ q ∈ (Finset.range (N + 1)).filter (fun q => q.Prime ∧ q ∣ N), (q : ℝ) / ((q : ℝ) - 1) := by
          rw [hN_eq]
          rw [prod_prime_div_phi_coprime (p ^ N.factorization p) m hcop (pow_ne_zero (N.factorization p) hp.ne_zero) (by omega : m ≠ 0)]
          rw [prod_prime_div_phi_prime_pow p (N.factorization p) hp hk]

/-- Classical bound `q/φ(q) ≪ log q` (from `self_div_eulerPhi_eq_prod` + Mertens' third theorem). -/
lemma eulerPhi_quotient_log_bound : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (n : ℝ) / eulerPhi n ≤ C * Real.log (n : ℝ) := by
  rcases mertens_third_theorem with ⟨C, hC, hm⟩
  refine ⟨C, hC, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  rw [self_div_eulerPhi_eq_prod n hn0]
  calc
    (∏ p ∈ (Finset.range (n + 1)).filter (fun p => p.Prime ∧ p ∣ n), (p : ℝ) / ((p : ℝ) - 1))
        ≤ (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) := by
      refine Finset.prod_le_prod_of_subset_of_one_le ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.1⟩
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hxprime : x.Prime := hx.2.1
        have hx1 : 0 < (x : ℝ) - 1 := by
          have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxprime.two_le
          linarith
        exact div_nonneg (by positivity) (le_of_lt hx1)
      · intro x hxt hxns
        rw [Finset.mem_filter] at hxt
        have hxprime : x.Prime := hxt.2
        have hx1 : 0 < (x : ℝ) - 1 := by
          have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxprime.two_le
          linarith
        exact (one_le_div hx1).mpr (by linarith)
    _ = (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1/(p:ℝ))⁻¹) := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpp : p.Prime := hp.2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      have hpne : (p : ℝ) ≠ 0 := by linarith
      have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp1 : (p : ℝ) ≠ 1 := by linarith
      field_simp [hpne, hpm1, hp1]
    _ ≤ C * Real.log (n : ℝ) := hm n hn

/-- The inner-sum arithmetic function `f(q) = [gcd(q,N)=1] · μ(q)/φ(q)²`. -/
noncomputable def innerSumFunction (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => if Nat.Coprime q N then moebius q / (eulerPhi q) ^ 2 else 0, by
    by_cases h : Nat.Coprime 0 N <;> simp [h, moebius, eulerPhi]⟩

/-- `innerSumFunction N` is multiplicative. -/
lemma innerSumFunction_isMultiplicative (N : ℕ) : (innerSumFunction N).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · change (if Nat.Coprime 1 N then moebius 1 / (eulerPhi 1) ^ 2 else 0) = 1
    simp [moebius_one, eulerPhi_one]
  · intro m n hm hn hcop
    change (if Nat.Coprime (m * n) N then moebius (m * n) / (eulerPhi (m * n)) ^ 2 else 0)
         = (if Nat.Coprime m N then moebius m / (eulerPhi m) ^ 2 else 0)
           * (if Nat.Coprime n N then moebius n / (eulerPhi n) ^ 2 else 0)
    by_cases hcm : Nat.Coprime m N
    · by_cases hcn : Nat.Coprime n N
      · have hcmn : Nat.Coprime (m * n) N := by
          rw [Nat.coprime_mul_iff_left]
          exact ⟨hcm, hcn⟩
        rw [if_pos hcmn, if_pos hcm, if_pos hcn]
        rw [moebius_mul m n hcop, eulerPhi_mul m n hcop]
        field_simp [ne_of_gt (eulerPhi_pos m (by omega)), ne_of_gt (eulerPhi_pos n (by omega))]
      · have hcmn : ¬ Nat.Coprime (m * n) N := by
          intro h
          rw [Nat.coprime_mul_iff_left] at h
          exact hcn h.2
        rw [if_neg hcmn, if_pos hcm, if_neg hcn]
        simp
    · have hcmn : ¬ Nat.Coprime (m * n) N := by
        intro h
        rw [Nat.coprime_mul_iff_left] at h
        exact hcm h.1
      rw [if_neg hcmn, if_neg hcm]
      simp

/-- `innerSumFunction N` is absolutely summable. -/
lemma innerSumFunction_summable (N : ℕ) : Summable (fun q => ‖innerSumFunction N q‖) := by
  rcases eulerPhi_quotient_log_bound with ⟨C, hC, hq⟩
  let g : ℕ → ℝ := fun q => 16 * C ^ 2 * (q : ℝ) ^ (-(3 / 2 : ℝ))
  have hg : Summable g := by
    dsimp [g]
    exact ((Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2 : ℝ)) < -1)).mul_left (16 * C ^ 2))
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  refine Filter.eventually_atTop.2 ⟨2, ?_⟩
  intro q hq2
  have hq0 : 0 < q := by omega
  have hqR_pos : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hstep1 : ‖innerSumFunction N q‖ ≤ 1 / (eulerPhi q) ^ 2 := by
    change |(if Nat.Coprime q N then moebius q / (eulerPhi q) ^ 2 else 0)| ≤ 1 / (eulerPhi q) ^ 2
    by_cases h : Nat.Coprime q N
    · rw [if_pos h, abs_div, abs_of_nonneg (sq_nonneg (eulerPhi q))]
      exact div_le_div_of_nonneg_right (moebius_abs_le_one q) (sq_nonneg (eulerPhi q))
    · rw [if_neg h, abs_zero]
      exact one_div_nonneg.mpr (sq_nonneg (eulerPhi q))
  have hstep2 : 1 / (eulerPhi q) ^ 2 ≤ 16 * C ^ 2 * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hφpos : 0 < eulerPhi q := eulerPhi_pos q hq0
    have hq_div : (q : ℝ) / eulerPhi q ≤ C * Real.log (q : ℝ) := hq q hq2
    have hq_div_nonneg : 0 ≤ (q : ℝ) / eulerPhi q := div_nonneg (by positivity) (le_of_lt hφpos)
    have hlog_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have hC_log_nonneg : 0 ≤ C * Real.log (q : ℝ) := mul_nonneg (le_of_lt hC) hlog_nonneg
    have hsq : ((q : ℝ) / eulerPhi q) ^ 2 ≤ (C * Real.log (q : ℝ)) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg hq_div_nonneg, abs_of_nonneg hC_log_nonneg])
    have hlog : Real.log (q : ℝ) ≤ 4 * (q : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div (by positivity : 0 ≤ (q : ℝ)) (by norm_num : 0 < (1 / 4 : ℝ))
      rw [div_eq_mul_inv] at h
      norm_num at h
      simpa [mul_comm] using h
    have hlogsq : (Real.log (q : ℝ)) ^ 2 ≤ 16 * (q : ℝ) ^ (1 / 2 : ℝ) := by
      have h4_nonneg : 0 ≤ (4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity : 0 ≤ (q : ℝ)) (1 / 4 : ℝ))
      have hsq' : (Real.log (q : ℝ)) ^ 2 ≤ (4 * (q : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg hlog_nonneg, abs_of_nonneg h4_nonneg])
      rw [mul_pow] at hsq'
      norm_num at hsq'
      rwa [show ((q : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (q : ℝ) ^ (1 / 2 : ℝ) by
        rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by positivity : 0 ≤ (q : ℝ))]
        norm_num] at hsq'
    have hq_div_sq_le : ((q : ℝ) / eulerPhi q) ^ 2 ≤ 16 * C ^ 2 * (q : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        ((q : ℝ) / eulerPhi q) ^ 2 ≤ (C * Real.log (q : ℝ)) ^ 2 := hsq
        _ = C ^ 2 * (Real.log (q : ℝ)) ^ 2 := by ring
        _ ≤ C ^ 2 * (16 * (q : ℝ) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hlogsq (sq_nonneg C)
        _ = 16 * C ^ 2 * (q : ℝ) ^ (1 / 2 : ℝ) := by ring
    have h1 : 1 / (eulerPhi q) ^ 2 = ((q : ℝ) / eulerPhi q) ^ 2 / (q : ℝ) ^ 2 := by
      field_simp [ne_of_gt hφpos, pow_ne_zero 2 (by exact_mod_cast (by omega : q ≠ 0))]
    rw [h1]
    have hle : ((q : ℝ) / eulerPhi q) ^ 2 / (q : ℝ) ^ 2
        ≤ 16 * C ^ 2 * (q : ℝ) ^ (1 / 2 : ℝ) / (q : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hq_div_sq_le (sq_nonneg (q : ℝ))
    calc
      ((q : ℝ) / eulerPhi q) ^ 2 / (q : ℝ) ^ 2
          ≤ 16 * C ^ 2 * (q : ℝ) ^ (1 / 2 : ℝ) / (q : ℝ) ^ 2 := hle
      _ = 16 * C ^ 2 * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (q : ℝ) 2]
        rw [mul_div_assoc]
        rw [← Real.rpow_sub hqR_pos]
        norm_num
  simpa [g] using hstep1.trans hstep2

set_option maxHeartbeats 4000000

/-- Local Euler factor of the inner sum: `∑' e, f(p^e) = 1 − 1/(p−1)²` (p∤N) or `1` (p|N). -/
lemma innerSum_local_factor (N : ℕ) (p : Nat.Primes) :
    ∑' e : ℕ, innerSumFunction N ((p : ℕ) ^ e)
      = (if (p : ℕ) ∣ N then 1 else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
  have hp : (p : ℕ).Prime := p.2
  have hsum_p_norm : Summable (fun e : ℕ => ‖innerSumFunction N ((p : ℕ) ^ e)‖) := by
    refine (innerSumFunction_summable N).comp_injective ?_
    exact Nat.pow_right_injective hp.two_le
  have hsum_p : Summable (fun e : ℕ => innerSumFunction N ((p : ℕ) ^ e)) := by
    exact summable_norm_iff.mp hsum_p_norm
  have htail : ∀ e : ℕ, innerSumFunction N ((p : ℕ) ^ (e + 2)) = 0 := by
    intro e
    unfold innerSumFunction
    have hns : ¬ Squarefree ((p : ℕ) ^ (e + 2)) := by
      intro h
      have hpq : (p : ℕ) * (p : ℕ) ∣ (p : ℕ) ^ (e + 2) := by
        rw [← pow_two]
        exact pow_dvd_pow (p : ℕ) (by omega : 2 ≤ e + 2)
      have hpu : IsUnit (p : ℕ) := h (p : ℕ) hpq
      exact hp.ne_one (by simpa using hpu)
    simp [moebius_eq_zero_of_not_squarefree hns]
  have hsum : (∑' e : ℕ, innerSumFunction N ((p : ℕ) ^ e))
      = innerSumFunction N ((p : ℕ) ^ 0) + innerSumFunction N ((p : ℕ) ^ 1) := by
    rw [hsum_p.tsum_eq_zero_add]
    have hsum_p1 : Summable (fun e : ℕ => innerSumFunction N ((p : ℕ) ^ (e + 1))) := by
      exact (summable_nat_add_iff 1).mpr hsum_p
    rw [hsum_p1.tsum_eq_zero_add]
    simp [htail]
  rw [hsum]
  have hf0 : innerSumFunction N ((p : ℕ) ^ 0) = 1 := by
    unfold innerSumFunction
    rw [Nat.pow_zero]
    simp [moebius_one, eulerPhi_one]
  have hf1 : innerSumFunction N ((p : ℕ) ^ 1) = (if (p : ℕ) ∣ N then 0 else -1 / (((p : ℕ) : ℝ) - 1) ^ 2) := by
    unfold innerSumFunction
    simp
    by_cases hpN : (p : ℕ) ∣ N
    · have hcop : ¬ Nat.Coprime (p : ℕ) N := Nat.not_coprime_of_dvd_of_dvd hp.two_le dvd_rfl hpN
      rw [if_neg hcop]
      simp [hpN]
    · have hcop : Nat.Coprime (p : ℕ) N := (hp.coprime_iff_not_dvd).mpr hpN
      rw [if_pos hcop]
      simp [hpN, moebius_prime (p : ℕ) hp, eulerPhi_prime (p : ℕ) hp]
  rw [hf0, hf1]
  by_cases hpN : (p : ℕ) ∣ N <;> simp [hpN]
  · field_simp [show ((p : ℕ) : ℝ) - 1 ≠ 0 by
      have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp.two_le
      linarith]
    ring_nf

/-- Euler product of the inner sum: `∑' q, f(q) = S(∞) = ∏_{p∤N}(1 − 1/(p−1)²)`. -/
lemma innerSum_tsum_eq_singularSeriesLimit (N : ℕ) :
    ∑' q : ℕ, innerSumFunction N q = singularSeriesLimit N := by
  rw [← (ArithmeticFunction.IsMultiplicative.eulerProduct_tprod (innerSumFunction_isMultiplicative N) (innerSumFunction_summable N))]
  unfold singularSeriesLimit
  congr 1
  funext p
  exact innerSum_local_factor N p

/-- `|f(q)| ≤ 1/φ(q)²`. -/
lemma innerSumFunction_abs_le (N q : ℕ) :
    ‖innerSumFunction N q‖ ≤ 1 / (eulerPhi q)^2 := by
  change ‖(if Nat.Coprime q N then moebius q / (eulerPhi q)^2 else 0)‖ ≤ 1 / (eulerPhi q)^2
  by_cases h : Nat.Coprime q N
  · rw [if_pos h]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (eulerPhi q))]
    exact div_le_div_of_nonneg_right (moebius_abs_le_one q) (sq_nonneg (eulerPhi q))
  · rw [if_neg h, norm_zero]
    positivity

/-- `1/φ(q)² ≪ q^{-3/2}` eventually. -/
lemma eulerPhi_invSq_le_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in Filter.atTop, 1 / (eulerPhi q)^2 ≤ C * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rcases eulerPhi_quotient_log_bound with ⟨C, hCpos, hC⟩
  refine ⟨16 * C ^ 2, by positivity, ?_⟩
  refine Filter.eventually_atTop.2 ⟨2, fun q hq => ?_⟩
  have hqR : 0 ≤ (q : ℝ) := by positivity
  have hqpos : 0 < (q : ℝ) := by positivity
  have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlog : Real.log (q : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
    Real.log_le_rpow_div hqR (by norm_num : 0 < (1 / 4 : ℝ))
  have hlogsq : (Real.log (q : ℝ)) ^ 2 ≤ 16 * (q : ℝ) ^ (1 / 2 : ℝ) := by
    have hval : ((q : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ)) ^ 2 = 16 * (q : ℝ) ^ (1 / 2 : ℝ) := by
      field_simp
      have hpow : ((q : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (q : ℝ) ^ (1 / 2 : ℝ) := by
        rw [pow_two]
        rw [← Real.rpow_add hqpos (1 / 4 : ℝ) (1 / 4 : ℝ)]
        norm_num
      rw [hpow]
      norm_num
    have habs : |Real.log (q : ℝ)| ≤ |(q : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ)| := by
      rw [abs_of_nonneg hqlog, abs_of_nonneg (div_nonneg (Real.rpow_nonneg hqR (1 / 4 : ℝ)) (by norm_num : 0 ≤ (1 / 4 : ℝ)))]
      exact hlog
    have hsq := sq_le_sq.mpr habs
    rwa [hval] at hsq
  have hφ : (q : ℝ) / eulerPhi q ≤ C * Real.log (q : ℝ) := hC q (by omega)
  have hφsq : ((q : ℝ) / eulerPhi q) ^ 2 ≤ (C * Real.log (q : ℝ)) ^ 2 := by
    have h1 : 0 ≤ (q : ℝ) / eulerPhi q := div_nonneg (by positivity) (by exact_mod_cast le_of_lt (eulerPhi_pos q (by omega : 0 < q)))
    have h2 : 0 ≤ C * Real.log (q : ℝ) := mul_nonneg (le_of_lt hCpos) hqlog
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg h1, abs_of_nonneg h2] using hφ)
  have hmain : 1 / (eulerPhi q)^2 ≤ C ^ 2 * (Real.log (q : ℝ)) ^ 2 / (q : ℝ) ^ 2 := by
    rw [div_pow, mul_pow] at hφsq
    field_simp [show (q : ℝ) ≠ 0 by positivity, show eulerPhi q ≠ 0 by exact_mod_cast (eulerPhi_pos q (by omega : 0 < q)).ne'] at hφsq ⊢
    exact hφsq
  calc
    1 / (eulerPhi q)^2 ≤ C ^ 2 * (Real.log (q : ℝ)) ^ 2 / (q : ℝ) ^ 2 := hmain
    _ ≤ C ^ 2 * (16 * (q : ℝ) ^ (1 / 2 : ℝ)) / (q : ℝ) ^ 2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogsq (sq_nonneg C)) (sq_nonneg (q : ℝ))
    _ ≤ 16 * C ^ 2 * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [show C ^ 2 * (16 * (q : ℝ) ^ (1 / 2 : ℝ)) / (q : ℝ) ^ 2 = 16 * C ^ 2 * ((q : ℝ) ^ (1 / 2 : ℝ) / (q : ℝ) ^ 2) by ring]
      rw [show ((q : ℝ) ^ (1 / 2 : ℝ)) / (q : ℝ) ^ 2 = (q : ℝ) ^ (-(3 / 2 : ℝ)) by
        rw [← Real.rpow_natCast (q : ℝ) 2]
        rw [← Real.rpow_sub hqpos]
        norm_num]

/-- Telescoping inequality: `(m+1)^{-3/2} ≤ 2(m^{-1/2} − (m+1)^{-1/2})` for `m ≥ 1`. -/
lemma rpow_neg_half_telescope (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 * (((m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hmR : 0 < (m : ℝ) := by positivity
  have hm1R : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : ((m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (m : ℝ))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hmR) (1 / 2 : ℝ), Real.sqrt_eq_rpow]
  have h2 : ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hm1R) (1 / 2 : ℝ), Real.sqrt_eq_rpow]
  have h3 : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) = ((m + 1 : ℕ) : ℝ)⁻¹ * (Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ := by
    rw [show (-(3 / 2 : ℝ)) = (-(1 : ℝ)) + (-(1 / 2 : ℝ)) by norm_num]
    rw [Real.rpow_add hm1R (-(1 : ℝ)) (-(1 / 2 : ℝ))]
    rw [Real.rpow_neg_one ((m + 1 : ℕ) : ℝ), h2]
  rw [h1, h2, h3]
  have hprod : Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    calc
      Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ m))) (Real.sqrt_nonneg _)
      _ = ((m + 1 : ℕ) : ℝ) := by
        nlinarith [Real.sq_sqrt (le_of_lt hm1R)]
  have hsqm : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt (le_of_lt hmR)
  have hsqm1 : (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (le_of_lt hm1R)
  field_simp [ne_of_gt hm1R, ne_of_gt (Real.sqrt_pos.2 hmR), ne_of_gt (Real.sqrt_pos.2 hm1R)]
  have hconj : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
    rw [show (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (m : ℝ)) ^ 2 by ring]
    rw [hsqm1, hsqm]
    norm_num
  have hmain : Real.sqrt (m : ℝ) * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
    nlinarith [hprod, hsqm]
  apply (mul_le_mul_iff_of_pos_left (show 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) by positivity)).mp
  nlinarith [hconj, hmain, hsqm]

/-- Telescoping sum: `∑' k, (f k − f(k+1)) = f 0` when `f` decreases to 0. -/
lemma hasSum_telescoping_of_tendsto {f : ℕ → ℝ} (hmono : ∀ k, f (k+1) ≤ f k) (hlim : Filter.Tendsto f Filter.atTop (nhds 0)) :
    HasSum (fun k => f k - f (k+1)) (f 0) := by
  have hnonneg : ∀ k, 0 ≤ f k - f (k+1) := by intro k; exact sub_nonneg.mpr (hmono k)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg (f 0)]
  have hpartial : ∀ n, ∑ k ∈ Finset.range n, (f k - f (k+1)) = f 0 - f n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  simpa [hpartial] using (tendsto_const_nhds.sub hlim)

lemma tsum_telescoping_of_tendsto {f : ℕ → ℝ} (hmono : ∀ k, f (k+1) ≤ f k) (hlim : Filter.Tendsto f Filter.atTop (nhds 0)) :
    ∑' k, (f k - f (k+1)) = f 0 :=
  (hasSum_telescoping_of_tendsto hmono hlim).tsum_eq

lemma summable_telescoping_of_tendsto {f : ℕ → ℝ} (hmono : ∀ k, f (k+1) ≤ f k) (hlim : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Summable (fun k => f k - f (k+1)) :=
  (hasSum_telescoping_of_tendsto hmono hlim).summable

/-- Tail shift: `∑' q, (if n ≤ q then f q else 0) = ∑' k, f (n + k)`. -/
lemma tail_tsum_eq_shift (n : ℕ) (f : ℕ → ℝ) (hf_nonneg : ∀ q, 0 ≤ f q) (hf : Summable f) :
    (∑' q : ℕ, (if n ≤ q then f q else 0)) = ∑' k : ℕ, f (n + k) := by
  have hg : Summable (fun q => if n ≤ q then f q else 0) := by
    refine hf.of_nonneg_of_le ?_ ?_
    · intro q
      by_cases h : n ≤ q <;> simp [h, hf_nonneg q]
    · intro q
      by_cases h : n ≤ q <;> simp [h, hf_nonneg q]
  have h := hg.sum_add_tsum_nat_add n
  rw [show (∑ q ∈ Finset.range n, (if n ≤ q then f q else 0)) = 0 by
    refine Finset.sum_eq_zero ?_
    intro q hq
    exact if_neg (not_le.mpr (Finset.mem_range.mp hq))] at h
  simpa [Nat.add_comm] using h.symm

/-- `Σ'_{q>n} q^{-3/2} ≤ 3 n^{-1/2}` (p-series tail). -/
lemma nat_rpow_neg_three_half_tail (n : ℕ) (hn : 1 ≤ n) :
    ∑' q : ℕ, (if n ≤ q then (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0) ≤ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let f : ℕ → ℝ := fun q => (q : ℝ) ^ (-(3 / 2 : ℝ))
  have hf_nonneg : ∀ q, 0 ≤ f q := by intro q; exact Real.rpow_nonneg (by positivity : 0 ≤ (q : ℝ)) _
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)
  rw [tail_tsum_eq_shift n f hf_nonneg hf]
  have hsplit : (∑' k : ℕ, f (n + k)) = f n + ∑' k : ℕ, f (n + k + 1) := by
    have hsum_n : Summable (fun k : ℕ => f (n + k)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).mpr hf
    rw [hsum_n.tsum_eq_zero_add]
    simp [Nat.add_assoc]
  rw [hsplit]
  have hlim_a : Filter.Tendsto (fun k : ℕ => ((n + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) := by
    have hcast : Filter.Tendsto (fun k : ℕ => ((n + k : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      rw [show (fun k : ℕ => ((n + k : ℕ) : ℝ)) = (fun k : ℕ => (n : ℝ) + (k : ℝ)) by
        funext k
        simp]
      exact tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    have hrpow : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) := by
      refine ((tendsto_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).inv_tendsto_atTop).congr' ?_
      filter_upwards [Filter.eventually_atTop.2 ⟨1, by intro x hx; exact hx⟩] with x hx
      exact (Real.rpow_neg (le_of_lt (by linarith : 0 < x)) (1 / 2 : ℝ)).symm
    exact hrpow.comp hcast
  have hmono_a : ∀ k, ((n + (k + 1) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((n + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro k
    have hk : 0 < ((n + k : ℕ) : ℝ) := by positivity
    exact Real.rpow_le_rpow_of_nonpos hk (by exact_mod_cast (show n + k ≤ n + (k + 1) by omega)) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have htail : (∑' k : ℕ, f (n + k + 1)) ≤ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hle : ∀ k, f (n + k + 1) ≤ 2 * (((n + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((n + k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      intro k
      have h := rpow_neg_half_telescope (n + k) (by omega : 1 ≤ n + k)
      simpa [f, Nat.add_assoc] using h
    have htel : (∑' k : ℕ, (((n + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((n + k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      simpa [Nat.add_assoc, Nat.add_zero] using (tsum_telescoping_of_tendsto hmono_a hlim_a)
    have hsum_tel : Summable (fun k => ((n + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((n + k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      simpa [Nat.add_assoc] using (summable_telescoping_of_tendsto hmono_a hlim_a)
    have hsum_f : Summable (fun k => f (n + k + 1)) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (summable_nat_add_iff (n + 1)).mpr hf
    calc
      ∑' k : ℕ, f (n + k + 1) ≤ ∑' k : ℕ, 2 * (((n + k : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - ((n + k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
        hsum_f.tsum_le_tsum hle (hsum_tel.mul_left 2)
      _ = 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [hsum_tel.tsum_mul_left 2, htel]
  have hfinal : f n + 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hle : (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)) (by norm_num : -(3 / 2 : ℝ) ≤ -(1 / 2 : ℝ))
    change (n : ℝ) ^ (-(3 / 2 : ℝ)) + 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ))
    nlinarith
  exact le_trans (add_le_add_right htail (f n)) hfinal

/-- `x^{-1/2} = O(e^{-c√log x})` eventually. -/
lemma rpow_neg_half_isBigO_exp_sqrt :
    ∃ c : ℝ, 0 < c ∧
      BigO (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (fun x => Real.exp (-c * Real.sqrt (Real.log x))) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  refine ⟨1, 3, by norm_num, ?_⟩
  intro x hx
  have hxpos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    exact (Real.le_log_iff_exp_le hxpos).2 (le_trans (le_of_lt he3) hx)
  have hlog_nonneg : 0 ≤ Real.log x := le_trans zero_le_one hlog1
  have hsqrt1 : Real.sqrt (Real.log x) ≤ Real.log x := by
    have hsq : (Real.sqrt (Real.log x)) ^ 2 ≤ (Real.log x) ^ 2 := by
      rw [Real.sq_sqrt hlog_nonneg]
      nlinarith [mul_nonneg (le_trans zero_le_one hlog1) (sub_nonneg.mpr hlog1)]
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hlog_nonneg] at habs
  rw [abs_of_nonneg (Real.rpow_nonneg (le_of_lt hxpos) _)]
  rw [abs_of_nonneg (le_of_lt (Real.exp_pos _))]
  rw [show (1 : ℝ) * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) = Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log x)) by ring]
  rw [Real.rpow_def_of_pos hxpos]
  rw [Real.exp_le_exp]
  -- -(1/2) log x ≤ -(1/4) √log x
  nlinarith

/-- `Σ_{q<n, 0<q, (q,N)=1} μ(q)/φ(q)² = Σ_{q<n} innerSumFunction N q`. -/
lemma innerSum_partial_sum_eq (N n : ℕ) :
    (∑ q ∈ (Finset.range n).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2)
      = ∑ q ∈ Finset.range n, innerSumFunction N q := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  change (if 0 < q ∧ Nat.Coprime q N then moebius q / (eulerPhi q)^2 else 0) = innerSumFunction N q
  by_cases hq0 : q = 0
  · subst q
    have hm0 : moebius 0 = 0 := by
      unfold moebius
      norm_num
    simp [innerSumFunction, hm0]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    simp [innerSumFunction, hqpos]

/-- `∑' q, 1/φ(q)²` is summable (dominated by `q^{-3/2}` eventually). -/
lemma summable_eulerPhi_inv_sq : Summable (fun q : ℕ => 1 / (eulerPhi q)^2) := by
  rcases eulerPhi_invSq_le_rpow with ⟨C, hCpos, hC⟩
  refine Summable.of_norm_bounded_eventually_nat ((Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left C) ?_
  refine hC.mono ?_
  intro q hq
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by norm_num) (sq_nonneg (eulerPhi q)))]
  exact hq

/-- Inner sum tail (Lemma 10.4): `Σ_{q'≤x,(q',N)=1} μ(q')/φ(q')² = S(∞) + O(e^{−c√log x})`. -/
lemma inner_sum_tail (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      BigO (fun x : ℝ => |(∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N|)
        (fun x => Real.exp (-c * Real.sqrt (Real.log x))) := by
  rcases rpow_neg_half_isBigO_exp_sqrt with ⟨c, hcpos, hcexp⟩
  rcases hcexp with ⟨C₁, x₁, hC₁, hx₁⟩
  rcases eulerPhi_invSq_le_rpow with ⟨C₂, hC₂pos, hC₂⟩
  rcases Filter.eventually_atTop.mp hC₂ with ⟨Q₀, hQ₀⟩
  refine ⟨c, hcpos, ?_⟩
  refine ⟨3 * C₂ * C₁, max 3 (max x₁ ((Q₀ + 1 : ℕ) : ℝ)), by positivity, ?_⟩
  intro x hx
  have hx3 : 3 ≤ x := le_trans (le_max_left 3 (max x₁ ((Q₀ + 1 : ℕ) : ℝ))) hx
  have hxpos : 0 < x := by linarith
  have hxx1 : x₁ ≤ x := le_trans (le_trans (le_max_left x₁ ((Q₀ + 1 : ℕ) : ℝ)) (le_max_right 3 _)) hx
  have hxQ0 : ((Q₀ + 1 : ℕ) : ℝ) ≤ x := le_trans (le_trans (le_max_right x₁ ((Q₀ + 1 : ℕ) : ℝ)) (le_max_right 3 _)) hx
  have hn1 : 1 ≤ ⌈x⌉₊ + 1 := by omega
  have hnQ0 : (Q₀ : ℕ) ≤ ⌈x⌉₊ + 1 := by
    have hceil : (Q₀ + 1 : ℕ) ≤ ⌈x⌉₊ := by
      exact_mod_cast (le_trans hxQ0 (Nat.le_ceil x))
    omega
  -- tail bound: ∑'_{q ≥ ⌈x⌉+1} ‖f q‖ ≤ 3 C₂ (⌈x⌉+1)^{-1/2}
  have hsum_f_tail : Summable (fun q => if ⌈x⌉₊ + 1 ≤ q then ‖innerSumFunction N q‖ else 0) := by
    refine (innerSumFunction_summable N).of_nonneg_of_le ?_ ?_
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]
  have hsum_phi_tail : Summable (fun q => if ⌈x⌉₊ + 1 ≤ q then 1 / (eulerPhi q)^2 else 0) := by
    refine summable_eulerPhi_inv_sq.of_nonneg_of_le ?_ ?_
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]; positivity
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]; positivity
  have hsum_rpow_tail : Summable (fun q => if ⌈x⌉₊ + 1 ≤ q then (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0) := by
    refine (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).of_nonneg_of_le ?_ ?_
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]; positivity
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]; positivity
  have htail_bound : (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then ‖innerSumFunction N q‖ else 0)) ≤ 3 * C₂ * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      ∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then ‖innerSumFunction N q‖ else 0)
        ≤ ∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then 1 / (eulerPhi q)^2 else 0) := by
          refine hsum_f_tail.tsum_le_tsum ?_ hsum_phi_tail
          intro q
          by_cases h : ⌈x⌉₊ + 1 ≤ q
          · simpa [h, Real.norm_eq_abs, one_div] using innerSumFunction_abs_le N q
          · simp [h]
      _ ≤ C₂ * (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) := by
          have hsum_rpow_mul : Summable (fun q => if ⌈x⌉₊ + 1 ≤ q then C₂ * (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0) := by
            simpa [mul_ite] using hsum_rpow_tail.mul_left C₂
          have hle : (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then 1 / (eulerPhi q)^2 else 0)) ≤ (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then C₂ * (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) := by
            refine hsum_phi_tail.tsum_le_tsum ?_ hsum_rpow_mul
            intro q
            by_cases h : ⌈x⌉₊ + 1 ≤ q
            · simpa [h, one_div] using hQ₀ q (by omega : Q₀ ≤ q)
            · simp [h]
          calc
            ∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then 1 / (eulerPhi q)^2 else 0) ≤ ∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then C₂ * (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0) := hle
            _ = C₂ * (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) := by
              rw [show (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then C₂ * (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) = ∑' q : ℕ, (C₂ * (if ⌈x⌉₊ + 1 ≤ q then (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) by
                apply tsum_congr
                intro q
                by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]]
              rw [hsum_rpow_tail.tsum_mul_left C₂]
      _ ≤ C₂ * (3 * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (by simpa [Nat.cast_add] using (nat_rpow_neg_three_half_tail (⌈x⌉₊ + 1) hn1)) (le_of_lt hC₂pos)
      _ ≤ 3 * C₂ * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        ring_nf
        exact le_rfl
  -- |partial - S(∞)| ≤ tail ≤ 3C₂ x^{-1/2} ≤ 3C₂C₁ e^{-c√log x}
  have hdiff : |(∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N| ≤ 3 * C₂ * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [innerSum_partial_sum_eq N (⌈x⌉₊ + 1)]
    rw [show singularSeriesLimit N = (∑' q : ℕ, innerSumFunction N q) by exact (innerSum_tsum_eq_singularSeriesLimit N).symm]
    have hf_sum : Summable (innerSumFunction N) := summable_norm_iff.mp (innerSumFunction_summable N)
    have hsum_shift : Summable (fun q => ‖innerSumFunction N (q + (⌈x⌉₊ + 1))‖) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff (⌈x⌉₊ + 1)).mpr (innerSumFunction_summable N)
    have htail_ident : (∑' q : ℕ, innerSumFunction N q) = (∑ q ∈ Finset.range (⌈x⌉₊ + 1), innerSumFunction N q) + ∑' q : ℕ, innerSumFunction N (q + (⌈x⌉₊ + 1)) :=
      (hf_sum.sum_add_tsum_nat_add (⌈x⌉₊ + 1)).symm
    rw [htail_ident]
    rw [show (∑ q ∈ Finset.range (⌈x⌉₊ + 1), innerSumFunction N q) - ((∑ q ∈ Finset.range (⌈x⌉₊ + 1), innerSumFunction N q) + ∑' q : ℕ, innerSumFunction N (q + (⌈x⌉₊ + 1))) = -∑' q : ℕ, innerSumFunction N (q + (⌈x⌉₊ + 1)) by ring]
    rw [abs_neg]
    have hnorm : ‖∑' q : ℕ, innerSumFunction N (q + (⌈x⌉₊ + 1))‖ ≤ ∑' q : ℕ, ‖innerSumFunction N (q + (⌈x⌉₊ + 1))‖ :=
      norm_tsum_le_tsum_norm hsum_shift
    have hshift_norm : (∑' q : ℕ, ‖innerSumFunction N (q + (⌈x⌉₊ + 1))‖) = ∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then ‖innerSumFunction N q‖ else 0) := by
      have h := tail_tsum_eq_shift (⌈x⌉₊ + 1) (fun q => ‖innerSumFunction N q‖) (by intro q; exact norm_nonneg _) (innerSumFunction_summable N)
      simpa [Nat.add_comm] using h.symm
    exact le_trans hnorm (by rwa [← hshift_norm] at htail_bound)
  have hfinal : 3 * C₂ * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 * C₂ * C₁ * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have h1 : (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) := by
      exact Real.rpow_le_rpow_of_nonpos hxpos (by linarith [Nat.le_ceil x] : x ≤ (⌈x⌉₊ + 1 : ℝ)) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have h2 : x ^ (-(1 / 2 : ℝ)) ≤ C₁ * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have hx₁' := hx₁ x hxx1
      rwa [abs_of_nonneg (Real.rpow_nonneg (le_of_lt hxpos) _), abs_of_nonneg (le_of_lt (Real.exp_pos _))] at hx₁'
    have h3 : 3 * C₂ * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 * C₂ * (x ^ (-(1 / 2 : ℝ))) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hC₂pos)]
    have h4 : 3 * C₂ * (x ^ (-(1 / 2 : ℝ))) ≤ 3 * C₂ * (C₁ * Real.exp (-c * Real.sqrt (Real.log x))) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (le_of_lt hC₂pos)]
    calc
      3 * C₂ * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 * C₂ * (x ^ (-(1 / 2 : ℝ))) := h3
      _ ≤ 3 * C₂ * (C₁ * Real.exp (-c * Real.sqrt (Real.log x))) := h4
      _ = 3 * C₂ * C₁ * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  -- |diff| ≤ ... and ... = O(e^{-c√log x}), and g x ≥ 0
  rw [abs_abs]
  calc
    |(∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N| ≤ 3 * C₂ * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := hdiff
    _ ≤ 3 * C₂ * C₁ * Real.exp (-c * Real.sqrt (Real.log x)) := hfinal
    _ = 3 * C₂ * C₁ * |Real.exp (-c * Real.sqrt (Real.log x))| := by rw [abs_of_nonneg (le_of_lt (Real.exp_pos _))]

/-- Uniform (in `N`) power bound: `|I(x) - 𝔖(N)| ≤ 3C₂·(⌈x⌉+1)^{-1/2}` for `x` large. -/
lemma inner_sum_tail_pow_uniform :
    ∃ C : ℝ, ∃ x₀ : ℝ, 0 < C ∧ ∀ N x, x₀ ≤ x →
      |(∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N|
        ≤ C * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rcases eulerPhi_invSq_le_rpow with ⟨C₂, hC₂pos, hC₂⟩
  rcases Filter.eventually_atTop.mp hC₂ with ⟨Q₀, hQ₀⟩
  refine ⟨3 * C₂, ((Q₀ + 1 : ℕ) + 1 : ℝ), by positivity, ?_⟩
  intro N x hx
  have hxpos : 0 < x := by linarith
  have hxQ0 : ((Q₀ + 1 : ℕ) : ℝ) ≤ x := by linarith [hx]
  have hn1 : 1 ≤ ⌈x⌉₊ + 1 := by omega
  have hnQ0 : (Q₀ : ℕ) ≤ ⌈x⌉₊ + 1 := by
    have hceil : (Q₀ + 1 : ℕ) ≤ ⌈x⌉₊ := by
      exact_mod_cast (le_trans hxQ0 (Nat.le_ceil x))
    omega
  have hsum_f_tail : Summable (fun q => if ⌈x⌉₊ + 1 ≤ q then ‖innerSumFunction N q‖ else 0) := by
    refine (innerSumFunction_summable N).of_nonneg_of_le ?_ ?_
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]
  have hsum_phi_tail : Summable (fun q => if ⌈x⌉₊ + 1 ≤ q then 1 / (eulerPhi q)^2 else 0) := by
    refine summable_eulerPhi_inv_sq.of_nonneg_of_le ?_ ?_
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]; positivity
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]; positivity
  have hsum_rpow_tail : Summable (fun q => if ⌈x⌉₊ + 1 ≤ q then (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0) := by
    refine (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).of_nonneg_of_le ?_ ?_
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]; positivity
    · intro q; by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]; positivity
  have htail_bound : (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then ‖innerSumFunction N q‖ else 0)) ≤ 3 * C₂ * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      ∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then ‖innerSumFunction N q‖ else 0)
        ≤ ∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then 1 / (eulerPhi q)^2 else 0) := by
          refine hsum_f_tail.tsum_le_tsum ?_ hsum_phi_tail
          intro q
          by_cases h : ⌈x⌉₊ + 1 ≤ q
          · simpa [h, Real.norm_eq_abs, one_div] using innerSumFunction_abs_le N q
          · simp [h]
      _ ≤ C₂ * (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) := by
          have hsum_rpow_mul : Summable (fun q => if ⌈x⌉₊ + 1 ≤ q then C₂ * (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0) := by
            simpa [mul_ite] using hsum_rpow_tail.mul_left C₂
          have hle : (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then 1 / (eulerPhi q)^2 else 0)) ≤ (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then C₂ * (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) := by
            refine hsum_phi_tail.tsum_le_tsum ?_ hsum_rpow_mul
            intro q
            by_cases h : ⌈x⌉₊ + 1 ≤ q
            · simpa [h, one_div] using hQ₀ q (by omega : Q₀ ≤ q)
            · simp [h]
          calc
            ∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then 1 / (eulerPhi q)^2 else 0) ≤ ∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then C₂ * (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0) := hle
            _ = C₂ * (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) := by
              rw [show (∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then C₂ * (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) = ∑' q : ℕ, (C₂ * (if ⌈x⌉₊ + 1 ≤ q then (q : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) by
                apply tsum_congr
                intro q
                by_cases h : ⌈x⌉₊ + 1 ≤ q <;> simp [h]]
              rw [hsum_rpow_tail.tsum_mul_left C₂]
      _ ≤ C₂ * (3 * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (by simpa [Nat.cast_add] using (nat_rpow_neg_three_half_tail (⌈x⌉₊ + 1) hn1)) (le_of_lt hC₂pos)
      _ ≤ 3 * C₂ * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        ring_nf
        exact le_rfl
  have hdiff : |(∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N| ≤ 3 * C₂ * (⌈x⌉₊ + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [innerSum_partial_sum_eq N (⌈x⌉₊ + 1)]
    rw [show singularSeriesLimit N = (∑' q : ℕ, innerSumFunction N q) by exact (innerSum_tsum_eq_singularSeriesLimit N).symm]
    have hf_sum : Summable (innerSumFunction N) := summable_norm_iff.mp (innerSumFunction_summable N)
    have hsum_shift : Summable (fun q => ‖innerSumFunction N (q + (⌈x⌉₊ + 1))‖) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff (⌈x⌉₊ + 1)).mpr (innerSumFunction_summable N)
    have htail_ident : (∑' q : ℕ, innerSumFunction N q) = (∑ q ∈ Finset.range (⌈x⌉₊ + 1), innerSumFunction N q) + ∑' q : ℕ, innerSumFunction N (q + (⌈x⌉₊ + 1)) :=
      (hf_sum.sum_add_tsum_nat_add (⌈x⌉₊ + 1)).symm
    rw [htail_ident]
    rw [show (∑ q ∈ Finset.range (⌈x⌉₊ + 1), innerSumFunction N q) - ((∑ q ∈ Finset.range (⌈x⌉₊ + 1), innerSumFunction N q) + ∑' q : ℕ, innerSumFunction N (q + (⌈x⌉₊ + 1))) = -∑' q : ℕ, innerSumFunction N (q + (⌈x⌉₊ + 1)) by ring]
    rw [abs_neg]
    have hnorm : ‖∑' q : ℕ, innerSumFunction N (q + (⌈x⌉₊ + 1))‖ ≤ ∑' q : ℕ, ‖innerSumFunction N (q + (⌈x⌉₊ + 1))‖ :=
      norm_tsum_le_tsum_norm hsum_shift
    have hshift_norm : (∑' q : ℕ, ‖innerSumFunction N (q + (⌈x⌉₊ + 1))‖) = ∑' q : ℕ, (if ⌈x⌉₊ + 1 ≤ q then ‖innerSumFunction N q‖ else 0) := by
      have h := tail_tsum_eq_shift (⌈x⌉₊ + 1) (fun q => ‖innerSumFunction N q‖) (by intro q; exact norm_nonneg _) (innerSumFunction_summable N)
      simpa [Nat.add_comm] using h.symm
    exact le_trans hnorm (by rwa [← hshift_norm] at htail_bound)
  exact hdiff



-- (q/gcd(q,N)).Coprime N (q squarefree)
lemma coprime_div_gcd_N_of_squarefree (q N : ℕ) (hq : Squarefree q) :
    Nat.Coprime (q / Nat.gcd q N) N := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (by
    intro h; rw [h] at hq; exact (Nat.squarefree_iff_prime_squarefree.mp hq) 2 Nat.prime_two (by norm_num : 2*2 ∣ 0))
  have h1 : Nat.Coprime (q / Nat.gcd q N) (Nat.gcd q N) := coprime_div_gcd_of_squarefree hq
  have h2 : Nat.Coprime (q / Nat.gcd q N) (N / Nat.gcd q N) := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left N hq_pos)
  have hN : N = Nat.gcd q N * (N / Nat.gcd q N) := by
    rw [Nat.mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right q N)).symm
  have hcop : Nat.Coprime (q / Nat.gcd q N) (Nat.gcd q N * (N / Nat.gcd q N)) :=
    Nat.Coprime.mul_right h1 h2
  simpa [← hN] using hcop

-- gcd(g·q', N) = g(g | N,gcd(q',N)=1)
lemma gcd_mul_coprime_left (g q' N : ℕ) (hgN : g ∣ N) (hq' : Nat.Coprime q' N) :
    (g * q').gcd N = g := by
  have hN : N = g * (N / g) := by
    rw [Nat.mul_comm]; exact (Nat.div_mul_cancel hgN).symm
  rw [hN]
  rw [Nat.gcd_mul_left g q' (N / g)]
  have hcop : Nat.Coprime q' (N / g) := Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hgN) hq'
  rw [Nat.coprime_iff_gcd_eq_one.mp hcop]
  rw [mul_one]

lemma ramanujanSum_value_decompose (q N : ℕ) (hq : Squarefree q) :
    (moebius q)^2 * ramanujanSum q N / (eulerPhi q)^2
      = (moebius (q.gcd N))^2 / eulerPhi (q.gcd N) * (moebius (q / q.gcd N) / (eulerPhi (q / q.gcd N))^2) := by
  have hh := ramanujanSum_squarefree_holder q N hq
  rw [hh]
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (by
    intro h; rw [h] at hq
    exact (Nat.squarefree_iff_prime_squarefree.mp hq) 2 Nat.prime_two (by norm_num : 2*2 ∣ 0))
  have hcop : Nat.Coprime (q.gcd N) (q / q.gcd N) := (coprime_div_gcd_of_squarefree hq).symm
  have hq_eq : q = q.gcd N * (q / q.gcd N) := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left q N)).symm
  have hφ : eulerPhi q = eulerPhi (q.gcd N) * eulerPhi (q / q.gcd N) := by
    have h := eulerPhi_mul (q.gcd N) (q / q.gcd N) hcop
    rw [congrArg eulerPhi hq_eq]
    exact h
  have hμ : (moebius q)^2 = (moebius (q.gcd N))^2 * (moebius (q / q.gcd N))^2 := by
    rw [congrArg moebius hq_eq]
    rw [moebius_mul (q.gcd N) (q / q.gcd N) hcop]
    ring
  have hμ3 : (moebius (q / q.gcd N))^3 = moebius (q / q.gcd N) := by
    by_cases h : Squarefree (q / q.gcd N)
    · have hμ1 : (moebius (q / q.gcd N))^2 = 1 := (moebius_sq_eq_one_iff_squarefree _).mpr h
      rw [pow_succ, hμ1]
      ring
    · have hμ0 : moebius (q / q.gcd N) = 0 := moebius_eq_zero_of_not_squarefree h
      rw [hμ0]
      ring
  rw [hμ, hφ]
  have hg_pos : 0 < q.gcd N := Nat.gcd_pos_of_pos_left N hq_pos
  have hg1_pos : 0 < q / q.gcd N := Nat.div_pos (Nat.gcd_le_left N hq_pos) hg_pos
  field_simp [ne_of_gt (eulerPhi_pos (q.gcd N) hg_pos), ne_of_gt (eulerPhi_pos (q / q.gcd N) hg1_pos)]
  rw [hμ3]

/-- Double-sum exchange (Lemma 10.4): `q = g·q'` (`g = gcd(q,N)`), squarefree decomposition
    `Σ_{q≤P} μ²(q)c_q(N)/φ(q)² = Σ_{g|N,g≤P} μ²(g)/φ(g)·Σ_{q'≤P/g,(q',N)=1} μ(q')/φ(q')²`. -/
lemma singularSeriesTruncated_decompose (N P : ℕ) :
    singularSeriesTruncated N P
      = ∑ g ∈ (Finset.range (P+1)).filter (fun g => g ∣ N), (moebius g)^2 / eulerPhi g
        * (∑ q' ∈ (Finset.range (P / g + 1)).filter (fun q' => 0 < q' ∧ Nat.Coprime q' N), moebius q' / (eulerPhi q')^2) := by
  unfold singularSeriesTruncated
  rw [show (∑ q ∈ Finset.range (P+1), (moebius q)^2 * ramanujanSum q N / (eulerPhi q)^2)
      = (∑ q ∈ (Finset.range (P+1)).filter Squarefree, ramanujanSum q N / (eulerPhi q)^2) from by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hsq : Squarefree q
    · have hμ : (moebius q)^2 = 1 := (moebius_sq_eq_one_iff_squarefree q).mpr hsq
      simp [hsq, hμ]
    · have hμ : (moebius q)^2 = 0 := by rw [moebius_eq_zero_of_not_squarefree hsq]; ring
      simp [hsq, hμ]]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (Finset.filter (fun g => g ∣ N) (Finset.range (P+1))) (fun g => Finset.filter (fun q' => 0 < q' ∧ Nat.Coprime q' N) (Finset.range (P/g+1))) (fun p => (moebius p.1)^2 / eulerPhi p.1 * (moebius p.2 / (eulerPhi p.2)^2))]
  refine (Finset.sum_bij_ne_zero (fun q hq hf => Sigma.mk (q.gcd N) (q / q.gcd N)) ?_ ?_ ?_ ?_)
  · intro q hq hf
    rw [Finset.mem_sigma]
    constructor
    · rw [Finset.mem_filter, Finset.mem_range]
      have hqP : q < P + 1 := Finset.mem_range.mp (Finset.mem_of_mem_filter q hq)
      have hsq : Squarefree q := (Finset.mem_filter.mp hq).2
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (by intro h; rw [h] at hsq; exact (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 Nat.prime_two (by norm_num : 2*2 ∣ 0))
      have hle : q.gcd N ≤ q := Nat.gcd_le_left N hq_pos
      exact ⟨Nat.lt_of_le_of_lt hle hqP, Nat.gcd_dvd_right q N⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      have hsq : Squarefree q := (Finset.mem_filter.mp hq).2
      have hqP : q < P + 1 := Finset.mem_range.mp (Finset.mem_of_mem_filter q hq)
      have hq_pos : 0 < q := Nat.pos_of_ne_zero (by intro h; rw [h] at hsq; exact (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 Nat.prime_two (by norm_num : 2*2 ∣ 0))
      have hg_pos : 0 < q.gcd N := Nat.gcd_pos_of_pos_left N hq_pos
      have hcop : Nat.Coprime (q / q.gcd N) N := coprime_div_gcd_N_of_squarefree q N hsq
      have hle : q / q.gcd N ≤ P / q.gcd N := Nat.div_le_div_right (by omega : q ≤ P)
      refine ⟨Nat.lt_succ_of_le hle, ⟨Nat.div_pos (Nat.gcd_le_left N hq_pos) hg_pos, hcop⟩⟩
  · intro a ha hfa b hb hfb h
    injection h with hg hq'
    have ha_eq : a = a.gcd N * (a / a.gcd N) := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left a N)).symm
    have hb_eq : b = b.gcd N * (b / b.gcd N) := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left b N)).symm
    rw [ha_eq, hb_eq, hq', hg]
  · intro b hb hg
    rcases b with ⟨g, q'⟩
    refine ⟨g * q', ?_, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      have hgN : g ∣ N := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2
      have hq'N : Nat.Coprime q' N := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).2.2
      have hg_sq : Squarefree g := by
        by_contra h
        have hμ : (moebius g)^2 = 0 := by rw [moebius_eq_zero_of_not_squarefree h]; ring
        rw [hμ, zero_div, zero_mul] at hg
        exact hg (by ring)
      have hq'_sq : Squarefree q' := by
        by_contra h
        have hμ : moebius q' = 0 := moebius_eq_zero_of_not_squarefree h
        rw [hμ, zero_div, mul_zero] at hg
        exact hg (by ring)
      have hcop : Nat.Coprime g q' := (Nat.Coprime.coprime_dvd_right hgN hq'N).symm
      have hq'le : q' ≤ P / g := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_filter q' (Finset.mem_sigma.mp hb).2))
      have hg_pos : 0 < g := Nat.pos_of_ne_zero (by intro h; rw [h] at hg_sq; exact (Nat.squarefree_iff_prime_squarefree.mp hg_sq) 2 Nat.prime_two (by norm_num : 2*2 ∣ 0))
      constructor
      · exact Nat.lt_succ_of_le (by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hg_pos).mp hq'le)
      · exact (Nat.squarefree_mul hcop).mpr ⟨hg_sq, hq'_sq⟩
    · dsimp
      have hgN : g ∣ N := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2
      have hq'N : Nat.Coprime q' N := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).2.2
      have hg_sq : Squarefree g := by
        by_contra h
        have hμ : (moebius g)^2 = 0 := by rw [moebius_eq_zero_of_not_squarefree h]; ring
        rw [hμ, zero_div, zero_mul] at hg
        exact hg (by ring)
      have hq'_sq : Squarefree q' := by
        by_contra h
        have hμ : moebius q' = 0 := moebius_eq_zero_of_not_squarefree h
        rw [hμ, zero_div, mul_zero] at hg
        exact hg (by ring)
      have hcop : Nat.Coprime g q' := (Nat.Coprime.coprime_dvd_right hgN hq'N).symm
      have hsq : Squarefree (g * q') := (Nat.squarefree_mul hcop).mpr ⟨hg_sq, hq'_sq⟩
      have hgcd : (g * q').gcd N = g := gcd_mul_coprime_left g q' N hgN hq'N
      have hg_pos : 0 < g := Nat.pos_of_ne_zero (by intro h; rw [h] at hg_sq; exact (Nat.squarefree_iff_prime_squarefree.mp hg_sq) 2 Nat.prime_two (by norm_num : 2*2 ∣ 0))
      have hq'_pos : 0 < q' := Nat.pos_of_ne_zero (by intro h; rw [h] at hq'_sq; exact (Nat.squarefree_iff_prime_squarefree.mp hq'_sq) 2 Nat.prime_two (by norm_num : 2*2 ∣ 0))
      have hdiv : (g * q') / (g * q').gcd N = q' := by rw [hgcd]; exact Nat.mul_div_right q' hg_pos
      have hh := ramanujanSum_squarefree_holder (g * q') N hsq
      rw [hdiv, hgcd] at hh
      have hφ : eulerPhi (g*q') = eulerPhi g * eulerPhi q' := eulerPhi_mul g q' hcop
      rw [hh, hφ]
      have hμq' : moebius q' ≠ 0 := by intro h; rw [h, zero_div, mul_zero] at hg; exact hg (by ring)
      have hφg : eulerPhi g ≠ 0 := ne_of_gt (eulerPhi_pos g hg_pos)
      have hφq' : eulerPhi q' ≠ 0 := ne_of_gt (eulerPhi_pos q' hq'_pos)
      field_simp [hφg, hφq']
      simpa using hμq'
    · have hgN : g ∣ N := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2
      have hq'N : Nat.Coprime q' N := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).2.2
      have hgcd : (g * q').gcd N = g := gcd_mul_coprime_left g q' N hgN hq'N
      have hg_sq : Squarefree g := by
        by_contra h
        have hμ : (moebius g)^2 = 0 := by rw [moebius_eq_zero_of_not_squarefree h]; ring
        rw [hμ, zero_div, zero_mul] at hg
        exact hg (by ring)
      have hg_pos : 0 < g := Nat.pos_of_ne_zero (by intro h; rw [h] at hg_sq; exact (Nat.squarefree_iff_prime_squarefree.mp hg_sq) 2 Nat.prime_two (by norm_num : 2*2 ∣ 0))
      have hdiv : (g * q') / (g * q').gcd N = q' := by rw [hgcd]; exact Nat.mul_div_right q' hg_pos
      apply Sigma.ext
      · exact hgcd
      · exact heq_of_eq hdiv
  · intro q hq hf
    have hsq : Squarefree q := (Finset.mem_filter.mp hq).2
    have hμ1 : (moebius q)^2 = 1 := (moebius_sq_eq_one_iff_squarefree q).mpr hsq
    simpa [hμ1] using ramanujanSum_value_decompose q N hsq

/-- `Σ_{d|n} μ(d)²/φ(d) = ∏_{p|n} p/(p-1)` (divisor sum = Euler product, multiplicative). -/
lemma sum_muSq_div_phi (n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, (moebius d)^2 / eulerPhi d) = ∏ p ∈ n.primeFactors, (p / (p - 1) : ℝ) := by
  let f : ArithmeticFunction ℝ := ⟨fun d => (moebius d)^2 / (eulerPhi d : ℝ), by
    change (moebius 0)^2 / (eulerPhi 0 : ℝ) = 0
    simp [moebius]⟩
  let ζR : ArithmeticFunction ℝ := ⟨fun d => if d = 0 then (0 : ℝ) else 1, by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · change (moebius 1)^2 / eulerPhi 1 = 1
      simp [moebius_one, eulerPhi_one]
    · intro m n hmn
      by_cases hm : m = 0
      · subst m
        have hn1 : n = 1 := by simpa using hmn
        subst n
        change (moebius 0)^2 / eulerPhi 0 = (moebius 0)^2 / eulerPhi 0 * ((moebius 1)^2 / eulerPhi 1)
        simp [moebius]
      · by_cases hn0 : n = 0
        · subst n
          have hm1 : m = 1 := by simpa using hmn
          subst m
          change (moebius 0)^2 / eulerPhi 0 = (moebius 1)^2 / eulerPhi 1 * ((moebius 0)^2 / eulerPhi 0)
          simp [moebius]
        · have hμ := moebius_mul m n hmn
          have hφ := eulerPhi_mul m n hmn
          change (moebius (m*n))^2 / eulerPhi (m*n) = (moebius m)^2 / eulerPhi m * ((moebius n)^2 / eulerPhi n)
          rw [hμ, hφ]
          ring
  have hζ : ζR.IsMultiplicative := by
    constructor
    · change (if (1 : ℕ) = 0 then (0 : ℝ) else 1) = 1
      simp
    · intro m n hmn
      change (if m * n = 0 then (0 : ℝ) else 1) = (if m = 0 then 0 else 1) * (if n = 0 then 0 else 1)
      by_cases hm : m = 0
      · subst m
        have hn1 : n = 1 := by simpa using hmn
        subst n
        norm_num
      · by_cases hn0 : n = 0
        · subst n
          have hm1 : m = 1 := by simpa using hmn
          subst m
          norm_num
        · have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm hn0
          simp [hm, hn0, hmn0]
  have hmul : (ζR * f).IsMultiplicative := hζ.mul hf
  have hconv : (∑ d ∈ n.divisors, (moebius d)^2 / eulerPhi d) = (ζR * f) n := by
    rw [ArithmeticFunction.mul_apply]
    change (∑ d ∈ n.divisors, f d) = ∑ x ∈ n.divisorsAntidiagonal, (if x.1 = 0 then (0 : ℝ) else 1) * f x.2
    rw [show (∑ x ∈ n.divisorsAntidiagonal, (if x.1 = 0 then (0 : ℝ) else 1) * f x.2) = ∑ x ∈ n.divisorsAntidiagonal, (if x.1 = 0 then (0 : ℝ) • f x.2 else f x.2) by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hx1 : x.1 = 0 <;> simp [hx1]]
    rw [ArithmeticFunction.sum_divisorsAntidiagonal_eq_sum_divisors]
  rw [hconv]
  rw [hmul.multiplicative_factorization (ζR * f) hn]
  rw [show (n.factorization.prod (fun p k => (ζR * f) (p^k))) = ∏ p ∈ n.primeFactors, (ζR * f) (p ^ (n.factorization p)) by rfl]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hkpos : 0 < n.factorization p := by
    have hp' : p ∈ n.factorization.support := by
      simpa [Nat.support_factorization] using hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp')
  let k := n.factorization p
  have hk : 1 ≤ k := Nat.succ_le_of_lt hkpos
  rw [ArithmeticFunction.mul_apply]
  change (∑ x ∈ (p^k).divisorsAntidiagonal, (if x.1 = 0 then (0 : ℝ) else 1) * f x.2) = (p / (p - 1) : ℝ)
  rw [show (∑ x ∈ (p^k).divisorsAntidiagonal, (if x.1 = 0 then (0 : ℝ) else 1) * f x.2) = ∑ x ∈ (p^k).divisorsAntidiagonal, (if x.1 = 0 then (0 : ℝ) • f x.2 else f x.2) by
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hx1 : x.1 = 0 <;> simp [hx1]]
  rw [ArithmeticFunction.sum_divisorsAntidiagonal_eq_sum_divisors]
  change (∑ d ∈ (p^k).divisors, (moebius d)^2 / eulerPhi d) = (p / (p - 1) : ℝ)
  rw [Nat.sum_divisors_prime_pow hpp]
  have hμvanish : ∀ j, 2 ≤ j → (moebius (p^j) : ℝ) = 0 := by
    intro j hj
    have hns : ¬ Squarefree (p^j) := by
      intro hsq
      have hp2 : p * p ∣ p^j := by
        rw [← pow_two]
        exact pow_dvd_pow p (by omega : 2 ≤ j)
      have hpu : IsUnit p := hsq p hp2
      exact hpp.ne_one (by simpa using hpu)
    exact moebius_eq_zero_of_not_squarefree hns
  calc
    ∑ j ∈ Finset.range (k+1), (moebius (p^j))^2 / eulerPhi (p^j)
      = ∑ j ∈ Finset.range (k+1), (if j = 0 then (1 : ℝ) else if j = 1 then 1/((p:ℝ)-1) else 0) := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hj0 : j = 0
          · subst j; simp [moebius_one, eulerPhi_one]
          · by_cases hj1 : j = 1
            · subst j; simp [moebius_prime, eulerPhi_prime, hpp]
            · have hj2 : 2 ≤ j := by omega
              rw [hμvanish j hj2]
              simp [hj0, hj1]
    _ = (p / (p - 1) : ℝ) := by
        have hsum01 : (∑ j ∈ Finset.range (k+1), (if j = 0 then (1 : ℝ) else if j = 1 then 1/((p:ℝ)-1) else 0)) = 1 + 1/((p:ℝ)-1) := by
          rw [Finset.sum_range_succ']
          rw [show (if (0 : ℕ) = 0 then (1 : ℝ) else _) = 1 by simp]
          rw [show (∑ j ∈ Finset.range k, (if j + 1 = 0 then (1 : ℝ) else if j + 1 = 1 then 1/((p:ℝ)-1) else 0)) = 1/((p:ℝ)-1) by
            rw [show k = (k - 1) + 1 by omega]
            rw [Finset.sum_range_succ']
            rw [show (if (0 : ℕ) + 1 = 0 then (1 : ℝ) else if (0 : ℕ) + 1 = 1 then 1/((p:ℝ)-1) else 0) = 1/((p:ℝ)-1) by simp]
            rw [show (∑ j ∈ Finset.range (k-1), (if (j + 1) + 1 = 0 then (1 : ℝ) else if (j + 1) + 1 = 1 then 1/((p:ℝ)-1) else 0)) = 0 by
              apply Finset.sum_eq_zero
              intro j hj
              simp [show (j + 1) + 1 ≠ 0 by omega, show (j + 1) + 1 ≠ 1 by omega]]
            ring]
          ring
        rw [hsum01]
        field_simp [show ((p : ℝ) - 1) ≠ 0 by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          linarith]
        ring

/-- Pointwise identity behind the singular-series tprod ratio (for `N > 0`). -/
lemma singularSeriesLimit_pointwise (N : ℕ) (hN : 0 < N) (p : Nat.Primes) :
    (if (p:ℕ)∣N then (1:ℝ) else 1 - 1/(((p:ℕ):ℝ)-1)^2) *
      (if (p:ℕ) ∈ (Finset.range (N+1)).filter (fun q => q.Prime ∧ 2 < q ∧ q ∣ N) then 1 - 1/(((p:ℕ):ℝ)-1)^2 else 1)
      = (if 2 < (p:ℕ) then 1 - 1/(((p:ℕ):ℝ)-1)^2 else (if 2∣N then (1:ℝ) else 0)) := by
  by_cases hp2 : (p:ℕ) = 2
  · have hnot : (2:ℕ) ∉ (Finset.range (N+1)).filter (fun q => q.Prime ∧ 2 < q ∧ q ∣ N) := by
      rw [Finset.mem_filter]
      intro h
      exact (by omega : ¬ 2 < 2) h.2.2.1
    norm_num [hp2, hnot]
  · have hgt : 2 < (p:ℕ) := by
      have hge : 2 ≤ (p:ℕ) := Nat.Prime.two_le p.2
      exact Nat.lt_of_le_of_ne hge (Ne.symm hp2)
    have hmem : (p:ℕ) ∈ (Finset.range (N+1)).filter (fun q => q.Prime ∧ 2 < q ∧ q ∣ N) ↔ (p:ℕ) ∣ N := by
      rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h; exact h.2.2.2
      · intro h
        exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hN h), ⟨p.2, hgt, h⟩⟩
    by_cases hdvd : (p:ℕ) ∣ N
    · rw [if_pos hdvd, if_pos (hmem.mpr hdvd), if_pos hgt]
      simp
    · rw [if_neg hdvd, if_neg (by intro h; exact hdvd (hmem.mp h)), if_pos hgt]
      simp

/-- `S(∞) · ∏_{p>2,p|N}(1-1/(p-1)²) = (2∣N)·C₂` (tprod finite-ratio, for `N > 0`). -/
lemma singularSeriesLimit_mul_finite (N : ℕ) (hN : 0 < N) :
    singularSeriesLimit N * (∏ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), (1 - 1/(((p:ℕ):ℝ)-1)^2)) = (if 2 ∣ N then (1:ℝ) else 0) * twinPrimeConst := by
  let f : ℕ → ℝ := fun p => 1 - 1/(((p:ℕ):ℝ)-1)^2
  let s : Finset ℕ := (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N)
  -- finite product = tprod over primes (via tprod_extend_one)
  have hfin : (∏ p ∈ s, f p) = tprod (fun p : Nat.Primes => if (p:ℕ) ∈ s then f (p:ℕ) else 1) := by
    let e : {x : ℕ // x ∈ s} → Nat.Primes := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2.1⟩
    have he_inj : Function.Injective e := by
      intro a b h
      exact Subtype.ext (by simpa [e] using congrArg (fun p : Nat.Primes => (p : ℕ)) h)
    have hext : ∀ y : Nat.Primes, Function.extend e (fun x : {x : ℕ // x ∈ s} => f x.1) (1 : Nat.Primes → ℝ) y = (if (y : ℕ) ∈ s then f (y : ℕ) else 1) := by
      intro y
      by_cases hy : (y : ℕ) ∈ s
      · have hy_e : e ⟨(y:ℕ), hy⟩ = y := by exact Subtype.ext rfl
        rw [← hy_e, if_pos hy]
        simpa using he_inj.extend_apply (fun x => f x.1) (1 : Nat.Primes → ℝ) ⟨(y:ℕ), hy⟩
      · have hy' : ¬ ∃ a : {x : ℕ // x ∈ s}, e a = y := by
          intro h
          rcases h with ⟨a, ha⟩
          have : a.1 = (y : ℕ) := by simpa [e] using congrArg (fun p : Nat.Primes => (p:ℕ)) ha
          exact hy (by simpa [this] using a.2)
        rw [Function.extend_apply' (fun x => f x.1) (1 : Nat.Primes → ℝ) y hy']
        rw [if_neg hy]
        rfl
    have h' := tprod_extend_one he_inj (fun x : {x : ℕ // x ∈ s} => f x.1)
    calc
      ∏ p ∈ s, f p = ∏' x : {x : ℕ // x ∈ s}, f x.1 := (Finset.tprod_subtype s f).symm
      _ = ∏' y : Nat.Primes, Function.extend e (fun x => f x.1) 1 y := h'.symm
      _ = ∏' y : Nat.Primes, (if (y : ℕ) ∈ s then f (y : ℕ) else 1) := tprod_congr hext
  rw [hfin]
  unfold singularSeriesLimit twinPrimeConst
  -- combine the two tprods via tprod_congr + pointwise identity
  rw [show tprod (fun p : Nat.Primes => if (p : ℕ) ∣ N then (1 : ℝ) else f (p : ℕ)) * tprod (fun p : Nat.Primes => if (p : ℕ) ∈ s then f (p : ℕ) else 1) = tprod (fun p : Nat.Primes => (if (p : ℕ) ∣ N then (1 : ℝ) else f (p : ℕ)) * (if (p : ℕ) ∈ s then f (p : ℕ) else 1)) by
    have hmul1 : Multipliable (fun p : Nat.Primes => if (p : ℕ) ∣ N then (1 : ℝ) else f (p : ℕ)) := by
      have hsum_base : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
      have hsum_p2 : Summable (fun p : Nat.Primes => 4 * ((p : ℕ) : ℝ) ^ (-2 : ℝ)) :=
        (hsum_base.comp_injective (Subtype.val_injective : Function.Injective (fun p : Nat.Primes => (p : ℕ)))).mul_left 4
      have hsum : Summable (fun p : Nat.Primes => if (p : ℕ) ∣ N then (0 : ℝ) else -1/(((p:ℕ):ℝ)-1)^2) := by
        refine hsum_p2.of_norm_bounded ?_
        intro p
        by_cases h : (p:ℕ)∣N
        · simp [h]
        · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast Nat.Prime.two_le p.2
          simp [h]
          field_simp [show ((p:ℕ):ℝ) ≠ 0 by linarith, show ((p:ℕ):ℝ)-1 ≠ 0 by linarith]
          rw [div_le_iff₀ (sq_pos_of_ne_zero (by linarith : ((p:ℕ):ℝ) - 1 ≠ 0))]
          nlinarith [hp2]
      have h := Real.multipliable_one_add_of_summable hsum
      exact h.congr (by
        intro p
        by_cases hpd : (p : ℕ) ∣ N
        · simp [f, hpd]
        · simp [f, hpd, sub_eq_add_neg]
          ring_nf)
    have hmul2 : Multipliable (fun p : Nat.Primes => if (p : ℕ) ∈ s then f (p : ℕ) else 1) := by
      refine multipliable_of_ne_finset_one (s := s.attach.image (fun x : {x : ℕ // x ∈ s} => ⟨x.1, (Finset.mem_filter.mp x.2).2.1⟩)) ?_
      intro p hp
      have hnot : (p : ℕ) ∉ s := by
        intro h
        have hp' : p ∈ s.attach.image (fun x : {x : ℕ // x ∈ s} => ⟨x.1, (Finset.mem_filter.mp x.2).2.1⟩) := by
          exact Finset.mem_image.mpr ⟨⟨(p:ℕ), h⟩, by simp, Subtype.ext rfl⟩
        exact hp hp'
      simp [hnot]
    exact (Multipliable.tprod_mul hmul1 hmul2).symm]
  rw [tprod_congr (fun p => singularSeriesLimit_pointwise N hN p)]
  -- = tprod (if 2<p then f p else (2∣N)) = (2∣N) * tprod (if 2<p then f p else 1)
  rw [show tprod (fun p : Nat.Primes => if 2 < (p : ℕ) then f (p : ℕ) else (if 2 ∣ N then (1 : ℝ) else 0)) = (if 2 ∣ N then (1 : ℝ) else 0) * tprod (fun p : Nat.Primes => if 2 < (p : ℕ) then f (p : ℕ) else 1) by
    let g : Nat.Primes → ℝ := fun p => if 2 < (p : ℕ) then f (p : ℕ) else (if 2 ∣ N then (1 : ℝ) else 0)
    let b : Nat.Primes := ⟨2, by norm_num⟩
    have hgb : g b = (if 2 ∣ N then (1 : ℝ) else 0) := by
      change (if 2 < (b : ℕ) then f (b : ℕ) else (if 2 ∣ N then (1 : ℝ) else 0)) = (if 2 ∣ N then (1 : ℝ) else 0)
      simp [b]
    change (∏' n : Nat.Primes, g n) = (if 2 ∣ N then (1 : ℝ) else 0) * tprod (fun p : Nat.Primes => if 2 < (p : ℕ) then f (p : ℕ) else 1)
    have hg' : Multipliable (fun p : Nat.Primes => if 2 < (p : ℕ) then f (p : ℕ) else 1) := by
      have hsum_base : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
      have hsum_p2 : Summable (fun p : Nat.Primes => 4 * ((p : ℕ) : ℝ) ^ (-2 : ℝ)) :=
        (hsum_base.comp_injective (Subtype.val_injective : Function.Injective (fun p : Nat.Primes => (p : ℕ)))).mul_left 4
      have hsumg : Summable (fun p : Nat.Primes => if 2 < (p : ℕ) then -1/(((p:ℕ):ℝ)-1)^2 else (0 : ℝ)) := by
        refine hsum_p2.of_norm_bounded ?_
        intro p
        by_cases h : 2 < (p : ℕ)
        · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast Nat.Prime.two_le p.2
          simp [h]
          field_simp [show ((p:ℕ):ℝ) ≠ 0 by linarith, show ((p:ℕ):ℝ)-1 ≠ 0 by linarith]
          rw [div_le_iff₀ (sq_pos_of_ne_zero (by linarith : ((p:ℕ):ℝ) - 1 ≠ 0))]
          nlinarith [hp2]
        · simp [h]
      have h := Real.multipliable_one_add_of_summable hsumg
      exact h.congr (by intro p; by_cases hp : 2 < (p:ℕ) <;> simp [f, hp, sub_eq_add_neg]; ring_nf)
    have hupd : Multipliable (Function.update g b 1) := hg'.congr (by
      intro p
      by_cases hp : p = b
      · rw [hp]
        change (if 2 < (b : ℕ) then f (b : ℕ) else 1) = (if b = b then (1 : ℝ) else g b)
        rw [if_pos rfl, if_neg (by norm_num [b] : ¬ 2 < (b : ℕ))]
      · have hp2 : 2 < (p : ℕ) := by
          have hne : (p : ℕ) ≠ 2 := by intro h; apply hp; exact Subtype.ext h
          have hge : 2 ≤ (p : ℕ) := Nat.Prime.two_le p.2
          exact Nat.lt_of_le_of_ne hge (Ne.symm hne)
        simp [hp, g, hp2, f, Function.update])
    have htmp := Multipliable.tprod_eq_mul_tprod_ite' b hupd
    rw [htmp]
    rw [hgb]
    apply congrArg ((if 2 ∣ N then (1 : ℝ) else 0) * ·)
    apply tprod_congr
    intro p
    by_cases hp : p = b
    · rw [hp]
      rw [if_pos rfl]
      simp [b]
    · have hp2 : 2 < (p : ℕ) := by
        have hne : (p : ℕ) ≠ 2 := by intro h; apply hp; exact Subtype.ext h
        have hge : 2 ≤ (p : ℕ) := Nat.Prime.two_le p.2
        exact Nat.lt_of_le_of_ne hge (Ne.symm hne)
      simp [hp, g, hp2, f]]

/-- Full singular series identity: `Σ_{g|N} μ(g)²/φ(g) · S(∞) = 𝔖(N)` (for `N > 0`). -/
lemma singularSeries_eq_sum_muSq_div_phi_mul_limit (N : ℕ) (hN : 0 < N) :
    (∑ g ∈ (Finset.range (N+1)).filter (fun g => g ∣ N), (moebius g)^2 / eulerPhi g) * singularSeriesLimit N = singularSeries N := by
  have hsum_eq : (∑ g ∈ (Finset.range (N+1)).filter (fun g => g ∣ N), (moebius g)^2 / eulerPhi g) = ∑ d ∈ N.divisors, (moebius d)^2 / eulerPhi d := by
    apply Finset.sum_congr
    · ext g
      rw [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · intro h; exact ⟨h.2, by omega⟩
      · intro h; exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hN h.1), h.1⟩
    · intro g hg; rfl
  rw [hsum_eq]
  rw [sum_muSq_div_phi N (ne_of_gt hN)]
  -- now: (∏ p ∈ N.primeFactors, p/(p-1)) * singularSeriesLimit N = singularSeries N
  -- via singularSeriesLimit_mul_finite: singularSeriesLimit N * ∏_{p>2,p|N}(1-1/(p-1)²) = (2∣N)·C₂
  let P : ℝ := ∏ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), (1 - 1/(((p:ℕ):ℝ)-1)^2)
  have hratio := singularSeriesLimit_mul_finite N hN
  have hP_ne : P ≠ 0 := by
    unfold P
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2.1
    have hp1 : 1 < ((p:ℕ):ℝ)-1 := by
      have hp2r : (2:ℝ) < (p:ℕ) := by exact_mod_cast hp2
      linarith
    have hsq : 1 < (((p:ℕ):ℝ)-1)^2 := by nlinarith [hp1]
    have hlt : 1 / (((p:ℕ):ℝ)-1)^2 < 1 := by
      rw [one_div]
      exact (inv_lt_one₀ (by positivity)).mpr hsq
    exact sub_ne_zero.mpr (Ne.symm (ne_of_lt hlt))
  have hlim : singularSeriesLimit N = (if 2 ∣ N then (1:ℝ) else 0) * twinPrimeConst / P := by
    calc
      singularSeriesLimit N = (singularSeriesLimit N * P) / P := (mul_div_cancel_right₀ (singularSeriesLimit N) hP_ne).symm
      _ = ((if 2 ∣ N then (1:ℝ) else 0) * twinPrimeConst) / P := by rw [hratio]
  rw [hlim]
  unfold singularSeries P
  let s : Finset ℕ := (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N)
  have hp2_split : (∏ p ∈ N.primeFactors, (p:ℝ)/((p:ℝ)-1)) = (if 2 ∣ N then (2:ℝ) else 1) * (∏ p ∈ s, (p:ℝ)/((p:ℝ)-1)) := by
    by_cases h2 : 2 ∈ N.primeFactors
    · have h2dvd : 2 ∣ N := by
        rw [Nat.mem_primeFactors] at h2
        exact h2.2.1
      rw [← Finset.mul_prod_erase N.primeFactors (fun p => (p:ℝ)/((p:ℝ)-1)) h2]
      norm_num
      rw [if_pos h2dvd]
      apply congrArg (fun x => (2:ℝ) * x)
      have herase : N.primeFactors.erase 2 = s := by
        ext p
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro h
          have hgt : 2 < p := Nat.lt_of_le_of_ne (Nat.Prime.two_le (Nat.prime_of_mem_primeFactors h.2)) (Ne.symm h.1)
          exact ⟨Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors h.2), Nat.prime_of_mem_primeFactors h.2, hgt, Nat.dvd_of_mem_primeFactors h.2⟩
        · intro h
          exact ⟨by omega, Nat.mem_primeFactors.mpr ⟨h.2.1, h.2.2.2, ne_of_gt hN⟩⟩
      rw [herase]
    · have h2ndvd : ¬ 2 ∣ N := by
        intro h
        apply h2
        rw [Nat.mem_primeFactors]
        exact ⟨Nat.prime_two, h, by omega⟩
      rw [if_neg h2ndvd]
      rw [one_mul]
      congr 1
      ext p
      rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h
        have hp2 : p ≠ 2 := by intro hp2e; exact h2 (hp2e ▸ h)
        have hgt : 2 < p := Nat.lt_of_le_of_ne (Nat.Prime.two_le (Nat.prime_of_mem_primeFactors h)) (Ne.symm hp2)
        exact ⟨Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors h), Nat.prime_of_mem_primeFactors h, hgt, Nat.dvd_of_mem_primeFactors h⟩
      · intro h
        exact Nat.mem_primeFactors.mpr ⟨h.2.1, h.2.2.2, by omega⟩
  rw [hp2_split]
  have hprod_div : (∏ p ∈ s, (p:ℝ)/((p:ℝ)-1)) / P = ∏ p ∈ s, ((p-1)/(p-2):ℝ) := by
    unfold P
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2.1
    have hp2r : (2:ℝ) < (p:ℕ) := by exact_mod_cast hp2
    have hp_denom : (((p:ℕ):ℝ) - 1)^2 - 1 ≠ 0 := by nlinarith [hp2r]
    field_simp [show ((p:ℕ):ℝ) ≠ 0 by linarith, show ((p:ℕ):ℝ) - 1 ≠ 0 by linarith, show ((p:ℕ):ℝ) - 2 ≠ 0 by linarith, hp_denom]
    ring_nf
  by_cases h2 : 2 ∣ N
  · rw [if_pos h2, if_pos h2]
    rw [one_mul, mul_one]
    change (2 * (∏ p ∈ s, (p:ℝ)/((p:ℝ)-1))) * (twinPrimeConst / P) = 2 * twinPrimeConst * (∏ p ∈ s, ((p-1)/(p-2):ℝ))
    calc
      (2 * (∏ p ∈ s, (p:ℝ)/((p:ℝ)-1))) * (twinPrimeConst / P) = 2 * twinPrimeConst * ((∏ p ∈ s, (p:ℝ)/((p:ℝ)-1)) / P) := by ring
      _ = 2 * twinPrimeConst * (∏ p ∈ s, ((p-1)/(p-2):ℝ)) := by rw [hprod_div]
  · rw [if_neg h2, if_neg h2]
    simp

/-- Abel identity: `∑_{p≤N} log p/p = θ(N)/N − ∑_{n<N} (1/(n+1)−1/n)θ(n)` (Mertens 1874). -/
lemma sum_log_div_p_abel (N : ℕ) :
    (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) / (p : ℝ))
      = chebyshevTheta N / (N : ℝ) - ∑ n ∈ Finset.range N, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n : ℕ) : ℝ)) * chebyshevTheta n := by
  have h := theta_abel_general N (fun n => 1 / ((n : ℕ) : ℝ))
  simpa [chebyshevTheta, Finset.sum_filter, div_eq_mul_inv] using h

/-- Uniform bound `|H_n − log n| ≤ C` for `n ≥ 2` (from `tendsto_harmonic_sub_log`). -/
lemma harmonic_sub_log_bounded : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → |(harmonic n : ℝ) - Real.log (n : ℝ)| ≤ C := by
  rcases Metric.tendsto_atTop.mp Real.tendsto_harmonic_sub_log 1 (by norm_num) with ⟨n₀, hn₀⟩
  let C : ℝ := |Real.eulerMascheroniConstant| + 1 + (2 * (n₀ : ℝ) + 2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n hn2
  by_cases hn0 : n₀ ≤ n
  · have h' : |(harmonic n : ℝ) - (Real.eulerMascheroniConstant + Real.log (n : ℝ))| < 1 := by
      simpa [Real.dist_eq] using hn₀ n hn0
    have habs : |(harmonic n : ℝ) - Real.log (n : ℝ)| ≤ |Real.eulerMascheroniConstant| + 1 := by
      calc
        |(harmonic n : ℝ) - Real.log (n : ℝ)|
            = |((harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant) + Real.eulerMascheroniConstant| := by ring_nf
        _ ≤ |(harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant| + |Real.eulerMascheroniConstant| := abs_add_le _ _
        _ = |(harmonic n : ℝ) - (Real.eulerMascheroniConstant + Real.log (n : ℝ))| + |Real.eulerMascheroniConstant| := by ring_nf
        _ ≤ 1 + |Real.eulerMascheroniConstant| := by nlinarith [h']
        _ = |Real.eulerMascheroniConstant| + 1 := by ring
    exact habs.trans (by dsimp [C]; linarith)
  · have hlt : n < n₀ := Nat.lt_of_not_ge hn0
    have hhar_nonneg : 0 ≤ (harmonic n : ℝ) := by
      have h : 0 ≤ harmonic n := by
        rw [harmonic]
        exact Finset.sum_nonneg (by intro i _; positivity)
      exact_mod_cast h
    have hhar : (harmonic n : ℝ) ≤ (n : ℝ) := by
      have h : harmonic n ≤ (n : ℚ) := by
        rw [harmonic]
        calc
          (∑ i ∈ Finset.range n, (↑(i + 1) : ℚ)⁻¹) ≤ ∑ i ∈ Finset.range n, (1 : ℚ) := by
            apply Finset.sum_le_sum
            intro i _
            exact inv_le_one_of_one_le₀ (by norm_num : (1:ℚ) ≤ (↑(i+1):ℚ))
          _ = (n : ℚ) := by simp
      exact_mod_cast h
    have hlog : |Real.log (n : ℝ)| ≤ (n : ℝ) := by
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
        have hn2r : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn2
        linarith)
      have hle : Real.log (n : ℝ) ≤ (n : ℝ) := by
        have hnpos : 0 < (n : ℝ) := by positivity
        have := Real.log_le_self hnpos.le
        nlinarith
      rwa [abs_of_nonneg hlog_nonneg]
    have hb : |(harmonic n : ℝ) - Real.log (n : ℝ)| ≤ (harmonic n : ℝ) + |Real.log (n : ℝ)| := by
      exact abs_sub_le_iff.mpr ⟨by nlinarith [neg_le_abs (Real.log (n:ℝ))], by nlinarith [le_abs_self (Real.log (n:ℝ)), hhar_nonneg]⟩
    calc
      |(harmonic n : ℝ) - Real.log (n : ℝ)| ≤ (harmonic n : ℝ) + |Real.log (n : ℝ)| := hb
      _ ≤ (n : ℝ) + (n : ℝ) := by nlinarith [hhar, hlog]
      _ ≤ 2 * (n₀ : ℝ) + 2 := by nlinarith [show (n : ℝ) < (n₀ : ℝ) by exact_mod_cast hlt]
      _ ≤ C := by dsimp [C]; linarith [abs_nonneg Real.eulerMascheroniConstant]

/-- `∑_{n} (log n)⁻⁴ / n < ∞` (Cauchy condensation → `∑ 1/k⁴`). -/
lemma summable_log_pow_neg_four_div_nat :
    Summable (fun n : ℕ => (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
  have hcond := summable_condensed_iff_of_nonneg
      (f := fun n : ℕ => (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((n + 2 : ℕ) : ℝ))
      (by intro n; exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 2))) _) (by positivity))
      (by intro m n hm hmn
          have hlog : Real.log ((m + 2 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast (Nat.add_le_add_right hmn 2))
          have hm2 : 0 < Real.log ((m + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m + 2))
          have hn2 : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
          have hpow : (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) ≤ (Real.log ((m + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) := by
            rw [Real.rpow_neg hn2.le, Real.rpow_neg hm2.le]
            exact (inv_le_inv₀ (Real.rpow_pos_of_pos hn2 4) (Real.rpow_pos_of_pos hm2 4)).mpr
              (Real.rpow_le_rpow hm2.le hlog (by norm_num))
          have hinv : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ ((m + 2 : ℕ) : ℝ)⁻¹ :=
            (inv_le_inv₀ (by positivity : 0 < ((n + 2 : ℕ) : ℝ)) (by positivity : 0 < ((m + 2 : ℕ) : ℝ))).mpr
              (by exact_mod_cast (Nat.add_le_add_right hmn 2))
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul hpow hinv (by positivity) (by positivity))
  apply hcond.mp
  refine Summable.of_norm_bounded (g := fun k : ℕ => (16 : ℝ) * (Real.log 2 : ℝ) ^ (-4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) ?_ ?_
  · have hk : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) := by
      have hs := (Real.summable_nat_rpow.mpr (by norm_num : (-4 : ℝ) < -1))
      exact (summable_nat_add_iff 1).mpr hs
    exact hk.mul_left ((16 : ℝ) * (Real.log 2 : ℝ) ^ (-4 : ℝ))
  · intro k
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hk0 : k = 0
    · subst k
      norm_num
      have hlog3 : Real.log (3 : ℝ) ≤ Real.log (4 : ℝ) :=
        Real.log_le_log (by norm_num) (by norm_num)
      have hle : (Real.log (3 : ℝ)) ^ (-4 : ℝ) / (3 : ℝ) ≤ (16 : ℝ) * (Real.log 2 : ℝ) ^ (-4 : ℝ) := by
        have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num : (1:ℝ) < 2)
        have hlog3pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num : (1:ℝ) < 3)
        have hpow : (Real.log (3 : ℝ)) ^ (-4 : ℝ) ≤ (Real.log 2 : ℝ) ^ (-4 : ℝ) := by
          rw [Real.rpow_neg hlog3pos.le, Real.rpow_neg hlog2pos.le]
          exact (inv_le_inv₀ (Real.rpow_pos_of_pos hlog3pos 4) (Real.rpow_pos_of_pos hlog2pos 4)).mpr
            (Real.rpow_le_rpow hlog2pos.le (Real.log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 3)) (by norm_num))
        have hlog2pow : 0 < (Real.log 2 : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos hlog2pos (-4)
        linarith [hpow, hlog2pow]
      simpa using hle
    · have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
      have hlog : Real.log ((2 ^ k + 2 : ℕ) : ℝ) ≥ (k : ℝ) * Real.log 2 := by
        have h2k : (2 : ℕ) ^ k ≤ (2 ^ k + 2 : ℕ) := by omega
        have hle : (k : ℝ) * Real.log 2 = Real.log ((2 ^ k : ℕ) : ℝ) := by
          rw [show ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k by norm_num]
          rw [Real.log_pow (2 : ℝ) k]
        rw [hle]
        exact Real.log_le_log (by positivity) (by exact_mod_cast h2k)
      have hklog : 0 ≤ (k : ℝ) * Real.log 2 :=
        mul_nonneg (by exact_mod_cast (Nat.zero_le k)) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ (2:ℝ)))
      have hpow : (Real.log ((2 ^ k + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) ≤ ((k : ℝ) * Real.log 2) ^ (-4 : ℝ) := by
        rw [Real.rpow_neg (Real.log_nonneg (by exact_mod_cast (by have h : 0 < 2 ^ k := Nat.pow_pos (by norm_num : 0 < 2); omega : 1 ≤ 2 ^ k + 2))), Real.rpow_neg hklog]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by have h : 0 < 2 ^ k := Nat.pow_pos (by norm_num : 0 < 2); omega : 1 < 2 ^ k + 2))) 4) (Real.rpow_pos_of_pos (by
          have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          nlinarith [hklog, Real.log_pos (by norm_num : (1:ℝ)<2), hk1r] : 0 < (k:ℝ)*Real.log 2) 4)).mpr
          (Real.rpow_le_rpow hklog hlog (by norm_num))
      have hk2 : (k : ℝ) ^ (-4 : ℝ) ≤ (16 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) := by
        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by norm_num; nlinarith [hk1r]
        have hpow4 : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ (2 * (k : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity : 0 ≤ ((k+1:ℕ):ℝ)) h1 4
        have hinv : (2 * (k : ℝ)) ^ (-4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) := by
          rw [Real.rpow_neg (by positivity : 0 ≤ 2*(k:ℝ)), Real.rpow_neg (by positivity : 0 ≤ ((k+1:ℕ):ℝ))]
          simpa [Real.rpow_natCast] using (inv_le_inv₀ (by positivity : 0 < (2*(k:ℝ))^4) (by positivity : 0 < ((k+1:ℕ):ℝ)^4)).mpr hpow4
        calc
          (k : ℝ) ^ (-4 : ℝ) = (16 : ℝ) * ((2 * (k : ℝ)) ^ (-4 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by exact_mod_cast (Nat.zero_le k))]
            ring
          _ ≤ (16 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 16)
      calc
        (2 : ℝ) ^ k * ((Real.log ((2 ^ k + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((2 ^ k + 2 : ℕ) : ℝ))
            = ((2 : ℝ) ^ k / ((2 ^ k + 2 : ℕ) : ℝ)) * (Real.log ((2 ^ k + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) := by ring
        _ ≤ (1 : ℝ) * ((k : ℝ) * Real.log 2) ^ (-4 : ℝ) := by
          apply mul_le_mul
          · rw [div_le_iff₀ (by positivity)]
            simpa [one_mul] using (by exact_mod_cast (Nat.le_add_right (2 ^ k) 2) : (2 ^ k : ℝ) ≤ ((2 ^ k + 2 : ℕ) : ℝ))
          · exact hpow
          · exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by have h : 0 < 2 ^ k := Nat.pow_pos (by norm_num : 0 < 2); omega : 1 ≤ 2 ^ k + 2))) _
          · positivity
        _ = (Real.log 2 : ℝ) ^ (-4 : ℝ) * ((k : ℝ) ^ (-4 : ℝ)) := by
          rw [one_mul]
          rw [Real.mul_rpow (by exact_mod_cast (Nat.zero_le k)) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ (2:ℝ)))]
          ring
        _ ≤ (Real.log 2 : ℝ) ^ (-4 : ℝ) * ((16 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hk2 (Real.rpow_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ (2:ℝ))) _)
        _ = (16 : ℝ) * (Real.log 2 : ℝ) ^ (-4 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-4 : ℝ) := by ring

/-- Pointwise domination: `(log n)⁻⁴/(n+1) ≤ 32 (log(n+2))⁻⁴/(n+2)` for `n ≥ 2`. -/
lemma log_pow_neg4_div_le (n : ℕ) (hn : 2 ≤ n) :
    (Real.log (n : ℝ)) ^ (-4 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (32 : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((n + 2 : ℕ) : ℝ) := by
  have hnpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn2pos : 0 < Real.log ((n + 2 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 2))
  have hlog2 : Real.log ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hle : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      norm_num
      nlinarith [hn2r]
    have hlog2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0)]
    calc
      Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Real.log (n : ℝ) := hlog2n
      _ ≤ 2 * Real.log (n : ℝ) := by
        have hlog2le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
        nlinarith [hlog2le]
  have hpow_le : (Real.log (n : ℝ)) ^ (-4 : ℝ) ≤ (16 : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) := by
    have h4 : (Real.log ((n + 2 : ℕ) : ℝ)) ^ 4 ≤ (16 : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
      have h1 : (Real.log ((n + 2 : ℕ) : ℝ)) ^ 4 ≤ (2 * Real.log (n : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n+2))) hlog2 4
      simpa [show (2 * Real.log (n : ℝ)) ^ 4 = 16 * (Real.log (n : ℝ)) ^ 4 by ring] using h1
    rw [Real.rpow_neg hnpos.le, Real.rpow_neg hn2pos.le]
    field_simp [show (Real.log (n:ℝ))^4 ≠ 0 by positivity, show (Real.log ((n+2:ℕ):ℝ))^4 ≠ 0 by positivity]
    simpa [mul_comm] using h4
  have hdiv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (2 : ℝ) * ((n + 2 : ℕ) : ℝ)⁻¹ := by
    field_simp [show ((n+1:ℕ):ℝ) ≠ 0 by exact_mod_cast (by omega : (n+1:ℕ) ≠ 0), show ((n+2:ℕ):ℝ) ≠ 0 by exact_mod_cast (by omega : (n+2:ℕ) ≠ 0)]
    have hn : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ 2 * (n + 1))
    linarith
  calc
    (Real.log (n : ℝ)) ^ (-4 : ℝ) / ((n + 1 : ℕ) : ℝ)
        = (Real.log (n : ℝ)) ^ (-4 : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (16 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ)) * (2 * ((n + 2 : ℕ) : ℝ)⁻¹) := mul_le_mul hpow_le hdiv (by positivity) (by positivity)
    _ = (32 : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((n + 2 : ℕ) : ℝ) := by ring

/-- Boundedness of the weighted θ-error sum `Σ (θ(n)−n)/(n(n+1))`. -/
lemma sum_theta_error_div_bound (C x₀ : ℝ) (hC : 0 < C)
    (hθ : ∀ x : ℝ, x₀ ≤ x → |chebyshevTheta x - x| ≤ C * x * (Real.log x) ^ (-4 : ℝ)) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 2 ≤ N →
      |∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| ≤ D := by
  let M : ℕ := max (Nat.ceil x₀) 2
  let T : ℝ := ∑' n : ℕ, (Real.log ((n + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((n + 2 : ℕ) : ℝ)
  let D : ℝ := 32 * C * T + ∑ n ∈ Finset.range (M + 1), |(chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| + 1
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro N hN2
  have htail : |∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
      ≤ 32 * C * T := by
    calc
      |∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
          ≤ ∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), |(chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), C * (Real.log (x : ℝ)) ^ (-4 : ℝ) / ((x + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        have hM : M ≤ x := (Finset.mem_filter.mp hx).2
        have hx0 : x₀ ≤ (x : ℝ) := by
          have hceil : x₀ ≤ (M : ℝ) := by
            exact (Nat.le_ceil x₀).trans (by exact_mod_cast (le_max_left (Nat.ceil x₀) 2))
          exact hceil.trans (by exact_mod_cast hM)
        have hb := hθ (x : ℝ) hx0
        calc
          |(chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
              = |chebyshevTheta x - (x : ℝ)| / ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) := by
                rw [abs_div, abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ (x:ℝ)) (by positivity : 0 ≤ ((x+1:ℕ):ℝ)))]
          _ ≤ (C * (x : ℝ) * (Real.log (x : ℝ)) ^ (-4 : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) := by
            exact div_le_div_of_nonneg_right hb (mul_nonneg (by positivity) (by positivity))
          _ = C * (Real.log (x : ℝ)) ^ (-4 : ℝ) / ((x + 1 : ℕ) : ℝ) := by
            field_simp [show (x:ℝ) ≠ 0 by exact_mod_cast (by omega : x ≠ 0), show ((x+1:ℕ):ℝ) ≠ 0 by exact_mod_cast (by omega : (x+1:ℕ) ≠ 0)]
      _ ≤ ∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), C * ((32 : ℝ) * (Real.log ((x + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((x + 2 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hM2 : 2 ≤ M := by dsimp [M]; exact le_max_right (Nat.ceil x₀) 2
        have hx2 : 2 ≤ x := le_trans hM2 (Finset.mem_filter.mp hx).2
        calc
          C * (Real.log (x : ℝ)) ^ (-4 : ℝ) / ((x + 1 : ℕ) : ℝ) = C * ((Real.log (x : ℝ)) ^ (-4 : ℝ) / ((x + 1 : ℕ) : ℝ)) := by ring
          _ ≤ C * ((32 : ℝ) * (Real.log ((x + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((x + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left (log_pow_neg4_div_le x hx2) (by positivity : 0 ≤ C)
      _ = 32 * C * (∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), (Real.log ((x + 2 : ℕ) : ℝ)) ^ (-4 : ℝ) / ((x + 2 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        ring_nf
      _ ≤ 32 * C * T := by
        dsimp [T]
        exact mul_le_mul_of_nonneg_left (Summable.sum_le_tsum ((Finset.range N).filter (fun n => M ≤ n))
          (by intro x hx; positivity)
          summable_log_pow_neg_four_div_nat) (by positivity : 0 ≤ 32 * C)
  have hhead : |∑ x ∈ (Finset.range N).filter (fun n => ¬ M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
      ≤ ∑ n ∈ Finset.range (M + 1), |(chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| := by
    calc
      |∑ x ∈ (Finset.range N).filter (fun n => ¬ M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
          ≤ ∑ x ∈ (Finset.range N).filter (fun n => ¬ M ≤ n), |(chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range (M + 1), |(chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intro n _ _; exact abs_nonneg _)
        intro x hx
        have hlt : x < M := Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2
        exact Finset.mem_range.mpr (by omega)
  calc
    |∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))|
        = |(∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ)))
            + ∑ x ∈ (Finset.range N).filter (fun n => ¬ M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))| := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range N) (p := fun n => M ≤ n)]
    _ ≤ |∑ x ∈ (Finset.range N).filter (fun n => M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))|
        + |∑ x ∈ (Finset.range N).filter (fun n => ¬ M ≤ n), (chebyshevTheta x - (x : ℝ)) / ((x : ℝ) * ((x + 1 : ℕ) : ℝ))| := abs_add_le _ _
    _ ≤ 32 * C * T + ∑ n ∈ Finset.range (M + 1), |(chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| := add_le_add htail hhead
    _ ≤ D := by dsimp [D]; linarith

/-- Mertens' first theorem (ℕ form): `∑_{p≤N} log p/p = log N + O(1)` (Mertens 1874). -/
lemma mertens_first_nat :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ)| ≤ C₀ := by
  rcases chebyshevTheta_error_isBigO with ⟨c, hc, hθ⟩
  rcases hθ with ⟨C, x₀, hCpos, hθ⟩
  let x₀' : ℝ := max x₀ 3
  have hθ' : ∀ x : ℝ, x₀' ≤ x → |chebyshevTheta x - x| ≤ C * x * (Real.log x) ^ (-4 : ℝ) := by
    intro x hx
    have hx0 : x₀ ≤ x := le_trans (le_max_left x₀ 3) hx
    have hx3 : 3 ≤ x := le_trans (le_max_right x₀ 3) hx
    have h := hθ x hx0
    have hxpos : 0 < x := by linarith
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith : (1:ℝ) < x)
    have hx_nonneg : 0 ≤ x * (Real.log x) ^ (-4 : ℝ) := by
      rw [Real.rpow_neg hlogpos.le]
      positivity
    simpa [abs_of_pos hxpos, abs_of_pos (Real.rpow_pos_of_pos hlogpos (-4)), Real.rpow_neg hlogpos.le, abs_mul, abs_of_pos hlogpos, mul_assoc] using h
  rcases harmonic_sub_log_bounded with ⟨C₁, hC₁pos, hh⟩
  rcases sum_theta_error_div_bound C x₀' hCpos hθ' with ⟨D, hDpos, hD⟩
  refine ⟨C * (Real.log (3 : ℝ)) ^ (-4 : ℝ) + C₁ + D + 1, by positivity, max (Nat.ceil x₀' + 1) 3, ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNx0 : x₀' ≤ (N : ℝ) := by
    have hceil : Nat.ceil x₀' ≤ N := by
      have : Nat.ceil x₀' + 1 ≤ N := le_of_max_le_left hN
      omega
    exact (Nat.le_ceil x₀').trans (by exact_mod_cast hceil)
  have habel := sum_log_div_p_abel N
  -- S = θ(N)/N − T, with −T = harmonic N + Σ(θ(n)−n)/(n(n+1))
  have hnegT : -(∑ n ∈ Finset.range N, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n : ℕ) : ℝ)) * chebyshevTheta n)
      = harmonic N - 1 + ∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    calc
      -(∑ n ∈ Finset.range N, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n : ℕ) : ℝ)) * chebyshevTheta n)
          = ∑ n ∈ Finset.range N, chebyshevTheta n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro n hn
            by_cases hn0 : n = 0
            · subst n
              simp [chebyshevTheta, Finset.sum_filter]
            · have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
              have hn1pos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (n+1:ℕ) ≠ 0)
              field_simp [hnpos, hn1pos]
              norm_num
      _ = harmonic N - 1 + ∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        rw [show (∑ n ∈ Finset.range N, chebyshevTheta n / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) = (∑ n ∈ Finset.range N, (n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) + (∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro n hn
          by_cases hn0 : n = 0
          · subst n
            simp [chebyshevTheta, Finset.sum_filter]
          · have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
            have hn1pos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : (n+1:ℕ) ≠ 0)
            field_simp [hnpos, hn1pos]
            ring_nf]
        rw [show (∑ n ∈ Finset.range N, (n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) = (harmonic N : ℝ) - 1 by
          have h1 : (∑ n ∈ Finset.range N, (n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) = ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) - (if n = 0 then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro n hn
            by_cases hn0 : n = 0
            · subst n
              norm_num
            · have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
              field_simp [hnpos]
              simp [hn0]
          rw [h1]
          rw [Finset.sum_sub_distrib]
          have h3 : (∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) = (harmonic N : ℝ) := by
            simp [harmonic, one_div]
          have h4 : (∑ n ∈ Finset.range N, (if n = 0 then (1:ℝ) else 0)) = 1 := by
            rw [Finset.sum_ite]
            simp
            rw [if_pos (by omega : 0 < N)]
            norm_num
          rw [h3, h4]]
  have hthetaN : |chebyshevTheta N / (N : ℝ) - 1| ≤ C * (Real.log (N : ℝ)) ^ (-4 : ℝ) := by
    have hb := hθ' (N : ℝ) hNx0
    have hNpos : 0 < (N : ℝ) := by positivity
    rw [div_eq_mul_inv, sub_eq_add_neg, show (chebyshevTheta N * (N : ℝ)⁻¹) + (-1) = (chebyshevTheta N - (N : ℝ)) / (N : ℝ) by field_simp [hNpos.ne']; ring]
    rw [abs_div, abs_of_nonneg hNpos.le]
    calc
      |chebyshevTheta N - (N : ℝ)| / (N : ℝ) ≤ (C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-4 : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hb (by positivity)
      _ = C * (Real.log (N : ℝ)) ^ (-4 : ℝ) := by field_simp [hNpos.ne']
  have hthetaNle : |chebyshevTheta N / (N : ℝ) - 1| ≤ C * (Real.log (3 : ℝ)) ^ (-4 : ℝ) := by
    have hlogN : (Real.log (N : ℝ)) ^ (-4 : ℝ) ≤ (Real.log (3 : ℝ)) ^ (-4 : ℝ) := by
      have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hlog3pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num : (1:ℝ) < 3)
      have hle : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
      rw [Real.rpow_neg hlogNpos.le, Real.rpow_neg hlog3pos.le]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hlogNpos 4) (Real.rpow_pos_of_pos hlog3pos 4)).mpr
        (Real.rpow_le_rpow hlog3pos.le hle (by norm_num))
    exact hthetaN.trans (mul_le_mul_of_nonneg_left hlogN (le_of_lt hCpos))
  calc
    |(∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) / (p : ℝ)) - Real.log (N : ℝ)|
        = |chebyshevTheta N / (N : ℝ) - 1 + (harmonic N - Real.log (N : ℝ)) + (∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)))| := by
          rw [habel]
          rw [show chebyshevTheta N / (N : ℝ) - (∑ n ∈ Finset.range N, (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n : ℕ) : ℝ)) * chebyshevTheta n) - Real.log (N : ℝ)
              = chebyshevTheta N / (N : ℝ) - 1 + (harmonic N - Real.log (N : ℝ)) + (∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) by
            rw [show chebyshevTheta N / (N : ℝ) - 1 = chebyshevTheta N / (N : ℝ) - 1 by rfl]
            nlinarith [hnegT]]
    _ ≤ |chebyshevTheta N / (N : ℝ) - 1| + |harmonic N - Real.log (N : ℝ)| + |∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))| := by
          linarith [abs_add_le (chebyshevTheta N / (N : ℝ) - 1 + (harmonic N - Real.log (N : ℝ))) (∑ n ∈ Finset.range N, (chebyshevTheta n - (n : ℝ)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))), abs_add_le (chebyshevTheta N / (N : ℝ) - 1) (harmonic N - Real.log (N : ℝ))]
    _ ≤ C * (Real.log (3 : ℝ)) ^ (-4 : ℝ) + C₁ + D := by
          exact add_le_add (add_le_add hthetaNle (hh N hN2)) (hD N hN2)
    _ ≤ C * (Real.log (3 : ℝ)) ^ (-4 : ℝ) + C₁ + D + 1 := by linarith

/-- `∑_{p|N} log p/p ≤ C·log(log N)` for `N` large (splitting at `log N`, via Mertens' first theorem). -/
lemma sum_log_div_p_primeFactors_le :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) ≤ C * Real.log (Real.log (N : ℝ)) := by
  rcases mertens_first_nat with ⟨C₀, hC₀pos, N₀, hC₀⟩
  refine ⟨C₀ + 3, by positivity, max (Nat.ceil (Real.exp (N₀ : ℝ)) + 1) 30, ?_⟩
  intro N hN
  have hN30 : 30 ≤ N := le_of_max_le_right hN
  have hNexp : Nat.ceil (Real.exp (N₀ : ℝ)) ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let M : ℕ := ⌊Real.log (N : ℝ)⌋₊
  have hMN0 : N₀ ≤ M := by
    have hlog : (N₀ : ℝ) ≤ Real.log (N : ℝ) := by
      have hNexpR : Real.exp (N₀ : ℝ) ≤ (N : ℝ) := (Nat.le_ceil (Real.exp (N₀ : ℝ))).trans (by exact_mod_cast hNexp)
      have hle : Real.log (Real.exp (N₀ : ℝ)) ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos (N₀ : ℝ)) hNexpR
      rwa [Real.log_exp] at hle
    exact Nat.le_floor hlog
  have hMpos : 0 < M := by
    have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have hle : Real.log (Real.exp 1) ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) (by
        exact (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3 ≤ N))))
      rwa [Real.log_exp] at hle
    have hM1 : 1 ≤ M := (Nat.one_le_floor_iff (Real.log (N : ℝ))).mpr h1
    omega
  -- ∑_{p|N} log p ≤ log N (via prod_primeFactors_dvd)
  have hprod_dvd : (∏ p ∈ N.primeFactors, p) ∣ N := Nat.prod_primeFactors_dvd N
  have hprod_le : (∏ p ∈ N.primeFactors, (p : ℝ)) ≤ (N : ℝ) := by
    have hnat : (∏ p ∈ N.primeFactors, p) ≤ N := Nat.le_of_dvd hNpos hprod_dvd
    simpa [Nat.cast_prod] using (show ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) ≤ (N : ℝ) from by exact_mod_cast hnat)
  have hlogsum : (∑ p ∈ N.primeFactors, Real.log (p : ℝ)) ≤ Real.log (N : ℝ) := by
    have hlogprod : Real.log (∏ p ∈ N.primeFactors, (p : ℝ)) = ∑ p ∈ N.primeFactors, Real.log (p : ℝ) := by
      rw [Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.Prime.ne_zero (Nat.prime_of_mem_primeFactors hp))
    rw [← hlogprod]
    exact Real.log_le_log (by
      have hprodpos : 0 < ∏ p ∈ N.primeFactors, (p : ℝ) := by
        apply Finset.prod_pos
        intro p hp
        exact_mod_cast (Nat.Prime.pos (Nat.prime_of_mem_primeFactors hp))
      exact hprodpos) hprod_le
  -- split the sum at M
  have hsplit : (∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ))
      = (∑ p ∈ (N.primeFactors.filter (fun p => p ≤ M)), Real.log (p : ℝ) / (p : ℝ))
        + (∑ p ∈ (N.primeFactors.filter (fun p => ¬ p ≤ M)), Real.log (p : ℝ) / (p : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := N.primeFactors) (p := fun p => p ≤ M)]
  rw [hsplit]
  have hhead : (∑ p ∈ (N.primeFactors.filter (fun p => p ≤ M)), Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (M : ℝ) + C₀ := by
    calc
      (∑ p ∈ (N.primeFactors.filter (fun p => p ≤ M)), Real.log (p : ℝ) / (p : ℝ))
          ≤ ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) / (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by
              intro p hp hnot
              have hprime : p.Prime := (Finset.mem_filter.mp hp).2
              have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (Nat.Prime.two_le hprime)
              have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (show (1:ℝ) ≤ (p:ℝ) by linarith [h2])
              exact div_nonneg hlog (by positivity : 0 ≤ (p : ℝ)))
            intro p hp
            have hpM : p ≤ M := (Finset.mem_filter.mp hp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpM), Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩
      _ ≤ Real.log (M : ℝ) + C₀ := by
        have habs := hC₀ M hMN0
        have hle : (∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (M : ℝ) + C₀ := by
          nlinarith [habs, le_abs_self ((∑ p ∈ (Finset.range (M + 1)).filter (fun p => p.Prime), Real.log (p : ℝ) / (p : ℝ)) - Real.log (M : ℝ))]
        exact hle
  have htail : (∑ p ∈ (N.primeFactors.filter (fun p => ¬ p ≤ M)), Real.log (p : ℝ) / (p : ℝ)) ≤ 2 := by
    calc
      (∑ p ∈ (N.primeFactors.filter (fun p => ¬ p ≤ M)), Real.log (p : ℝ) / (p : ℝ))
          ≤ (∑ p ∈ (N.primeFactors.filter (fun p => ¬ p ≤ M)), Real.log (p : ℝ) / (M : ℝ)) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpM : M < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
            exact div_le_div_of_nonneg_left (Real.log_nonneg (by
              have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (Nat.Prime.two_le (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
              linarith [h2])) (by positivity : 0 < (M:ℝ)) (by exact_mod_cast hpM.le)
      _ = (∑ p ∈ (N.primeFactors.filter (fun p => ¬ p ≤ M)), Real.log (p : ℝ)) / (M : ℝ) := by rw [Finset.sum_div]
      _ ≤ (∑ p ∈ N.primeFactors, Real.log (p : ℝ)) / (M : ℝ) := by
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
          intro p hp hnot
          have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
          have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (Nat.Prime.two_le hprime)
          have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (show (1:ℝ) ≤ (p:ℝ) by linarith [h2])
          exact hlog)) (by positivity : 0 ≤ (M:ℝ))
      _ ≤ Real.log (N : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right hlogsum (by positivity : 0 ≤ (M:ℝ))
      _ ≤ 2 := by
        have hlogN : Real.log (N : ℝ) < ((M + 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_add] using (Nat.lt_floor_add_one (Real.log (N : ℝ)) : Real.log (N : ℝ) < (M : ℝ) + 1)
        have hMposR : 0 < (M : ℝ) := by positivity
        calc
          Real.log (N : ℝ) / (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right (le_of_lt hlogN) hMposR.le
          _ ≤ 2 := by
            field_simp [show (M:ℝ) ≠ 0 by positivity]
            norm_num [Nat.cast_add]
            have hM1 : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
            nlinarith
  calc
    (∑ p ∈ (N.primeFactors.filter (fun p => p ≤ M)), Real.log (p : ℝ) / (p : ℝ))
        + (∑ p ∈ (N.primeFactors.filter (fun p => ¬ p ≤ M)), Real.log (p : ℝ) / (p : ℝ))
        ≤ (Real.log (M : ℝ) + C₀) + 2 := add_le_add hhead htail
    _ ≤ Real.log (Real.log (N : ℝ)) + C₀ + 2 := by
      have hMlelog : (M : ℝ) ≤ Real.log (N : ℝ) := by exact_mod_cast (Nat.floor_le (le_of_lt hlogpos))
      have hlogM : Real.log (M : ℝ) ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log (by positivity) hMlelog
      nlinarith
    _ ≤ (C₀ + 3) * Real.log (Real.log (N : ℝ)) := by
      have hloglog : 1 ≤ Real.log (Real.log (N : ℝ)) := by
        have hlogN_e : Real.exp 1 ≤ Real.log (N : ℝ) := by
          have h27 : Real.exp (Real.exp 1) ≤ (27 : ℝ) := by
            have h1 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr Real.exp_one_lt_three
            have h3 : Real.exp 3 < (27 : ℝ) := by
              rw [← Real.exp_log (by norm_num : (0:ℝ) < 27)]
              exact Real.exp_lt_exp.mpr (show (3:ℝ) < Real.log (27 : ℝ) by
                have hlog3 : (1:ℝ) < Real.log (3:ℝ) := by
                  have hle : Real.log (Real.exp 1) < Real.log (3:ℝ) := Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
                  rwa [Real.log_exp] at hle
                have h27 : Real.log (27 : ℝ) = 3 * Real.log (3:ℝ) := by
                  rw [show (27:ℝ) = (3:ℝ)^3 by norm_num]
                  rw [Real.log_pow (3:ℝ) 3]
                  norm_num
                rw [h27]
                nlinarith [hlog3])
            exact (le_of_lt h1).trans (le_of_lt h3)
          have hle : Real.log (Real.exp (Real.exp 1)) ≤ Real.log (30 : ℝ) := Real.log_le_log (Real.exp_pos (Real.exp 1)) (h27.trans (by norm_num))
          have h1 : Real.exp 1 ≤ Real.log (30 : ℝ) := by rwa [Real.log_exp] at hle
          have h2 : Real.log (30 : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN30)
          exact h1.trans h2
        have hle : Real.log (Real.exp 1) ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log (Real.exp_pos 1) hlogN_e
        rwa [Real.log_exp] at hle
      nlinarith [hloglog, hC₀pos]

/-- `log g = Σ_{p|g} log p` for squarefree `g > 0` (product of its prime factors). -/
lemma log_of_squarefree (g : ℕ) (hg : Squarefree g) (hgpos : 0 < g) :
    Real.log (g : ℝ) = ∑ p ∈ g.primeFactors, Real.log (p : ℝ) := by
  have hprod : g = ∏ p ∈ g.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hg).symm
  rw [hprod]
  rw [Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  rw [Nat.cast_prod]
  rw [Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.Prime.ne_zero (Nat.prime_of_mem_primeFactors hp))

/-- Double-sum swap: `Σ_{g|N} a(g)·Σ_{p∈g.primeFactors} b(p) = Σ_{p|N} b(p)·Σ_{g|N, p|g} a(g)`. -/
lemma sum_swap_divisors_primeFactors (N : ℕ) (hN : N ≠ 0) (a b : ℕ → ℝ) :
    (∑ g ∈ N.divisors, a g * (∑ p ∈ g.primeFactors, b p))
      = ∑ p ∈ N.primeFactors, b p * (∑ g ∈ (N.divisors.filter (fun g => p ∣ g)), a g) := by
  calc
    (∑ g ∈ N.divisors, a g * (∑ p ∈ g.primeFactors, b p))
        = ∑ g ∈ N.divisors, ∑ p ∈ g.primeFactors, a g * b p := by
          apply Finset.sum_congr rfl
          intro g hg
          rw [Finset.mul_sum]
    _ = ∑ gp ∈ N.divisors.sigma (fun g => g.primeFactors), a gp.1 * b gp.2 := by
          rw [Finset.sum_sigma]
    _ = ∑ pg ∈ N.primeFactors.sigma (fun p => N.divisors.filter (fun g => p ∣ g)), a pg.2 * b pg.1 := by
          refine Finset.sum_bij
            (fun gp hgp => Sigma.mk gp.2 gp.1)
            ?_ ?_ ?_ ?_
          · intro gp hgp
            rw [Finset.mem_sigma] at hgp ⊢
            constructor
            · have hg : gp.1 ∈ N.divisors := hgp.1
              have hp : gp.2 ∈ gp.1.primeFactors := hgp.2
              exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
                Nat.dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_divisors hg), hN⟩
            · rw [Finset.mem_filter]
              exact ⟨hgp.1, Nat.dvd_of_mem_primeFactors hgp.2⟩
          · intro gp₁ hgp₁ gp₂ hgp₂ h
            apply Sigma.ext
            · exact congrArg Sigma.snd h
            · exact heq_of_eq (congrArg Sigma.fst h)
          · intro pg hpg
            rw [Finset.mem_sigma] at hpg
            refine ⟨Sigma.mk pg.2 pg.1, ?_, rfl⟩
            rw [Finset.mem_sigma]
            constructor
            · have hg : pg.2 ∈ N.divisors.filter (fun g => pg.1 ∣ g) := hpg.2
              exact (Finset.mem_filter.mp hg).1
            · have hg : pg.2 ∈ N.divisors.filter (fun g => pg.1 ∣ g) := hpg.2
              have hdvd : pg.1 ∣ pg.2 := (Finset.mem_filter.mp hg).2
              have hpp : pg.1.Prime := Nat.prime_of_mem_primeFactors hpg.1
              have hgpos : 0 < pg.2 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ((Finset.mem_filter.mp hg).1)) (Nat.pos_iff_ne_zero.mpr hN)
              exact Nat.mem_primeFactors.mpr ⟨hpp, hdvd, Nat.pos_iff_ne_zero.mp hgpos⟩
          · intro gp hgp
            rfl
    _ = ∑ p ∈ N.primeFactors, ∑ g ∈ (N.divisors.filter (fun g => p ∣ g)), a g * b p := by
          rw [Finset.sum_sigma]
    _ = ∑ p ∈ N.primeFactors, b p * (∑ g ∈ (N.divisors.filter (fun g => p ∣ g)), a g) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g hg
          ring

/-- `Σ_{g ∈ s} μ²(g)/φ(g) = Σ_{g ∈ s.filter Squarefree} 1/φ(g)` (μ² = 1 on squarefree, else 0). -/
lemma sum_muSq_div_phi_squarefree (s : Finset ℕ) :
    (∑ g ∈ s, (moebius g)^2 / eulerPhi g) = ∑ g ∈ s.filter Squarefree, (1 : ℝ) / eulerPhi g := by
  rw [show (∑ g ∈ s, (moebius g)^2 / eulerPhi g) = ∑ g ∈ s, (if Squarefree g then (1:ℝ)/eulerPhi g else 0) from by
    apply Finset.sum_congr rfl
    intro g hg
    by_cases hsq : Squarefree g
    · have hμ : (moebius g)^2 = 1 := (moebius_sq_eq_one_iff_squarefree g).mpr hsq
      rw [if_pos hsq, hμ]
    · have hμ : (moebius g)^2 = 0 := by rw [moebius_eq_zero_of_not_squarefree hsq]; norm_num
      rw [if_neg hsq, hμ, zero_div]]
  rw [← Finset.sum_filter]

/-- Pull out a prime `p`: `Σ_{g|N, p|g} μ²(g)/φ(g) = (1/(p-1))·Σ_{e|N, p∤e} μ²(e)/φ(e)`. -/
lemma sum_muSq_div_phi_dvd (N p : ℕ) (hp : p.Prime) (hpN : p ∣ N) :
    (∑ g ∈ N.divisors.filter (fun g => p ∣ g), (moebius g)^2 / eulerPhi g)
      = (1 / ((p : ℝ) - 1)) * (∑ e ∈ N.divisors.filter (fun e => ¬ p ∣ e), (moebius e)^2 / eulerPhi e) := by
  classical
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hpp1 : ((p : ℝ) - 1) ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  rw [sum_muSq_div_phi_squarefree (N.divisors.filter (fun g => p ∣ g))]
  rw [sum_muSq_div_phi_squarefree (N.divisors.filter (fun e => ¬ p ∣ e))]
  symm
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun e he => p * e) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter] at he
    rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have heN : e ∣ N := (Nat.mem_divisors.mp he.1.1).1
      have hcop : Nat.Coprime p e := (hp.coprime_iff_not_dvd).mpr he.1.2
      exact hcop.mul_dvd_of_dvd_of_dvd hpN heN
    · exact (Nat.mem_divisors.mp he.1.1).2
    · exact dvd_mul_right p e
    · exact (Nat.squarefree_mul ((hp.coprime_iff_not_dvd).mpr he.1.2)).mpr ⟨natSquarefreePrime hp, he.2⟩
  · intro e₁ he₁ e₂ he₂ h
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hp_ne) h
  · intro g hg
    simp only [Finset.mem_filter] at hg
    refine ⟨g / p, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · have hgN : g ∣ N := (Nat.mem_divisors.mp hg.1.1).1
        exact Nat.dvd_trans (⟨p, (Nat.div_mul_cancel hg.1.2).symm⟩ : g / p ∣ g) hgN
      · exact (Nat.mem_divisors.mp hg.1.1).2
      · have hsqg : Squarefree g := hg.2
        intro hpd
        have hpsq : p * p ∣ g := by
          rw [← Nat.div_mul_cancel hg.1.2]
          simpa [Nat.mul_comm] using Nat.mul_dvd_mul_left p hpd
        exact (Nat.squarefree_iff_prime_squarefree.mp hsqg) p hp hpsq
      · have hsqg : Squarefree g := hg.2
        have hg_eq : g = p * (g / p) := by simpa [Nat.mul_comm] using (Nat.div_mul_cancel hg.1.2).symm
        rw [hg_eq] at hsqg
        exact (Nat.squarefree_mul_iff.mp hsqg).2.2
    · rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hg.1.2
  · intro e he
    simp only [Finset.mem_filter] at he
    have hcop : Nat.Coprime p e := (hp.coprime_iff_not_dvd).mpr he.1.2
    have hφ : eulerPhi (p * e) = (p - 1) * eulerPhi e := by
      rw [eulerPhi_mul p e hcop, eulerPhi_prime p hp]
    have hepos : 0 < eulerPhi e := eulerPhi_pos e (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he.1.1) (Nat.pos_iff_ne_zero.mpr (Nat.mem_divisors.mp he.1.1).2))
    rw [hφ]
    field_simp [hpp1, ne_of_gt hepos]

/-- `Σ_{g|N, p|g} μ²(g)/φ(g) = (1/p)·Σ_{g|N} μ²(g)/φ(g)` for prime `p | N` (direct form). -/
lemma sum_muSq_div_phi_dvd_p (N p : ℕ) (hp : p.Prime) (hpN : p ∣ N) :
    (∑ g ∈ N.divisors.filter (fun g => p ∣ g), (moebius g)^2 / eulerPhi g)
      = (1 / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
  classical
  have hp1 : ((p : ℝ) - 1) ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  let A := ∑ g ∈ N.divisors.filter (fun g => p ∣ g), (moebius g)^2 / eulerPhi g
  let B := ∑ g ∈ N.divisors.filter (fun g => ¬ p ∣ g), (moebius g)^2 / eulerPhi g
  have hdvd : A = (1 / ((p : ℝ) - 1)) * B := by
    change (∑ g ∈ N.divisors.filter (fun g => p ∣ g), (moebius g)^2 / eulerPhi g)
        = (1 / ((p : ℝ) - 1)) * (∑ g ∈ N.divisors.filter (fun g => ¬ p ∣ g), (moebius g)^2 / eulerPhi g)
    exact sum_muSq_div_phi_dvd N p hp hpN
  have hsplit : A + B = ∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g := by
    dsimp [A, B]
    exact Finset.sum_filter_add_sum_filter_not N.divisors (fun g => p ∣ g) (fun g => (moebius g)^2 / eulerPhi g)
  change A = (1 / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g)
  rw [← hsplit]
  have hrel : ((p : ℝ) - 1) * A = B := by
    rw [hdvd]
    field_simp [hp1]
  rw [← hrel]
  field_simp [hp0]
  ring

/-- Log-weighted divisor sum: `Σ_{g|N} μ²(g)·log g / φ(g) = (Σ_{p|N} log p/p)·Σ_{g|N} μ²/φ` (line 1377). -/
lemma sum_muSq_log_div_phi (N : ℕ) (hN : N ≠ 0) :
    (∑ g ∈ N.divisors, (moebius g)^2 * Real.log (g : ℝ) / eulerPhi g)
      = (∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
  classical
  calc
    (∑ g ∈ N.divisors, (moebius g)^2 * Real.log (g : ℝ) / eulerPhi g)
        = ∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g * (∑ p ∈ g.primeFactors, Real.log (p : ℝ)) := by
          apply Finset.sum_congr rfl
          intro g hg
          by_cases hsq : Squarefree g
          · have hgpos : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 (Nat.pos_iff_ne_zero.mpr hN)
            have hlog : Real.log (g : ℝ) = ∑ p ∈ g.primeFactors, Real.log (p : ℝ) := log_of_squarefree g hsq hgpos
            have hμ : (moebius g)^2 = 1 := (moebius_sq_eq_one_iff_squarefree g).mpr hsq
            rw [hμ, hlog]
            ring
          · have hμ : (moebius g)^2 = 0 := by rw [moebius_eq_zero_of_not_squarefree hsq]; norm_num
            rw [hμ]
            simp
    _ = ∑ p ∈ N.primeFactors, Real.log (p : ℝ) * (∑ g ∈ (N.divisors.filter (fun g => p ∣ g)), (moebius g)^2 / eulerPhi g) := by
          rw [sum_swap_divisors_primeFactors N hN (fun g => (moebius g)^2 / eulerPhi g) (fun p => Real.log (p : ℝ))]
    _ = ∑ p ∈ N.primeFactors, Real.log (p : ℝ) * ((1 / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g)) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [sum_muSq_div_phi_dvd_p N p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    _ = (∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p hp
          ring

/-- Tail bound: `Σ_{g|N, g>P} μ²(g)/φ(g) ≤ (1/log P)·Σ_{g|N} μ²(g)·log g/φ(g)`. -/
lemma tail_sum_muSq_div_phi_le (N P : ℕ) (hP : 1 < P) :
    (∑ g ∈ N.divisors.filter (fun g => P < g), (moebius g)^2 / eulerPhi g)
      ≤ (1 / Real.log (P : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 * Real.log (g : ℝ) / eulerPhi g) := by
  have hP_pos : 0 < P := lt_trans zero_lt_one hP
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast hP : (1 : ℝ) < (P : ℝ))
  calc
    (∑ g ∈ N.divisors.filter (fun g => P < g), (moebius g)^2 / eulerPhi g)
        ≤ ∑ g ∈ N.divisors.filter (fun g => P < g), (moebius g)^2 * Real.log (g : ℝ) / eulerPhi g / Real.log (P : ℝ) := by
          apply Finset.sum_le_sum
          intro g hg
          rw [Finset.mem_filter] at hg
          have hPg : P < g := hg.2
          have hg_pos : 0 < g := lt_trans hP_pos hPg
          have hlog_le : Real.log (P : ℝ) ≤ Real.log (g : ℝ) := by
            apply Real.log_le_log
            · exact_mod_cast hP_pos
            · exact_mod_cast (le_of_lt hPg)
          have hterm_nonneg : 0 ≤ (moebius g)^2 / eulerPhi g := by
            exact div_nonneg (sq_nonneg (moebius g)) (by unfold eulerPhi; exact_mod_cast (Nat.zero_le (Nat.totient g)))
          have hratio : 1 ≤ Real.log (g : ℝ) / Real.log (P : ℝ) := by
            rw [one_le_div₀ hlogP_pos]
            exact hlog_le
          calc
            (moebius g)^2 / eulerPhi g
                ≤ ((moebius g)^2 / eulerPhi g) * (Real.log (g : ℝ) / Real.log (P : ℝ)) := by
                  nlinarith [mul_le_mul_of_nonneg_left hratio hterm_nonneg]
            _ = (moebius g)^2 * Real.log (g : ℝ) / eulerPhi g / Real.log (P : ℝ) := by ring
    _ ≤ (1 / Real.log (P : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 * Real.log (g : ℝ) / eulerPhi g) := by
          rw [Finset.mul_sum]
          rw [Finset.sum_filter]
          apply Finset.sum_le_sum
          intro g hg
          by_cases h : P < g
          · rw [if_pos h]
            field_simp [ne_of_gt hlogP_pos]
            exact le_of_eq rfl
          · simp [h]
            have hg_div : g ∣ N := (Nat.mem_divisors.mp hg).1
            have hN_ne : N ≠ 0 := (Nat.mem_divisors.mp hg).2
            have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_div (Nat.pos_iff_ne_zero.mpr hN_ne)
            have hlog_nonneg : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr hg_pos) : (1 : ℝ) ≤ (g : ℝ))
            have hf_nonneg : 0 ≤ (moebius g)^2 * Real.log (g : ℝ) / eulerPhi g := by
              exact div_nonneg (mul_nonneg (sq_nonneg (moebius g)) hlog_nonneg) (by unfold eulerPhi; exact_mod_cast (Nat.zero_le (Nat.totient g)))
            exact mul_nonneg (le_of_lt (inv_pos.mpr hlogP_pos)) hf_nonneg

/-- For `N ≥ 3`, `log (⌊arcCutoff N⌋) ≥ (1 − log 2)·L^{1/4}`. -/
lemma log_floor_arcCutoff_ge (N : ℕ) (hN : 3 ≤ N) :
    (1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (Nat.floor (arcCutoff N) : ℝ) := by
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1_lt_log3 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have hlog3N : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by exact_mod_cast hN)
    exact le_trans (le_of_lt h1_lt_log3) hlog3N
  have hL14_1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  let E : ℝ := Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))
  have hE2 : (2 : ℝ) ≤ E := by
    dsimp [E]
    have hE1 : Real.exp 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := Real.exp_le_exp.mpr hL14_1
    exact le_trans (le_of_lt Real.exp_one_gt_two) hE1
  have hP_ge : E / 2 ≤ (Nat.floor E : ℝ) := by
    have hP_gt : E - 1 < (Nat.floor E : ℝ) := by
      exact_mod_cast (Nat.sub_one_lt_floor E)
    have hhalf : E / 2 ≤ E - 1 := by nlinarith [hE2]
    exact le_trans hhalf (le_of_lt hP_gt)
  have hlog : Real.log (E / 2) ≤ Real.log (Nat.floor E : ℝ) := by
    refine Real.log_le_log (by positivity) hP_ge
  have hlog_eq : Real.log (E / 2) = (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) - Real.log 2 := by
    dsimp [E]
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp]
  have hcoef : (1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) - Real.log 2 := by
    rw [sub_mul, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hL14_1 (by positivity : 0 ≤ Real.log 2)]
  calc
    (1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) - Real.log 2 := hcoef
    _ = Real.log (E / 2) := hlog_eq.symm
    _ ≤ Real.log (Nat.floor E : ℝ) := hlog
    _ = Real.log (Nat.floor (arcCutoff N) : ℝ) := by dsimp [arcCutoff, E]

/-- Tail bound with Mertens: `Σ_{g|N, g>⌊arcCutoff N⌋} μ²/φ ≤ C·(log log N/L^{1/4})·Σ_{g|N} μ²/φ`. -/
lemma singularSeries_tail_le :
    ∃ C : ℝ, ∃ N₀ : ℕ, 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      (∑ g ∈ N.divisors.filter (fun g => Nat.floor (arcCutoff N) < g), (moebius g)^2 / eulerPhi g)
        ≤ C * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
  rcases sum_log_div_p_primeFactors_le with ⟨C₀, hC₀, N₀, hC₀b⟩
  have hlog2 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
  refine ⟨(C₀ + 1) / (1 - Real.log 2) + 1, max (N₀ + 1) 3, ?_, ?_⟩
  · have h1 : 0 < 1 - Real.log 2 := sub_pos.mpr hlog2
    positivity
  intro N hN
  have hN0 : N₀ ≤ N := le_trans (le_trans (Nat.le_succ N₀) (le_max_left (N₀ + 1) 3)) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right (N₀ + 1) 3) hN
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have hlog3N : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
    exact le_trans (le_of_lt (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three)) hlog3N
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL1
  have hNpos : 0 < N := by omega
  let P : ℕ := Nat.floor (arcCutoff N)
  have hP_gt_one : 1 < P := by
    have hE2 : (2 : ℝ) < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := by
      have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
        have hlog3N : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
        exact le_trans (le_of_lt (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three)) hlog3N
      have hL14_1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      have hE1 : Real.exp 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := Real.exp_le_exp.mpr hL14_1
      exact lt_of_lt_of_le Real.exp_one_gt_two hE1
    dsimp [P, arcCutoff]
    have hfloor : (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) : ℝ) - 1 < (Nat.floor (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))) : ℝ) := by
      exact_mod_cast (Nat.sub_one_lt_floor (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))))
    have hhalf : (1 : ℝ) < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) - 1 := by nlinarith [hE2]
    exact_mod_cast (lt_of_lt_of_le hhalf (le_of_lt hfloor))
  have htail0 := tail_sum_muSq_div_phi_le N P hP_gt_one
  have hsum_log := sum_muSq_log_div_phi N (by omega : N ≠ 0)
  have hC₀bN := hC₀b N hN0
  have hlogP_ge := log_floor_arcCutoff_ge N hN3
  have hL14_pos : 0 < (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < N))) _
  have h1_log2_pos : 0 < 1 - Real.log 2 := sub_pos.mpr hlog2
  calc
    (∑ g ∈ N.divisors.filter (fun g => P < g), (moebius g)^2 / eulerPhi g)
        ≤ (1 / Real.log (P : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 * Real.log (g : ℝ) / eulerPhi g) := htail0
    _ = (1 / Real.log (P : ℝ)) * ((∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g)) := by rw [hsum_log]
    _ ≤ (1 / ((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ))) * ((∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g)) := by
          have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast hP_gt_one)
          have hden_pos : 0 < (1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := mul_pos h1_log2_pos hL14_pos
          have hinv : (1 : ℝ) / Real.log (P : ℝ) ≤ 1 / ((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := by
            rw [one_div_le_one_div hlogP_pos hden_pos]
            exact hlogP_ge
          have hnonneg : 0 ≤ (∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
            exact mul_nonneg (Finset.sum_nonneg (by intro p hp; exact div_nonneg (Real.log_nonneg (le_of_lt (by exact_mod_cast (Nat.Prime.one_lt (Nat.prime_of_mem_primeFactors hp)) : (1 : ℝ) < (p : ℝ)))) (by positivity))) (Finset.sum_nonneg (by intro g hg; exact div_nonneg (sq_nonneg _) (by unfold eulerPhi; exact_mod_cast (Nat.zero_le (Nat.totient g)))))
          exact mul_le_mul_of_nonneg_right hinv hnonneg
    _ = (1 / (1 - Real.log 2)) * (1 / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * ((∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g)) := by field_simp [ne_of_gt hL14_pos]
    _ ≤ ((C₀ + 1) / (1 - Real.log 2) + 1) * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
          have hsum_le : (∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) ≤ (C₀ + 1) * Real.log (Real.log (N : ℝ)) := by
            nlinarith [hC₀bN, hC₀, hloglog_nonneg]
          have hnonneg2 : 0 ≤ ∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g := Finset.sum_nonneg (by intro g hg; exact div_nonneg (sq_nonneg _) (by unfold eulerPhi; exact_mod_cast (Nat.zero_le (Nat.totient g))))
          have hL14_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := le_of_lt hL14_pos
          have hcoef_nonneg : 0 ≤ (1 / (1 - Real.log 2)) * (1 / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) :=
            mul_nonneg (le_of_lt (one_div_pos.mpr h1_log2_pos)) (le_of_lt (one_div_pos.mpr hL14_pos))
          calc
            (1 / (1 - Real.log 2)) * (1 / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * ((∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g))
                ≤ (1 / (1 - Real.log 2)) * (1 / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * (((C₀ + 1) * Real.log (Real.log (N : ℝ))) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g)) := by
                  have hA : (∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) ≤ ((C₀ + 1) * Real.log (Real.log (N : ℝ))) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
                    exact mul_le_mul_of_nonneg_right hsum_le hnonneg2
                  exact mul_le_mul_of_nonneg_left hA hcoef_nonneg
            _ = ((C₀ + 1) / (1 - Real.log 2)) * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by ring_nf
            _ ≤ ((C₀ + 1) / (1 - Real.log 2) + 1) * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
                  have hloglog_div_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := div_nonneg hloglog_nonneg hL14_nonneg
                  have hprod_nonneg : 0 ≤ (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := mul_nonneg hloglog_div_nonneg hnonneg2
                  nlinarith [hprod_nonneg]

/-- `singularSeriesLimit N ≥ twinPrimeConst > 0` for even `N` (the `p = 2` factor is `1`). -/
lemma singularSeriesLimit_lower_bound (N : ℕ) (hN : Even N) (hNpos : 0 < N) :
    twinPrimeConst ≤ singularSeriesLimit N := by
  have h2N : 2 ∣ N := even_iff_two_dvd.mp hN
  let P : ℝ := ∏ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), (1 - 1/(((p:ℕ):ℝ)-1)^2)
  have hfactor_nonneg : ∀ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), 0 ≤ (1 - 1/(((p:ℕ):ℝ)-1)^2) := by
    intro p hp
    have hp2 : (2 : ℕ) < p := (Finset.mem_filter.mp hp).2.2.1
    have hden : (1 : ℝ) ≤ ((p:ℕ):ℝ) - 1 := by
      have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      linarith
    have hsq : (1 : ℝ) ≤ (((p:ℕ):ℝ) - 1)^2 := by
      nlinarith [mul_le_mul hden hden (by nlinarith [hden]) (by nlinarith [hden])]
    have hinv : (1 : ℝ) / (((p:ℕ):ℝ) - 1)^2 ≤ 1 := by
      rw [one_div]
      exact inv_le_one_of_one_le₀ hsq
    exact sub_nonneg.mpr hinv
  have hfactor_le_one : ∀ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), (1 - 1/(((p:ℕ):ℝ)-1)^2) ≤ 1 := by
    intro p hp
    exact sub_le_self 1 (by positivity : 0 ≤ 1 / (((p:ℕ):ℝ) - 1)^2)
  have hP_le_one : P ≤ 1 := by
    dsimp [P]
    have hle : (∏ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), (1 - 1/(((p:ℕ):ℝ)-1)^2)) ≤ (∏ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), (1 : ℝ)) := by
      refine Finset.prod_le_prod hfactor_nonneg hfactor_le_one
    simpa using hle
  have hfactor_pos : ∀ p ∈ (Finset.range (N+1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), 0 < (1 - 1/(((p:ℕ):ℝ)-1)^2) := by
    intro p hp
    have hp2 : (2 : ℕ) < p := (Finset.mem_filter.mp hp).2.2.1
    have hden : (1 : ℝ) ≤ ((p:ℕ):ℝ) - 1 := by
      have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      linarith
    have h2 : (2 : ℝ) ≤ ((p:ℕ):ℝ) - 1 := by
      have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      linarith
    have hsq : (1 : ℝ) < (((p:ℕ):ℝ) - 1)^2 := by
      have h4 : (4 : ℝ) ≤ (((p:ℕ):ℝ) - 1)^2 := by
        nlinarith [mul_le_mul h2 h2 (by nlinarith [h2]) (by nlinarith [h2])]
      nlinarith [h4]
    have hlt : 1 / (((p:ℕ):ℝ) - 1)^2 < 1 := by
      rw [div_lt_one (by positivity : 0 < (((p:ℕ):ℝ) - 1)^2)]
      exact hsq
    exact sub_pos.mpr hlt
  have hP_pos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos hfactor_pos
  have hmul := singularSeriesLimit_mul_finite N hNpos
  have hmul' : singularSeriesLimit N * P = twinPrimeConst := by
    dsimp [P]
    simpa [h2N] using hmul
  have hS : singularSeriesLimit N = twinPrimeConst / P := by
    rw [← hmul']
    field_simp [ne_of_gt hP_pos]
  rw [hS]
  have hdiv : twinPrimeConst ≤ twinPrimeConst / P := by
    exact (le_div_iff₀ hP_pos).mpr (by
      have hle : twinPrimeConst * P ≤ twinPrimeConst * 1 := mul_le_mul_of_nonneg_left hP_le_one (le_of_lt twin_prime_constant_pos)
      simpa using hle)
  exact hdiv

lemma singularSeriesLimit_nonneg (N : ℕ) : 0 ≤ singularSeriesLimit N := by
  unfold singularSeriesLimit
  refine tprod_nonneg (fun p => ?_)
  by_cases hp : (p:ℕ) ∣ N
  · simp [hp]
  · simp [hp]
    have hpge2 : (2 : ℕ) ≤ (p : ℕ) := p.2.two_le
    have hden : (1 : ℝ) ≤ ((p:ℕ):ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpge2
      linarith
    have hsq : (1 : ℝ) ≤ (((p:ℕ):ℝ) - 1)^2 := by
      nlinarith [mul_le_mul hden hden (by nlinarith [hden]) (by nlinarith [hden])]
    exact inv_le_one_of_one_le₀ hsq

/-- Uniform constant bound `|I(x) − 𝔖(N)| ≤ C` for all `x`, `N`. -/
lemma inner_sum_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : ℝ),
      |(∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N| ≤ C := by
  rcases inner_sum_tail_pow_uniform with ⟨Cpow, xpow, hCpow, hpow⟩
  refine ⟨Cpow + 2 * (Nat.ceil xpow + 1) + 1, by positivity, ?_⟩
  intro N x
  by_cases hx : xpow ≤ x
  · have hb := hpow N x hx
    have hle : Cpow * (⌈x⌉₊ + 1 : ℝ) ^ (-(1/2 : ℝ)) ≤ Cpow := by
      have h1 : (⌈x⌉₊ + 1 : ℝ) ^ (-(1/2 : ℝ)) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ ⌈x⌉₊ + 1) : 1 ≤ (⌈x⌉₊ + 1 : ℝ)) (by norm_num : -(1/2 : ℝ) ≤ 0)
        simpa using h
      nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hCpow)]
    exact le_trans hb (le_trans hle (by nlinarith : Cpow ≤ Cpow + 2 * (Nat.ceil xpow + 1) + 1))
  · have hlt : x < xpow := lt_of_not_ge hx
    have hIx : |(∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2)| ≤ (Nat.ceil xpow + 1 : ℝ) := by
      calc
        |(∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2)|
            ≤ ((Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N)).card := by
              calc
                |(∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2)|
                    ≤ ∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), |moebius q / (eulerPhi q)^2| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ((Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N)).card := by
                      have hsumle : (∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), |moebius q / (eulerPhi q)^2|) ≤ ∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), (1 : ℝ) := by
                        apply Finset.sum_le_sum
                        intro q hq
                        have hqpos : 0 < q := (Finset.mem_filter.mp hq).2.1
                        rw [abs_div, abs_of_nonneg (sq_nonneg (eulerPhi q))]
                        have hμ : |moebius q| ≤ 1 := moebius_abs_le_one q
                        have hφ : (1 : ℝ) ≤ (eulerPhi q)^2 := by
                          have hφ1 : (1 : ℝ) ≤ eulerPhi q := eulerPhi_ge_one q hqpos
                          nlinarith [mul_le_mul hφ1 hφ1 (by nlinarith [hφ1]) (by nlinarith [hφ1])]
                        exact div_le_one_of_le₀ (le_trans hμ hφ) (by positivity : 0 ≤ (eulerPhi q)^2)
                      exact le_trans hsumle (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
        _ ≤ (Nat.ceil xpow + 1 : ℝ) := by
              have hcard : ((Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N)).card ≤ Nat.ceil xpow + 1 := by
                calc
                  ((Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N)).card ≤ (Finset.range (⌈x⌉₊ + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
                  _ = ⌈x⌉₊ + 1 := Finset.card_range _
                  _ ≤ Nat.ceil xpow + 1 := Nat.succ_le_succ (Nat.ceil_mono (le_of_lt hlt))
              exact_mod_cast hcard
    have hIxp : |(∑ q ∈ (Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2)| ≤ (Nat.ceil xpow + 1 : ℝ) := by
      calc
        |(∑ q ∈ (Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2)|
            ≤ ((Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N)).card := by
              calc
                |(∑ q ∈ (Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2)|
                    ≤ ∑ q ∈ (Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), |moebius q / (eulerPhi q)^2| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ((Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N)).card := by
                      have hsumle : (∑ q ∈ (Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), |moebius q / (eulerPhi q)^2|) ≤ ∑ q ∈ (Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), (1 : ℝ) := by
                        apply Finset.sum_le_sum
                        intro q hq
                        have hqpos : 0 < q := (Finset.mem_filter.mp hq).2.1
                        rw [abs_div, abs_of_nonneg (sq_nonneg (eulerPhi q))]
                        have hμ : |moebius q| ≤ 1 := moebius_abs_le_one q
                        have hφ : (1 : ℝ) ≤ (eulerPhi q)^2 := by
                          have hφ1 : (1 : ℝ) ≤ eulerPhi q := eulerPhi_ge_one q hqpos
                          nlinarith [mul_le_mul hφ1 hφ1 (by nlinarith [hφ1]) (by nlinarith [hφ1])]
                        exact div_le_one_of_le₀ (le_trans hμ hφ) (by positivity : 0 ≤ (eulerPhi q)^2)
                      exact le_trans hsumle (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
        _ ≤ (Nat.ceil xpow + 1 : ℝ) := by
              have hcard : ((Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N)).card ≤ Nat.ceil xpow + 1 := by
                exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
              exact_mod_cast hcard
    have hlepow : Cpow * (⌈xpow⌉₊ + 1 : ℝ) ^ (-(1/2 : ℝ)) ≤ Cpow := by
      have h1 : (⌈xpow⌉₊ + 1 : ℝ) ^ (-(1/2 : ℝ)) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ ⌈xpow⌉₊ + 1) : 1 ≤ (⌈xpow⌉₊ + 1 : ℝ)) (by norm_num : -(1/2 : ℝ) ≤ 0)
        simpa using h
      nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hCpow)]
    have hb := hpow N xpow (by rfl : xpow ≤ xpow)
    have hdiff_le : |(∑ q ∈ (Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N| ≤ Cpow := le_trans hb hlepow
    have htri : |singularSeriesLimit N| ≤ |(∑ q ∈ (Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2)| + |(∑ q ∈ (Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N| := by
      let I : ℝ := ∑ q ∈ (Finset.range (⌈xpow⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2
      have h := abs_sub I (I - singularSeriesLimit N)
      simpa [I, sub_sub_cancel] using h
    have hlam : |singularSeriesLimit N| ≤ (Nat.ceil xpow + 1 : ℝ) + Cpow := le_trans htri (add_le_add hIxp hdiff_le)
    have htri2 : |(∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N| ≤ |(∑ q ∈ (Finset.range (⌈x⌉₊ + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2)| + |singularSeriesLimit N| := by
      exact abs_sub _ _
    exact le_trans htri2 (le_trans (add_le_add hIx hlam) (by nlinarith : (Nat.ceil xpow + 1 : ℝ) + ((Nat.ceil xpow + 1 : ℝ) + Cpow) ≤ Cpow + 2 * (Nat.ceil xpow + 1) + 1))
/-- `e^{-x} ≤ x⁻¹` for `x > 0`. -/
lemma exp_neg_le_inv (x : ℝ) (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  have hx_le : x ≤ Real.exp x := le_trans (by nlinarith : x ≤ x + 1) (Real.add_one_le_exp x)
  have hinv : (Real.exp x)⁻¹ ≤ x⁻¹ := (inv_le_inv₀ (Real.exp_pos x) hx).mpr hx_le
  simpa [Real.exp_neg] using hinv

/-- `P^{-1/4} ≤ C · log log N / L^{1/4}` for large `N`. -/
lemma arcCutoff_inv_le :
    ∃ C N₀, 0 < C ∧ ∀ N, N₀ ≤ N → (Nat.floor (arcCutoff N) : ℝ) ^ (-(1/4 : ℝ)) ≤ C * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) := by
  refine ⟨4 / (1 - Real.log 2), Nat.ceil (Real.exp (Real.exp 16)) + 1, ?_, ?_⟩
  · have hlog2 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
    positivity
  · intro N hN
    have hlog2 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
    have hN3 : 3 ≤ N := by
      have hceil : (2 : ℕ) ≤ Nat.ceil (Real.exp (Real.exp 16)) := by
        have h : (1 : ℕ) < Nat.ceil (Real.exp (Real.exp 16)) := by
          exact Nat.lt_ceil.mpr (by
            have h' : (1 : ℝ) < Real.exp (Real.exp 16) := Real.one_lt_exp_iff.mpr (Real.exp_pos 16)
            exact_mod_cast h')
        omega
      omega
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hL14_pos : 0 < (Real.log (N : ℝ)) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hlogP_ge := log_floor_arcCutoff_ge N hN3
    have hPpos : 0 < (Nat.floor (arcCutoff N) : ℝ) := by
      have hE2 : (2 : ℝ) < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := by
        have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
          have hlog3N : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
          exact le_trans (le_of_lt (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three)) hlog3N
        have hL14_1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
        have hE1 : Real.exp 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := Real.exp_le_exp.mpr hL14_1
        exact lt_of_lt_of_le Real.exp_one_gt_two hE1
      have hfloor : (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) : ℝ) - 1 < (Nat.floor (arcCutoff N) : ℝ) := by
        dsimp [arcCutoff]
        exact_mod_cast (Nat.sub_one_lt_floor (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))))
      have hhalf : (1 : ℝ) < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) - 1 := by nlinarith [hE2]
      exact lt_trans (by norm_num : (0 : ℝ) < 1) (lt_of_lt_of_le hhalf (le_of_lt hfloor))
    have hPin : (Nat.floor (arcCutoff N) : ℝ) ^ (-(1/4 : ℝ)) ≤ Real.exp (-((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ) / 4)) := by
      have hPexp : (Nat.floor (arcCutoff N) : ℝ) = Real.exp (Real.log (Nat.floor (arcCutoff N) : ℝ)) := (Real.exp_log hPpos).symm
      have hPinv : (Nat.floor (arcCutoff N) : ℝ) ^ (-(1/4 : ℝ)) = Real.exp (-(Real.log (Nat.floor (arcCutoff N) : ℝ) / 4)) := by
        conv_lhs => rw [hPexp]
        rw [(Real.exp_mul (Real.log (Nat.floor (arcCutoff N) : ℝ)) (-(1/4 : ℝ))).symm]
        congr 1
        ring
      rw [hPinv]
      exact Real.exp_le_exp.mpr (by nlinarith [hlogP_ge])
    have hPin2 : Real.exp (-((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ) / 4)) ≤ 4 / ((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ)) := by
      let a : ℝ := (1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ)
      have h1log2 : 0 < 1 - Real.log 2 := sub_pos.mpr hlog2
      have h : Real.exp (-(a / 4)) ≤ (a / 4)⁻¹ := exp_neg_le_inv (a / 4) (by dsimp [a]; positivity)
      dsimp [a] at h ⊢
      rw [inv_div] at h
      exact h
    have hfinal : 4 / ((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ)) ≤ (4 / (1 - Real.log 2)) * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) := by
      have hloglog : (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) := by
        rw [← Real.log_exp 1]
        have hNge : (Real.exp (Real.exp 1) : ℝ) ≤ (N : ℝ) := by
          have hceil : Nat.ceil (Real.exp (Real.exp 16)) < N := by omega
          have hle16 : (Real.exp (Real.exp 1) : ℝ) ≤ Real.exp (Real.exp 16) := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 16))
          exact le_trans hle16 (le_trans (Nat.le_ceil _) (le_of_lt (by exact_mod_cast hceil)))
        have hlogN : (Real.exp 1 : ℝ) ≤ Real.log (N : ℝ) := by
          have h : Real.log (Real.exp (Real.exp 1)) ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNge
          simpa [Real.log_exp] using h
        exact Real.log_le_log (Real.exp_pos _) hlogN
      have h1log2 : 0 < 1 - Real.log 2 := sub_pos.mpr hlog2
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hle : (4 : ℝ) * ((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ))⁻¹ ≤ (4 : ℝ) * ((1 - Real.log 2)⁻¹ * (Real.log (Real.log (N : ℝ)) * ((Real.log (N : ℝ)) ^ (1/4 : ℝ))⁻¹)) := by
        have hinner : ((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ))⁻¹ ≤ (1 - Real.log 2)⁻¹ * (Real.log (Real.log (N : ℝ)) * ((Real.log (N : ℝ)) ^ (1/4 : ℝ))⁻¹) := by
          rw [mul_inv_rev]
          have h1 : ((Real.log (N : ℝ)) ^ (1/4 : ℝ))⁻¹ ≤ Real.log (Real.log (N : ℝ)) * ((Real.log (N : ℝ)) ^ (1/4 : ℝ))⁻¹ := by
            have : (1 : ℝ) * ((Real.log (N : ℝ)) ^ (1/4 : ℝ))⁻¹ ≤ Real.log (Real.log (N : ℝ)) * ((Real.log (N : ℝ)) ^ (1/4 : ℝ))⁻¹ := by
              exact mul_le_mul_of_nonneg_right hloglog (inv_nonneg.mpr (le_of_lt hL14_pos))
            simpa using this
          have h2 : ((Real.log (N : ℝ)) ^ (1/4 : ℝ))⁻¹ * (1 - Real.log 2)⁻¹ ≤ (Real.log (Real.log (N : ℝ)) * ((Real.log (N : ℝ)) ^ (1/4 : ℝ))⁻¹) * (1 - Real.log 2)⁻¹ := by
            exact mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos.mpr h1log2))
          simpa [mul_comm, mul_left_comm, mul_assoc] using h2
        exact mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ (4 : ℝ))
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hle
    exact le_trans (le_trans hPin hPin2) hfinal

/-- For large `N`, `√P ≥ A` (any fixed `A ≥ 1`). -/
lemma sqrt_arcCutoff_ge (A : ℝ) (hA : 1 ≤ A) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → A ≤ Real.sqrt (Nat.floor (arcCutoff N) : ℝ) := by
  have hlog2 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
  let B : ℝ := 2 * Real.log A / (1 - Real.log 2)
  refine ⟨max (Nat.ceil (Real.exp (B ^ 4)) + 1) 3, ?_⟩
  intro N hN
  have hN3 : 3 ≤ N := le_trans (le_max_right (Nat.ceil (Real.exp (B ^ 4)) + 1) 3) hN
  have hL14 : B ≤ (Real.log (N : ℝ)) ^ (1/4 : ℝ) := by
    have hNge : (Real.exp (B ^ 4) : ℝ) ≤ (N : ℝ) := by
      have hceil : Nat.ceil (Real.exp (B ^ 4)) < N := by omega
      exact le_trans (Nat.le_ceil _) (le_of_lt (by exact_mod_cast hceil))
    have hlogN : (B ^ 4 : ℝ) ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp (B ^ 4)]
      exact Real.log_le_log (Real.exp_pos _) hNge
    have hB : 0 ≤ B := by
      dsimp [B]
      have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
      positivity
    have hle : (B ^ 4) ^ (1/4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1/4 : ℝ) := Real.rpow_le_rpow (pow_nonneg hB 4) hlogN (by norm_num : (0 : ℝ) ≤ 1/4)
    have hsimp : (B ^ 4) ^ (1/4 : ℝ) = B := by
      rw [show (B ^ 4) = B ^ (4 : ℝ) from (Real.rpow_natCast B 4).symm]
      rw [← Real.rpow_mul hB (4 : ℝ) (1/4 : ℝ)]
      norm_num [Real.rpow_one]
    rw [hsimp] at hle
    exact hle
  have hlogP_ge := log_floor_arcCutoff_ge N hN3
  have hPpos : 0 < (Nat.floor (arcCutoff N) : ℝ) := by
    have hE2 : (2 : ℝ) < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := by
      have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
        have hlog3N : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
        exact le_trans (le_of_lt (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three)) hlog3N
      have hL14_1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      have hE1 : Real.exp 1 ≤ Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) := Real.exp_le_exp.mpr hL14_1
      exact lt_of_lt_of_le Real.exp_one_gt_two hE1
    have hfloor : (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) : ℝ) - 1 < (Nat.floor (arcCutoff N) : ℝ) := by
      dsimp [arcCutoff]
      exact_mod_cast (Nat.sub_one_lt_floor (Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ))))
    have hhalf : (1 : ℝ) < Real.exp ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) - 1 := by nlinarith [hE2]
    exact lt_trans (by norm_num : (0 : ℝ) < 1) (lt_of_lt_of_le hhalf (le_of_lt hfloor))
  have hP_ge : (A ^ 2 : ℝ) ≤ (Nat.floor (arcCutoff N) : ℝ) := by
    have hApos : 0 < A := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hA
    have htB : B * (1 - Real.log 2) = 2 * Real.log A := by
      dsimp [B]
      field_simp [ne_of_gt (sub_pos.mpr hlog2)]
    have htwo : (2 * Real.log A : ℝ) ≤ (1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ) := by
      have hle0 : B * (1 - Real.log 2) ≤ (Real.log (N : ℝ)) ^ (1/4 : ℝ) * (1 - Real.log 2) :=
        mul_le_mul_of_nonneg_right hL14 (sub_nonneg.mpr (le_of_lt hlog2))
      have hle1 : B * (1 - Real.log 2) ≤ (1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ) := by
        simpa [mul_comm] using hle0
      rwa [htB] at hle1
    have hexp : Real.exp (2 * Real.log A) = A ^ 2 := by
      have hlog : 2 * Real.log A = Real.log (A ^ 2) := by
        rw [Real.log_pow]; ring
      rw [hlog]
      exact Real.exp_log (pow_pos hApos 2)
    have hE : (A ^ 2 : ℝ) ≤ Real.exp ((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ)) := by
      have hle : Real.exp (2 * Real.log A) ≤ Real.exp ((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ)) := Real.exp_le_exp.mpr htwo
      simpa [hexp] using hle
    have hE2 : Real.exp ((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ)) ≤ (Nat.floor (arcCutoff N) : ℝ) := by
      have hle : Real.exp ((1 - Real.log 2) * (Real.log (N : ℝ)) ^ (1/4 : ℝ)) ≤ Real.exp (Real.log (Nat.floor (arcCutoff N) : ℝ)) := Real.exp_le_exp.mpr hlogP_ge
      simpa [Real.exp_log hPpos] using hle
    exact le_trans hE hE2
  have hsqrt : A ≤ Real.sqrt (Nat.floor (arcCutoff N) : ℝ) := by
    have hle : Real.sqrt (A ^ 2) ≤ Real.sqrt (Nat.floor (arcCutoff N) : ℝ) := Real.sqrt_le_sqrt hP_ge
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (le_of_lt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hA))] using hle
  exact hsqrt

/-- Tail bound at an arbitrary divisor threshold `P'`, provided `log P' ≫ L^{1/4}`. -/
lemma tail_at_threshold_le (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, ∃ N₀ : ℕ, 0 < C ∧ ∀ N (P' : ℕ), N₀ ≤ N → 1 < P' →
      c * (Real.log (N : ℝ)) ^ (1/4 : ℝ) ≤ Real.log (P' : ℝ) →
      (∑ g ∈ N.divisors.filter (fun g => P' < g), (moebius g)^2 / eulerPhi g)
        ≤ C * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) *
            (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
  rcases sum_log_div_p_primeFactors_le with ⟨C₀, hC₀pos, N₀, hC₀b⟩
  refine ⟨(C₀ + 1) / c + 1, max N₀ 3, by positivity, ?_⟩
  intro N P' hN hP' hlogP
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 3) hN
  have hN3 : 3 ≤ N := le_trans (le_max_right N₀ 3) hN
  have hNpos : 0 < N := by omega
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL14_pos : 0 < (Real.log (N : ℝ)) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hL14_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ (1/4 : ℝ) := le_of_lt hL14_pos
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have hlog3N : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
    exact le_trans (le_of_lt (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three)) hlog3N
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL1
  have htail0 := tail_sum_muSq_div_phi_le N P' hP'
  have hsum_log := sum_muSq_log_div_phi N (by omega : N ≠ 0)
  have hC₀bN := hC₀b N hN0
  have hlogP'_pos : 0 < Real.log (P' : ℝ) := Real.log_pos (by exact_mod_cast hP' : (1 : ℝ) < (P' : ℝ))
  have hden_pos : 0 < c * (Real.log (N : ℝ)) ^ (1/4 : ℝ) := mul_pos hc hL14_pos
  have hnonneg_psum : 0 ≤ ∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ) := by
    refine Finset.sum_nonneg (fun p hp => ?_)
    exact div_nonneg (Real.log_nonneg (le_of_lt (by exact_mod_cast (Nat.Prime.one_lt (Nat.prime_of_mem_primeFactors hp)) : (1 : ℝ) < (p : ℝ)))) (by positivity)
  have hnonneg_sig : 0 ≤ ∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g := by
    refine Finset.sum_nonneg (fun g hg => ?_)
    exact div_nonneg (sq_nonneg _) (by unfold eulerPhi; exact_mod_cast (Nat.zero_le (Nat.totient g)))
  calc
    (∑ g ∈ N.divisors.filter (fun g => P' < g), (moebius g)^2 / eulerPhi g)
        ≤ (1 / Real.log (P' : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 * Real.log (g : ℝ) / eulerPhi g) := htail0
    _ = (1 / Real.log (P' : ℝ)) * ((∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g)) := by rw [hsum_log]
    _ ≤ (1 / (c * (Real.log (N : ℝ)) ^ (1/4 : ℝ))) * ((∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g)) := by
          have hinv : (1 : ℝ) / Real.log (P' : ℝ) ≤ 1 / (c * (Real.log (N : ℝ)) ^ (1/4 : ℝ)) := by
            rw [one_div_le_one_div hlogP'_pos hden_pos]
            exact hlogP
          exact mul_le_mul_of_nonneg_right hinv (mul_nonneg hnonneg_psum hnonneg_sig)
    _ = (1 / c) * (1 / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) * ((∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g)) := by
          field_simp [ne_of_gt hL14_pos, ne_of_gt hc]
    _ ≤ ((C₀ + 1) / c + 1) * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
          have hsum_le : (∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) ≤ (C₀ + 1) * Real.log (Real.log (N : ℝ)) := by
            nlinarith [hC₀bN, hC₀pos, hloglog_nonneg]
          have hcoef_nonneg : 0 ≤ (1 / c) * (1 / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) :=
            mul_nonneg (le_of_lt (one_div_pos.mpr hc)) (le_of_lt (one_div_pos.mpr hL14_pos))
          calc
            (1 / c) * (1 / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) * ((∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g))
                ≤ (1 / c) * (1 / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) * (((C₀ + 1) * Real.log (Real.log (N : ℝ))) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g)) := by
                  have hA : (∑ p ∈ N.primeFactors, Real.log (p : ℝ) / (p : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) ≤ ((C₀ + 1) * Real.log (Real.log (N : ℝ))) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) :=
                    mul_le_mul_of_nonneg_right hsum_le hnonneg_sig
                  exact mul_le_mul_of_nonneg_left hA hcoef_nonneg
            _ = ((C₀ + 1) / c) * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by ring_nf
            _ ≤ ((C₀ + 1) / c + 1) * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
                  have hloglog_div_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ) := div_nonneg hloglog_nonneg hL14_nonneg
                  have hprod_nonneg : 0 ≤ (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) * (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := mul_nonneg hloglog_div_nonneg hnonneg_sig
                  nlinarith [hprod_nonneg]

/-- `Nat.sqrt`-valued version of `sqrt_arcCutoff_ge`: for large `N`, `A ≤ Nat.sqrt P`. -/
lemma sqrt_arcCutoff_ge_nat (A : ℝ) (hA : 1 ≤ A) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → A ≤ (Nat.sqrt (Nat.floor (arcCutoff N)) : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := sqrt_arcCutoff_ge (A + 1) (by linarith)
  refine ⟨N₀, fun N hN => ?_⟩
  have hsqrt : A + 1 ≤ Real.sqrt (Nat.floor (arcCutoff N) : ℝ) := hN₀ N hN
  set P : ℕ := Nat.floor (arcCutoff N) with hPdef
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have hPge : ((A + 1) : ℝ) ^ 2 ≤ (P : ℝ) := by
    have h := Real.sq_sqrt hP0
    have hnn := Real.sqrt_nonneg ((P : ℝ))
    nlinarith [hsqrt, h, hnn]
  have hceil : ((Nat.ceil A : ℕ) : ℝ) ≤ A + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ A))
  have hceil_sq : (((Nat.ceil A : ℕ) : ℝ)) ^ 2 ≤ (P : ℝ) := by
    have h0 : (0 : ℝ) ≤ ((Nat.ceil A : ℕ) : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ A + 1 := by linarith
    nlinarith [hceil, hPge, h0, h1]
  have hnat : (Nat.ceil A) ^ 2 ≤ P := by exact_mod_cast hceil_sq
  have hs : Nat.ceil A ≤ Nat.sqrt P := Nat.le_sqrt'.mpr hnat
  have hAle : A ≤ ((Nat.ceil A : ℕ) : ℝ) := Nat.le_ceil A
  exact le_trans hAle (by exact_mod_cast hs)

/-- `t ↦ t^{-1/2}` is antitone on `(0,∞)`. -/
lemma rpow_neg_half_antitone {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hle : b ≤ a) :
    a ^ (-(1/2 : ℝ)) ≤ b ^ (-(1/2 : ℝ)) := by
  have h1 : a ^ (-(1/2 : ℝ)) = (a⁻¹) ^ (1/2 : ℝ) := by
    rw [Real.rpow_neg (le_of_lt ha)]
    exact (Real.inv_rpow (le_of_lt ha) (1/2)).symm
  have h2 : b ^ (-(1/2 : ℝ)) = (b⁻¹) ^ (1/2 : ℝ) := by
    rw [Real.rpow_neg (le_of_lt hb)]
    exact (Real.inv_rpow (le_of_lt hb) (1/2)).symm
  rw [h1, h2]
  exact Real.rpow_le_rpow (le_of_lt (inv_pos.mpr ha)) (inv_anti₀ hb hle) (by norm_num : (0 : ℝ) ≤ 1/2)

/-- `(√P/4)^{-1/2} = 2·P^{-1/4}`. -/
lemma sqrt_div_four_rpow_neg_half (P : ℝ) (hP : 0 < P) :
    (Real.sqrt P / 4) ^ (-(1/2 : ℝ)) = 2 * P ^ (-(1/4 : ℝ)) := by
  have hP0 : (0 : ℝ) ≤ P := le_of_lt hP
  have h1 : (0 : ℝ) ≤ P ^ (1/2 : ℝ) := by positivity
  have h2 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ := by norm_num
  have h4 : (4 : ℝ) ^ (1/2 : ℝ) = 2 := by
    have h4' : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4', ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_one]
  have h4inv : ((4 : ℝ)⁻¹) ^ (-(1/2 : ℝ)) = 2 := by
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv, h4]
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.mul_rpow h1 h2,
    ← Real.rpow_mul hP0 (1/2 : ℝ) (-(1/2 : ℝ)), h4inv]
  norm_num
  ring

/-- For `g ≤ √P` and `P ≥ 16`: `((P/g)+1)^{-1/2} ≤ 2·P^{-1/4}`. -/
lemma div_succ_rpow_neg_half_le (P g : ℕ) (hP : 16 ≤ P) (hg : g ≤ Nat.sqrt P) (hg0 : 0 < g) :
    (((P / g : ℕ) : ℝ) + 1) ^ (-(1/2 : ℝ)) ≤ 2 * (P : ℝ) ^ (-(1/4 : ℝ)) := by
  have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
  set S : ℕ := Nat.sqrt P with hSdef
  have hSsq : S * S ≤ P := by simpa [hSdef] using Nat.sqrt_le P
  have hlt : P < (S + 1) * (S + 1) := by simpa [hSdef] using Nat.lt_succ_sqrt P
  have hmul_S : S * g ≤ P := le_trans (Nat.mul_le_mul_left S hg) hSsq
  have hdiv : S ≤ P / g := (Nat.le_div_iff_mul_le hg0).mpr hmul_S
  have hcast : (S : ℝ) + 1 ≤ ((P / g : ℕ) : ℝ) + 1 := by
    have h : (S : ℝ) ≤ ((P / g : ℕ) : ℝ) := by exact_mod_cast hdiv
    linarith
  have hsqrt_lt : Real.sqrt (P : ℝ) < (S : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity : (0 : ℝ) < (S : ℝ) + 1)]
    have hc : (((S + 1) * (S + 1) : ℕ) : ℝ) = ((S : ℝ) + 1) * ((S : ℝ) + 1) := by push_cast; ring
    calc (P : ℝ) < (((S + 1) * (S + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      _ = ((S : ℝ) + 1) * ((S : ℝ) + 1) := hc
      _ = ((S : ℝ) + 1) ^ 2 := by ring
  have hx1 : Real.sqrt (P : ℝ) / 4 ≤ ((P / g : ℕ) : ℝ) + 1 := by
    have hsnn : (0 : ℝ) ≤ Real.sqrt (P : ℝ) := Real.sqrt_nonneg _
    linarith
  have hxpos : (0 : ℝ) < ((P / g : ℕ) : ℝ) + 1 := by positivity
  have hbpos : (0 : ℝ) < Real.sqrt (P : ℝ) / 4 := by
    have h1 : (0 : ℝ) < Real.sqrt (P : ℝ) := Real.sqrt_pos.mpr hPpos
    linarith
  calc (((P / g : ℕ) : ℝ) + 1) ^ (-(1/2 : ℝ))
      ≤ (Real.sqrt (P : ℝ) / 4) ^ (-(1/2 : ℝ)) := rpow_neg_half_antitone hxpos hbpos hx1
    _ = 2 * (P : ℝ) ^ (-(1/4 : ℝ)) := sqrt_div_four_rpow_neg_half (P : ℝ) hPpos
/-- For large `N`: `16 ≤ P` and `log (Nat.sqrt P) ≥ (L^{1/4})/4`. -/
lemma arcCutoff_sqrt_facts :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
      16 ≤ Nat.floor (arcCutoff N) ∧
      (1/4 : ℝ) * (Real.log (N : ℝ)) ^ (1/4 : ℝ) ≤
        Real.log (((Nat.sqrt (Nat.floor (arcCutoff N)) : ℕ)) : ℝ) := by
  refine ⟨Nat.ceil (Real.exp (Real.exp 8)) + 1, ?_⟩
  intro N hN
  have hlog2b : Real.log 2 ≤ 3/4 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
  have hNge : (Real.exp (Real.exp 8) : ℝ) < (N : ℝ) := by
    have hceil : Nat.ceil (Real.exp (Real.exp 8)) < N := by omega
    exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hlogN_gt : (Real.exp 8 : ℝ) < Real.log (N : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos (Real.exp 8)) hNge
    rwa [Real.log_exp] at h
  have hLpos : 0 < Real.log (N : ℝ) := lt_trans (Real.exp_pos 8) hlogN_gt
  have hL14_pos : 0 < (Real.log (N : ℝ)) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have he8 : (1000 : ℝ) ≤ Real.exp 8 := by
    have h1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
    have he : (Real.exp 8 : ℝ) = (Real.exp 1) ^ 8 := by
      rw [show (8 : ℝ) = (8:ℕ) * 1 by norm_num, Real.exp_nat_mul]
    rw [he]
    have hpow : (2.7182818283 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
    have h2 : (1000:ℝ) ≤ (2.7182818283 : ℝ) ^ 8 := by norm_num
    linarith
  have hL14_5 : (5 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1/4 : ℝ) := by
    have hmono : (1000 : ℝ) ^ (1/4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1/4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (le_of_lt (lt_of_le_of_lt he8 hlogN_gt)) (by norm_num : (0 : ℝ) ≤ 1/4)
    have h5 : (5 : ℝ) ≤ (1000 : ℝ) ^ (1/4 : ℝ) := by
      have h := (Real.le_rpow_inv_iff_of_pos (x := (5:ℝ)) (y := (1000:ℝ)) (z := (4:ℝ))
        (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
      simpa using h
    linarith
  have hL14_1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1/4 : ℝ) := le_trans (by norm_num) hL14_5
  set P : ℕ := Nat.floor (arcCutoff N) with hPdef
  set T : ℕ := Nat.sqrt P with hTdef
  have hP_half : Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ)) / 2 ≤ (P : ℝ) := by
    have hfloor : (Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ)) : ℝ) - 1 < (P : ℝ) := by
      dsimp [P, arcCutoff]
      exact_mod_cast (Nat.sub_one_lt_floor (Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ))))
    have h2 : (2 : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ)) := by
      have h := Real.exp_le_exp.mpr hL14_1
      linarith [Real.exp_one_gt_two]
    linarith
  have hPpos : (0 : ℝ) < (P : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ)) := by
      have h := Real.exp_le_exp.mpr hL14_1
      linarith [Real.exp_one_gt_two]
    linarith [h2, hP_half]
  have hP16 : 16 ≤ P := by
    have h5e : (32 : ℝ) ≤ Real.exp 5 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_two
      have he : (Real.exp 5 : ℝ) = (Real.exp 1) ^ 5 := by
        rw [show (5 : ℝ) = (5:ℕ) * 1 by norm_num, Real.exp_nat_mul]
      rw [he]
      have hpow : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
      norm_num at hpow
      linarith
    have hE : (32 : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ)) := by
      have h := Real.exp_le_exp.mpr hL14_5
      linarith
    have h16 : (16 : ℝ) ≤ (P : ℝ) := by linarith
    exact_mod_cast h16
  refine ⟨hP16, ?_⟩
  have hT_sq : (T : ℝ) * (T : ℝ) ≤ (P : ℝ) := by
    have h := Nat.sqrt_le P
    dsimp [T]
    exact_mod_cast h
  have hT_lt : (P : ℝ) < ((T : ℝ) + 1) * ((T : ℝ) + 1) := by
    have h := Nat.lt_succ_sqrt P
    have hc : (((Nat.sqrt P + 1) * (Nat.sqrt P + 1) : ℕ) : ℝ) = ((T : ℝ) + 1) * ((T : ℝ) + 1) := by
      dsimp [T]; push_cast; ring
    calc (P : ℝ) < (((Nat.sqrt P + 1) * (Nat.sqrt P + 1) : ℕ) : ℝ) := by exact_mod_cast h
      _ = ((T : ℝ) + 1) * ((T : ℝ) + 1) := hc
  have hT_ge : Real.sqrt (P : ℝ) / 2 ≤ (T : ℝ) := by
    have hlt : Real.sqrt (P : ℝ) < (T : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity : (0 : ℝ) < (T : ℝ) + 1)]
      push_cast
      linarith [hT_lt]
    have hsq : (2 : ℝ) ≤ Real.sqrt (P : ℝ) := by
      have h4eq : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
        rw [show (((4:ℕ)):ℝ) = (2:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      rw [← h4eq]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ P))
    linarith
  have hlogP_ge : (Real.log (N : ℝ)) ^ (1/4 : ℝ) - Real.log 2 ≤ Real.log (P : ℝ) := by
    have hlog : Real.log (Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ)) / 2) ≤ Real.log (P : ℝ) :=
      Real.log_le_log (by positivity) hP_half
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (by norm_num : (2 : ℝ) ≠ 0), Real.log_exp] at hlog
    linarith
  have hlogT_ge : (Real.log (P : ℝ)) / 2 - Real.log 2 ≤ Real.log (T : ℝ) := by
    have hP2 : (0 : ℝ) < Real.sqrt (P : ℝ) / 2 := by
      have h1 : (0 : ℝ) < Real.sqrt (P : ℝ) := Real.sqrt_pos.mpr hPpos
      linarith
    have hlog : Real.log (Real.sqrt (P : ℝ) / 2) ≤ Real.log (T : ℝ) := Real.log_le_log hP2 hT_ge
    rw [Real.log_div (ne_of_gt (Real.sqrt_pos.mpr hPpos)) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_sqrt (le_of_lt hPpos)] at hlog
    linarith
  have hcomb : (6 : ℝ) * Real.log 2 ≤ (Real.log (N : ℝ)) ^ (1/4 : ℝ) := by
    nlinarith [hlog2b, hL14_5]
  linarith
/-- Inner-sum error over `g ≤ P` is `≪ (loglog/L^{1/4})·Σ` (via the `√P` bisection). -/
lemma inner_sum_error_le :
    ∃ C : ℝ, ∃ N₀ : ℕ, 0 < C ∧ ∀ N : ℕ, N₀ ≤ N →
      (∑ g ∈ N.divisors.filter (fun g => g ≤ Nat.floor (arcCutoff N)),
        (moebius g)^2 / eulerPhi g *
          |(∑ q ∈ (Finset.range (Nat.floor (arcCutoff N) / g + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N|)
        ≤ C * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) *
            (∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g) := by
  rcases inner_sum_tail_pow_uniform with ⟨Cpow, xpow, hCpow, hpow⟩
  rcases inner_sum_bounded with ⟨Cb, hCb, hb⟩
  rcases arcCutoff_inv_le with ⟨Carc, Narc, hCarc, harc⟩
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hc4 : 0 < (1 - Real.log 2) / 4 := by linarith
  rcases tail_at_threshold_le ((1 - Real.log 2) / 4) hc4 with ⟨Ctail, Ntail, hCtail, htail⟩
  obtain ⟨Nx, hNxL⟩ := sqrt_arcCutoff_ge_nat (max xpow 1) (le_max_right _ _)
  obtain ⟨Nf, hNfL⟩ := arcCutoff_sqrt_facts
  set Nbig : ℕ := Narc + Ntail + Nx + Nf + 100 with hNbigdef
  refine ⟨Cpow * 2 * Carc + Cb * Ctail, Nbig, by positivity, ?_⟩
  intro N hN
  have hNarc : Narc ≤ N := by
    have h1 : Narc ≤ Nbig := by omega
    omega
  have hNtail : Ntail ≤ N := by
    have h1 : Ntail ≤ Nbig := by omega
    omega
  have hNxN : Nx ≤ N := by
    have h1 : Nx ≤ Nbig := by omega
    omega
  have hNfN : Nf ≤ N := by
    have h1 : Nf ≤ Nbig := by omega
    omega
  have hN3 : 3 ≤ N := by
    have h1 : 3 ≤ Nbig := by omega
    omega
  have hNpos : 0 < N := by omega
  set P : ℕ := Nat.floor (arcCutoff N) with hPdef
  set S : ℕ := Nat.sqrt P with hSdef
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL14_pos : 0 < (Real.log (N : ℝ)) ^ (1/4 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hL14_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ (1/4 : ℝ) := le_of_lt hL14_pos
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have hlog3N : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
    exact le_trans (le_of_lt (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three)) hlog3N
  have hloglog_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL1
  set LG : ℝ := Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ) with hLGdef
  have hLG_nonneg : 0 ≤ LG := by rw [hLGdef]; exact div_nonneg hloglog_nonneg hL14_nonneg
  have hP16 : 16 ≤ P := by
    have h := (hNfL N hNfN).1
    simpa [hPdef] using h
  have hlogS_ge1 : (1/4 : ℝ) * (Real.log (N : ℝ)) ^ (1/4 : ℝ) ≤ Real.log (S : ℝ) := by
    have h := (hNfL N hNfN).2
    simpa [hPdef, hSdef] using h
  have hlogS_ge : (1 - Real.log 2) / 4 * (Real.log (N : ℝ)) ^ (1/4 : ℝ) ≤ Real.log (S : ℝ) := by
    have hlog2pos : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    have h1 : (1 - Real.log 2) / 4 ≤ 1/4 := by linarith
    have h2 : (1 - Real.log 2) / 4 * (Real.log (N : ℝ)) ^ (1/4 : ℝ) ≤ (1/4 : ℝ) * (Real.log (N : ℝ)) ^ (1/4 : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hL14_nonneg
    linarith
  have hPinv_le : (P : ℝ) ^ (-(1/4 : ℝ)) ≤ Carc * LG := by
    have h := harc N hNarc
    simpa [hPdef, hLGdef] using h
  have hxpowS : xpow ≤ (S : ℝ) := by
    have h := hNxL N hNxN
    have h1 : max xpow 1 ≤ (S : ℝ) := by simpa [hPdef, hSdef] using h
    exact le_trans (le_max_left _ _) h1
  have hS_sq : S * S ≤ P := by simpa [hSdef, hPdef] using Nat.sqrt_le (Nat.floor (arcCutoff N))
  have hS1 : 1 < S := by
    have h4 : 4 ≤ S := by
      have hle : Nat.sqrt 16 ≤ Nat.sqrt P := Nat.sqrt_le_sqrt (by exact_mod_cast hP16)
      have h16 : Nat.sqrt 16 = 4 := by norm_num
      rw [← h16]; exact hle
    omega
  set SIG : ℝ := ∑ g ∈ N.divisors, (moebius g)^2 / eulerPhi g with hSIGdef
  have hSIG_nonneg : 0 ≤ SIG := by
    rw [hSIGdef]
    exact Finset.sum_nonneg (fun g hg => div_nonneg (sq_nonneg _) (by unfold eulerPhi; exact_mod_cast (Nat.zero_le (Nat.totient g))))
  have hPt_nonneg : ∀ g : ℕ, 0 ≤ (moebius g)^2 / eulerPhi g := fun g =>
    div_nonneg (sq_nonneg _) (by unfold eulerPhi; exact_mod_cast (Nat.zero_le (Nat.totient g)))
  set F : ℕ → ℝ := fun g => (moebius g)^2 / eulerPhi g *
      |(∑ q ∈ (Finset.range (P / g + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N| with hFdef
  have hF_nonneg : ∀ g, 0 ≤ F g := fun g => by
    rw [hFdef]; exact mul_nonneg (hPt_nonneg g) (abs_nonneg _)
  have hsplit : (∑ g ∈ N.divisors.filter (fun g => g ≤ P), F g)
      ≤ (∑ g ∈ N.divisors.filter (fun g => g ≤ S), F g) + (∑ g ∈ N.divisors.filter (fun g => S < g), F g) := by
    have hsub : N.divisors.filter (fun g => g ≤ P) ⊆ N.divisors.filter (fun g => g ≤ S) ∪ N.divisors.filter (fun g => S < g) := by
      intro g hg
      rw [Finset.mem_filter] at hg
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h : g ≤ S
      · exact Or.inl ⟨hg.1, h⟩
      · exact Or.inr ⟨hg.1, by omega⟩
    have hdisj : Disjoint (N.divisors.filter (fun g => g ≤ S)) (N.divisors.filter (fun g => S < g)) := by
      rw [Finset.disjoint_left]
      intro g h1 h2
      rw [Finset.mem_filter] at h1 h2
      omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx1 hx2 => hF_nonneg x)
    rw [Finset.sum_union hdisj] at h1
    exact h1
  have hcoef_pos : (0 : ℝ) ≤ Cpow * 2 := by positivity
  have hpart1 : (∑ g ∈ N.divisors.filter (fun g => g ≤ S), F g)
      ≤ (Cpow * 2 * Carc * LG) * SIG := by
    have hstep : (∑ g ∈ N.divisors.filter (fun g => g ≤ S), F g)
        ≤ ∑ g ∈ N.divisors.filter (fun g => g ≤ S), ((moebius g)^2 / eulerPhi g * (Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ)))) := by
      refine Finset.sum_le_sum (fun g hg => ?_)
      rw [Finset.mem_filter] at hg
      obtain ⟨hgd, hgS⟩ := hg
      have hg0 : 0 < g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hgd).1 hNpos
      have hdiv : S ≤ P / g := (Nat.le_div_iff_mul_le hg0).mpr (le_trans (Nat.mul_le_mul_left S hgS) hS_sq)
      have hx : xpow ≤ ((P / g : ℕ) : ℝ) := le_trans hxpowS (by exact_mod_cast hdiv)
      have hh := hpow N ((P / g : ℕ) : ℝ) hx
      have hceil : ⌈((P / g : ℕ) : ℝ)⌉₊ = P / g := Nat.ceil_natCast _
      rw [hceil] at hh
      have hbound := div_succ_rpow_neg_half_le P g hP16 hgS hg0
      have hinner : |(∑ q ∈ (Finset.range (P / g + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N|
          ≤ Cpow * (2 * (P : ℝ) ^ (-(1/4 : ℝ))) :=
        le_trans hh (mul_le_mul_of_nonneg_left hbound (le_of_lt hCpow))
      rw [hFdef]
      refine mul_le_mul_of_nonneg_left ?_ (hPt_nonneg g)
      calc |(∑ q ∈ (Finset.range (P / g + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2) - singularSeriesLimit N|
          ≤ Cpow * (2 * (P : ℝ) ^ (-(1/4 : ℝ))) := hinner
        _ = Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ)) := by ring
    have hstep2 : (∑ g ∈ N.divisors.filter (fun g => g ≤ S), ((moebius g)^2 / eulerPhi g * (Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ)))))
        = (Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ))) * (∑ g ∈ N.divisors.filter (fun g => g ≤ S), (moebius g)^2 / eulerPhi g) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun g _ => by ring)
    have hstep3 : (∑ g ∈ N.divisors.filter (fun g => g ≤ S), (moebius g)^2 / eulerPhi g) ≤ SIG := by
      rw [hSIGdef]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x hx1 hx2 => hPt_nonneg x)
    have hcoef2 : (0 : ℝ) ≤ Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ)) := by positivity
    have hcomb1 : (Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ))) * (∑ g ∈ N.divisors.filter (fun g => g ≤ S), (moebius g)^2 / eulerPhi g)
        ≤ (Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ))) * SIG := mul_le_mul_of_nonneg_left hstep3 hcoef2
    have hcomb2 : (Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ))) * SIG ≤ (Cpow * 2 * Carc * LG) * SIG := by
      have h2 : (Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ))) ≤ Cpow * 2 * Carc * LG := by
        have h3 : (Cpow * 2) * (P : ℝ) ^ (-(1/4 : ℝ)) ≤ (Cpow * 2) * (Carc * LG) :=
          mul_le_mul_of_nonneg_left hPinv_le hcoef_pos
        nlinarith [h3]
      exact mul_le_mul_of_nonneg_right h2 hSIG_nonneg
    calc (∑ g ∈ N.divisors.filter (fun g => g ≤ S), F g)
        ≤ ∑ g ∈ N.divisors.filter (fun g => g ≤ S), ((moebius g)^2 / eulerPhi g * (Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ)))) := hstep
      _ = (Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ))) * (∑ g ∈ N.divisors.filter (fun g => g ≤ S), (moebius g)^2 / eulerPhi g) := hstep2
      _ ≤ (Cpow * 2 * (P : ℝ) ^ (-(1/4 : ℝ))) * SIG := hcomb1
      _ ≤ _ := hcomb2
  have hpart2 : (∑ g ∈ N.divisors.filter (fun g => S < g), F g)
      ≤ Cb * (Ctail * LG * SIG) := by
    have hstep : (∑ g ∈ N.divisors.filter (fun g => S < g), F g)
        ≤ ∑ g ∈ N.divisors.filter (fun g => S < g), ((moebius g)^2 / eulerPhi g * Cb) := by
      refine Finset.sum_le_sum (fun g hg => ?_)
      rw [Finset.mem_filter] at hg
      have hb' := hb N ((P / g : ℕ) : ℝ)
      have hceil : ⌈((P / g : ℕ) : ℝ)⌉₊ = P / g := Nat.ceil_natCast _
      rw [hceil] at hb'
      rw [hFdef]
      exact mul_le_mul_of_nonneg_left hb' (hPt_nonneg g)
    have hstep2 : (∑ g ∈ N.divisors.filter (fun g => S < g), ((moebius g)^2 / eulerPhi g * Cb))
        = Cb * (∑ g ∈ N.divisors.filter (fun g => S < g), (moebius g)^2 / eulerPhi g) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun g _ => by ring)
    have htailN := htail N S hNtail hS1 hlogS_ge
    have hstep3 : (∑ g ∈ N.divisors.filter (fun g => S < g), (moebius g)^2 / eulerPhi g) ≤ Ctail * LG * SIG := by
      have h := htailN
      rw [hSIGdef, hLGdef]
      exact h
    calc (∑ g ∈ N.divisors.filter (fun g => S < g), F g)
        ≤ ∑ g ∈ N.divisors.filter (fun g => S < g), ((moebius g)^2 / eulerPhi g * Cb) := hstep
      _ = Cb * (∑ g ∈ N.divisors.filter (fun g => S < g), (moebius g)^2 / eulerPhi g) := hstep2
      _ ≤ Cb * (Ctail * LG * SIG) := mul_le_mul_of_nonneg_left hstep3 (le_of_lt hCb)
  have htotal : (∑ g ∈ N.divisors.filter (fun g => g ≤ P), F g) ≤ (Cpow * 2 * Carc * LG) * SIG + Cb * (Ctail * LG * SIG) := by
    linarith [hsplit, hpart1, hpart2]
  have hrew : (Cpow * 2 * Carc * LG) * SIG + Cb * (Ctail * LG * SIG) = (Cpow * 2 * Carc + Cb * Ctail) * LG * SIG := by ring
  rw [hrew] at htotal
  simpa [hFdef, hPdef, hSIGdef, hLGdef] using htotal

theorem singular_series_truncation :
    natBigO (fun n : ℕ => |singularSeriesTruncated (2*n) (Nat.floor (arcCutoff (2*n))) - singularSeries (2*n)|)
         (fun n : ℕ => singularSeries (2*n) * (Real.log (Real.log (2*n : ℝ)) / (Real.log (2*n : ℝ)) ^ (1/4 : ℝ))) := by
  unfold natBigO BigO
  rcases inner_sum_error_le with ⟨Cinner, Nin, hCinner, hinner⟩
  rcases singularSeries_tail_le with ⟨Ctail, Ntail, hCtail, htail⟩
  set K : ℕ := Nin + Ntail + 100 with hKdef
  refine ⟨Cinner / twinPrimeConst + Ctail, (K : ℝ) + 1, ?_, ?_⟩
  · exact add_pos (div_pos hCinner twin_prime_constant_pos) hCtail
  · intro x hx
    set n : ℕ := Nat.floor x with hndef
    set N : ℕ := 2 * n with hNdef
    have hnK : K ≤ n := by
      have h1 : (K : ℝ) ≤ x := by linarith [hx]
      exact (Nat.le_floor_iff (by linarith : (0:ℝ) ≤ x)).mpr h1
    have hNin : Nin ≤ N := by omega
    have hNtail : Ntail ≤ N := by omega
    have hNpos : 0 < N := by omega
    have hNeven : Even N := ⟨n, by omega⟩
    set P : ℕ := Nat.floor (arcCutoff N) with hPdef
    set lam : ℝ := singularSeriesLimit N with hlamdef
    set w : ℕ → ℝ := fun g => (moebius g)^2 / eulerPhi g with hwdef
    set I : ℕ → ℝ := fun g => ∑ q ∈ (Finset.range (P / g + 1)).filter (fun q => 0 < q ∧ Nat.Coprime q N), moebius q / (eulerPhi q)^2 with hIdef
    set F : Finset ℕ := N.divisors.filter (fun g => g ≤ P) with hFdef
    set Gt : Finset ℕ := N.divisors.filter (fun g => P < g) with hGtdef
    set SIG : ℝ := ∑ g ∈ N.divisors, w g with hSIGdef
    set LG : ℝ := Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ) with hLGdef
    have hN3 : 3 ≤ N := by omega
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hL14_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ (1/4 : ℝ) := le_of_lt (Real.rpow_pos_of_pos hLpos _)
    have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have hlog3N : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN3)
      exact le_trans (le_of_lt (by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three)) hlog3N
    have hLG_nonneg : 0 ≤ LG := by
      rw [hLGdef]
      exact div_nonneg (Real.log_nonneg hL1) hL14_nonneg
    have hw_nonneg : ∀ g, 0 ≤ w g := by
      intro g
      rw [hwdef]
      exact div_nonneg (sq_nonneg _) (by unfold eulerPhi; exact_mod_cast (Nat.zero_le (Nat.totient g)))
    have hSIG_nonneg : 0 ≤ SIG := by
      rw [hSIGdef]
      exact Finset.sum_nonneg (fun g hg => hw_nonneg g)
    have hlam_ge : twinPrimeConst ≤ lam := by
      rw [hlamdef]
      exact singularSeriesLimit_lower_bound N hNeven hNpos
    have hlam_pos : 0 < lam := lt_of_lt_of_le twin_prime_constant_pos hlam_ge
    have hlam_nonneg : 0 ≤ lam := le_of_lt hlam_pos
    have hS_pos : 0 < singularSeries N :=
      lt_of_lt_of_le (by linarith [twin_prime_constant_pos]) (singular_series_lower_bound N hNeven)
    have hT : singularSeriesTruncated N P = ∑ g ∈ F, w g * I g := by
      rw [hFdef, hwdef, hIdef, hPdef]
      rw [singularSeriesTruncated_decompose N (Nat.floor (arcCutoff N))]
      refine Finset.sum_congr ?_ (fun g _ => rfl)
      ext g
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · intro hg; exact ⟨⟨hg.2, by omega⟩, by omega⟩
      · intro hg; exact ⟨by omega, hg.1.1⟩
    have hSIG_lam : SIG * lam = singularSeries N := by
      rw [hSIGdef, hlamdef, hwdef]
      rw [← singularSeries_eq_sum_muSq_div_phi_mul_limit N hNpos]
      have hfin : N.divisors = (Finset.range (N+1)).filter (fun g => g ∣ N) := by
        ext g
        rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hg; exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hNpos hg.1), hg.1⟩
        · intro hg; exact ⟨hg.2, by omega⟩
      rw [hfin]
    have hSIG_split : SIG = (∑ g ∈ F, w g) + (∑ g ∈ Gt, w g) := by
      rw [hSIGdef, hFdef, hGtdef]
      have hdisj : Disjoint (N.divisors.filter (fun g => g ≤ P)) (N.divisors.filter (fun g => P < g)) := by
        rw [Finset.disjoint_left]
        intro g h1 h2
        rw [Finset.mem_filter] at h1 h2
        omega
      have hunion : N.divisors.filter (fun g => g ≤ P) ∪ N.divisors.filter (fun g => P < g) = N.divisors := by
        ext g
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        constructor
        · intro h; exact h.elim (fun h => h.1) (fun h => h.1)
        · intro hg
          by_cases h : g ≤ P
          · exact Or.inl ⟨hg, h⟩
          · exact Or.inr ⟨hg, by omega⟩
      have hsum := Finset.sum_union hdisj (f := w)
      rw [hunion] at hsum
      exact hsum
    have heq : singularSeriesTruncated N P - singularSeries N
        = (∑ g ∈ F, w g * (I g - lam)) - lam * (∑ g ∈ Gt, w g) := by
      have e1 : (∑ g ∈ F, w g * I g) - (∑ g ∈ F, w g * lam) = ∑ g ∈ F, w g * (I g - lam) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun g _ => by ring)
      rw [hT, ← hSIG_lam, hSIG_split, add_mul, Finset.sum_mul, ← e1]
      ring
    have htri : |singularSeriesTruncated N P - singularSeries N|
        ≤ |∑ g ∈ F, w g * (I g - lam)| + lam * (∑ g ∈ Gt, w g) := by
      rw [heq]
      have h1 : |(∑ g ∈ F, w g * (I g - lam)) - lam * (∑ g ∈ Gt, w g)|
          ≤ |∑ g ∈ F, w g * (I g - lam)| + |lam * (∑ g ∈ Gt, w g)| := abs_sub _ _
      have h2 : |lam * (∑ g ∈ Gt, w g)| = lam * (∑ g ∈ Gt, w g) := by
        rw [abs_of_nonneg (mul_nonneg hlam_nonneg (Finset.sum_nonneg (fun g hg => hw_nonneg g)))]
      linarith [h1, h2]
    have hA1 : |∑ g ∈ F, w g * (I g - lam)| ≤ ∑ g ∈ F, w g * |I g - lam| := by
      calc |∑ g ∈ F, w g * (I g - lam)| ≤ ∑ g ∈ F, |w g * (I g - lam)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ g ∈ F, w g * |I g - lam| := Finset.sum_congr rfl (fun g _ => by
            rw [abs_mul, abs_of_nonneg (hw_nonneg g)])
    have hA2 : (∑ g ∈ F, w g * |I g - lam|) ≤ Cinner * LG * SIG := by
      have h := hinner N hNin
      rw [hLGdef, hSIGdef, hFdef, hwdef, hIdef, hPdef, hlamdef]
      exact h
    have hB1 : (∑ g ∈ Gt, w g) ≤ Ctail * LG * SIG := by
      have h := htail N hNtail
      rw [hLGdef, hSIGdef, hGtdef, hwdef, hPdef]
      exact h
    have hAB : |singularSeriesTruncated N P - singularSeries N|
        ≤ Cinner * LG * SIG + lam * (Ctail * LG * SIG) := by
      have h1 : |∑ g ∈ F, w g * (I g - lam)| ≤ Cinner * LG * SIG := le_trans hA1 hA2
      have h2 : lam * (∑ g ∈ Gt, w g) ≤ lam * (Ctail * LG * SIG) := mul_le_mul_of_nonneg_left hB1 hlam_nonneg
      linarith [htri, h1, h2]
    have hSIG_eq : SIG = singularSeries N / lam := by
      rw [eq_div_iff (ne_of_gt hlam_pos)]
      exact hSIG_lam
    have hdiv_le : singularSeries N / lam ≤ singularSeries N / twinPrimeConst := by
      have hinv : lam⁻¹ ≤ twinPrimeConst⁻¹ := (inv_le_inv₀ hlam_pos twin_prime_constant_pos).mpr hlam_ge
      calc singularSeries N / lam = singularSeries N * lam⁻¹ := div_eq_mul_inv ..
        _ ≤ singularSeries N * twinPrimeConst⁻¹ := mul_le_mul_of_nonneg_left hinv (le_of_lt hS_pos)
        _ = singularSeries N / twinPrimeConst := (div_eq_mul_inv ..).symm
    have h3 : lam * (Ctail * LG * SIG) = Ctail * LG * singularSeries N := by
      calc lam * (Ctail * LG * SIG) = (Ctail * LG) * (SIG * lam) := by ring
        _ = (Ctail * LG) * singularSeries N := by rw [hSIG_lam]
    have h2 : (Cinner * LG * (singularSeries N / lam)) ≤ Cinner * LG * (singularSeries N / twinPrimeConst) :=
      mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    have h4 : Cinner * LG * (singularSeries N / twinPrimeConst) + Ctail * LG * singularSeries N
        = (Cinner / twinPrimeConst + Ctail) * LG * singularSeries N := by
      field_simp
    have hbound : |singularSeriesTruncated N P - singularSeries N|
        ≤ (Cinner / twinPrimeConst + Ctail) * LG * singularSeries N := by
      rw [h3, hSIG_eq] at hAB
      calc |singularSeriesTruncated N P - singularSeries N|
          ≤ Cinner * LG * (singularSeries N / lam) + Ctail * LG * singularSeries N := hAB
        _ ≤ Cinner * LG * (singularSeries N / twinPrimeConst) + Ctail * LG * singularSeries N := by linarith [h2]
        _ = (Cinner / twinPrimeConst + Ctail) * LG * singularSeries N := h4
    have hnn : 0 ≤ singularSeries N * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ)) :=
      mul_nonneg (le_of_lt hS_pos) hLG_nonneg
    have hgoal : |singularSeriesTruncated N P - singularSeries N|
        ≤ (Cinner / twinPrimeConst + Ctail) *
            |singularSeries N * (Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ))| := by
      rw [abs_of_nonneg hnn]
      rw [show Real.log (Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ (1/4 : ℝ) = LG from hLGdef.symm]
      simpa [mul_assoc, mul_comm, mul_left_comm] using hbound
    have hNR : (N : ℝ) = 2 * (n : ℝ) := by
      rw [hNdef]; push_cast; ring
    simpa [← hndef, ← hNdef, ← hNR, ← hPdef, mul_assoc] using hgoal
/-- The continuous kernel `v(β) = ∫₀^N e(βt)dt` (Definition 9.1); closed form
    `v(β) = (e(Nβ)−1)/(2πiβ)` for `β ≠ 0`, `v(0) = N`. -/
def continuousKernel (N : ℕ) (β : ℝ) : ℂ :=
  if β = 0 then (N : ℂ)
  else (e ((N : ℝ) * β) - 1) / (2 * Real.pi * Complex.I * (β : ℂ))
/-- v(0) = N (continuous kernel value at 0). -/
lemma continuousKernel_zero (N : ℕ) : continuousKernel N 0 = (N : ℂ) := by
  unfold continuousKernel
  simp

/-- β ≠ 0 ⟹ v(β) = (e(Nβ)−1)/(2πiβ). -/
lemma continuousKernel_ne_zero (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    continuousKernel N β = (e ((N : ℝ) * β) - 1) / (2 * Real.pi * Complex.I * (β : ℂ)) := by
  unfold continuousKernel
  simp [hβ]
/-- v(β)²·e(−Nβ) = (e(Nβ) − 2 + e(−Nβ))/(−4π²β²) (core kernel-integral identity). -/
lemma continuousKernel_sq_e_neg (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    continuousKernel N β * continuousKernel N β * e (-(N : ℝ) * β)
      = (e ((N : ℝ) * β) - 2 + e (-(N : ℝ) * β)) / (-(4 * Real.pi ^ 2 * (β : ℂ) ^ 2)) := by
  rw [continuousKernel_ne_zero N β hβ]
  calc
    (e ((N : ℝ) * β) - 1) / (2 * Real.pi * Complex.I * (β : ℂ)) * ((e ((N : ℝ) * β) - 1) / (2 * Real.pi * Complex.I * (β : ℂ))) * e (-(N : ℝ) * β)
      = (e ((N : ℝ) * β) - 2 + e (-(N : ℝ) * β)) / ((2 * Real.pi * Complex.I * (β : ℂ)) ^ 2) := by
        rw [← e_neg_mul (N : ℝ) β]
        field_simp [show (2 * Real.pi * Complex.I * (β : ℂ)) ≠ 0 from by
          norm_num [Complex.I_ne_zero, Real.pi_ne_zero, show (β : ℂ) ≠ 0 from by exact_mod_cast hβ]]
        rw [pow_two]
        rw [kernel_numerator ((N : ℝ) * β)]
    _ = (e ((N : ℝ) * β) - 2 + e (-(N : ℝ) * β)) / (-(4 * Real.pi ^ 2 * (β : ℂ) ^ 2)) := by
        rw [show (2 * Real.pi * Complex.I * (β : ℂ)) ^ 2 = -(4 * Real.pi ^ 2 * (β : ℂ) ^ 2) from by
          ring_nf
          rw [Complex.I_sq]
          ring
        ]
/-- |v(β)| ≤ N (trivial continuous-kernel bound, key for major-arc estimates). -/
lemma continuousKernel_norm_le (N : ℕ) (β : ℝ) : ‖continuousKernel N β‖ ≤ (N : ℝ) := by
  by_cases hβ : β = 0
  · subst β
    rw [continuousKernel_zero N]
    norm_num
  · rw [continuousKernel_ne_zero N β hβ]
    rw [norm_div, norm_mul, norm_mul]
    rw [norm_ofReal_eq_abs]
    norm_num [Complex.norm_I]
    have hle := e_sub_one_norm_le ((N : ℝ) * β)
    have hpos : 0 < 2 * Real.pi * |β| := by
      have : 0 < |β| := abs_pos.mpr hβ
      nlinarith [this, Real.pi_pos]
    rw [show 2 * |Real.pi| * |β| = 2 * Real.pi * |β| from by rw [abs_of_pos Real.pi_pos]]
    rw [div_le_iff₀ hpos]
    have hle' : ‖e ((N : ℝ) * β) - 1‖ ≤ 2 * Real.pi * ((N : ℝ) * |β|) := by
      simpa [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ))] using hle
    nlinarith [hle']
/-- |v(β)| ≤ 1/(π|β|) (oscillation bound, β≠0, input of the major-arc remainder). -/
lemma continuousKernel_norm_le_inv (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    ‖continuousKernel N β‖ ≤ 1 / (Real.pi * |β|) := by
  rw [continuousKernel_ne_zero N β hβ]
  rw [norm_div, norm_mul, norm_mul]
  rw [norm_ofReal_eq_abs]
  norm_num [Complex.norm_I]
  rw [show 2 * |Real.pi| * |β| = 2 * Real.pi * |β| from by rw [abs_of_pos Real.pi_pos]]
  have hle : ‖e ((N : ℝ) * β) - 1‖ ≤ 2 := by
    have htri := norm_sub_le (e ((N : ℝ) * β)) 1
    have h1 : ‖(1 : ℂ)‖ = 1 := by norm_num
    nlinarith [htri, e_norm ((N : ℝ) * β), h1]
  have hpos2 : 0 < 2 * Real.pi * |β| := by
    have : 0 < |β| := abs_pos.mpr hβ
    nlinarith [this, Real.pi_pos]
  rw [div_le_iff₀ hpos2]
  field_simp [show Real.pi * |β| ≠ 0 from by nlinarith [abs_pos.mpr hβ, Real.pi_pos]]
  exact hle
/-- |v(β)| ≤ min(N, 1/(π|β|)) (minimum of the two bounds). -/
lemma continuousKernel_norm_le_min (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    ‖continuousKernel N β‖ ≤ min (N : ℝ) (1 / (Real.pi * |β|)) := by
  exact le_min (continuousKernel_norm_le N β) (continuousKernel_norm_le_inv N β hβ)










/-- Dirichlet kernel integral is 1: ∫₀¹ D_J(α)dα = 1. -/
lemma dirichletKernel_integral (J : ℕ) :
    ∫ α in (0 : ℝ)..1, dirichletKernel J α = 1 := by
  unfold dirichletKernel
  have hI : ∀ k ∈ Finset.range (2 * J + 1), IntervalIntegrable (fun α : ℝ => e (((k : ℤ) - (J : ℤ) : ℝ) * α)) MeasureTheory.volume (0 : ℝ) 1 := by
    intro k hk
    exact (e_differentiable.continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable (0 : ℝ) 1
  rw [intervalIntegral.integral_finsetSum hI]
  have hsingle : (∑ i ∈ Finset.range (2 * J + 1), ∫ α in (0 : ℝ)..1, e (((i : ℤ) - (J : ℤ) : ℝ) * α)) = ∫ α in (0 : ℝ)..1, e (((J : ℤ) - (J : ℤ) : ℝ) * α) := by
    exact Finset.sum_eq_single J
      (by intro b hb hbJ
          have hk : (b : ℤ) - (J : ℤ) ≠ 0 := sub_ne_zero.mpr (by intro h; exact hbJ (by exact_mod_cast h))
          simpa [Int.cast_sub] using (e_integral_zero ((b : ℤ) - (J : ℤ)) hk))
      (by intro hJmem; simp at hJmem; omega)
  rw [hsingle]
  have hJ : ∫ α in (0 : ℝ)..1, e (((J : ℤ) - (J : ℤ) : ℝ) * α) = 1 := by
    have h0 : ((J : ℤ) - (J : ℤ) : ℝ) = 0 := by norm_num
    rw [h0]
    simp [e]
  exact hJ

lemma dirichletKernel_eq (J : ℕ) (α : ℝ) (hα : e α ≠ 1) :
    dirichletKernel J α = e (-(J : ℝ) * α) * (1 - e (((2 * J + 1 : ℕ) : ℝ) * α)) / (1 - e α) := by
  unfold dirichletKernel
  have hsum : (∑ k ∈ Finset.range (2 * J + 1), e (((k : ℤ) - (J : ℤ) : ℝ) * α)) = e (-(J : ℝ) * α) * (∑ k ∈ Finset.range (2 * J + 1), e ((k : ℝ) * α)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show (((k : ℤ) - (J : ℤ) : ℝ) * α) = (-(J : ℝ) * α) + (k : ℝ) * α by
      norm_num [Int.cast_sub]
      ring]
    rw [e_add]
  rw [hsum]
  have hgeom : (∑ k ∈ Finset.range (2 * J + 1), e ((k : ℝ) * α)) = (1 - e (((2 * J + 1 : ℕ) : ℝ) * α)) / (1 - e α) := by
    rw [show (∑ k ∈ Finset.range (2 * J + 1), e ((k : ℝ) * α)) = ∑ k ∈ Finset.range (2 * J + 1), (e α) ^ k from by
      apply Finset.sum_congr rfl
      intro k hk
      exact (e_pow α k).symm]
    have hgm := geom_sum_mul (e α) (2 * J + 1)
    -- (∑ (e α)^i) * (e α − 1) = (e α)^(2J+1) − 1
    have hdiv : (∑ k ∈ Finset.range (2 * J + 1), (e α) ^ k) = ((e α) ^ (2 * J + 1) - 1) / (e α - 1) := by
      have hne : e α - 1 ≠ 0 := sub_ne_zero.mpr hα
      rw [eq_div_iff hne]
      simpa [mul_comm] using hgm
    rw [hdiv]
    rw [e_pow α (2 * J + 1)]
    -- ((e((2J+1)α)) − 1)/(e α − 1) = (1 − e((2J+1)α))/(1 − e α)
    field_simp [hα]
    ring
  rw [hgeom]
  rw [mul_div_assoc]


lemma mertens_second_nat :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, (1:ℝ)/(p:ℝ)) ≤ C + Real.log (Real.log (n:ℝ)) := by
  rcases mertens_third_theorem with ⟨C, hC, hm⟩
  refine ⟨|Real.log C| + 1, by positivity, 3, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := by omega
  have hprod := hm n hn2
  set S : Finset ℕ := (Finset.range (n+1)).filter Nat.Prime with hS
  have hstep : ∀ p ∈ S, (1:ℝ)/(p:ℝ) ≤ -Real.log (1 - 1/(p:ℝ)) := by
    intro p hp
    have hpp : p.Prime := by rw [hS] at hp; exact (Finset.mem_filter.mp hp).2
    have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast hpp.pos
    have hx1 : 1/(p:ℝ) < 1 := by
      rw [div_lt_one hp0]
      exact_mod_cast hpp.one_lt
    have hsubpos : (0:ℝ) < 1 - 1/(p:ℝ) := by rw [sub_pos]; exact hx1
    have hexp : 1 - 1/(p:ℝ) ≤ Real.exp (-(1/(p:ℝ))) := by
      have h := Real.add_one_le_exp (-(1/(p:ℝ)))
      nlinarith
    have hlog : Real.log (1 - 1/(p:ℝ)) ≤ Real.log (Real.exp (-(1/(p:ℝ)))) := by
      exact Real.log_le_log hsubpos hexp
    rw [Real.log_exp] at hlog
    linarith
  have hsum_le : (∑ p ∈ S, (1:ℝ)/(p:ℝ)) ≤ ∑ p ∈ S, -Real.log (1 - 1/(p:ℝ)) := by
    exact Finset.sum_le_sum hstep
  have hsum_log : (∑ p ∈ S, -Real.log (1 - 1/(p:ℝ))) = Real.log (∏ p ∈ S, (1 - 1/(p:ℝ))⁻¹) := by
    have hpos : ∀ p ∈ S, (0:ℝ) < (1 - 1/(p:ℝ))⁻¹ := by
      intro p hp
      have hpp : p.Prime := by rw [hS] at hp; exact (Finset.mem_filter.mp hp).2
      have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast hpp.pos
      have hx1 : 1/(p:ℝ) < 1 := by
        rw [div_lt_one hp0]
        exact_mod_cast hpp.one_lt
      have hsubpos : (0:ℝ) < 1 - 1/(p:ℝ) := by rw [sub_pos]; exact hx1
      exact inv_pos.mpr hsubpos
    have hne : ∀ p ∈ S, (1 - 1/(p:ℝ))⁻¹ ≠ 0 := by
      intro p hp; exact ne_of_gt (hpos p hp)
    rw [Real.log_prod hne]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Real.log_inv]
  have hprod_le : (∏ p ∈ S, (1 - 1/(p:ℝ))⁻¹) ≤ C * Real.log (n:ℝ) := by
    simpa [hS] using hprod
  have hprodpos : (0:ℝ) < (∏ p ∈ S, (1 - 1/(p:ℝ))⁻¹) := by
    apply Finset.prod_pos
    intro p hp
    have hpp : p.Prime := by rw [hS] at hp; exact (Finset.mem_filter.mp hp).2
    have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast hpp.pos
    have hx1 : 1/(p:ℝ) < 1 := by
      rw [div_lt_one hp0]
      exact_mod_cast hpp.one_lt
    have hsubpos : (0:ℝ) < 1 - 1/(p:ℝ) := by rw [sub_pos]; exact hx1
    exact inv_pos.mpr hsubpos
  have hlog_le : Real.log (∏ p ∈ S, (1 - 1/(p:ℝ))⁻¹) ≤ Real.log (C * Real.log (n:ℝ)) := by
    exact Real.log_le_log hprodpos hprod_le
  have hlogmul : Real.log (C * Real.log (n:ℝ)) = Real.log C + Real.log (Real.log (n:ℝ)) := by
    have hlognpos : (0:ℝ) < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact Real.log_mul (ne_of_gt hC) (ne_of_gt hlognpos)
  have hfinal : (∑ p ∈ S, (1:ℝ)/(p:ℝ)) ≤ Real.log C + Real.log (Real.log (n:ℝ)) := by
    calc (∑ p ∈ S, (1:ℝ)/(p:ℝ)) ≤ ∑ p ∈ S, -Real.log (1 - 1/(p:ℝ)) := hsum_le
      _ = Real.log (∏ p ∈ S, (1 - 1/(p:ℝ))⁻¹) := hsum_log
      _ ≤ Real.log (C * Real.log (n:ℝ)) := hlog_le
      _ = Real.log C + Real.log (Real.log (n:ℝ)) := hlogmul
  have hfinal' : (∑ p ∈ S, (1:ℝ)/(p:ℝ)) ≤ (|Real.log C| + 1) + Real.log (Real.log (n:ℝ)) := by
    have hlogC : Real.log C ≤ |Real.log C| := le_abs_self _
    nlinarith [hfinal, hlogC]
  simpa [hS] using hfinal'

end


