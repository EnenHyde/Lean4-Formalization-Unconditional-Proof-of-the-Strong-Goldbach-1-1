import Goldbach.Literature
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Harmonic.Bounds


/-!
# Towards `Σ_{q≤X} φ(q)/q = (6/π²)X + O(log²X)` (former axiom `totient_sum_estimate`)

First block: the Möbius square-sum `∑_n μ(n)/n² = 6/π²`, proved via Euler products.
-/
open ArithmeticFunction
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 4000000

/-- `μ(n)/n²` as a real-valued arithmetic function (with `0 ↦ 0`). -/
def muSqFun (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) ^ 2

lemma muSqFun_zero : muSqFun 0 = 0 := by simp [muSqFun]

lemma muSqFun_one : muSqFun 1 = 1 := by
  simp [muSqFun, ArithmeticFunction.moebius_apply_one]

lemma muSqFun_coprime {m n : ℕ} (h : m.Coprime n) :
    muSqFun (m * n) = muSqFun m * muSqFun n := by
  rcases Nat.eq_zero_or_pos m with hm | hm <;> rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hm; subst hn; simp [muSqFun]
  · subst hm
    have hn1 : n = 1 := (Nat.coprime_zero_left n).mp h
    subst hn1; simp [muSqFun]
  · subst hn
    have hm1 : m = 1 := (Nat.coprime_zero_right m).mp h
    subst hm1; simp [muSqFun]
  · have hm0 : m ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
    have hmu : ArithmeticFunction.moebius (m * n)
        = ArithmeticFunction.moebius m * ArithmeticFunction.moebius n :=
      isMultiplicative_moebius.2 h
    have hm0R : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    have hn0R : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    simp only [muSqFun, if_neg hm0, if_neg hn0, if_neg hmn0]
    rw [hmu]
    push_cast
    field_simp

lemma muSqFun_summable : Summable (fun n : ℕ => ‖muSqFun n‖) := by
  have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hbase
  intro n
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [muSqFun]
  · have hn0 : n ≠ 0 := by omega
    have hden : (0 : ℝ) < ((n : ℝ) ^ 2) := by positivity
    rw [muSqFun, if_neg hn0, Real.norm_eq_abs, abs_div, abs_of_pos hden]
    have habs : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := n)
      have h1 : ((|ArithmeticFunction.moebius n| : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by exact_mod_cast h
      simpa using h1
    exact div_le_div_of_nonneg_right habs hden.le
/-- `∑_{n} μ(n)/n² = 6/π²`. -/
theorem hasSum_mu_div_sq :
    HasSum (fun n : ℕ => muSqFun n) (6 / Real.pi ^ 2) := by
  have hsum : Summable (fun n : ℕ => muSqFun n) := muSqFun_summable.of_norm
  have hμprod : (∏' p : Nat.Primes, (∑' e : ℕ, muSqFun ((p : ℕ) ^ e)))
      = ∑' n : ℕ, muSqFun n :=
    EulerProduct.eulerProduct_tprod (f := fun n => muSqFun n) muSqFun_one
      (fun {m n} h => muSqFun_coprime h) muSqFun_summable muSqFun_zero
  have hfac : ∀ p : Nat.Primes, (∑' e : ℕ, muSqFun ((p : ℕ) ^ e))
      = 1 - 1 / ((p : ℕ) : ℝ) ^ 2 := by
    intro p
    have hp : Nat.Prime (p : ℕ) := p.prop
    have hpne : (p : ℕ) ≠ 0 := hp.ne_zero
    have hzero : ∀ e ∉ ({0, 1} : Finset ℕ), muSqFun ((p : ℕ) ^ e) = 0 := by
      intro e he
      have he0 : e ≠ 0 := by intro h0; exact he (by simp [h0])
      have he1 : e ≠ 1 := by intro h1; exact he (by simp [h1])
      have hpe : (p : ℕ) ^ e ≠ 0 := pow_ne_zero e hpne
      rw [muSqFun, if_neg hpe,
        ArithmeticFunction.moebius_apply_prime_pow hp he0, if_neg he1]
      simp
    rw [tsum_eq_sum hzero]
    have h0 : muSqFun ((p : ℕ) ^ 0) = 1 := by
      rw [pow_zero]; exact muSqFun_one
    have h1 : muSqFun ((p : ℕ) ^ 1) = -(1 / ((p : ℕ) : ℝ) ^ 2) := by
      rw [pow_one, muSqFun, if_neg hpne,
        ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      rw [neg_div]
    rw [Finset.sum_insert (by decide : (0:ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
    rw [h0, h1]
    ring
  -- ζ-side Euler product
  let g : ℕ →*₀ ℝ :=
    { toFun := fun n => (1 : ℝ) / (n : ℝ) ^ 2,
      map_zero' := by norm_num,
      map_one' := by norm_num,
      map_mul' := by
        intro m n
        rcases Nat.eq_zero_or_pos m with hm | hm <;> rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hm; norm_num
        · subst hm; norm_num
        · subst hn; norm_num
        · have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          push_cast
          field_simp }
  have hsum_g : Summable (fun n : ℕ => ‖g n‖) := by
    have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hfun : (fun n : ℕ => ‖g n‖) = fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 := by
      funext n
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; norm_num
      · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        show ‖(1 : ℝ) / (n : ℝ) ^ 2‖ = 1 / (n : ℝ) ^ 2
        exact Real.norm_of_nonneg (by positivity)
    rw [hfun]; exact hbase
  have htsum_g : (∑' n : ℕ, g n) = Real.pi ^ 2 / 6 := by
    have hfun : (fun n : ℕ => g n) = fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 := rfl
    rw [hfun]
    exact hasSum_zeta_two.tsum_eq
  have hζhas : HasProd (fun p : Nat.Primes => (1 - g (p : ℕ))⁻¹) (Real.pi ^ 2 / 6) := by
    have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum_g
    rwa [htsum_g] at h
  have hinv : HasProd (fun p : Nat.Primes => 1 - g (p : ℕ)) (6 / Real.pi ^ 2) := by
    have h := hζhas.inv₀ (by positivity : Real.pi ^ 2 / 6 ≠ 0)
    have hval : (Real.pi ^ 2 / 6)⁻¹ = 6 / Real.pi ^ 2 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [hval] at h
    simpa only [inv_inv] using h
  have hζtprod : (∏' p : Nat.Primes, (1 - g (p : ℕ))) = 6 / Real.pi ^ 2 :=
    hinv.tprod_eq
  have hmain : (∑' n : ℕ, muSqFun n) = 6 / Real.pi ^ 2 := by
    calc (∑' n : ℕ, muSqFun n)
        = ∏' p : Nat.Primes, (∑' e : ℕ, muSqFun ((p : ℕ) ^ e)) := hμprod.symm
      _ = ∏' p : Nat.Primes, (1 - g (p : ℕ)) := by
          apply tprod_congr
          intro p
          rw [hfac p]
          rfl
      _ = 6 / Real.pi ^ 2 := hζtprod
  exact hsum.hasSum_iff.mpr hmain

/-- `φ(n)/n = Σ_{d|n} μ(d)/d` for `n ≥ 1`. -/
lemma totient_div_eq_sum_moebius (n : ℕ) (hn : 0 < n) :
    (Nat.totient n : ℝ) / (n : ℝ)
      = ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) := by
  have hsum : ∀ m : ℕ, m > 0 → ∑ i ∈ m.divisors, (Nat.totient i : ℝ) = (m : ℝ) := by
    intro m hm
    have h := Nat.sum_totient m
    have hcast : (((∑ i ∈ m.divisors, Nat.totient i) : ℕ) : ℝ) = (m : ℝ) := by rw [h]
    simpa using hcast
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (Nat.totient n : ℝ)) (g := fun n => (n : ℝ))).mp hsum n hn
  rw [Nat.sum_divisorsAntidiagonal
    (fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℝ) * (b : ℝ))] at h
  have h2 : (∑ d ∈ n.divisors,
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((n / d : ℕ) : ℝ)) / (n : ℝ)
      = (Nat.totient n : ℝ) / (n : ℝ) := by rw [h]
  rw [Finset.sum_div] at h2
  rw [← h2]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hquotpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hqR : ((n / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hquotpos.ne'
  have hdiv : n / d * d = n := Nat.div_mul_cancel hdvd
  have hn_eq : (n : ℝ) = ((n / d : ℕ) : ℝ) * (d : ℝ) := by
    have hcast : (((n / d) * d : ℕ) : ℝ) = (n : ℝ) := by rw [hdiv]
    rw [Nat.cast_mul] at hcast
    linarith [hcast]
  rw [hn_eq]
  field_simp
/-- Number of multiples of `d` in `[1, M]` is `M / d` (for `d ≥ 1`). -/
lemma card_Icc_filter_dvd (d M : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card = M / d := by
  rw [show M / d = (Finset.range (M / d)).card from (Finset.card_range _).symm]
  symm
  refine Finset.card_bij (fun k _ => d * (k + 1)) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.succ_le_of_lt (Nat.mul_pos hd (Nat.succ_pos k)),
      calc d * (k + 1) ≤ d * (M / d) := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hk)
        _ ≤ M := Nat.mul_div_le M d⟩, dvd_mul_right d (k + 1)⟩
  · intro k1 hk1 k2 hk2 h
    have h' : k1 + 1 = k2 + 1 := Nat.eq_of_mul_eq_mul_left hd h
    omega
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hn2⟩, hdvd⟩ := hn
    obtain ⟨k, hk⟩ := hdvd
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0; rw [Nat.mul_zero] at hk; omega
      · exact hkpos
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hle : k ≤ M / d := by
        rw [Nat.le_div_iff_mul_le hd]
        calc k * d = d * k := Nat.mul_comm k d
          _ = n := hk.symm
          _ ≤ M := hn2
      omega
    · show d * (k - 1 + 1) = n
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hkpos)]
      exact hk.symm

/-- Swap of summation over divisors: `Σ_{n∈[1,N]} Σ_{d|n} f d = Σ_{d∈[1,N]} f d · (N/d)`. -/
lemma sum_Icc_divisors_swap (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d)
      = ∑ d ∈ Finset.Icc 1 N, f d * ((N / d : ℕ) : ℝ) := by
  have hinner : ∀ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d
      = ∑ d ∈ Finset.Icc 1 N, if d ∣ n then f d else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hd
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1 (by omega),
        le_trans (Nat.le_of_dvd (by omega) hd.1) hn.2⟩, hd.1⟩
    · intro hd
      exact ⟨hd.2, hn0⟩
  rw [show (∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f d)
      = ∑ n ∈ Finset.Icc 1 N, (∑ d ∈ Finset.Icc 1 N, if d ∣ n then f d else 0) from
    Finset.sum_congr rfl hinner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_Icc] at hd
  have hdpos : 0 < d := hd.1
  have hstep : (∑ n ∈ Finset.Icc 1 N, if d ∣ n then f d else 0)
      = (∑ n ∈ (Finset.Icc 1 N).filter (fun n => d ∣ n), f d) := by
    rw [Finset.sum_filter]
  rw [hstep, Finset.sum_const, card_Icc_filter_dvd d N hdpos, nsmul_eq_mul]
  ring

/-- Pointwise norm bound for `muSqFun`. -/
lemma muSqFun_norm_le (n : ℕ) : ‖muSqFun n‖ ≤ 1 / (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [muSqFun]
  · have hn0 : n ≠ 0 := by omega
    have hden : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [muSqFun, if_neg hn0, Real.norm_eq_abs, abs_div, abs_of_pos hden]
    have habs : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := n)
      have h1 : ((|ArithmeticFunction.moebius n| : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by exact_mod_cast h
      simpa using h1
    exact div_le_div_of_nonneg_right habs hden.le

/-- `∑_{k<n} 1/(N+k)² ≤ 2/N` for `N ≥ 1`. -/
lemma sum_range_inv_sq_shift_le (N n : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range n, (1 : ℝ) / ((N + k : ℕ) : ℝ) ^ 2) ≤ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  · -- split off k = 0
    have hsplit : (∑ k ∈ Finset.range n, (1 : ℝ) / ((N + k : ℕ) : ℝ) ^ 2)
        = 1 / (N : ℝ) ^ 2
          + ∑ k ∈ Finset.range (n - 1), (1 : ℝ) / ((N + (k + 1) : ℕ) : ℝ) ^ 2 := by
      conv_lhs => rw [show n = (n - 1) + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm]
      rw [Finset.sum_range_succ']
      ring
    rw [hsplit]
    have hbound : (∑ k ∈ Finset.range (n - 1), (1 : ℝ) / ((N + (k + 1) : ℕ) : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range (n - 1), ((1 : ℝ) / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have h1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
      have h2 : ((N + k : ℕ) : ℝ) ≤ ((N + (k + 1) : ℕ) : ℝ) := by
        have : N + k ≤ N + (k + 1) := by omega
        exact_mod_cast this
      have h3 : (0 : ℝ) < ((N + (k + 1) : ℕ) : ℝ) := by positivity
      have heq : (1 : ℝ) / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ)
          = (((N + (k + 1) : ℕ) : ℝ) - ((N + k : ℕ) : ℝ)) / (((N + k : ℕ) : ℝ) * ((N + (k + 1) : ℕ) : ℝ)) := by
        field_simp
      rw [heq]
      have hnum : (((N + (k + 1) : ℕ) : ℝ) - ((N + k : ℕ) : ℝ)) = 1 := by
        push_cast [Nat.cast_add]; ring
      rw [hnum]
      have hle : ((N + k : ℕ) : ℝ) * ((N + (k + 1) : ℕ) : ℝ)
          ≤ ((N + (k + 1) : ℕ) : ℝ) ^ 2 := by
        nlinarith [h1, h2, h3]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hle
    have htel : (∑ k ∈ Finset.range (n - 1),
          ((1 : ℝ) / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ)))
        = 1 / (N : ℝ) - 1 / ((N + (n - 1) : ℕ) : ℝ) := by
      have h := Finset.sum_range_sub' (fun k => (1 : ℝ) / ((N + k : ℕ) : ℝ)) (n - 1)
      simpa [Nat.zero_add] using h
    rw [htel] at hbound
    have hnonneg : (0 : ℝ) ≤ 1 / ((N + (n - 1) : ℕ) : ℝ) := by positivity
    have h1 : 1 / (N : ℝ) ^ 2 + (1 / (N : ℝ) - 1 / ((N + (n - 1) : ℕ) : ℝ))
        ≤ 1 / (N : ℝ) ^ 2 + 1 / (N : ℝ) := by linarith
    have h2 : 1 / (N : ℝ) ^ 2 + 1 / (N : ℝ) ≤ 2 / (N : ℝ) := by
      have h3 : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
        apply one_div_le_one_div_of_le hNpos
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      have h4 : 2 / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
      rw [h4]
      linarith [h3]
    linarith [hbound, h1, h2]
/-- `∑' k, 1/(N+k)² ≤ 2/N`. -/
lemma tsum_inv_sq_shift_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, (1 : ℝ) / ((N + k : ℕ) : ℝ) ^ 2) ≤ 2 / (N : ℝ) := by
  apply Real.tsum_le_of_sum_le
  · intro k; positivity
  · intro u
    rcases Finset.eq_empty_or_nonempty u with rfl | hne
    · simp only [Finset.sum_empty]
      positivity
    · have hsub : u ⊆ Finset.range (u.max' hne + 1) := by
        intro k hk
        rw [Finset.mem_range]
        have := Finset.le_max' u k hk
        omega
      calc (∑ k ∈ u, (1 : ℝ) / ((N + k : ℕ) : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.range (u.max' hne + 1), (1 : ℝ) / ((N + k : ℕ) : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
        _ ≤ 2 / (N : ℝ) := sum_range_inv_sq_shift_le N (u.max' hne + 1) hN

/-- Tail bound: `|Σ'_k μ(N+k)/(N+k)²| ≤ 2/N` for `N ≥ 1`. -/
lemma muSqFun_tail_le (N : ℕ) (hN : 1 ≤ N) :
    |(∑' k : ℕ, muSqFun (N + k))| ≤ 2 / (N : ℝ) := by
  -- summability of the shifted norm series
  have hnorm : Summable (fun k : ℕ => ‖muSqFun (N + k)‖) :=
    muSqFun_summable.comp_injective (fun a b h => Nat.add_left_cancel h)
  -- summability of the comparison series
  have hcmp : Summable (fun k : ℕ => (1 : ℝ) / ((N + k : ℕ) : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0; simp only [Nat.zero_add]
      exact Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    · exact (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (fun a b h => Nat.add_left_cancel h)
  have h1 : |(∑' k : ℕ, muSqFun (N + k))| ≤ ∑' k : ℕ, ‖muSqFun (N + k)‖ :=
    norm_tsum_le_tsum_norm hnorm
  have h2 : (∑' k : ℕ, ‖muSqFun (N + k)‖) ≤ ∑' k : ℕ, (1 : ℝ) / ((N + k : ℕ) : ℝ) ^ 2 :=
    hnorm.tsum_le_tsum (fun k => muSqFun_norm_le (N + k)) hcmp
  have h3 : (∑' k : ℕ, (1 : ℝ) / ((N + k : ℕ) : ℝ) ^ 2) ≤ 2 / (N : ℝ) :=
    tsum_inv_sq_shift_le N hN
  linarith [h1, h2, h3]

/-- `Σ_{d∈[1,M]} 1/d ≤ 1 + log M`. -/
lemma harmonic_Icc_le_log (M : ℕ) :
    (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rcases Nat.eq_zero_or_pos M with hM0 | hMpos
      · subst hM0; norm_num
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
        have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hlog_eq : Real.log (((M : ℝ) + 1) / (M : ℝ))
            = Real.log ((M : ℝ) + 1) - Real.log (M : ℝ) := by
          rw [Real.log_div (by positivity) (by positivity)]
        have hx : 0 < ((M : ℝ) + 1) / (M : ℝ) := by positivity
        have hle := Real.one_sub_inv_le_log_of_pos hx
        have hsimp : 1 - (((M : ℝ) + 1) / (M : ℝ))⁻¹ = 1 / ((M : ℝ) + 1) := by
          field_simp
          ring
        rw [hsimp, hlog_eq] at hle
        linarith [ih, hle]

/-- `Σ_{d<N} μ(d)/d² = 6/π² + O(1/N)`. -/
lemma sum_muSq_range_close (N : ℕ) (hN : 1 ≤ N) :
    |(∑ d ∈ Finset.range N, muSqFun d) - 6 / Real.pi ^ 2| ≤ 2 / (N : ℝ) := by
  have hsum := hasSum_mu_div_sq.summable.sum_add_tsum_nat_add N
  have htail : |(∑' i : ℕ, muSqFun (i + N))| ≤ 2 / (N : ℝ) := by
    have hfun : (fun i : ℕ => muSqFun (i + N)) = fun i : ℕ => muSqFun (N + i) := by
      funext i; rw [Nat.add_comm]
    rw [hfun]
    exact muSqFun_tail_le N hN
  have htsum : (∑' i : ℕ, muSqFun i) = 6 / Real.pi ^ 2 := hasSum_mu_div_sq.tsum_eq
  have hEq : (∑ d ∈ Finset.range N, muSqFun d) - 6 / Real.pi ^ 2 = -(∑' i : ℕ, muSqFun (i + N)) := by
    linarith
  rw [hEq, abs_neg]
  exact htail
