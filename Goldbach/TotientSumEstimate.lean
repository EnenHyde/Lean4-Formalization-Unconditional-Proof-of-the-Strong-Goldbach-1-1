import Goldbach.Literature
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.ArithmeticFunction.Moebius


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