import Goldbach.SumLogSqPrimes
import Mathlib.NumberTheory.Chebyshev

open scoped BigOperators
open Filter

noncomputable section

/-- The packaged `chebyshevTheta` agrees with mathlib's `θ`. -/
lemma chebyshevTheta_eq_theta (x : ℝ) : chebyshevTheta x = Chebyshev.theta x := by
  rw [chebyshevTheta, Chebyshev.theta_eq_sum_Icc]
  congr 1
  ext k
  simp [Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]

/-- The packaged `primeCount` agrees with mathlib's `π` at the floor (for `x ≥ 0`). -/
lemma primeCount_eq_primeCounting_floor (x : ℝ) (hx : 0 ≤ x) :
    primeCount x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  unfold primeCount
  congr 1
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp1, hpp, _⟩
    exact ⟨by omega, hpp⟩
  · rintro ⟨hp1, hpp⟩
    have hp3 : p ≤ ⌊x⌋₊ := by omega
    have h1 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hp3
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    exact ⟨hp1, hpp, by linarith⟩

/-- Abel-summation identity (mathlib's Chebyshev lemma, in package notation):
`π(x) = θ(x)/log x + ∫_2^x θ(t)/(t log²t) dt`. -/
lemma primeCount_eq_theta_div_add_integral (x : ℝ) (hx : 2 ≤ x) :
    primeCount x
      = chebyshevTheta x / Real.log x
        + ∫ t in (2 : ℝ)..x, chebyshevTheta t / (t * Real.log t ^ 2) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have h := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  rw [← primeCount_eq_primeCounting_floor x hx0] at h
  simp_rw [← chebyshevTheta_eq_theta] at h
  exact h