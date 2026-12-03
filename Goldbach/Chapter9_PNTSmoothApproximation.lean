import Goldbach.Definitions
import Goldbach.Chapter8_CharacterDecomposition
import Goldbach.Literature

/-!
# Chapter 9: The Prime Number Theorem and Smooth Approximation

§9.1 continuous kernels v, Phi_k (Def 9.1, Lemma 9.2)
§9.2 smooth approximation (Lemma 9.3)
§9.3 principal character (Cor 9.4)
§9.4 prime-sum third-order expansion (Lemma 9.5)
§9.5 non-principal VK bound (Cor 9.7)
-/

open scoped BigOperators
open Complex
open Classical

noncomputable section

/-- continuous kernel v(beta) = ∫_0^N e(beta t) dt (Def 9.1). -/
def v (N : ℕ) (β : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..(N : ℝ), e (β * t)

/-- continuous kernel Phi_k(beta) = ∫_2^N log^k(N/t) e(beta t) dt (Def 9.1). -/
def Phi (N : ℕ) (k : ℕ) (β : ℝ) : ℂ :=
  ∫ t in (2 : ℝ)..(N : ℝ), (Real.log ((N : ℝ) / t)) ^ k * e (β * t)

/-- Auxiliary: ∫₀ᴺ e^{ct} dt = (e^{cN} − 1)/c (c ≠ 0, complex exponential interval integral). -/
lemma integral_exp_mul (N : ℕ) (c : ℂ) (hc : c ≠ 0) :
    (∫ t in (0 : ℝ)..(N : ℝ), Complex.exp (c * t)) = (Complex.exp (c * (N : ℝ)) - 1) / c := by
  letI : NormedSpace ℝ ℂ := NormedAlgebra.toNormedSpace (𝕜' := ℂ)
  have hderiv : deriv (fun t : ℝ => Complex.exp (c * t) / c) = (fun t : ℝ => Complex.exp (c * t)) := by
    funext t
    have h : deriv (fun t : ℝ => Complex.exp (c * t)) t = c * Complex.exp (c * t) := by
      have hh : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c t := by
        simpa using (HasDerivAt.const_mul c (Complex.ofRealCLM.hasDerivAt : HasDerivAt (⇑Complex.ofRealCLM) (1 : ℂ) t))
      have hcomp := (Complex.hasDerivAt_exp (c * t)).comp t hh
      change deriv (Complex.exp ∘ fun t => c * ↑t) t = c * Complex.exp (c * ↑t)
      rw [hcomp.deriv]
      rw [mul_comm]
    calc
      deriv (fun t : ℝ => Complex.exp (c * t) / c) t
        = deriv (fun t : ℝ => Complex.exp (c * t)) t / c := by simp [deriv_div_const]
      _ = (c * Complex.exp (c * t)) / c := by rw [h]
      _ = Complex.exp (c * t) := by field_simp [hc]
  rw [intervalIntegral.integral_deriv_eq_sub' (fun t => Complex.exp (c * t) / c) hderiv]
  · simp [Complex.exp_zero]
    field_simp [hc]
  · intro x hx; fun_prop
  · fun_prop

/-- Lemma 9.2 explicit: v(beta) = (e(N beta) - 1) / (2 pi i beta) for beta != 0. -/
lemma v_explicit (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    v N β = (e ((N : ℝ) * β) - 1) / (2 * Real.pi * Complex.I * β) := by
  unfold v e
  have hc : (2 * Real.pi * Complex.I * β : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num [Complex.I_ne_zero, Real.pi_ne_zero]) Complex.I_ne_zero) (by exact_mod_cast hβ)
  simpa [mul_assoc, mul_comm, mul_left_comm] using (integral_exp_mul N (2 * Real.pi * Complex.I * β) hc)

/-- Lemma 9.2 zero: v(0) = N. -/
lemma v_zero (N : ℕ) : v N 0 = (N : ℂ) := by
  unfold v
  simp [e, intervalIntegral.integral_const]

/-- Lemma 9.2 bound: |v(beta)| <= 1/(pi |beta|) for beta != 0. -/
lemma v_bound (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    ‖v N β‖ ≤ 1 / (Real.pi * |β|) := by
  rw [v_explicit N β hβ]
  rw [Complex.norm_div]
  have h1 : ‖e ((N : ℝ) * β) - 1‖ ≤ 2 := by
    calc
      ‖e ((N : ℝ) * β) - 1‖ ≤ ‖e ((N : ℝ) * β)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [show ‖e ((N : ℝ) * β)‖ = 1 from by
          rw [e, Complex.norm_exp]
          simp]
        norm_num
  have h2 : ‖2 * Real.pi * Complex.I * β‖ = 2 * Real.pi * |β| := by
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_mul]
    norm_num [Complex.norm_I, Complex.normSq_ofReal, Real.sqrt_sq_eq_abs, Real.pi_pos.le]
  rw [h2]
  have h3 : ‖e ((N : ℝ) * β) - 1‖ / (2 * Real.pi * |β|) ≤ 2 / (2 * Real.pi * |β|) := by
    exact div_le_div_of_nonneg_right h1 (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (abs_nonneg β))
  have h4 : 2 / (2 * Real.pi * |β|) = 1 / (Real.pi * |β|) := by
    field_simp [show |β| ≠ 0 from by exact_mod_cast (ne_of_gt (abs_pos.mpr hβ)), Real.pi_ne_zero]
  calc
    ‖e ((N : ℝ) * β) - 1‖ / (2 * Real.pi * |β|) ≤ 2 / (2 * Real.pi * |β|) := h3
    _ = 1 / (Real.pi * |β|) := h4

/-- Abel partial summation (structural identity of §9.2): ∑_{n≤N} Λ(n) f(n) = f(N)ψ(N) − ∑_{n<N} (f(n+1)−f(n))ψ(n). -/
lemma vonMangoldt_sum_abel (N : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range (N + 1), f n * (vonMangoldt n : ℂ)) =
      f N * (∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ)) - ∑ n ∈ Finset.range N, (f (n + 1) - f n) * (∑ k ∈ Finset.range (n + 1), (vonMangoldt k : ℂ)) := by
  simpa using (Finset.sum_range_by_parts f (fun i => (vonMangoldt i : ℂ)) (N + 1))

lemma integral_texp (N : ℕ) (c : ℂ) (hc : c ≠ 0) :
    (∫ t in (0 : ℝ)..(N : ℝ), (t : ℂ) * Complex.exp (c * t)) = ((c * (N : ℝ) - 1) * Complex.exp (c * (N : ℝ)) + 1) / c^2 := by
  letI : NormedSpace ℝ ℂ := NormedAlgebra.toNormedSpace (𝕜' := ℂ)
  have hderiv : deriv (fun t : ℝ => ((c * t - 1) * Complex.exp (c * t)) / c^2) = (fun t : ℝ => (t : ℂ) * Complex.exp (c * t)) := by
    funext t
    change deriv (fun x : ℝ => ((c * x - 1) * Complex.exp (c * x)) / c^2) t = (t : ℂ) * Complex.exp (c * t)
    rw [deriv_div_const]
    change deriv ((fun x : ℝ => c * x - 1) * (fun x : ℝ => Complex.exp (c * x))) t / c^2 = (t : ℂ) * Complex.exp (c * t)
    rw [deriv_mul (by fun_prop) (by fun_prop)]
    change (deriv (fun x : ℝ => c * x - 1) t * Complex.exp (c * t) + (c * t - 1) * deriv (fun x : ℝ => Complex.exp (c * x)) t) / c^2 = (t : ℂ) * Complex.exp (c * t)
    have h_exp : deriv (fun x : ℝ => Complex.exp (c * x)) t = c * Complex.exp (c * t) := by
      have hh : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (HasDerivAt.const_mul c (Complex.ofRealCLM.hasDerivAt : HasDerivAt (⇑Complex.ofRealCLM) (1 : ℂ) t))
      have hcomp := (Complex.hasDerivAt_exp (c * t)).comp t hh
      change deriv (Complex.exp ∘ fun x => c * ↑x) t = c * Complex.exp (c * ↑t)
      rw [hcomp.deriv]
      rw [mul_comm]
    rw [h_exp]
    have h_ofReal : deriv Complex.ofReal t = 1 := by exact Complex.ofRealCLM.hasDerivAt.deriv
    simp [deriv_sub, deriv_const_mul, deriv_const, h_ofReal]
    field_simp [hc]
    ring
  rw [intervalIntegral.integral_deriv_eq_sub' (fun t => ((c * t - 1) * Complex.exp (c * t)) / c^2) hderiv]
  · simp [Complex.exp_zero]
    ring
  · intro x hx; fun_prop
  · fun_prop

/-- Main-term identity (ψ=t part of Lemma 9.4): N·e^{cN} − c∫₀ᴺ t·e^{ct}dt = (e^{cN}−1)/c = v(β). -/
lemma mainTermIdentity_c (N : ℕ) (c : ℂ) (hc : c ≠ 0) :
    (N : ℂ) * Complex.exp (c * (N : ℝ)) - c * (∫ t in (0 : ℝ)..(N : ℝ), (t : ℂ) * Complex.exp (c * t)) = (Complex.exp (c * (N : ℝ)) - 1) / c := by
  rw [integral_texp N c hc]
  field_simp [hc]
  norm_num [Complex.ofReal_natCast]
  ring_nf

/-- Exponential-homomorphism factorization: e(β(n+1)) − e(βn) = e(βn)(e(β) − 1) (key of the discrete→integral bridge). -/
lemma e_step_diff (β : ℝ) (n : ℕ) :
    e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ)) = e (β * (n : ℝ)) * (e β - 1) := by
  rw [show β * ((n + 1 : ℕ) : ℝ) = β * (n : ℝ) + β from by
    rw [Nat.cast_add, Nat.cast_one]
    ring]
  rw [(e_add (β * (n : ℝ)) β).symm]
  ring_nf

/-- Discrete factorization identity (Abel partial summation + exponential-homomorphism factorization):
    ∑Λ(n)e(βn) = ψ(N)e(Nβ) − (e(β)−1)·∑_{n<N} ψ(n)e(βn). This is the discrete intermediate step of the Abel–Stieltjes bridge. -/
lemma vonMangoldt_sum_factorized (N : ℕ) (β : ℝ) :
    (∑ n ∈ Finset.range (N + 1), e (β * (n : ℝ)) * (vonMangoldt n : ℂ)) =
      e ((N : ℝ) * β) * (chebyshevPsi (N : ℝ) : ℂ) - (e β - 1) * (∑ n ∈ Finset.range N, e (β * (n : ℝ)) * (chebyshevPsi (n : ℝ) : ℂ)) := by
  rw [vonMangoldt_sum_abel N (fun n => e (β * (n : ℝ)))]
  have hPsi : ∀ m, (∑ k ∈ Finset.range (m + 1), (vonMangoldt k : ℂ)) = (chebyshevPsi (m : ℝ) : ℂ) := by
    intro m; unfold chebyshevPsi; simp [Nat.floor_natCast]
  simp_rw [hPsi]
  rw [show e (β * (N : ℝ)) = e ((N : ℝ) * β) from by rw [mul_comm]]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [e_step_diff β n]
  ring_nf

/-- Bound of e(β)−1 (the O(1) term of the paper's (8.5)): ‖e(β)−1‖ ≤ 4π|β| (for 2π|β| ≤ 1). -/
lemma e_sub_one_bound (β : ℝ) (hβ : 2 * Real.pi * |β| ≤ 1) :
    ‖e β - 1‖ ≤ 2 * (2 * Real.pi * |β|) := by
  have hx : ‖(2 * Real.pi * Complex.I * β : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_mul, Complex.norm_mul]
    norm_num [Complex.norm_I, Complex.normSq_ofReal, Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos]
    exact hβ
  have h := Complex.norm_exp_sub_one_le (x := 2 * Real.pi * Complex.I * β) hx
  unfold e at h ⊢
  have hnorm : ‖2 * Real.pi * Complex.I * β‖ = 2 * Real.pi * |β| := by
    rw [Complex.norm_mul, Complex.norm_mul]
    norm_num [Complex.norm_I, Complex.normSq_ofReal, Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm] at h
  simpa using h

/-- PNT error E(t) = ψ(t) − t (error term of Lemma 9.4). -/
def pntError (t : ℝ) : ℝ := chebyshevPsi t - t

/-- One-step difference of the PNT error: E(n+1) − E(n) = Λ(n+1) − 1 (key of the Abel cancellation). -/
lemma pntError_step (n : ℕ) :
    pntError ((n + 1 : ℕ) : ℝ) - pntError (n : ℝ) = (vonMangoldt (n + 1) : ℝ) - 1 := by
  unfold pntError chebyshevPsi
  simp only [Nat.floor_natCast]
  rw [Finset.sum_range_succ]
  rw [Nat.cast_add, Nat.cast_one]
  ring


/-- Derivative of e: deriv e t = 2πi·e t. -/
lemma e_deriv (t : ℝ) : deriv e t = 2 * Real.pi * Complex.I * e t := by
  letI : NormedSpace ℝ ℂ := NormedAlgebra.toNormedSpace (𝕜' := ℂ)
  unfold e
  have hh : HasDerivAt (fun x : ℝ => (2 * Real.pi * Complex.I) * (x : ℂ)) (2 * Real.pi * Complex.I) t := by
    simpa using (HasDerivAt.const_mul (2 * Real.pi * Complex.I) (Complex.ofRealCLM.hasDerivAt : HasDerivAt (⇑Complex.ofRealCLM) (1 : ℂ) t))
  have hcomp := (Complex.hasDerivAt_exp ((2 * Real.pi * Complex.I) * t)).comp t hh
  change deriv (Complex.exp ∘ fun x => (2 * Real.pi * Complex.I) * ↑x) t = 2 * Real.pi * Complex.I * Complex.exp ((2 * Real.pi * Complex.I) * t)
  rw [hcomp.deriv]
  ring_nf

/-- e is continuous. -/
lemma e_continuous : Continuous e := by
  unfold e
  fun_prop

/-- e is differentiable. -/
lemma e_differentiable : Differentiable ℝ e := by
  unfold e
  fun_prop

/-- Chain-rule derivative of e(β·): deriv (e(β·)) t = 2πiβ·e(βt). -/
lemma e_deriv_mul (β t : ℝ) : deriv (fun x : ℝ => e (β * x)) t = 2 * Real.pi * Complex.I * β * e (β * t) := by
  change deriv (e ∘ (fun x : ℝ => β * x)) t = 2 * Real.pi * Complex.I * β * e (β * t)
  rw [deriv.scomp t (e_differentiable (β * t)) (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => β * x) t)]
  rw [e_deriv (β * t)]
  simp [deriv_const_mul, deriv_id]
  ring_nf

lemma e_differentiableAt (t : ℝ) : DifferentiableAt ℝ e t := by
  unfold e
  fun_prop

/-- Single-interval FTC (core of the bridge): e(β(n+1)) − e(βn) = 2πiβ∫ₙ^{n+1}e(βt)dt. -/
lemma e_step_integral (β : ℝ) (n : ℕ) :
    e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ)) = 2 * Real.pi * Complex.I * β * (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), e (β * t)) := by
  have hftc : (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), deriv (fun x => e (β * x)) t) = e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ)) := by
    exact intervalIntegral.integral_deriv_eq_sub' (fun x => e (β * x)) (by rfl : deriv (fun x => e (β * x)) = deriv (fun x => e (β * x)))
      (by intro x hx; exact (e_differentiable (β * x)).comp x (by fun_prop : DifferentiableAt ℝ (fun y : ℝ => β * y) x))
      (by
        rw [show deriv (fun x => e (β * x)) = fun x => 2 * Real.pi * Complex.I * β * e (β * x) from by funext x; exact e_deriv_mul β x]
        exact Continuous.continuousOn ((continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))) : Continuous (fun x : ℝ => (2 * Real.pi * Complex.I * β) * e (β * x)))
      )
  rw [← hftc]
  rw [show (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), deriv (fun x => e (β * x)) t) = (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), 2 * Real.pi * Complex.I * β * e (β * t)) from by
    congr 1
    funext t
    rw [e_deriv_mul, mul_assoc]]
  rw [intervalIntegral.integral_const_mul]

/-- ∫₀¹ e(kx)dx = 0 (k≠0, core of Fourier orthogonality). -/
lemma e_integral_zero (k : ℤ) (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, e ((k : ℝ) * x) = 0 := by
  have h := e_step_integral (k : ℝ) 0
  norm_num at h
  rw [e_int k] at h
  have h0 : e (0 : ℝ) = 1 := by simpa using e_int 0
  rw [h0] at h
  norm_num at h
  exact h.resolve_left hk

lemma e_integral_orthonormal (n m : ℤ) :
    ∫ x in (0 : ℝ)..1, e ((n : ℝ) * x) * e (-((m : ℝ) * x)) = if n = m then 1 else 0 := by
  have hprod : (fun x : ℝ => e ((n : ℝ) * x) * e (-((m : ℝ) * x))) = fun x => e ((((n : ℤ) - m : ℤ) : ℝ) * x) := by
    funext x
    rw [e_add]
    congr 1
    rw [show (n : ℝ) * x + (-((m : ℝ) * x)) = (((n : ℤ) - m : ℤ) : ℝ) * x by
      norm_num [Int.cast_sub]
      ring]
  rw [hprod]
  by_cases hnm : n = m
  · subst hnm
    simp [e]
  · have hk : (n : ℤ) - m ≠ 0 := sub_ne_zero.mpr hnm
    rw [e_integral_zero (n - m) hk]
    simp [hnm]




/-- Step-function property (floor ψ): chebyshevPsi t = chebyshevPsi (n:ℝ) for t ∈ [n, n+1). -/
lemma chebyshevPsi_on_Ico (n : ℕ) (t : ℝ) (ht : t ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1)) :
    chebyshevPsi t = chebyshevPsi (n : ℝ) := by
  unfold chebyshevPsi
  rw [Nat.floor_eq_on_Ico n t ht]
  rw [Nat.floor_natCast]

/-- Main-term factorization (intermediate step of the SUM route): ∑ n·(e(β(n+1))−e(βn)) = (e(β)−1)·∑ n·e(βn). -/
lemma mainTerm_factorized (N : ℕ) (β : ℝ) :
    ∑ n ∈ Finset.range N, (n : ℂ) * (e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ))) = (e β - 1) * ∑ n ∈ Finset.range N, (n : ℂ) * e (β * (n : ℝ)) := by
  simp_rw [e_step_diff β]
  rw [Finset.mul_sum]
  congr 1
  ext n
  ring_nf

/-- Geometric series: ∑_{n<N} e(βn) = (e(βN) − 1)/(e(β) − 1) (e(β) ≠ 1). -/
lemma e_geom_sum (N : ℕ) (β : ℝ) (hβ : e β ≠ 1) :
    (∑ n ∈ Finset.range N, e (β * (n : ℝ))) = (e (β * (N : ℝ)) - 1) / (e β - 1) := by
  have hpow : ∀ n : ℕ, e (β * (n : ℝ)) = e β ^ n := by
    intro n
    unfold e
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [show (2 * Real.pi * Complex.I * ((β : ℂ) * (n : ℂ)) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I * β) from by ring]
    exact Complex.exp_nat_mul (2 * Real.pi * Complex.I * β) n
  simp_rw [hpow]
  rw [geom_sum_eq hβ]

/-- Main-term telescoping (Abel partial summation by parts): ∑ n·(e(β(n+1))−e(βn)) = (N−1)(e(βN)−1) − ∑(e(β(n+1))−1). -/
lemma sum_mul_diff (N : ℕ) (β : ℝ) :
    (∑ n ∈ Finset.range N, (n : ℂ) * (e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ)))) =
      ((N - 1 : ℕ) : ℂ) * (e (β * (N : ℝ)) - 1) - ∑ n ∈ Finset.range (N - 1), (e (β * ((n + 1 : ℕ) : ℝ)) - 1) := by
  have hsum1 : (∑ i ∈ Finset.range N, (e (β * ((i + 1 : ℕ) : ℝ)) - e (β * (i : ℝ)))) = e (β * (N : ℝ)) - 1 := by
    simpa [e, Complex.exp_zero] using (Finset.sum_range_sub (fun n => e (β * (n : ℝ))) N)
  have hinner : ∀ i, (∑ k ∈ Finset.range (i + 1), (e (β * ((k + 1 : ℕ) : ℝ)) - e (β * (k : ℝ)))) = e (β * ((i + 1 : ℕ) : ℝ)) - 1 := by
    intro i
    simpa [e, Complex.exp_zero] using (Finset.sum_range_sub (fun n => e (β * (n : ℝ))) (i + 1))
  have h1 := Finset.sum_range_by_parts (fun n => (n : ℂ)) (fun n => e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ))) N
  rw [hsum1] at h1
  simp_rw [hinner] at h1
  simp [Nat.cast_sub] at h1
  simpa using h1

/-- Main-term discrete geometric sum (core of the SUM route): N·e(Nβ) − ∑ n·(e(β(n+1))−e(βn)) = ∑_{n<N+1} e(βn) − 1. -/
lemma mainTerm_discrete (N : ℕ) (β : ℝ) :
    (N : ℂ) * e (β * (N : ℝ)) - ∑ n ∈ Finset.range N, (n : ℂ) * (e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ))) =
      ∑ n ∈ Finset.range (N + 1), e (β * (n : ℝ)) - 1 := by
  rw [sum_mul_diff N β]
  by_cases hN : N = 0
  · subst hN
    simp [e, Complex.exp_zero]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    simp only [Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_sub_distrib]
    have hsum1 : (∑ x ∈ Finset.range (N - 1), (1 : ℂ)) = ((N - 1 : ℕ) : ℂ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum1]
    have hshift : (∑ x ∈ Finset.range (N - 1), e (β * ((x : ℝ) + 1))) = (∑ x ∈ Finset.range N, e (β * (x : ℝ))) - 1 := by
      have h := Finset.sum_range_succ' (fun n => e (β * (n : ℝ))) (N - 1)
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hNpos)] at h
      rw [h]
      simp_rw [Nat.cast_add, Nat.cast_one]
      simp [e, Complex.exp_zero]
    rw [hshift]
    rw [Nat.cast_sub (Nat.succ_le_of_lt hNpos)]
    rw [Finset.sum_range_succ (fun n => e (β * (n : ℝ))) N]
    ring_nf

/-- Geometric sum = v(β)·(2πiβ/(e(β)−1)) (exact identity, connecting the geometric series to the continuous kernel v). -/
lemma geom_sum_eq_v (N : ℕ) (β : ℝ) (hβ : e β ≠ 1) (hβ0 : β ≠ 0) :
    (∑ n ∈ Finset.range N, e (β * (n : ℝ))) = v N β * ((2 * Real.pi * Complex.I * β) / (e β - 1)) := by
  rw [e_geom_sum N β hβ]
  rw [v_explicit N β hβ0]
  rw [show e (β * (N : ℝ)) = e ((N : ℝ) * β) from by rw [mul_comm]]
  have hβc : (↑β : ℂ) ≠ 0 := by exact_mod_cast hβ0
  field_simp [hβ, hβc]

/-- cos quadratic Taylor: |cos(2πβ) − 1| ≤ 4π²|β|² (2π|β| ≤ 1). -/
lemma cos_sub_one_sq_le (β : ℝ) (hβ : 2 * Real.pi * |β| ≤ 1) :
    |Real.cos (2 * Real.pi * β) - 1| ≤ 4 * Real.pi ^ 2 * |β| ^ 2 := by
  have hx : |2 * Real.pi * β| ≤ 1 := by
    rw [abs_mul, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    simpa [mul_assoc] using hβ
  have hc := Real.cos_bound hx
  have htri := abs_sub_le (Real.cos (2 * Real.pi * β)) (1 - (2 * Real.pi * β) ^ 2 / 2) 1
  have h2 : |(1 - (2 * Real.pi * β) ^ 2 / 2) - 1| = (2 * Real.pi * β) ^ 2 / 2 := by
    rw [show (1 - (2 * Real.pi * β) ^ 2 / 2) - 1 = -((2 * Real.pi * β) ^ 2 / 2) from by ring]
    rw [abs_neg]
    rw [abs_of_nonneg (by nlinarith [sq_nonneg (2 * Real.pi * β)] : 0 ≤ (2 * Real.pi * β) ^ 2 / 2)]
  rw [h2] at htri
  have hmain : |Real.cos (2 * Real.pi * β) - 1| ≤ (2 * Real.pi * β) ^ 2 / 2 + (2 * Real.pi * β) ^ 4 * (5 / 96) := by
    nlinarith [htri, hc, sq_abs (2 * Real.pi * β)]
  have hsq : (2 * Real.pi * β) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (2 * Real.pi * β)).mpr hx
  have hquad : (2 * Real.pi * β) ^ 4 ≤ (2 * Real.pi * β) ^ 2 := by
    nlinarith [hsq, sq_nonneg (2 * Real.pi * β)]
  have hsqβ : 4 * Real.pi ^ 2 * |β| ^ 2 = (2 * Real.pi * β) ^ 2 := by
    rw [mul_pow, mul_pow]
    rw [sq_abs]
    norm_num
  have hb : (2 * Real.pi * β) ^ 2 / 2 + (2 * Real.pi * β) ^ 4 * (5 / 96) ≤ 4 * Real.pi ^ 2 * |β| ^ 2 := by
    rw [hsqβ]
    nlinarith [hquad, sq_nonneg (2 * Real.pi * β)]
  nlinarith [hmain, hb]

/-- sin quadratic Taylor: |sin(2πβ) − 2πβ| ≤ 4π²|β|² (2π|β| ≤ 1). -/
lemma sin_sub_self_sq_le (β : ℝ) (hβ : 2 * Real.pi * |β| ≤ 1) :
    |Real.sin (2 * Real.pi * β) - 2 * Real.pi * β| ≤ 4 * Real.pi ^ 2 * |β| ^ 2 := by
  have hx : |2 * Real.pi * β| ≤ 1 := by
    rw [abs_mul, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    simpa [mul_assoc] using hβ
  have hs := Real.sin_bound hx
  have h3 : |2 * Real.pi * β| ^ 3 ≤ |2 * Real.pi * β| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hx (by norm_num : 2 ≤ 3)
  have h5 : |2 * Real.pi * β| ^ 5 ≤ |2 * Real.pi * β| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hx (by norm_num : 2 ≤ 5)
  have htri := abs_sub_le (Real.sin (2 * Real.pi * β)) (2 * Real.pi * β - (2 * Real.pi * β) ^ 3 / 6) (2 * Real.pi * β)
  have h2 : |(2 * Real.pi * β - (2 * Real.pi * β) ^ 3 / 6) - 2 * Real.pi * β| = |2 * Real.pi * β| ^ 3 / 6 := by
    rw [show (2 * Real.pi * β - (2 * Real.pi * β) ^ 3 / 6) - 2 * Real.pi * β = -((2 * Real.pi * β) ^ 3 / 6) from by ring]
    simp [abs_div, abs_pow, abs_neg]
  rw [h2] at htri
  have hmain : |Real.sin (2 * Real.pi * β) - 2 * Real.pi * β| ≤ (2 * Real.pi * β) ^ 2 := by
    nlinarith [htri, hs, h3, h5, sq_abs (2 * Real.pi * β)]
  have hsqβ : 4 * Real.pi ^ 2 * |β| ^ 2 = (2 * Real.pi * β) ^ 2 := by
    rw [mul_pow, mul_pow]
    rw [sq_abs]
    norm_num
  have hb : (2 * Real.pi * β) ^ 2 ≤ 4 * Real.pi ^ 2 * |β| ^ 2 := by
    rw [hsqβ]
  nlinarith [hmain, hb]

/-- Complex-norm triangle bound: ‖↑a + ↑b·I‖ ≤ |a| + |b| (a,b real). -/
lemma norm_add_mul_I_le (a b : ℝ) : ‖(↑a : ℂ) + (↑b : ℂ) * Complex.I‖ ≤ |a| + |b| := by
  simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] using
    Complex.norm_le_abs_re_add_abs_im ((↑a : ℂ) + (↑b : ℂ) * Complex.I)

/-- Quadratic Taylor: ‖e(β) − 1 − 2πiβ‖ ≤ 8π²|β|² (2π|β| ≤ 1). -/
lemma e_sub_one_sub_mul_le (β : ℝ) (hβ : 2 * Real.pi * |β| ≤ 1) :
    ‖e β - 1 - 2 * Real.pi * Complex.I * β‖ ≤ 8 * Real.pi ^ 2 * |β| ^ 2 := by
  have harg : (2 * Real.pi * Complex.I * β : ℂ) = ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hcos := cos_sub_one_sq_le β hβ
  have hsin := sin_sub_self_sq_le β hβ
  rw [show e β = Complex.cos (2 * Real.pi * β) + Complex.sin (2 * Real.pi * β) * Complex.I from by
    unfold e
    rw [harg]
    simpa using Complex.exp_mul_I ((2 * Real.pi * β : ℝ) : ℂ)]
  rw [show (Complex.cos (2 * Real.pi * β) + Complex.sin (2 * Real.pi * β) * Complex.I) - 1 - 2 * Real.pi * Complex.I * β
      = (Complex.cos (2 * Real.pi * β) - 1) + (Complex.sin (2 * Real.pi * β) - 2 * Real.pi * β) * Complex.I from by ring]
  have hnorm : ‖(Complex.cos (2 * Real.pi * β) - 1) + (Complex.sin (2 * Real.pi * β) - 2 * Real.pi * β) * Complex.I‖
      ≤ |Real.cos (2 * Real.pi * β) - 1| + |Real.sin (2 * Real.pi * β) - 2 * Real.pi * β| := by
    simpa [Complex.ofReal_sub, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_one] using
      norm_add_mul_I_le (Real.cos (2 * Real.pi * β) - 1) (Real.sin (2 * Real.pi * β) - 2 * Real.pi * β)
  nlinarith [hnorm, hcos, hsin]

/-- Norm reduction real→complex: ‖↑r‖ = |r| (r real). -/
lemma norm_ofReal_abs (r : ℝ) : ‖(↑r : ℂ)‖ = |r| := by
  rw [show ‖(↑r : ℂ)‖ = Real.sqrt (Complex.normSq (↑r : ℂ)) from rfl]
  rw [Complex.normSq_ofReal]
  rw [show r * r = r ^ 2 from by ring]
  rw [Real.sqrt_sq_eq_abs]

/-- Lower bound of e(β) − 1: π|β| ≤ ‖e(β) − 1‖ (8π|β| ≤ 1). By the reverse triangle inequality + quadratic Taylor. -/
lemma e_sub_one_lower_bound (β : ℝ) (hβ : 8 * Real.pi * |β| ≤ 1) :
    Real.pi * |β| ≤ ‖e β - 1‖ := by
  have h2π : 2 * Real.pi * |β| ≤ 1 := by nlinarith [hβ]
  have h := e_sub_one_sub_mul_le β h2π
  have hnorm2π : ‖2 * Real.pi * Complex.I * β‖ = 2 * Real.pi * |β| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I]
    rw [norm_ofReal_abs Real.pi, norm_ofReal_abs β]
    rw [abs_of_pos Real.pi_pos]
    norm_num
  have hrev := norm_sub_norm_le (2 * Real.pi * Complex.I * β) (e β - 1)
  have hneg : ‖2 * Real.pi * Complex.I * β - (e β - 1)‖ = ‖e β - 1 - 2 * Real.pi * Complex.I * β‖ := by
    rw [show 2 * Real.pi * Complex.I * β - (e β - 1) = -(e β - 1 - 2 * Real.pi * Complex.I * β) from by abel]
    rw [norm_neg]
  rw [hneg] at hrev
  rw [hnorm2π] at hrev
  have hπβ0 : 0 ≤ Real.pi * |β| := mul_nonneg Real.pi_pos.le (abs_nonneg β)
  nlinarith [h, hrev, hβ, abs_nonneg β, hπβ0]


/-- Relative-error bound: |2πiβ/(e(β)−1) − 1| ≤ 8π|β| (8π|β| ≤ 1, β ≠ 0). -/
lemma inv_exp_sub_one_sub_one_le (β : ℝ) (hβ : 8 * Real.pi * |β| ≤ 1) (hβ0 : β ≠ 0) :
    ‖(2 * Real.pi * Complex.I * β) / (e β - 1) - 1‖ ≤ 8 * Real.pi * |β| := by
  have h2π : 2 * Real.pi * |β| ≤ 1 := by nlinarith [hβ]
  have hlower := e_sub_one_lower_bound β hβ
  have hupper := e_sub_one_sub_mul_le β h2π
  have heβ0 : e β - 1 ≠ 0 := by
    intro h
    have hnorm : ‖e β - 1‖ = 0 := by simp [h]
    have hpos : 0 < Real.pi * |β| := mul_pos Real.pi_pos (abs_pos.mpr hβ0)
    nlinarith [hlower, hnorm, hpos]
  have hnum : ‖2 * Real.pi * Complex.I * β - (e β - 1)‖ ≤ 8 * Real.pi ^ 2 * |β| ^ 2 := by
    rw [show 2 * Real.pi * Complex.I * β - (e β - 1) = -(e β - 1 - 2 * Real.pi * Complex.I * β) from by abel]
    rw [norm_neg]
    exact hupper
  have hden : Real.pi * |β| ≤ ‖e β - 1‖ := hlower
  have hden_pos : 0 < ‖e β - 1‖ := by nlinarith [hden, mul_pos Real.pi_pos (abs_pos.mpr hβ0)]
  rw [show (2 * Real.pi * Complex.I * β) / (e β - 1) - 1 = (2 * Real.pi * Complex.I * β - (e β - 1)) / (e β - 1) from by
    field_simp [heβ0]]
  rw [norm_div]
  rw [div_le_iff₀ hden_pos]
  have h8πβ0 : 0 ≤ 8 * Real.pi * |β| := by positivity
  nlinarith [hnum, hden, h8πβ0]


/-- Main term ≈ v(β) (C = 10): ∑_{n<N+1}e(βn) − 1 = v(β) + O(1) (8π|β| ≤ 1).
    By combining geom_sum_eq_v + inv_exp_sub_one_sub_one_le + v_bound. -/
theorem mainTerm_approx_v :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 < N → ∀ β : ℝ, 8 * Real.pi * |β| ≤ 1 → β ≠ 0 → e β ≠ 1 →
      ‖(∑ n ∈ Finset.range (N + 1), e (β * (n : ℝ))) - 1 - v N β‖ ≤ C := by
  refine ⟨10, by norm_num, ?_⟩
  intro N hN β hβ hβ0 heβ
  rw [Finset.sum_range_succ (fun n => e (β * (n : ℝ))) N]
  rw [geom_sum_eq_v N β heβ hβ0]
  rw [show v N β * ((2 * Real.pi * Complex.I * β) / (e β - 1)) + e (β * (N : ℝ)) - 1 - v N β
      = v N β * ((2 * Real.pi * Complex.I * β) / (e β - 1) - 1) + (e (β * (N : ℝ)) - 1) from by ring]
  have hbound := inv_exp_sub_one_sub_one_le β hβ hβ0
  have hv := v_bound N β hβ0
  have he : ‖e (β * (N : ℝ)) - 1‖ ≤ 2 := by
    calc
      ‖e (β * (N : ℝ)) - 1‖ ≤ ‖e (β * (N : ℝ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [e]
        rw [Complex.norm_exp]
        norm_num
  calc
    ‖v N β * ((2 * Real.pi * Complex.I * β) / (e β - 1) - 1) + (e (β * (N : ℝ)) - 1)‖
      ≤ ‖v N β * ((2 * Real.pi * Complex.I * β) / (e β - 1) - 1)‖ + ‖e (β * (N : ℝ)) - 1‖ := norm_add_le _ _
    _ = ‖v N β‖ * ‖(2 * Real.pi * Complex.I * β) / (e β - 1) - 1‖ + ‖e (β * (N : ℝ)) - 1‖ := by rw [norm_mul]
    _ ≤ 1 / (Real.pi * |β|) * (8 * Real.pi * |β|) + 2 := by
        have hprod : ‖v N β‖ * ‖(2 * Real.pi * Complex.I * β) / (e β - 1) - 1‖ ≤ (1 / (Real.pi * |β|)) * (8 * Real.pi * |β|) := by
          exact mul_le_mul hv hbound (norm_nonneg _) (by positivity)
        nlinarith [hprod, he]
    _ = 10 := by
        field_simp [hβ0]
        ring


/-- Explicit PNT error bound (extracted from pnt_effective BigO): |pntError t| ≤ C·t·e^{−c√log t} (t large enough). -/
lemma pntError_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ x₀ : ℝ, ∀ t : ℝ, x₀ ≤ t → |pntError t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t)) := by
  rcases pnt_effective with ⟨c, hc, hψ, hθ, hM⟩
  rcases hψ with ⟨C, x₀, hC, h⟩
  refine ⟨C, c, hC, hc, max x₀ 1, ?_⟩
  intro t ht
  have hx0 : x₀ ≤ t := (max_le_iff.mp ht).1
  have ht1 : 1 ≤ t := (max_le_iff.mp ht).2
  have h1 := h t hx0
  unfold pntError
  rw [abs_of_nonneg (mul_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one ht1)) (Real.exp_nonneg _))] at h1
  simpa [mul_assoc, neg_mul] using h1

/-- PNT error bound of θ(x) − x (extracted from the θ part of pnt_effective). -/
lemma thetaError_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ x₀ : ℝ, ∀ t : ℝ, x₀ ≤ t →
      |chebyshevTheta t - t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t)) := by
  rcases pnt_effective with ⟨c, hc, hψ, hθ, hM⟩
  rcases hθ with ⟨C, x₀, hC, h⟩
  refine ⟨C, c, hC, hc, max x₀ 1, ?_⟩
  intro t ht
  have hx0 : x₀ ≤ t := (max_le_iff.mp ht).1
  have ht1 : 1 ≤ t := (max_le_iff.mp ht).2
  have h1 := h t hx0
  rw [abs_of_nonneg (mul_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one ht1)) (Real.exp_nonneg _))] at h1
  simpa [mul_assoc] using h1

/-- |(θ(N)−N)/log N| ≤ C·N·e^{−c√log N}. -/
lemma theta_log_quotient_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ x₀ : ℝ, ∀ N : ℕ, x₀ ≤ (N:ℝ) →
      |(chebyshevTheta (N:ℝ) - (N:ℝ)) / Real.log (N:ℝ)| ≤ C * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
  rcases thetaError_bound with ⟨C, c, hC, hc, x₀, hθ⟩
  refine ⟨C, c, hC, hc, max x₀ 3, ?_⟩
  intro N hx
  have hx₀ : x₀ ≤ (N:ℝ) := (max_le_iff.mp hx).1
  have h3 : 3 ≤ (N:ℝ) := (max_le_iff.mp hx).2
  have hlog1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
    rw [show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three, h3])
  have hlogpos : 0 < Real.log (N:ℝ) := lt_of_lt_of_le (by norm_num) hlog1
  have hdiff : |chebyshevTheta (N:ℝ) - (N:ℝ)| ≤ C * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := hθ (N:ℝ) hx₀
  have hnn : 0 ≤ Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := Real.exp_nonneg _
  have hNnn : (0:ℝ) ≤ (N:ℝ) := by linarith
  have hb : 0 ≤ C * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := mul_nonneg (mul_nonneg (le_of_lt hC) hNnn) hnn
  rw [abs_div, abs_of_pos hlogpos, div_le_iff₀ hlogpos]
  exact le_trans hdiff (by nlinarith [hb, hlog1])

/-- High block: `∫_{√N}^N e^{−c√log t}/log²t ≤ e^{−c√(L/2)}·N` (N ≥ 16). -/
lemma exp_neg_sqrt_log_high_block (N : ℕ) (c : ℝ) (hc : 0 < c) (hN : 16 ≤ N) :
    ∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2
      ≤ Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) * (N:ℝ) := by
  have hNreal : (16:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have h4 : Real.sqrt 16 = 4 := by
    rw [show (16:ℝ) = 4^2 from by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge4 : (4:ℝ) ≤ Real.sqrt (N:ℝ) := by
    rw [← h4]
    exact Real.sqrt_le_sqrt hNreal
  have hsqrt_le : Real.sqrt (N:ℝ) ≤ (N:ℝ) := by
    have h1 : Real.sqrt (N:ℝ) ≤ Real.sqrt ((N:ℝ) * (N:ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
    simpa [Real.sqrt_mul_self (le_of_lt hNpos)] using h1
  have hlogc : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) := by
    rw [Set.uIcc_of_le hsqrt_le]
    exact Real.continuousOn_log.mono (by
      intro t ht
      exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (by linarith [hsqrt_ge4, ht.1] : (0:ℝ) < t)))
  have hsqrtc : ContinuousOn (fun t : ℝ => Real.sqrt (Real.log t)) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) :=
    Real.continuous_sqrt.comp_continuousOn hlogc
  have hargc : ContinuousOn (fun t : ℝ => -c * Real.sqrt (Real.log t)) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) :=
    continuousOn_const.mul hsqrtc
  have hexpc : ContinuousOn (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t))) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) :=
    Real.continuous_exp.comp_continuousOn hargc
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) := by
    refine ContinuousOn.div hexpc (hlogc.pow 2) ?_
    intro t ht
    rw [Set.uIcc_of_le hsqrt_le] at ht
    have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [hsqrt_ge4, ht.1])
    positivity
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2) MeasureTheory.volume (Real.sqrt (N:ℝ)) N := hcont.intervalIntegrable
  have hconst_int : IntervalIntegrable (fun _ : ℝ => Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2))) MeasureTheory.volume (Real.sqrt (N:ℝ)) N := intervalIntegrable_const
  have hpoint : ∀ t ∈ Set.Icc (Real.sqrt (N:ℝ)) (N:ℝ),
      Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2
        ≤ Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
    intro t ht
    have ht3 : (3:ℝ) ≤ t := by linarith [hsqrt_ge4, ht.1]
    have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
    have hlog_ge : Real.log (N:ℝ) / 2 ≤ Real.log t := by
      have h1 : Real.log (Real.sqrt (N:ℝ)) ≤ Real.log t := Real.log_le_log (by positivity) ht.1
      rw [Real.log_sqrt (le_of_lt hNpos)] at h1
      linarith
    have hsqrt_mono : Real.sqrt (Real.log (N:ℝ) / 2) ≤ Real.sqrt (Real.log t) := Real.sqrt_le_sqrt hlog_ge
    have hexp : Real.exp (-c * Real.sqrt (Real.log t)) ≤ Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hsqrt_mono (le_of_lt hc)]
    have hlog1 : (1:ℝ) ≤ Real.log t := by
      rw [show (1:ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three, ht3])
    have hdiv : Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2 ≤ Real.exp (-c * Real.sqrt (Real.log t)) := by
      rw [div_le_iff₀ (by positivity : 0 < (Real.log t)^2)]
      have h1 : (1:ℝ) ≤ (Real.log t)^2 := by nlinarith
      nlinarith [Real.exp_pos (-c * Real.sqrt (Real.log t)), h1]
    exact le_trans hdiv hexp
  calc
    ∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2
        ≤ ∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
      exact intervalIntegral.integral_mono_on hsqrt_le hint hconst_int hpoint
    _ = Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) * ((N:ℝ) - Real.sqrt (N:ℝ)) := by
      rw [intervalIntegral.integral_const]
      ring
    _ ≤ Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) * (N:ℝ) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.exp_pos _))

/-- Low block: `∫₂^{√N} e^{−c√log t}/log²t ≤ 10·√N` (N ≥ 16). -/
lemma exp_neg_sqrt_log_low_block (N : ℕ) (c : ℝ) (hc : 0 < c) (hN : 16 ≤ N) :
    ∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2
      ≤ 10 * Real.sqrt (N:ℝ) := by
  have hNreal : (16:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have h2 : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 from by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge2 : (2:ℝ) ≤ Real.sqrt (N:ℝ) := by
    rw [← h2]
    exact Real.sqrt_le_sqrt (by linarith : (4:ℝ) ≤ (N:ℝ))
  have hlogc : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc (2:ℝ) (Real.sqrt (N:ℝ))) := by
    rw [Set.uIcc_of_le hsqrt_ge2]
    exact Real.continuousOn_log.mono (by
      intro t ht
      exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (by linarith [ht.1] : (0:ℝ) < t)))
  have hsqrtc : ContinuousOn (fun t : ℝ => Real.sqrt (Real.log t)) (Set.uIcc (2:ℝ) (Real.sqrt (N:ℝ))) :=
    Real.continuous_sqrt.comp_continuousOn hlogc
  have hargc : ContinuousOn (fun t : ℝ => -c * Real.sqrt (Real.log t)) (Set.uIcc (2:ℝ) (Real.sqrt (N:ℝ))) :=
    continuousOn_const.mul hsqrtc
  have hexpc : ContinuousOn (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t))) (Set.uIcc (2:ℝ) (Real.sqrt (N:ℝ))) :=
    Real.continuous_exp.comp_continuousOn hargc
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2) (Set.uIcc (2:ℝ) (Real.sqrt (N:ℝ))) := by
    refine ContinuousOn.div hexpc (hlogc.pow 2) ?_
    intro t ht
    rw [Set.uIcc_of_le hsqrt_ge2] at ht
    have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    positivity
  have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2) MeasureTheory.volume 2 (Real.sqrt (N:ℝ)) := hcont.intervalIntegrable
  have hpoint : ∀ t ∈ Set.Icc (2:ℝ) (Real.sqrt (N:ℝ)),
      Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2 ≤ 10 := by
    intro t ht
    have ht2 : (2:ℝ) ≤ t := ht.1
    have hlog2_le : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
    have hlog2sq : (1:ℝ) / 10 ≤ (Real.log t)^2 := by
      have hlog2nn : (0:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Real.log_two_gt_d9, mul_self_le_mul_self hlog2nn hlog2_le]
    have hexp_le : Real.exp (-c * Real.sqrt (Real.log t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      simpa [neg_mul] using (neg_nonpos.mpr (mul_nonneg (le_of_lt hc) (Real.sqrt_nonneg _)))
    have hdiv : Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2 ≤ 10 := by
      rw [div_le_iff₀ (by positivity : 0 < (Real.log t)^2)]
      nlinarith [hexp_le, hlog2sq]
    exact hdiv
  calc
    ∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), Real.exp (-c * Real.sqrt (Real.log t)) / (Real.log t)^2
        ≤ ∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), (10:ℝ) := by
      exact intervalIntegral.integral_mono_on hsqrt_ge2 hint intervalIntegrable_const hpoint
    _ = 10 * (Real.sqrt (N:ℝ) - 2) := by rw [intervalIntegral.integral_const]; ring
    _ ≤ 10 * Real.sqrt (N:ℝ) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

/-- θ(x) ≤ ψ(x) (primes are a subset of prime powers). -/
lemma chebyshevTheta_le_chebyshevPsi (x : ℝ) : chebyshevTheta x ≤ chebyshevPsi x := by
  unfold chebyshevTheta chebyshevPsi
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum ?_
  intro n hn
  by_cases h : n.Prime
  · simp [h]
    rw [vonMangoldt_prime n h]
  · simp [h]
    exact vonMangoldt_nonneg n

/-- arcCutoff growth: e^{(log N)^(1/4)} ≤ e^{1+√log N} (N > 1). By (log N)^(1/4) ≤ 1+√log N. -/
lemma arcCutoff_le_exp_one_add_sqrt_log (N : ℕ) (hN : 1 < N) :
    arcCutoff N ≤ Real.exp (1 + Real.sqrt (Real.log (N : ℝ))) := by
  unfold arcCutoff
  apply Real.exp_le_exp.mpr
  rw [Real.sqrt_eq_rpow]
  have hlog : 0 ≤ Real.log (N : ℝ) := le_of_lt (Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N))
  have hsqrt_nonneg : 0 ≤ Real.log (N : ℝ) ^ (1/2 : ℝ) := Real.rpow_nonneg hlog (1/2 : ℝ)
  by_cases h1 : 1 ≤ Real.log (N : ℝ)
  · have hpow := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/4 : ℝ) ≤ (1/2 : ℝ))
    nlinarith [hpow, hsqrt_nonneg]
  · have hx1 : Real.log (N : ℝ) ≤ 1 := le_of_lt (lt_of_not_ge h1)
    have hpow : Real.log (N : ℝ) ^ (1/4 : ℝ) ≤ 1 := by
      have h := Real.rpow_le_rpow hlog hx1 (by norm_num : 0 ≤ (1/4 : ℝ))
      simpa using h
    nlinarith [hpow, hsqrt_nonneg]

/-- Step-function integral: ∫ₙ^{n+1}ψ(t)e(βt) = ψ(n)·∫ₙ^{n+1}e(βt) (ψ is constant on [n,n+1), endpoints have measure zero). -/
lemma step_integral (n : ℕ) (β : ℝ) :
    (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (chebyshevPsi t : ℂ) * e (β * t)) =
      (chebyshevPsi (n : ℝ) : ℂ) * (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), e (β * t)) := by
  rw [← intervalIntegral.integral_const_mul ((chebyshevPsi (n : ℝ) : ℂ)) (fun t => e (β * t))]
  apply intervalIntegral.integral_congr_ae
  have hneq : ∀ᵐ x : ℝ, x ≠ (n : ℝ) + 1 := by
    rw [MeasureTheory.ae_iff]
    simpa using MeasureTheory.NullSingletonClass.measure_singleton ((n : ℝ) + 1)
  filter_upwards [hneq] with x hx_noteq hx_uioc
  have hxIoc : x ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1) := by
    simpa [Set.uIoc_of_le (by norm_num : (n : ℝ) ≤ ((n : ℝ) + 1))] using hx_uioc
  have hxIco : x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    exact Set.mem_Ico.mpr ⟨le_of_lt hxIoc.1, lt_of_le_of_ne hxIoc.2 hx_noteq⟩
  have h := chebyshevPsi_on_Ico n x hxIco
  rw [h]

/-- chebyshevPsi (step function) is AEStronglyMeasurable. -/
lemma aeStronglyMeasurable_chebyshevPsi : MeasureTheory.AEStronglyMeasurable chebyshevPsi := by
  refine MeasureTheory.AEStronglyMeasurable.congr (f := fun t => chebyshevPsi (Nat.floor t : ℝ)) ?_ ?_
  · have hfloor_meas : Measurable (fun t : ℝ => (Nat.floor t : ℕ)) := by
      measurability
    have hcheb_meas : Measurable (fun n : ℕ => chebyshevPsi (n : ℝ)) := by
      exact measurable_of_countable _
    exact (hcheb_meas.comp hfloor_meas).aestronglyMeasurable
  · filter_upwards with t
    by_cases ht0 : 0 ≤ t
    · have h := chebyshevPsi_on_Ico (Nat.floor t) t (Set.mem_Ico.mpr ⟨Nat.floor_le ht0, Nat.lt_floor_add_one t⟩)
      exact h.symm
    · have hfloor : Nat.floor t = 0 := Nat.floor_eq_zero.mpr (lt_trans (lt_of_not_ge ht0) zero_lt_one)
      simpa [hfloor, chebyshevPsi]

/-- chebyshevPsi is integrable on Ioc a b (bounded step function). -/
lemma chebyshevPsi_integrableOn_Ioc (a b : ℝ) :
    MeasureTheory.IntegrableOn chebyshevPsi (Set.Ioc a b) := by
  refine MeasureTheory.MemLp.integrable (by norm_num : 1 ≤ (1 : ENNReal)) ?_
  refine MeasureTheory.MemLp.of_bound ?_ (∑ k ∈ Finset.range (Nat.floor b + 1), |vonMangoldt k|) ?_
  · exact aeStronglyMeasurable_chebyshevPsi.mono_measure (MeasureTheory.Measure.restrict_le_self (s := Set.Ioc a b))
  · rw [MeasureTheory.ae_restrict_iff' (by measurability : MeasurableSet (Set.Ioc a b))]
    filter_upwards with t ht
    rw [Real.norm_eq_abs]
    unfold chebyshevPsi
    calc
      |∑ k ∈ Finset.range (⌊t⌋₊ + 1), vonMangoldt k| ≤ ∑ k ∈ Finset.range (⌊t⌋₊ + 1), |vonMangoldt k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (⌊b⌋₊ + 1), |vonMangoldt k| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · exact Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono ht.2))
          · intro i _ _
            exact abs_nonneg _

/-- Standard fact: step function times continuous function is interval-integrable. -/
lemma chebyshevPsi_e_intervalIntegrable (a b : ℝ) (β : ℝ) :
    IntervalIntegrable (fun t => (chebyshevPsi t : ℂ) * e (β * t)) MeasureTheory.volume a b := by
  have hchebC : IntervalIntegrable (fun t => (chebyshevPsi t : ℂ)) MeasureTheory.volume a b := by
    exact ⟨Complex.ofRealCLM.integrableOn_comp (chebyshevPsi_integrableOn_Ioc a b), Complex.ofRealCLM.integrableOn_comp (chebyshevPsi_integrableOn_Ioc b a)⟩
  have hcont : ContinuousOn (fun t => e (β * t)) (Set.uIcc a b) := by
    unfold e
    fun_prop
  exact IntervalIntegrable.mul_continuousOn hchebC hcont

/-- Step-function summation: ∑_{n<N} ψ(n)∫ₙ^{n+1}e(βt) = ∫₀ᴺ ψ(t)e(βt). -/
lemma step_function_sum (N : ℕ) (β : ℝ) :
    (∑ n ∈ Finset.range N, (chebyshevPsi (n : ℝ) : ℂ) * (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), e (β * t))) =
      ∫ t in (0 : ℝ)..(N : ℝ), (chebyshevPsi t : ℂ) * e (β * t) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      rw [← step_integral N β]
      exact intervalIntegral.integral_add_adjacent_intervals
        (chebyshevPsi_e_intervalIntegrable (0 : ℝ) (N : ℝ) β)
        (chebyshevPsi_e_intervalIntegrable (N : ℝ) ((N + 1 : ℕ) : ℝ) β)

/-- Riemann–Stieltjes partial summation: ∑Λe = ψ(N)e(Nβ) − 2πiβ∫₀ᴺψ(t)e(βt)dt. -/
theorem abelStieltjes_partial_summation (N : ℕ) (β : ℝ) :
    (∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) =
      (chebyshevPsi (N : ℝ) : ℂ) * e ((N : ℝ) * β) - (2 * Real.pi * Complex.I * β) * (∫ t in (0 : ℝ)..(N : ℝ), (chebyshevPsi t : ℂ) * e (β * t)) := by
  have habel := vonMangoldt_sum_abel N (fun n => e (β * (n : ℝ)))
  rw [show (∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) = (∑ n ∈ Finset.range (N + 1), e (β * (n : ℝ)) * (vonMangoldt n : ℂ)) from by
    apply Finset.sum_congr rfl
    intro n _
    exact mul_comm _ _]
  rw [habel]
  have hsumN : (∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ)) = (chebyshevPsi (N : ℝ) : ℂ) := by
    simp [chebyshevPsi, Nat.floor_natCast]
  rw [hsumN]
  have hinner : ∀ n, (∑ k ∈ Finset.range (n + 1), (vonMangoldt k : ℂ)) = (chebyshevPsi (n : ℝ) : ℂ) := by
    intro n
    simp [chebyshevPsi, Nat.floor_natCast]
  have hstep : (∑ n ∈ Finset.range N, (e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ))) * (∑ k ∈ Finset.range (n + 1), (vonMangoldt k : ℂ))) =
      (2 * Real.pi * Complex.I * β) * (∫ t in (0 : ℝ)..(N : ℝ), (chebyshevPsi t : ℂ) * e (β * t)) := by
    simp_rw [hinner]
    simp_rw [e_step_integral β]
    rw [← step_function_sum N β]
    simp [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
  rw [hstep]
  ring_nf


/-- Discrete integration by parts (Abel): ∑E(n)(e(n+1)−e(n)) = E(N)e(N) − E(0)e(0) − ∑(E(n+1)−E(n))e(n+1). -/
lemma sum_mul_sub (N : ℕ) (E : ℕ → ℂ) (e : ℕ → ℂ) :
    (∑ n ∈ Finset.range N, E n * (e (n + 1) - e n)) = E N * e N - E 0 * e 0 - ∑ n ∈ Finset.range N, (E (n + 1) - E n) * e (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      rw [Finset.sum_range_succ]
      ring

/-- Abel cancellation (SUM version): E(N)e(Nβ) − ∑E(n)Δe = ∑(Λ(n+1)−1)e(β(n+1)). -/
lemma pnt_error_abel_sum (N : ℕ) (β : ℝ) :
    (pntError (N : ℝ) : ℂ) * e ((N : ℝ) * β) - ∑ n ∈ Finset.range N, (pntError (n : ℝ) : ℂ) * (e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ))) =
      ∑ n ∈ Finset.range N, ((vonMangoldt (n + 1) : ℂ) - 1) * e (β * ((n + 1 : ℕ) : ℝ)) := by
  have h := sum_mul_sub N (fun n => (pntError (n : ℝ) : ℂ)) (fun n => e (β * (n : ℝ)))
  rw [h]
  rw [show e ((N : ℝ) * β) = e (β * (N : ℝ)) from by rw [mul_comm]]
  have hE0 : (pntError ((0 : ℕ) : ℝ) : ℂ) = 0 := by
    unfold pntError chebyshevPsi
    simp [vonMangoldt, Nat.floor_natCast]
  rw [hE0]
  simp [e, Complex.exp_zero]
  apply Finset.sum_congr rfl
  intro n hn
  rw [show pntError (↑n + 1 : ℝ) = pntError ((n + 1 : ℕ) : ℝ) from by rw [Nat.cast_add, Nat.cast_one]]
  rw [show (pntError ((n + 1 : ℕ) : ℝ) : ℂ) - (pntError (n : ℝ) : ℂ) = (vonMangoldt (n + 1) - 1 : ℂ) from by
    exact_mod_cast (pntError_step n)]


/-- Main-term identity: Ne(Nβ) − 2πiβ∫₀ᴺ te(βt)dt = v(β) (β ≠ 0). -/
lemma mainTerm_eq_v (N : ℕ) (β : ℝ) (hβ : β ≠ 0) :
    (N : ℂ) * e (β * (N : ℝ)) - (2 * Real.pi * Complex.I * β) * (∫ t in (0 : ℝ)..(N : ℝ), (t : ℂ) * e (β * t)) = v N β := by
  have hc : (2 * Real.pi * Complex.I * β : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num [Complex.I_ne_zero, Real.pi_ne_zero]) Complex.I_ne_zero) (by exact_mod_cast hβ)
  have h := mainTermIdentity_c N (2 * Real.pi * Complex.I * β) hc
  rw [v_explicit N β hβ]
  simpa [e, mul_assoc, mul_comm, mul_left_comm] using h

/-- Main-term identity (without the β≠0 assumption, β=0 via v_zero). -/
lemma mainTerm_eq_v' (N : ℕ) (β : ℝ) :
    (N : ℂ) * e (β * (N : ℝ)) - (2 * Real.pi * Complex.I * β) * (∫ t in (0 : ℝ)..(N : ℝ), (t : ℂ) * e (β * t)) = v N β := by
  by_cases hβ : β = 0
  · subst hβ
    simp [e, v_zero]
  · exact mainTerm_eq_v N β hβ


/-- Major-arc bound: |β| ≤ (arcScale N)⁻¹ → |β|·N ≤ arcCutoff N. -/
lemma arcScale_bound (N : ℕ) (β : ℝ) (hN : 1 < N) (hβ : |β| ≤ (arcScale N)⁻¹) :
    |β| * (N : ℝ) ≤ arcCutoff N := by
  have hscale : (arcScale N)⁻¹ = arcCutoff N / (N : ℝ) := by
    unfold arcScale
    field_simp [show (N : ℝ) ≠ 0 from by positivity]
  rw [hscale] at hβ
  have h := mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ (N : ℝ))
  rw [div_mul_cancel₀ _ (show (N : ℝ) ≠ 0 from by positivity)] at h
  exact h

/-- Identity of 8.4: the main term of ψ splits into v(β) + the pntError error. -/
lemma smooth_approx_identity (N : ℕ) (β : ℝ) :
    (chebyshevPsi (N : ℝ) : ℂ) * e ((N : ℝ) * β) - (2 * Real.pi * Complex.I * β) * (∫ t in (0 : ℝ)..(N : ℝ), (chebyshevPsi t : ℂ) * e (β * t)) - v N β =
      (pntError (N : ℝ) : ℂ) * e ((N : ℝ) * β) - (2 * Real.pi * Complex.I * β) * (∫ t in (0 : ℝ)..(N : ℝ), (pntError t : ℂ) * e (β * t)) := by
  have hte : IntervalIntegrable (fun t => (t : ℂ) * e (β * t)) MeasureTheory.volume (0 : ℝ) (N : ℝ) := by
    have hcont : Continuous (fun t : ℝ => (t : ℂ) * e (β * t)) := by
      exact Continuous.mul Complex.continuous_ofReal (e_continuous.comp (continuous_const.mul continuous_id : Continuous (fun t : ℝ => β * t)))
    exact hcont.intervalIntegrable (0 : ℝ) (N : ℝ)
  have hge : IntervalIntegrable (fun t => (pntError t : ℂ) * e (β * t)) MeasureTheory.volume (0 : ℝ) (N : ℝ) := by
    have h1 := chebyshevPsi_e_intervalIntegrable (0 : ℝ) (N : ℝ) β
    simpa [pntError, Complex.ofReal_sub, sub_mul] using h1.sub hte
  have hψt : ∀ t : ℝ, (chebyshevPsi t : ℂ) = (t : ℂ) + (pntError t : ℂ) := by
    intro t
    unfold pntError
    rw [Complex.ofReal_sub]
    ring
  simp_rw [hψt]
  rw [show (∫ t in (0 : ℝ)..(N : ℝ), ((t : ℂ) + (pntError t : ℂ)) * e (β * t)) = (∫ t in (0 : ℝ)..(N : ℝ), ((t : ℂ) * e (β * t) + (pntError t : ℂ) * e (β * t))) from by
    congr 1
    funext t
    ring
  ]
  rw [intervalIntegral.integral_add hte hge]
  rw [← mainTerm_eq_v' N β]
  simp [Complex.ofReal_natCast, mul_comm, mul_assoc, mul_left_comm]
  ring

/-- 1 < N ⟹ logN N > 0. -/
lemma logN_pos (N : ℕ) (hN : 1 < N) : 0 < logN N := by
  unfold logN
  exact Real.log_pos (by exact_mod_cast hN)

/-- arcCutoff N > 0. -/
lemma arcCutoff_pos (N : ℕ) : 0 < arcCutoff N := by
  unfold arcCutoff
  exact Real.exp_pos _

/-- arcScale N > 0(N > 0). -/
lemma arcScale_pos (N : ℕ) (hN : 0 < N) : 0 < arcScale N := by
  unfold arcScale
  exact div_pos (by exact_mod_cast hN) (arcCutoff_pos N)
/-- arcScale N · arcCutoff N = N(arcScale = N/arcCutoff). -/
lemma arcScale_mul_arcCutoff (N : ℕ) : arcScale N * arcCutoff N = (N : ℝ) := by
  unfold arcScale
  field_simp [arcCutoff_pos N]
  rw [div_eq_mul_inv]
  rw [mul_assoc, mul_inv_cancel₀ (arcCutoff_pos N).ne', mul_one]
/-- (arcScale N)⁻¹ = arcCutoff N / N(N > 0). -/
lemma arcScale_inv (N : ℕ) (hN : 0 < N) : (arcScale N)⁻¹ = arcCutoff N / (N : ℝ) := by
  unfold arcScale
  rw [inv_div]
/-- arcCutoff N ≤ N(N ≥ 3). -/
lemma arcCutoff_le_N (N : ℕ) (hN : 3 ≤ N) : arcCutoff N ≤ (N : ℝ) := by
  unfold arcCutoff
  rw [← Real.exp_log (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < (N : ℝ))]
  apply Real.exp_le_exp.mpr
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num : 0 < (3 : ℝ)) (by exact_mod_cast hN : (3 : ℝ) ≤ (N : ℝ))
    have h1 : 1 ≤ Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
    exact le_trans h1 h3
  have h14 : (1/4 : ℝ) ≤ (1 : ℝ) := by norm_num
  rw [Real.log_exp]
  simpa [pow_one] using (Real.rpow_le_rpow_of_exponent_le hlog1 h14)

/-- 1 ≤ arcCutoff N(N ≥ 1). -/
lemma arcCutoff_ge_one (N : ℕ) (hN : 1 ≤ N) : 1 ≤ arcCutoff N := by
  unfold arcCutoff
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))
  exact Real.rpow_nonneg hlog _
/-- arcScale N ≤ N(N ≥ 1). -/
lemma arcScale_le_N (N : ℕ) (hN : 1 ≤ N) : arcScale N ≤ (N : ℝ) := by
  unfold arcScale
  have hge : 1 ≤ arcCutoff N := arcCutoff_ge_one N hN
  rw [div_le_iff₀ (arcCutoff_pos N)]
  nlinarith [hge, show 0 ≤ (N : ℝ) from by positivity]













/-- ψ is monotone: t ≤ u → chebyshevPsi t ≤ chebyshevPsi u. -/
lemma chebyshevPsi_mono {t u : ℝ} (h : t ≤ u) : chebyshevPsi t ≤ chebyshevPsi u := by
  unfold chebyshevPsi
  have hfloor : Nat.floor t ≤ Nat.floor u := Nat.floor_mono h
  have hsub : Finset.range (Nat.floor t + 1) ⊆ Finset.range (Nat.floor u + 1) := by
    intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => vonMangoldt_nonneg n)

/-- Uniform Chebyshev bound: ∃ C₁>0, ∀ t ≥ 1, ψ(t) ≤ C₁·t. -/
lemma chebyshevPsi_le_const_mul :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, 1 ≤ t → chebyshevPsi t ≤ C₁ * t := by
  rcases pntError_bound with ⟨C, c, hC, hc, x₀, hbound⟩
  let C₁ : ℝ := (C + 1) * max x₀ 1
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁, hC₁, ?_⟩
  intro t ht
  by_cases hx₀ : max x₀ 1 ≤ t
  · have h := hbound t (le_trans (le_max_left x₀ 1) hx₀)
    have hle : |chebyshevPsi t - t| ≤ C * t := by
      have he : C * t * Real.exp (-c * Real.sqrt (Real.log t)) ≤ C * t := by
        have hle : Real.exp (-c * Real.sqrt (Real.log t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log t), hc] : -c * Real.sqrt (Real.log t) ≤ 0)
        simpa [mul_one, mul_assoc, mul_left_comm, mul_comm] using (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C * t))
      exact le_trans h he
    have hψ : chebyshevPsi t ≤ (C+1) * t := by
      have h' : chebyshevPsi t - t ≤ C * t := le_trans (le_abs_self _) hle
      nlinarith
    exact le_trans hψ (mul_le_mul_of_nonneg_right (by dsimp [C₁]; nlinarith [show (1 : ℝ) ≤ max x₀ 1 from le_max_right _ _]) (le_of_lt (lt_of_lt_of_le zero_lt_one ht)))
  · have htmax : t ≤ max x₀ 1 := le_of_lt (lt_of_not_ge hx₀)
    have hψ : chebyshevPsi t ≤ chebyshevPsi (max x₀ 1) := chebyshevPsi_mono htmax
    have hψmax : chebyshevPsi (max x₀ 1) ≤ C₁ := by
      have h := hbound (max x₀ 1) (le_max_left x₀ 1)
      have hle : |chebyshevPsi (max x₀ 1) - (max x₀ 1)| ≤ C * (max x₀ 1) := by
        have he : C * (max x₀ 1) * Real.exp (-c * Real.sqrt (Real.log (max x₀ 1))) ≤ C * (max x₀ 1) := by
          have hle : Real.exp (-c * Real.sqrt (Real.log (max x₀ 1))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log (max x₀ 1)), hc] : -c * Real.sqrt (Real.log (max x₀ 1)) ≤ 0)
          simpa [mul_one, mul_assoc, mul_left_comm, mul_comm] using (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C * (max x₀ 1)))
        exact le_trans h he
      have hψ1 : chebyshevPsi (max x₀ 1) ≤ (C+1) * (max x₀ 1) := by
        have h' : chebyshevPsi (max x₀ 1) - (max x₀ 1) ≤ C * (max x₀ 1) := le_trans (le_abs_self _) hle
        nlinarith
      dsimp [C₁]
      exact hψ1
    exact le_trans hψ (le_trans hψmax (by
      have h : C₁ ≤ C₁ * t := by
        simpa [mul_one] using (mul_le_mul_of_nonneg_left ht (le_of_lt hC₁))
      exact h))


lemma norm_ofReal_sub (x y : ℝ) : ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
  rw [← Complex.ofReal_sub]
  rw [norm_ofReal_abs]
lemma pntError_integral_bound :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ β : ℝ,
        ‖(∫ t in (0 : ℝ)..(N : ℝ), (pntError t : ℂ) * e (β * t))‖
          ≤ C' * (N : ℝ)^2 * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) := by
  rcases pntError_bound with ⟨C, c, hC, hc, x₀, hbound⟩
  rcases chebyshevPsi_le_const_mul with ⟨C₁, hC₁, hψle⟩
  let c' : ℝ := c / 4
  have hc' : 0 < c' := by dsimp [c']; positivity
  let C' : ℝ := C₁ + C + 2
  have hC' : 0 < C' := by dsimp [C']; positivity
  let N₀ : ℕ := max (Nat.ceil (max (x₀^2) 1)) (Nat.ceil (Real.exp (c' ^ 2)))
  refine ⟨C', c', hC', hc', N₀, ?_⟩
  intro N hN β
  have hN1 : 1 < N := by
    have h : 1 ≤ N₀ := le_trans (Nat.succ_le_iff.mpr (Nat.ceil_pos.mpr (by positivity : 0 < max (x₀^2) 1))) (le_max_left _ _)
    omega
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 0 ≤ N)
  have hnorm : ‖(∫ t in (0 : ℝ)..(N : ℝ), (pntError t : ℂ) * e (β * t))‖ ≤ ∫ t in (0 : ℝ)..(N : ℝ), |pntError t| := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (E := ℂ) (f := fun t => (pntError t : ℂ) * e (β * t)) hN0
    have h2 : (∫ t in (0 : ℝ)..(N : ℝ), ‖(pntError t : ℂ) * e (β * t)‖) = ∫ t in (0 : ℝ)..(N : ℝ), |pntError t| := by
      apply intervalIntegral.integral_congr
      intro t ht
      change ‖(pntError t : ℂ) * e (β * t)‖ = |pntError t|
      rw [norm_mul, norm_ofReal_abs, e_norm]
      ring
    rw [h2] at h1
    exact h1
  have hint : (∫ t in (0 : ℝ)..(N : ℝ), |pntError t|) ≤ C' * (N : ℝ)^2 * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) := by
    let s : ℝ := Real.sqrt (N : ℝ)
    have hs0 : (0 : ℝ) ≤ s := Real.sqrt_nonneg _
    have hsN : s ≤ (N : ℝ) := by
      rw [Real.sqrt_le_iff, sq]
      exact ⟨hN0, le_mul_of_one_le_left hN0 (by exact_mod_cast hN1.le : (1:ℝ) ≤ (N:ℝ))⟩
    have hsx₀ : x₀ ≤ s := by
      have hNle : (max (x₀^2) 1 : ℝ) ≤ (N : ℝ) := le_trans (Nat.le_ceil (max (x₀^2) 1)) (by exact_mod_cast (le_trans (le_max_left _ _) (Nat.le_of_lt hN)))
      have hN2 : x₀^2 ≤ (N : ℝ) := le_trans (le_max_left (x₀^2) 1) hNle
      have hsqrt : Real.sqrt (x₀^2) ≤ s := Real.sqrt_le_sqrt hN2
      rw [Real.sqrt_sq_eq_abs] at hsqrt
      exact le_trans (le_abs_self x₀) hsqrt
    have hψ_monoOn : MonotoneOn chebyshevPsi (Set.uIcc (0 : ℝ) (N : ℝ)) := by
      intro a ha b hb hab
      exact chebyshevPsi_mono hab
    have hψ_int : IntervalIntegrable chebyshevPsi MeasureTheory.volume 0 (N : ℝ) := MonotoneOn.intervalIntegrable (μ := MeasureTheory.volume) hψ_monoOn
    have hid_int : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume 0 (N : ℝ) := Continuous.intervalIntegrable (μ := MeasureTheory.volume) continuous_id 0 (N : ℝ)
    have hE_int : IntervalIntegrable (fun t => |pntError t|) MeasureTheory.volume 0 (N : ℝ) := by
      exact (hψ_int.sub hid_int).abs
    have hsplit : (∫ t in (0 : ℝ)..(N : ℝ), |pntError t|) = (∫ t in (0 : ℝ)..(s), |pntError t|) + (∫ t in (s)..(N : ℝ), |pntError t|) := by
      have h1 : IntervalIntegrable (fun t => |pntError t|) MeasureTheory.volume 0 s := hE_int.mono_set (by intro x hx; simp only [Set.uIcc_of_le hs0, Set.uIcc_of_le hN0, Set.mem_Icc] at hx ⊢; exact ⟨hx.1, le_trans hx.2 hsN⟩)
      have h2 : IntervalIntegrable (fun t => |pntError t|) MeasureTheory.volume s (N : ℝ) := hE_int.mono_set (by intro x hx; simp only [Set.uIcc_of_le hsN, Set.uIcc_of_le hN0, Set.mem_Icc] at hx ⊢; exact ⟨le_trans hs0 hx.1, hx.2⟩)
      exact (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) h1 h2).symm
    have hpart1 : (∫ t in (0 : ℝ)..(s), |pntError t|) ≤ (C₁ + 1) * (N : ℝ) := by
      have hEbound : ∀ t ∈ Set.Icc (0 : ℝ) s, |pntError t| ≤ (C₁ + 1) * s := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1
        have hts : t ≤ s := ht.2
        have hψt : chebyshevPsi t ≤ C₁ * t := by
          by_cases h1 : 1 ≤ t
          · exact hψle t h1
          · have hψ0 : chebyshevPsi t = 0 := by
              unfold chebyshevPsi
              have hfloor : Nat.floor t = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge h1)
              rw [hfloor]
              simp [vonMangoldt]
            rw [hψ0]
            positivity
        unfold pntError
        have habs : |chebyshevPsi t - t| ≤ chebyshevPsi t + t := by
          have hψnn : 0 ≤ chebyshevPsi t := by
            unfold chebyshevPsi
            exact Finset.sum_nonneg (fun n _ => vonMangoldt_nonneg n)
          exact abs_sub_le_iff.mpr ⟨by nlinarith, by nlinarith [hψnn]⟩
        have hle : chebyshevPsi t + t ≤ (C₁ + 1) * s := by nlinarith [hψt, hts, hC₁]
        exact le_trans habs hle
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs0 (hE_int.mono_set (by intro x hx; simp only [Set.uIcc_of_le hs0, Set.uIcc_of_le hN0, Set.mem_Icc] at hx ⊢; exact ⟨hx.1, le_trans hx.2 hsN⟩)) (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (continuous_const.mul continuous_const) 0 s) hEbound
      have hconst : (∫ t in (0 : ℝ)..(s), (C₁ + 1) * s) = (C₁ + 1) * s * s := by
        rw [intervalIntegral.integral_const]
        ring
      have hsq : s * s = (N : ℝ) := by
        dsimp [s]
        rw [← pow_two]
        exact Real.sq_sqrt hN0
      simp only [Pi.mul_apply] at hmono
      rw [hconst] at hmono
      nlinarith [hmono, hsq, hC₁]
    have hpart2 : (∫ t in (s)..(N : ℝ), |pntError t|) ≤ C * (N : ℝ)^2 * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) := by
      have hEbound2 : ∀ t ∈ Set.Icc s (N : ℝ), |pntError t| ≤ C * (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log s)) := by
        intro t ht
        have htx : x₀ ≤ t := le_trans hsx₀ ht.1
        have hb := hbound t htx
        have htN : t ≤ (N : ℝ) := ht.2
        have he1 : C * t * Real.exp (-c * Real.sqrt (Real.log t)) ≤ C * (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log s)) := by
          have h1 : t ≤ (N : ℝ) := htN
          have h2 : Real.exp (-c * Real.sqrt (Real.log t)) ≤ Real.exp (-c * Real.sqrt (Real.log s)) := by
            have h3 : -c * Real.sqrt (Real.log t) ≤ -c * Real.sqrt (Real.log s) := by
              have h4 : Real.sqrt (Real.log s) ≤ Real.sqrt (Real.log t) := Real.sqrt_le_sqrt (Real.log_le_log (by dsimp [s]; positivity) ht.1)
              nlinarith [h4, hc]
            exact Real.exp_le_exp.mpr h3
          nlinarith [mul_le_mul h1 h2 (le_of_lt (Real.exp_pos _)) hN0]
        exact le_trans hb he1
      have hmono2 := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hsN (hE_int.mono_set (by intro x hx; simp only [Set.uIcc_of_le hsN, Set.uIcc_of_le hN0, Set.mem_Icc] at hx ⊢; exact ⟨le_trans hs0 hx.1, hx.2⟩)) (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (continuous_const : Continuous (fun _ : ℝ => C * (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log s)))) s (N:ℝ)) hEbound2
      have hconst2 : (∫ t in (s)..(N : ℝ), C * (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log s))) = C * (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log s)) * ((N : ℝ) - s) := by
        rw [intervalIntegral.integral_const]
        ring
      have hexp : Real.exp (-c * Real.sqrt (Real.log s)) ≤ Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) := by
        have hlogs : Real.log s = Real.log (N : ℝ) / 2 := by
          dsimp [s]
          rw [Real.log_sqrt (le_of_lt (by positivity : 0 < (N:ℝ)))]
        have hle : -c * Real.sqrt (Real.log s) ≤ -c' * Real.sqrt (Real.log (N : ℝ)) := by
          dsimp [c']
          have hlogs : Real.log s = Real.log (N : ℝ) / 2 := by
            dsimp [s]
            rw [Real.log_sqrt (le_of_lt (by positivity : 0 < (N:ℝ)))]
          have hmono : Real.sqrt (Real.log s) ≥ Real.sqrt (Real.log (N : ℝ)) / 4 := by
            have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1.le : (1:ℝ) ≤ (N:ℝ))
            have h1 : Real.log (N : ℝ) / 16 ≤ Real.log (N : ℝ) / 2 := by nlinarith [hlog]
            have h2 : Real.sqrt (Real.log (N : ℝ) / 16) ≤ Real.sqrt (Real.log (N : ℝ) / 2) := Real.sqrt_le_sqrt h1
            rw [Real.sqrt_div hlog (16 : ℝ)] at h2
            rw [← hlogs] at h2
            norm_num at h2
            exact h2
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using (neg_le_neg (mul_le_mul_of_nonneg_left hmono (le_of_lt hc)))
        exact Real.exp_le_exp.mpr hle
      have hle2 : C * (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log s)) * ((N : ℝ) - s) ≤ C * (N : ℝ)^2 * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) := by
        have h1 : (N : ℝ) - s ≤ (N : ℝ) := by nlinarith [hs0]
        have h3 : (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log s)) ≤ (N : ℝ) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (N : ℝ))
        have h4 : (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log s)) * ((N : ℝ) - s) ≤ (N : ℝ) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) * (N : ℝ) :=
          mul_le_mul h3 h1 (by positivity : 0 ≤ (N : ℝ) - s) (by positivity : 0 ≤ (N : ℝ) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))))
        have h5 : C * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log s)) * ((N : ℝ) - s)) ≤ C * ((N : ℝ) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (le_of_lt hC)
        simpa [mul_assoc, mul_left_comm, mul_comm, pow_two] using h5
      nlinarith [hmono2, hconst2, hle2]
    have hNlarge : (C₁ + 1) * (N : ℝ) ≤ (C₁ + 2) * (N : ℝ)^2 * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) := by
      have hNexp : Real.exp (c' ^ 2) ≤ (N : ℝ) := by
        have hceil : Real.exp (c' ^ 2) ≤ (Nat.ceil (Real.exp (c' ^ 2)) : ℝ) := Nat.le_ceil (Real.exp (c' ^ 2))
        have hle : (Nat.ceil (Real.exp (c' ^ 2)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp (c' ^ 2)) ≤ N)
        exact le_trans hceil hle
      have hlog : c' ^ 2 ≤ Real.log (N : ℝ) := by
        rw [← Real.log_exp (c' ^ 2)]
        exact Real.log_le_log (Real.exp_pos _) hNexp
      have h1 : 1 ≤ (N : ℝ) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) := by
        have h2 : 0 ≤ Real.log (N : ℝ) - c' * Real.sqrt (Real.log (N : ℝ)) := by
          have hsqrt : c' ≤ Real.sqrt (Real.log (N : ℝ)) := by
            have h : Real.sqrt (c' ^ 2) ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_le_sqrt hlog
            rwa [Real.sqrt_sq_eq_abs, abs_of_nonneg (le_of_lt hc')] at h
          nlinarith [hsqrt, hlog, hc', Real.sqrt_nonneg (Real.log (N : ℝ)), Real.sq_sqrt (Real.log_nonneg (by exact_mod_cast hN1.le : (1:ℝ) ≤ (N:ℝ)))]
        rw [show (N : ℝ) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) = Real.exp (Real.log (N : ℝ) - c' * Real.sqrt (Real.log (N : ℝ))) from by
          rw [show -c' * Real.sqrt (Real.log (N : ℝ)) = -(c' * Real.sqrt (Real.log (N : ℝ))) from by ring]
          rw [Real.exp_neg]
          rw [Real.exp_sub, Real.exp_log (by positivity : 0 < (N : ℝ))]
          rw [div_eq_mul_inv]
        ]
        simpa [Real.exp_zero] using (Real.exp_le_exp.mpr h2)
      have h2' : (C₁ + 1) ≤ (C₁ + 2) * ((N : ℝ) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ)))) := by
        have h : (C₁ + 1) * 1 ≤ (C₁ + 2) * ((N : ℝ) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ)))) := by
          exact mul_le_mul (by norm_num : C₁ + 1 ≤ C₁ + 2) h1 (by positivity) (by positivity)
        simpa [mul_one] using h
      have h3 : (C₁ + 1) * (N : ℝ) ≤ (C₁ + 2) * ((N : ℝ) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ)))) * (N : ℝ) := by
        exact mul_le_mul_of_nonneg_right h2' (by positivity : 0 ≤ (N : ℝ))
      simpa [mul_assoc, mul_left_comm, mul_comm, pow_two] using h3
    rw [hsplit]
    nlinarith [hpart1, hpart2, hNlarge, hC₁, hC]
  exact le_trans hnorm hint



/-- arcCutoff·e^{−c√L} ≤ e^{1+(1−c)√L} (exp comparison of pnt_error_abel step 2). -/
lemma arcCutoff_exp_bound (N : ℕ) (hN : 1 < N) (c : ℝ) :
    arcCutoff N * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) ≤ Real.exp (1 + (1 - c) * Real.sqrt (Real.log (N : ℝ))) := by
  have harc := arcCutoff_le_exp_one_add_sqrt_log N hN
  calc
    arcCutoff N * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) ≤ Real.exp (1 + Real.sqrt (Real.log (N : ℝ))) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
      exact mul_le_mul_of_nonneg_right harc (Real.exp_pos _).le
    _ = Real.exp (1 + (1 - c) * Real.sqrt (Real.log (N : ℝ))) := by
      rw [← Real.exp_add]
      ring_nf

/-- 2π|β|·C'·N² ≤ 2πC'·arcCutoff·N (first step of pnt_error_abel step 2, via arcScale_bound). -/
lemma abel_integral_term_bound (N : ℕ) (β : ℝ) (C' : ℝ) (hN : 1 < N) (hβ : |β| ≤ (arcScale N)⁻¹) (hC' : 0 < C') :
    2 * Real.pi * |β| * (C' * (N : ℝ)^2) ≤ 2 * Real.pi * C' * arcCutoff N * (N : ℝ) := by
  have hβN := arcScale_bound N β hN hβ
  have hle : |β| * (N : ℝ) * (N : ℝ) ≤ arcCutoff N * (N : ℝ) := by
    exact mul_le_mul_of_nonneg_right hβN (by positivity : 0 ≤ (N : ℝ))
  have hle2 : (|β| * (N : ℝ) * (N : ℝ)) * (2 * Real.pi * C') ≤ (arcCutoff N * (N : ℝ)) * (2 * Real.pi * C') := by
    exact mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * Real.pi * C')
  ring_nf at hle2 ⊢
  nlinarith [hle2]

/-- Constant absorption: ∃ x₀, ∀ x ≥ x₀, C ≤ e^{(d−c)x} (core of the uniform constant of pnt_error_abel). -/
lemma exp_const_absorb {C c d : ℝ} (hC : 0 < C) (hcd : 0 < d - c) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C ≤ Real.exp ((d - c) * x) := by
  refine ⟨Real.log C / (d - c), ?_⟩
  intro x hx
  rw [show C = Real.exp (Real.log C) from (Real.exp_log hC).symm]
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ hcd] at hx
  simpa [mul_comm] using hx

/-- 2πC'·e^{1−(c'−1)x} ≤ e^{−min·x} (when min c0 (c'/2) < c'−1, uniform-constant application). -/
lemma abel_exp_absorb (C' c' c0 : ℝ) (hC' : 0 < C') (h : min c0 (c' / 2) < c' - 1) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      2 * Real.pi * C' * Real.exp (1 - (c' - 1) * x) ≤ Real.exp (-(min c0 (c' / 2)) * x) := by
  have hC : 0 < 2 * Real.pi * C' * Real.exp 1 := by positivity
  have hcd : 0 < (c' - 1) - min c0 (c' / 2) := by nlinarith
  rcases exp_const_absorb hC hcd with ⟨x₀, hx⟩
  refine ⟨x₀, ?_⟩
  intro x hx0
  have hle : 2 * Real.pi * C' * Real.exp 1 ≤ Real.exp (((c' - 1) - min c0 (c' / 2)) * x) := hx x hx0
  calc
    2 * Real.pi * C' * Real.exp (1 - (c' - 1) * x)
      = 2 * Real.pi * C' * Real.exp 1 * Real.exp (-(c' - 1) * x) := by
        rw [show Real.exp (1 - (c' - 1) * x) = Real.exp 1 * Real.exp (-(c' - 1) * x) from by
          rw [show 1 - (c' - 1) * x = 1 + (-(c' - 1) * x) from by ring]
          rw [Real.exp_add]
        ]
        ring
    _ ≤ Real.exp (((c' - 1) - min c0 (c' / 2)) * x) * Real.exp (-(c' - 1) * x) := by
        exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = Real.exp (-(min c0 (c' / 2)) * x) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- 2πC'·e^{x^{1/4}−c'√x} ≤ e^{−c√x} (when c < c', uniform-constant core, x large enough). -/
lemma arcCutoff_absorb (C' c' c : ℝ) (hC' : 0 < C') (hcc' : 0 < c' - c) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → 2 * Real.pi * C' * Real.exp (x ^ (1/4 : ℝ) - c' * Real.sqrt x) ≤ Real.exp (-c * Real.sqrt x) := by
  have hC : 0 < 2 * Real.pi * C' := by positivity
  have hcd : 0 < (c' - c) / 2 := by nlinarith
  rcases exp_const_absorb (C := 2 * Real.pi * C') (c := 0) (d := (c' - c) / 2) hC (by simpa using hcd) with ⟨y₀, hy₀⟩
  refine ⟨max ((2 / (c' - c)) ^ 4) (y₀ ^ 2), ?_⟩
  intro x hx
  have hy : y₀ ≤ Real.sqrt x := by
    have hy2 : y₀ ^ 2 ≤ x := le_trans (le_max_right _ _) hx
    have hsqrt : Real.sqrt (y₀ ^ 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hy2
    rw [Real.sqrt_sq_eq_abs] at hsqrt
    exact le_trans (le_abs_self y₀) hsqrt
  have hx14 : x ^ (1/4 : ℝ) ≤ (c' - c) / 2 * Real.sqrt x := by
    have hxbig : (2 / (c' - c)) ^ 4 ≤ x := le_trans (le_max_left _ _) hx
    have hxpos : 0 < x := by
      have h0 : 0 < (2 / (c' - c)) ^ 4 := by positivity
      exact lt_of_lt_of_le h0 hxbig
    have hroot : 2 / (c' - c) ≤ x ^ (1/4 : ℝ) := by
      have h : ((2 / (c' - c)) ^ 4) ^ (1/4 : ℝ) ≤ x ^ (1/4 : ℝ) := by
        exact Real.rpow_le_rpow (by positivity : 0 ≤ (2/(c'-c))^4) hxbig (by norm_num : 0 ≤ (1/4 : ℝ))
      have heq : ((2 / (c' - c)) ^ 4) ^ (1/4 : ℝ) = 2 / (c' - c) := by
        rw [show (2 / (c' - c)) ^ 4 = (2 / (c' - c)) ^ (4 : ℝ) from (Real.rpow_natCast (2/(c'-c)) 4).symm]
        rw [← Real.rpow_mul (by positivity : 0 ≤ 2/(c'-c)) (4 : ℝ) (1/4 : ℝ)]
        norm_num [Real.rpow_one]
      rwa [heq] at h
    have hpow : Real.sqrt x = x ^ (1/4 : ℝ) * x ^ (1/4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      rw [show (1/2 : ℝ) = (1/4 : ℝ) + (1/4 : ℝ) from by norm_num]
      rw [Real.rpow_add hxpos]
    have hc : 1 ≤ (c' - c) / 2 * x ^ (1/4 : ℝ) := by
      have hmul : (c' - c) / 2 * (2 / (c' - c)) ≤ (c' - c) / 2 * x ^ (1/4 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hroot (le_of_lt (by nlinarith : 0 < (c' - c) / 2))
      have heq : (c' - c) / 2 * (2 / (c' - c)) = 1 := by
        field_simp [show c' - c ≠ 0 from ne_of_gt hcc']
      rwa [heq] at hmul
    calc
      x ^ (1/4 : ℝ) = 1 * x ^ (1/4 : ℝ) := by ring
      _ ≤ ((c' - c) / 2 * x ^ (1/4 : ℝ)) * x ^ (1/4 : ℝ) := by
        exact mul_le_mul_of_nonneg_right hc (le_of_lt (Real.rpow_pos_of_pos hxpos (1/4 : ℝ)))
      _ = (c' - c) / 2 * (x ^ (1/4 : ℝ) * x ^ (1/4 : ℝ)) := by ring
      _ = (c' - c) / 2 * Real.sqrt x := by rw [hpow]
  calc
    2 * Real.pi * C' * Real.exp (x ^ (1/4 : ℝ) - c' * Real.sqrt x)
      = 2 * Real.pi * C' * Real.exp (x ^ (1/4 : ℝ)) * Real.exp (-c' * Real.sqrt x) := by
        rw [show x ^ (1/4 : ℝ) - c' * Real.sqrt x = x ^ (1/4 : ℝ) + (-c' * Real.sqrt x) from by ring]
        rw [Real.exp_add]
        ring
    _ ≤ Real.exp ((c' - c) * Real.sqrt x) * Real.exp (-c' * Real.sqrt x) := by
        have h1 : 2 * Real.pi * C' ≤ Real.exp ((c' - c) / 2 * Real.sqrt x) := by
          simpa using (hy₀ (Real.sqrt x) hy)
        have h2 : Real.exp (x ^ (1/4 : ℝ)) ≤ Real.exp ((c' - c) / 2 * Real.sqrt x) := Real.exp_le_exp.mpr hx14
        have hprod : 2 * Real.pi * C' * Real.exp (x ^ (1/4 : ℝ)) ≤ Real.exp ((c' - c) / 2 * Real.sqrt x) * Real.exp ((c' - c) / 2 * Real.sqrt x) := by
          exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
        have hsum : (c' - c) / 2 * Real.sqrt x + (c' - c) / 2 * Real.sqrt x = (c' - c) * Real.sqrt x := by ring
        rw [← Real.exp_add] at hprod
        rw [hsum] at hprod
        exact mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = Real.exp (-c * Real.sqrt x) := by
        rw [← Real.exp_add]
        congr 1
        ring

/-- Abel bound of the PNT error (error term of Lemma 9.4): E(N)e(Nβ) − 2πiβ∫E(t)e(βt) ≪ Ne^{−c√L}. Triangle inequality + pntError_bound + integral bound + arcCutoff absorption. -/
theorem pnt_error_abel :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ →
      ‖(pntError (N : ℝ) : ℂ) * e ((N : ℝ) * β) - (2 * Real.pi * Complex.I * β) * (∫ t in (0 : ℝ)..(N : ℝ), (pntError t : ℂ) * e (β * t))‖
        ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
  rcases pntError_bound with ⟨C, c0, hC, hc0, x₀, hbound⟩
  rcases pntError_integral_bound with ⟨C', c', hC', hc', N₀', hint⟩
  let c : ℝ := min (c0 / 2) (c' / 2)
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hcc0 : c < c0 := by
    dsimp [c]
    exact lt_of_le_of_lt (min_le_left _ _) (by nlinarith [hc0] : c0 / 2 < c0)
  have hcc' : c < c' := by
    dsimp [c]
    exact lt_of_le_of_lt (min_le_right _ _) (by nlinarith [hc'] : c' / 2 < c')
  refine ⟨c, hcpos, ?_⟩
  rcases exp_const_absorb (C := 2 * C) (c := 0) (d := c0 - c) (by positivity : 0 < 2 * C) (by nlinarith [hcc0] : 0 < (c0 - c) - 0) with ⟨x₀₁, hx₀₁⟩
  rcases arcCutoff_absorb (C' := 2 * C') c' c (by positivity : 0 < 2 * C') (by nlinarith [hcc'] : 0 < c' - c) with ⟨x₀₂, hx₀₂⟩
  let xmax : ℝ := max x₀ (max (Real.exp (x₀₁ ^ 2)) (Real.exp x₀₂))
  refine ⟨max (Nat.ceil xmax + 1) N₀', ?_⟩
  intro N hN β hβ
  have hx0 : x₀ ≤ (N : ℝ) := by
    have hceilN : Nat.ceil xmax ≤ N := by omega
    have hceil : (Nat.ceil xmax : ℝ) ≤ (N : ℝ) := by exact_mod_cast hceilN
    exact le_trans (le_trans (le_max_left x₀ _) (Nat.le_ceil xmax)) hceil
  have hN1 : 1 < N := by omega
  have hN₀' : N₀' < N := by omega
  have hsqrt₁ : x₀₁ ≤ Real.sqrt (Real.log (N : ℝ)) := by
    have hexp : Real.exp (x₀₁ ^ 2) ≤ (N : ℝ) := by
      have h : Real.exp (x₀₁ ^ 2) ≤ xmax := le_trans (le_max_left _ _) (le_max_right x₀ _)
      have hceilN : Nat.ceil xmax ≤ N := by omega
      have hceil : (Nat.ceil xmax : ℝ) ≤ (N : ℝ) := by exact_mod_cast hceilN
      exact le_trans h (le_trans (Nat.le_ceil xmax) hceil)
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog : x₀₁ ^ 2 ≤ Real.log (N : ℝ) := by
      rw [show x₀₁ ^ 2 = Real.log (Real.exp (x₀₁ ^ 2)) from (Real.log_exp (x₀₁ ^ 2)).symm]
      rw [Real.log_le_log_iff (Real.exp_pos _) hNpos]
      exact hexp
    have habs : |x₀₁| ≤ Real.sqrt (Real.log (N : ℝ)) := by
      have hsqrt : Real.sqrt (x₀₁ ^ 2) ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_le_sqrt hlog
      rwa [Real.sqrt_sq_eq_abs] at hsqrt
    exact le_trans (le_abs_self x₀₁) habs
  have hlog₂ : x₀₂ ≤ Real.log (N : ℝ) := by
    have hexp : Real.exp x₀₂ ≤ (N : ℝ) := by
      have h : Real.exp x₀₂ ≤ xmax := le_trans (le_max_right _ _) (le_max_right x₀ _)
      have hceilN : Nat.ceil xmax ≤ N := by omega
      have hceil : (Nat.ceil xmax : ℝ) ≤ (N : ℝ) := by exact_mod_cast hceilN
      exact le_trans h (le_trans (Nat.le_ceil xmax) hceil)
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [show x₀₂ = Real.log (Real.exp x₀₂) from (Real.log_exp x₀₂).symm]
    rw [Real.log_le_log_iff (Real.exp_pos _) hNpos]
    exact hexp
  calc
    ‖(pntError (N : ℝ) : ℂ) * e ((N : ℝ) * β) - (2 * Real.pi * Complex.I * β) * (∫ t in (0 : ℝ)..(N : ℝ), (pntError t : ℂ) * e (β * t))‖
      ≤ ‖(pntError (N : ℝ) : ℂ) * e ((N : ℝ) * β)‖ + ‖(2 * Real.pi * Complex.I * β) * (∫ t in (0 : ℝ)..(N : ℝ), (pntError t : ℂ) * e (β * t))‖ := norm_sub_le _ _
    _ = |pntError (N : ℝ)| + 2 * Real.pi * |β| * ‖(∫ t in (0 : ℝ)..(N : ℝ), (pntError t : ℂ) * e (β * t))‖ := by
        rw [norm_mul, norm_ofReal_abs, norm_mul]
        have he : ‖e ((N : ℝ) * β)‖ = 1 := by rw [e, Complex.norm_exp]; simp
        rw [he]
        have h2pi : ‖(2 * Real.pi * Complex.I * β : ℂ)‖ = 2 * Real.pi * |β| := by
          rw [norm_mul, norm_mul, norm_mul]
          norm_num [Complex.norm_I, Complex.normSq_ofReal, Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos]
        rw [h2pi]
        ring
    _ ≤ C * (N : ℝ) * Real.exp (-c0 * Real.sqrt (Real.log (N : ℝ))) + 2 * Real.pi * |β| * (C' * (N : ℝ)^2 * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ)))) := by
        have hb : |pntError (N : ℝ)| ≤ C * (N : ℝ) * Real.exp (-c0 * Real.sqrt (Real.log (N : ℝ))) := hbound (N : ℝ) hx0
        have hi : ‖(∫ t in (0 : ℝ)..(N : ℝ), (pntError t : ℂ) * e (β * t))‖ ≤ C' * (N : ℝ)^2 * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) := hint N hN₀' β
        have hle : 2 * Real.pi * |β| * ‖(∫ t in (0 : ℝ)..(N : ℝ), (pntError t : ℂ) * e (β * t))‖ ≤ 2 * Real.pi * |β| * (C' * (N : ℝ)^2 * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * Real.pi * |β|)
        nlinarith [hb, hle]
    _ ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
        have hCabs2 : 2 * C ≤ Real.exp ((c0 - c) * Real.sqrt (Real.log (N : ℝ))) := by
          simpa using (hx₀₁ (Real.sqrt (Real.log (N : ℝ))) hsqrt₁)
        have h1 : C * (N : ℝ) * Real.exp (-c0 * Real.sqrt (Real.log (N : ℝ))) ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) / 2 := by
          calc
            C * (N : ℝ) * Real.exp (-c0 * Real.sqrt (Real.log (N : ℝ)))
              = (N : ℝ) * (C * Real.exp (-c0 * Real.sqrt (Real.log (N : ℝ)))) := by ring
            _ ≤ (N : ℝ) * (Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) / 2) := by
              exact mul_le_mul_of_nonneg_left (by
                have hbody : 2 * (C * Real.exp (-c0 * Real.sqrt (Real.log (N : ℝ)))) ≤ Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
                  calc
                    2 * (C * Real.exp (-c0 * Real.sqrt (Real.log (N : ℝ))))
                      = (2 * C) * Real.exp (-c0 * Real.sqrt (Real.log (N : ℝ))) := by ring
                    _ ≤ Real.exp ((c0 - c) * Real.sqrt (Real.log (N : ℝ))) * Real.exp (-c0 * Real.sqrt (Real.log (N : ℝ))) := by
                      exact mul_le_mul_of_nonneg_right hCabs2 (Real.exp_pos _).le
                    _ = Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
                      rw [← Real.exp_add]
                      congr 1
                      ring
                nlinarith [hbody]
              ) (by positivity : 0 ≤ (N : ℝ))
            _ = (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) / 2 := by
              exact (mul_div_assoc (N : ℝ) (Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) 2).symm
        have h2 : 2 * Real.pi * |β| * (C' * (N : ℝ)^2 * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ)))) ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) / 2 := by
          have hab : 2 * Real.pi * |β| * (C' * (N : ℝ)^2) ≤ 2 * Real.pi * C' * arcCutoff N * (N : ℝ) := abel_integral_term_bound N β C' hN1 hβ hC'
          calc
            2 * Real.pi * |β| * (C' * (N : ℝ)^2 * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))))
              = (2 * Real.pi * |β| * (C' * (N : ℝ)^2)) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) := by ring
            _ ≤ (2 * Real.pi * C' * arcCutoff N * (N : ℝ)) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) := by
              exact mul_le_mul_of_nonneg_right hab (Real.exp_pos _).le
            _ = (N : ℝ) * (2 * Real.pi * C' * Real.exp (Real.log (N : ℝ) ^ (1/4 : ℝ) - c' * Real.sqrt (Real.log (N : ℝ)))) := by
              unfold arcCutoff
              rw [show (2 * Real.pi * C' * Real.exp (Real.log (N : ℝ) ^ (1/4 : ℝ)) * (N : ℝ)) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) = (N : ℝ) * (2 * Real.pi * C' * (Real.exp (Real.log (N : ℝ) ^ (1/4 : ℝ)) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))))) from by ring]
              rw [← Real.exp_add]
              ring
            _ ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) / 2 := by
              have hle : 2 * Real.pi * C' * Real.exp (Real.log (N : ℝ) ^ (1/4 : ℝ) - c' * Real.sqrt (Real.log (N : ℝ))) ≤ Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) / 2 := by
                have h4 : 4 * Real.pi * C' * Real.exp (Real.log (N : ℝ) ^ (1/4 : ℝ) - c' * Real.sqrt (Real.log (N : ℝ))) ≤ Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
                  have h42 : 2 * Real.pi * (2 * C') * Real.exp (Real.log (N : ℝ) ^ (1/4 : ℝ) - c' * Real.sqrt (Real.log (N : ℝ))) ≤ Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := hx₀₂ (Real.log (N : ℝ)) hlog₂
                  nlinarith [h42]
                nlinarith [h4]
              have hNle : (N : ℝ) * (2 * Real.pi * C' * Real.exp (Real.log (N : ℝ) ^ (1/4 : ℝ) - c' * Real.sqrt (Real.log (N : ℝ)))) ≤ (N : ℝ) * (Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) / 2) := by
                exact mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (N : ℝ))
              have heq : (N : ℝ) * (Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) / 2) = (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) / 2 := by
                exact (mul_div_assoc (N : ℝ) (Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) 2).symm
              rwa [heq] at hNle
        nlinarith [h1, h2]

theorem smooth_approximation :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ →
      ‖(∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) - v N β‖
        ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
  rcases pnt_error_abel with ⟨c, hc, N₀, herr⟩
  refine ⟨c, hc, N₀, ?_⟩
  intro N hN β hβ
  rw [abelStieltjes_partial_summation N β]
  rw [smooth_approx_identity N β]
  exact herr N hN β hβ
/-- Split of T_χ₀ for the principal character: T_χ₀ = F − non-coprime contribution. -/
lemma Tchi_principal_eq_F_sub (N q : ℕ) (hq : 0 < q) (β : ℝ) :
    Tchi N q (principalCharLabel q) β =
      (∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (β * (n : ℝ)))
        - (∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) := by
  unfold Tchi
  rw [show (∑ n ∈ (Finset.range (N + 1)).filter (fun n => Nat.Coprime n q), chiValue q (principalCharLabel q) n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))) = (∑ n ∈ (Finset.range (N + 1)).filter (fun n => Nat.Coprime n q), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) from by
    apply Finset.sum_congr rfl
    intro n hn
    rw [chiValue_principal q n hq, trivial_char_eq_indicator q n]
    have hcop : Nat.Coprime n q := (Finset.mem_filter.mp hn).2
    rw [if_pos hcop]
    ring
  ]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.range (N + 1)) (p := fun n => Nat.Coprime n q)]
  ring

/-- Non-coprime pointwise bound: ¬Coprime n q ⟹ Λ(n) ≤ ∑_{p|q prime} log p · [n=p^k] (non-coprime term of the principal-character Cor 9.4). -/
lemma vonMangoldt_nonCoprime_le (n q : ℕ) (hq : 0 < q) (hnc : ¬ Nat.Coprime n q) :
    vonMangoldt n ≤ ∑ p ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q),
          (if ∃ k : ℕ, 0 < k ∧ p ^ k = n then Real.log (p : ℝ) else 0) := by
  by_cases hn0 : vonMangoldt n = 0
  · rw [hn0]
    apply Finset.sum_nonneg
    intro p hp
    by_cases hk : ∃ k : ℕ, 0 < k ∧ p ^ k = n
    · simp [hk]
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
      exact Real.log_nonneg (by linarith [show (2 : ℝ) ≤ (p : ℝ) from by exact_mod_cast hpp.two_le])
    · simp [hk]
  · have hn1 : 1 < n := by
      by_contra h
      have hle : n ≤ 1 := by omega
      have h0 : vonMangoldt n = 0 := by simp [vonMangoldt, hle]
      exact hn0 h0
    have hpow : ∃ k : ℕ, 0 < k ∧ (Nat.minFac n) ^ k = n := by
      by_contra h
      have : vonMangoldt n = 0 := vonMangoldt_eq_zero_of_not_prime_pow hn1 h
      exact hn0 this
    have hminp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega : n ≠ 1)
    have hlog : vonMangoldt n = Real.log (Nat.minFac n : ℝ) := by
      rcases hpow with ⟨k, hk, hkn⟩
      have h := vonMangoldt_prime_pow (Nat.minFac n) k hminp hk
      rw [hkn] at h
      exact h
    have hminq : Nat.minFac n ∣ q := by
      rw [Nat.coprime_iff_gcd_eq_one] at hnc
      have hgne : Nat.gcd n q ≠ 1 := hnc
      rcases Nat.exists_prime_and_dvd hgne with ⟨r, hr, hrdvd⟩
      have hrn : r ∣ n := Nat.dvd_trans hrdvd (Nat.gcd_dvd_left n q)
      have hrq : r ∣ q := Nat.dvd_trans hrdvd (Nat.gcd_dvd_right n q)
      rcases hpow with ⟨k, hk, hkn⟩
      have hrmin : r = Nat.minFac n := by
        have hrd : r ∣ (Nat.minFac n) ^ k := by
          rw [hkn.symm] at hrn
          exact hrn
        have hrd2 : r ∣ Nat.minFac n := Nat.Prime.dvd_of_dvd_pow hr hrd
        exact ((Nat.dvd_prime hminp).mp hrd2).resolve_left hr.ne_one
      rwa [hrmin] at hrq
    have hminin : Nat.minFac n ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q) := by
      simp [Finset.mem_filter, Finset.mem_range, Nat.le_of_dvd hq hminq, hminp, hminq]
    have hnonneg : ∀ p ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q),
        0 ≤ (if ∃ k : ℕ, 0 < k ∧ p ^ k = n then Real.log (p : ℝ) else 0) := by
      intro p hp
      by_cases hk : ∃ k : ℕ, 0 < k ∧ p ^ k = n
      · simp [hk]
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
        exact Real.log_nonneg (by linarith [show (2 : ℝ) ≤ (p : ℝ) from by exact_mod_cast hpp.two_le])
      · simp [hk]
    calc
      vonMangoldt n = (if ∃ k : ℕ, 0 < k ∧ (Nat.minFac n) ^ k = n then Real.log (Nat.minFac n : ℝ) else 0) := by
        simp [hpow, hlog]
      _ ≤ ∑ p ∈ (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q),
            (if ∃ k : ℕ, 0 < k ∧ p ^ k = n then Real.log (p : ℝ) else 0) := by
        exact Finset.single_le_sum hnonneg hminin




/-- Prime-power count bound: ∑_{n}(if ∃k,p^k=n then log p else 0) ≤ log N (p ≥ 2). -/
lemma sum_prime_pow_log_le (p N : ℕ) (hp : 2 ≤ p) :
    (∑ n ∈ Finset.range (N + 1), (if ∃ k : ℕ, 0 < k ∧ p ^ k = n then Real.log (p : ℝ) else 0))
      ≤ Real.log (N : ℝ) := by
  by_cases hN : N = 0
  · subst N
    norm_num
    by_cases h : ∃ k : ℕ, 0 < k ∧ p = 0 ∧ ¬ k = 0
    · rcases h with ⟨k, hk, hp0, h⟩
      omega
    · rw [if_neg h]
  · rw [← Finset.sum_filter (fun n => ∃ k : ℕ, 0 < k ∧ p ^ k = n) (fun _ => Real.log (p : ℝ))]
    have hcard : ((Finset.range (N + 1)).filter (fun n => ∃ k : ℕ, 0 < k ∧ p ^ k = n)).card ≤ Nat.log p N := by
      have hsubset : (Finset.range (N + 1)).filter (fun n => ∃ k : ℕ, 0 < k ∧ p ^ k = n)
          ⊆ (Finset.range (Nat.log p N)).image (fun j => p ^ (j + 1)) := by
        intro n hn
        rcases (Finset.mem_filter.mp hn).2 with ⟨k, hk, hkn⟩
        have hle : p ^ k ≤ N := by
          rw [hkn]
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)
        have hkle : k ≤ Nat.log p N := by
          have hmono : Nat.log p (p ^ k) ≤ Nat.log p N := Nat.log_monotone hle
          rwa [Nat.log_pow (by omega : 1 < p) k] at hmono
        rw [Finset.mem_image]
        refine ⟨k - 1, ?_, ?_⟩
        · rw [Finset.mem_range]
          have hpN : p ≤ N := le_trans (Nat.le_self_pow (by omega : k ≠ 0) p) hle
          have hlogpos : 0 < Nat.log p N := Nat.log_pos (by omega : 1 < p) hpN
          omega
        · rw [Nat.sub_add_cancel hk]
          exact hkn
      exact le_trans (Finset.card_le_card hsubset) (Finset.card_image_le.trans (by simp))
    have hsum : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => ∃ k : ℕ, 0 < k ∧ p ^ k = n), Real.log (p : ℝ))
        ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
      have h1 : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => ∃ k : ℕ, 0 < k ∧ p ^ k = n), Real.log (p : ℝ))
          ≤ ((Finset.range (N + 1)).filter (fun n => ∃ k : ℕ, 0 < k ∧ p ^ k = n)).card • Real.log (p : ℝ) :=
        Finset.sum_le_card_nsmul _ _ _ (fun n hn => le_rfl)
      have h2 : ((Finset.range (N + 1)).filter (fun n => ∃ k : ℕ, 0 < k ∧ p ^ k = n)).card • Real.log (p : ℝ)
          ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by exact_mod_cast (by omega : (1 : ℕ) ≤ p)))
      exact le_trans h1 h2
    exact le_trans hsum (natLog_mul_log_le p N hp (by omega : 0 < N))

/-- Principal-sum bound: ∑_{n≤N, ¬Coprime n q} Λ(n) ≤ ω(q)·log N (non-coprime term of the principal-character Cor 9.4). -/
lemma sum_vonMangoldt_nonCoprime_le (N q : ℕ) (hq : 0 < q) :
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), vonMangoldt n)
      ≤ ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card * Real.log (N : ℝ) := by
  calc
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), vonMangoldt n)
      = ∑ n ∈ Finset.range (N + 1), (if ¬ Nat.Coprime n q then vonMangoldt n else 0) := by
        rw [Finset.sum_filter]
    _ ≤ ∑ n ∈ Finset.range (N + 1), ∑ p ∈ ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)),
          (if ∃ k : ℕ, 0 < k ∧ p ^ k = n then Real.log (p : ℝ) else 0) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        by_cases hnc : ¬ Nat.Coprime n q
        · simp [hnc]
          exact vonMangoldt_nonCoprime_le n q hq hnc
        · simp [hnc]
          apply Finset.sum_nonneg
          intro p hp
          by_cases hk : ∃ k : ℕ, 0 < k ∧ p ^ k = n
          · simp [hk]
            have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
            exact Real.log_nonneg (by linarith [show (2 : ℝ) ≤ (p : ℝ) from by exact_mod_cast hpp.two_le])
          · simp [hk]
    _ = ∑ p ∈ ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)), ∑ n ∈ Finset.range (N + 1),
          (if ∃ k : ℕ, 0 < k ∧ p ^ k = n then Real.log (p : ℝ) else 0) := by
        rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)), Real.log (N : ℝ) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
        exact sum_prime_pow_log_le p N hpp.two_le
    _ = ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card * Real.log (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Norm bound of the non-coprime term: ‖∑_{¬Coprime} Λ(n)e(βn)‖ ≤ ω(q)·log N. -/
lemma nonCoprime_norm_le (N q : ℕ) (hq : 0 < q) (β : ℝ) :
    ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card * Real.log (N : ℝ) := by
  calc
    ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), ‖(vonMangoldt n : ℂ) * e (β * (n : ℝ))‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), vonMangoldt n := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        rw [norm_mul, norm_ofReal_abs, e_norm]
        rw [abs_of_nonneg (vonMangoldt_nonneg n)]
        simp
    _ ≤ ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card * Real.log (N : ℝ) :=
        sum_vonMangoldt_nonCoprime_le N q hq



lemma arcCutoff_log_absorb :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N →
      arcCutoff N * Real.log (N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
  refine ⟨1/8, by norm_num, Nat.ceil (Real.exp 100), ?_⟩
  intro N hN
  have hN1 : 1 < N := by
    have h1 : 1 ≤ Nat.ceil (Real.exp 100) := Nat.succ_le_iff.mpr (Nat.ceil_pos.mpr (Real.exp_pos 100))
    omega
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  have hLge : 64 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 100 ≤ (N : ℝ) := by
      have hceil : Real.exp 100 ≤ (Nat.ceil (Real.exp 100) : ℝ) := by exact_mod_cast (Nat.le_ceil (Real.exp 100))
      have hNle : (Nat.ceil (Real.exp 100) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_lt hN)
      exact le_trans hceil hNle
    have h2 : 100 ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp 100]
      exact Real.log_le_log (Real.exp_pos 100) h1
    linarith
  have hlog_le_sqrt : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
    have h : Real.log (Real.sqrt (Real.log (N : ℝ))) ≤ Real.sqrt (Real.log (N : ℝ)) := Real.log_le_self (Real.sqrt_nonneg (Real.log (N : ℝ)))
    have h' : Real.log (Real.log (N : ℝ)) / 2 ≤ Real.sqrt (Real.log (N : ℝ)) := by
      rwa [Real.log_sqrt (le_of_lt hLpos)] at h
    nlinarith [h']
  have h8sqrt : (8 : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) := by
    have hsqrt : Real.sqrt (64 : ℝ) ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_le_sqrt (by exact_mod_cast hLge)
    rwa [show Real.sqrt (64 : ℝ) = 8 from by norm_num] at hsqrt
  have h8mul : 8 * Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
    have hmul : 8 * Real.sqrt (Real.log (N : ℝ)) ≤ Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) := by
      exact mul_le_mul_of_nonneg_right h8sqrt (Real.sqrt_nonneg (Real.log (N : ℝ)))
    have hsq : Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) = Real.log (N : ℝ) := by
      rw [← pow_two]
      exact Real.sq_sqrt (le_of_lt hLpos)
    rwa [hsq] at hmul
  have hmain : (1 : ℝ) + (9/8 : ℝ) * Real.sqrt (Real.log (N : ℝ)) + Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
    have h1 : (9/8 : ℝ) * Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) / 2 := by nlinarith [h8mul]
    have h2 : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) / 4 := by
      have hsqrt2 : 2 * Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) / 4 := by nlinarith [h8mul]
      exact le_trans hlog_le_sqrt hsqrt2
    have h3 : (1 : ℝ) ≤ Real.log (N : ℝ) / 4 := by nlinarith [hLge]
    nlinarith [h1, h2, h3]
  have harc : arcCutoff N ≤ Real.exp (1 + Real.sqrt (Real.log (N : ℝ))) := arcCutoff_le_exp_one_add_sqrt_log N hN1
  calc
    arcCutoff N * Real.log (N : ℝ)
      ≤ Real.exp (1 + Real.sqrt (Real.log (N : ℝ))) * Real.log (N : ℝ) := by
        exact mul_le_mul_of_nonneg_right harc (le_of_lt hLpos)
    _ = Real.exp (1 + Real.sqrt (Real.log (N : ℝ)) + Real.log (Real.log (N : ℝ))) := by
        conv_rhs => rw [Real.exp_add]
        rw [Real.exp_log hLpos]
    _ ≤ Real.exp (Real.log (N : ℝ) - (1/8 : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
        exact Real.exp_le_exp.mpr (by nlinarith [hmain])
    _ = (N : ℝ) * Real.exp (-(1/8 : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
        rw [Real.exp_sub, Real.exp_log (by exact_mod_cast (by omega : 0 < N) : 0 < (N : ℝ)), div_eq_mul_inv, ← Real.exp_neg]
        ring_nf


/-- Cor 9.4 principal character: T_χ₀(β) = v(β) + O(N e^{-c√L}) (q≤arcCutoff, |β|≤(arcScale N)⁻¹, N large enough). -/
theorem principal_char_smooth :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ arcCutoff N → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ →
        ‖Tchi N q (principalCharLabel q) β - v N β‖
          ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
  rcases smooth_approximation with ⟨c₁, hc₁, N₁, hF⟩
  rcases arcCutoff_log_absorb with ⟨c₂, hc₂, N₂, habs⟩
  let m : ℝ := min c₁ c₂
  have hm : 0 < m := lt_min hc₁ hc₂
  let c : ℝ := m / 2
  have hc : 0 < c := by dsimp [c, m]; positivity
  rcases exp_const_absorb (C := 3) (c := 0) (d := m / 2) (by norm_num) (by dsimp [m]; positivity : 0 < m / 2 - 0) with ⟨x₀, hx₀⟩
  let N₃ : ℕ := Nat.ceil (Real.exp (x₀ ^ 2))
  let N₀ : ℕ := N₁ + N₂ + N₃ + 1
  refine ⟨c, hc, N₀, ?_⟩
  intro N hN q hq hqle β hβ
  have hN1 : N₁ < N := by omega
  have hN2 : N₂ < N := by omega
  have hN3 : N₃ < N := by omega
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  -- ω(q) ≤ q+1
  have hω : ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card ≤ q + 1 := by
    have hsub : (Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q) ⊆ Finset.range (q + 1) := by
      intro x hx; exact (Finset.mem_filter.mp hx).1
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_range] at hcard
  -- non-coprime term ≤ 2·arcCutoff·log N
  have hnoncop : ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ 2 * arcCutoff N * Real.log (N : ℝ) := by
    have h1 := nonCoprime_norm_le N q hq β
    have h2 : ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card * Real.log (N : ℝ) ≤ (q + 1) * Real.log (N : ℝ) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hω) (le_of_lt hL)
    have h3 : (q + 1) * Real.log (N : ℝ) ≤ 2 * (q : ℝ) * Real.log (N : ℝ) := by
      nlinarith [show (1 : ℝ) ≤ (q : ℝ) from by exact_mod_cast hq]
    have h4 : 2 * (q : ℝ) * Real.log (N : ℝ) ≤ 2 * arcCutoff N * Real.log (N : ℝ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hqle) ((by norm_num : (0 : ℝ) ≤ 2))) (le_of_lt hL)
    exact le_trans h1 (le_trans h2 (le_trans h3 h4))
  -- non-coprime term ≤ 2·N·e^{-c₂√L}
  have hnoncop2 : ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ 2 * (N : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (N : ℝ))) := by
    exact le_trans hnoncop (by simpa [mul_assoc, mul_left_comm, mul_comm] using (mul_le_mul_of_nonneg_left (habs N hN2) (by norm_num : (0 : ℝ) ≤ 2)))
  -- triangle inequality
  have htri : ‖Tchi N q (principalCharLabel q) β - v N β‖
      ≤ ‖(∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) - v N β‖
        + ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖ := by
    rw [Tchi_principal_eq_F_sub N q hq β]
    rw [show (∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (β * (n : ℝ)))
        - (∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) - v N β
        = ((∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) - v N β)
        - (∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) from by abel]
    exact norm_sub_le _ _
  -- principal term + non-coprime ≤ 3·N·e^{-m√L} ≤ N·e^{-(m/2)√L}
  have hmainbound : ‖(∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) - v N β‖ ≤ (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ))) := by
    have hF' := hF N hN1 β hβ
    have hm1 : (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) ≤ (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ))) := by
      have hle : -c₁ * Real.sqrt (Real.log (N : ℝ)) ≤ -m * Real.sqrt (Real.log (N : ℝ)) := by
        dsimp [m]
        nlinarith [min_le_left c₁ c₂, Real.sqrt_nonneg (Real.log (N : ℝ))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by positivity : 0 ≤ (N : ℝ))
    exact le_trans hF' hm1
  have hnoncop3 : ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ 2 * (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ))) := by
    have hm2 : 2 * (N : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (N : ℝ))) ≤ 2 * (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ))) := by
      have hle : -c₂ * Real.sqrt (Real.log (N : ℝ)) ≤ -m * Real.sqrt (Real.log (N : ℝ)) := by
        dsimp [m]
        nlinarith [min_le_right c₁ c₂, Real.sqrt_nonneg (Real.log (N : ℝ))]
      have hexp : Real.exp (-c₂ * Real.sqrt (Real.log (N : ℝ))) ≤ Real.exp (-m * Real.sqrt (Real.log (N : ℝ))) := Real.exp_le_exp.mpr hle
      have h2exp : 2 * Real.exp (-c₂ * Real.sqrt (Real.log (N : ℝ))) ≤ 2 * Real.exp (-m * Real.sqrt (Real.log (N : ℝ))) := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2)
      have hN2exp : (N : ℝ) * (2 * Real.exp (-c₂ * Real.sqrt (Real.log (N : ℝ)))) ≤ (N : ℝ) * (2 * Real.exp (-m * Real.sqrt (Real.log (N : ℝ)))) := mul_le_mul_of_nonneg_left h2exp (by positivity : 0 ≤ (N : ℝ))
      simpa [mul_assoc, mul_left_comm, mul_comm] using hN2exp
    exact le_trans hnoncop2 hm2
  have hthree : (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ))) + 2 * (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ)))
      ≤ (N : ℝ) * Real.exp (-(m/2 : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
    have hsqrt : x₀ ≤ Real.sqrt (Real.log (N : ℝ)) := by
      have hNexp : Real.exp (x₀ ^ 2) ≤ (N : ℝ) := by
        have hceil : Real.exp (x₀ ^ 2) ≤ (Nat.ceil (Real.exp (x₀ ^ 2)) : ℝ) := Nat.le_ceil (Real.exp (x₀ ^ 2))
        have hNle : (Nat.ceil (Real.exp (x₀ ^ 2)) : ℝ) ≤ (N : ℝ) := by
          have h : Nat.ceil (Real.exp (x₀ ^ 2)) ≤ N := by
            change N₃ ≤ N
            exact Nat.le_of_lt hN3
          exact Nat.cast_le.mpr h
        exact le_trans hceil hNle
      have hlog : x₀ ^ 2 ≤ Real.log (N : ℝ) := by
        rw [← Real.log_exp (x₀ ^ 2)]
        exact Real.log_le_log (Real.exp_pos _) hNexp
      have hsqrt' : Real.sqrt (x₀ ^ 2) ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_le_sqrt hlog
      have hsqrt'' : |x₀| ≤ Real.sqrt (Real.log (N : ℝ)) := by
        rwa [Real.sqrt_sq_eq_abs] at hsqrt'
      exact le_trans (le_abs_self x₀) hsqrt''  -- hmm, x₀ not necessarily nonnegative
    have h3 : (3 : ℝ) ≤ Real.exp ((m/2 : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
      simpa [sub_zero] using (hx₀ (Real.sqrt (Real.log (N : ℝ))) hsqrt)
    calc
      (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ))) + 2 * (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ)))
        = 3 * (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ))) := by ring
      _ ≤ Real.exp ((m/2 : ℝ) * Real.sqrt (Real.log (N : ℝ))) * ((N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ)))) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ)))))
      _ = (N : ℝ) * Real.exp (-(m/2 : ℝ) * Real.sqrt (Real.log (N : ℝ))) := by
          rw [mul_comm, mul_assoc]
          congr 2
          rw [← Real.exp_add]
          ring_nf
  calc
    ‖Tchi N q (principalCharLabel q) β - v N β‖
      ≤ ‖(∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) - v N β‖
        + ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖ := htri
    _ ≤ (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ))) + 2 * (N : ℝ) * Real.exp (-m * Real.sqrt (Real.log (N : ℝ))) := by
        exact add_le_add hmainbound hnoncop3
    _ ≤ (N : ℝ) * Real.exp (-(m/2 : ℝ) * Real.sqrt (Real.log (N : ℝ))) := hthree



lemma vonMangoldt_div_log_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (vonMangoldt (p^k) : ℂ) / (Real.log ((p^k : ℕ) : ℝ) : ℂ) = (1 / (k : ℝ) : ℂ) := by
  have hΛ : vonMangoldt (p^k) = Real.log (p : ℝ) := vonMangoldt_prime_pow p k hp hk
  have hlog : Real.log ((p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
    rw [show ((p ^ k : ℕ) : ℝ) = (p : ℝ) ^ k from by exact_mod_cast (Nat.cast_pow p k)]
    rw [Real.log_pow]
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < (p:ℝ))
  have hdiv_real : Real.log (p : ℝ) / ((k : ℝ) * Real.log (p : ℝ)) = 1 / (k : ℝ) := by
    field_simp [ne_of_gt hlogp_pos, (by exact_mod_cast (ne_of_gt hk) : (k:ℝ) ≠ 0)]
  rw [hΛ, hlog]
  simpa [Complex.ofReal_div, Complex.ofReal_mul] using (congrArg Complex.ofReal hdiv_real)

lemma prime_power_exp_ge_two_count_le (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun n => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n)).card ≤ N + 1 := by
  have hsub : (Finset.range (N + 1)).filter (fun n => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n) ⊆ Finset.range (N + 1) := by
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_range] at hcard

lemma prime_pow_le_sqrt (p k N : ℕ) (hk : 2 ≤ k) (h : p ^ k ≤ N) : p ≤ Nat.sqrt N := by
  by_cases hp : p = 0
  · subst p; exact Nat.zero_le _
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    have hp2 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp_pos hk
    have hp2N : p ^ 2 ≤ N := le_trans hp2 h
    exact Nat.le_sqrt.mpr (by simpa [pow_two] using hp2N)

lemma pow_le_log (p k N : ℕ) (hp2 : 2 ≤ p) (h : p ^ k ≤ N) : k ≤ Nat.log 2 N := by
  have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
  have h2kN : 2 ^ k ≤ N := le_trans h2k h
  exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2kN

lemma prime_pow_eq (p q k l : ℕ) (hp : p.Prime) (hq : q.Prime) (hk : 0 < k) (h : p ^ k = q ^ l) : p = q ∧ k = l := by
  have hpd : p ∣ q ^ l := by
    rw [← h]
    exact dvd_pow_self p (ne_of_gt hk)
  have hd : p ∣ q := Nat.Prime.dvd_of_dvd_pow hp hpd
  have hpq : p = q := by
    have h := (Nat.dvd_prime hq).mp hd
    cases h with
    | inl h1 => exfalso; exact hp.ne_one h1
    | inr hpq => exact hpq
  subst hpq
  have hkl : k = l := Nat.pow_right_injective hq.two_le h
  exact ⟨rfl, hkl⟩

lemma minFac_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : Nat.minFac (p ^ k) = p := by
  have hne : p ^ k ≠ 1 := ne_of_gt (Nat.one_lt_pow (ne_of_gt hk) hp.one_lt)
  have hmf_prime : (Nat.minFac (p ^ k)).Prime := Nat.minFac_prime hne
  have hdvd : Nat.minFac (p ^ k) ∣ p ^ k := Nat.minFac_dvd (p ^ k)
  have hd : Nat.minFac (p ^ k) ∣ p := Nat.Prime.dvd_of_dvd_pow hmf_prime hdvd
  have h := (Nat.dvd_prime hp).mp hd
  cases h with
  | inl h1 => exfalso; exact hmf_prime.ne_one h1
  | inr hpq => exact hpq

lemma prime_power_count_le (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun n => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n)).card
      ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  let f : ℕ → ℕ × ℕ := fun n => (Nat.minFac n, Nat.log (Nat.minFac n) n)
  let T : Finset (ℕ × ℕ) := (Finset.range (Nat.sqrt N + 1)) ×ˢ (Finset.range (Nat.log 2 N + 1))
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun n => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n)
  have hf : Set.MapsTo f (↑S) (↑T) := by
    intro n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨p, k, hp, hk2, hpk⟩
    have hle : p ^ k ≤ N := by
      have hmem : n ∈ Finset.range (N + 1) := (Finset.mem_filter.mp hn).1
      rw [Finset.mem_range] at hmem
      have hn' : n ≤ N := Nat.lt_succ_iff.mp hmem
      rwa [← hpk] at hn'
    have hp_sqrt : p ≤ Nat.sqrt N := prime_pow_le_sqrt p k N hk2 hle
    have hk_log : k ≤ Nat.log 2 N := pow_le_log p k N hp.two_le hle
    have hkpos : 0 < k := by omega
    have hf_p : Nat.minFac n = p := by rw [← hpk]; exact minFac_prime_pow p k hp hkpos
    have hf_k : Nat.log (Nat.minFac n) n = k := by rw [hf_p, ← hpk]; exact Nat.log_pow hp.one_lt k
    change (Nat.minFac n, Nat.log (Nat.minFac n) n) ∈ T
    rw [Finset.mem_product]
    constructor
    · rw [Finset.mem_range]
      rw [hf_p]
      exact Nat.lt_succ_iff.mpr hp_sqrt
    · rw [Finset.mem_range]
      rw [hf_k]
      exact Nat.lt_succ_iff.mpr hk_log
  have hinj : Set.InjOn f (↑S) := by
    intro n hn m hm h
    rcases (Finset.mem_filter.mp hn).2 with ⟨p, k, hp, hk2, hpk⟩
    rcases (Finset.mem_filter.mp hm).2 with ⟨q, l, hq, hl2, hql⟩
    have hkpos : 0 < k := by omega
    have hlpos : 0 < l := by omega
    have hf_pn : Nat.minFac n = p := by rw [← hpk]; exact minFac_prime_pow p k hp hkpos
    have hf_pm : Nat.minFac m = q := by rw [← hql]; exact minFac_prime_pow q l hq hlpos
    have hf_kn : Nat.log (Nat.minFac n) n = k := by rw [hf_pn, ← hpk]; exact Nat.log_pow hp.one_lt k
    have hf_km : Nat.log (Nat.minFac m) m = l := by rw [hf_pm, ← hql]; exact Nat.log_pow hq.one_lt l
    have hpq : p = q := by
      have h1 := congrArg Prod.fst h
      simpa [f, hf_pn, hf_pm] using h1
    have hkl : k = l := by
      have h2 := congrArg Prod.snd h
      simpa [f, hf_kn, hf_km] using h2
    rw [← hpk, ← hql, hpq, hkl]
  have hcard := Finset.card_le_card_of_injOn f hf hinj
  simpa [S, T, Finset.card_product] using hcard

lemma prime_power_remainder_norm_le (N : ℕ) (β : ℝ) :
    ‖(∑ n ∈ (Finset.range (N + 1)).filter (fun n => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n),
        ((1 : ℝ) / (Nat.log (Nat.minFac n) n : ℝ) : ℂ) * e (β * (n : ℝ)))‖
      ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun n => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n)
  have hnorm := norm_sum_le S (fun n => ((1 : ℝ) / (Nat.log (Nat.minFac n) n : ℝ) : ℂ) * e (β * (n : ℝ)))
  have hbound : ∀ n ∈ S, ‖((1 : ℝ) / (Nat.log (Nat.minFac n) n : ℝ) : ℂ) * e (β * (n : ℝ))‖ ≤ 1 := by
    intro n hn
    rcases (Finset.mem_filter.mp hn).2 with ⟨p, k, hp, hk2, hpk⟩
    have hkpos : 0 < k := by omega
    have hlog : Nat.log (Nat.minFac n) n = k := by
      rw [← hpk, minFac_prime_pow p k hp hkpos]
      exact Nat.log_pow hp.one_lt k
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hkpos
    have hkR_ne : (k : ℝ) ≠ 0 := ne_of_gt hkR
    rw [norm_mul, hlog, norm_div, norm_ofReal_abs, norm_ofReal_abs, e_norm]
    rw [mul_one]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (1 : ℝ) from by norm_num), abs_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) from le_of_lt hkR)]
    field_simp [hkR_ne]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith [hk1]
  have hsum := Finset.sum_le_card_nsmul S (fun n => ‖((1 : ℝ) / (Nat.log (Nat.minFac n) n : ℝ) : ℂ) * e (β * (n : ℝ))‖) 1 hbound
  have hsum' : (∑ n ∈ S, ‖((1 : ℝ) / (Nat.log (Nat.minFac n) n : ℝ) : ℂ) * e (β * (n : ℝ))‖) ≤ S.card := by simpa using hsum
  have hcard := prime_power_count_le N
  have hcard' : (S.card : ℝ) ≤ (Nat.sqrt N + 1 : ℝ) * (Nat.log 2 N + 1 : ℝ) := by exact_mod_cast hcard
  nlinarith [hnorm, hsum', hcard']

/-- `1/log t` geometric expansion: `1/log t = 1/L + log(N/t)/L² + log²(N/t)/L³ + log³(N/t)/(L³·log t)`
    (finite geometric series form of the paper's (9.8), `t ≥ 2`, `L = log N`). -/
lemma inv_log_expansion (N : ℕ) (t : ℝ) (hN1 : 1 < N) (ht : 2 ≤ t) :
    1 / Real.log t = 1 / Real.log (N:ℝ) + Real.log ((N:ℝ)/t) / (Real.log (N:ℝ))^2
      + (Real.log ((N:ℝ)/t))^2 / (Real.log (N:ℝ))^3
      + (Real.log ((N:ℝ)/t))^3 / ((Real.log (N:ℝ))^3 * Real.log t) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have htpos : (0:ℝ) < t := by linarith [ht]
  have hNne : (N:ℝ) ≠ 0 := ne_of_gt hNpos
  have htne : t ≠ 0 := ne_of_gt htpos
  have hNgt1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast hN1
  have htgt1 : (1:ℝ) < t := by linarith [ht]
  have hL : Real.log (N:ℝ) ≠ 0 := ne_of_gt (Real.log_pos hNgt1)
  have hlog : Real.log t = Real.log (N:ℝ) - Real.log ((N:ℝ)/t) := by
    have h := Real.log_div hNne htne
    linarith
  rw [hlog]
  have ht0 : Real.log (N:ℝ) - Real.log ((N:ℝ)/t) ≠ 0 := by
    rw [← hlog]; exact ne_of_gt (Real.log_pos htgt1)
  field_simp [hL, ht0]
  ring

/-- The prime count is constant on [n, n+1). -/
lemma primeCount_on_Ico (n : ℕ) (t : ℝ) (ht : t ∈ Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ)) :
    primeCount t = primeCount (n : ℝ) := by
  unfold primeCount
  have hfloor : Nat.floor t = n := Nat.floor_eq_on_Ico n t (by simpa using ht)
  rw [hfloor]
  simp [Nat.floor_natCast]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hk
    exact ⟨hk.1, hk.2.1, by
      have hklt : (k : ℝ) < ((n : ℕ) : ℝ) + 1 := by exact_mod_cast hk.1
      have hkle : k ≤ n := by omega
      exact_mod_cast hkle⟩
  · intro hk
    exact ⟨hk.1, hk.2.1, by
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2.2
      exact le_trans hkn ht.1⟩

/-- primeCount is AEStronglyMeasurable (step function). -/
lemma aeStronglyMeasurable_primeCount : MeasureTheory.AEStronglyMeasurable primeCount := by
  refine MeasureTheory.AEStronglyMeasurable.congr (f := fun t => primeCount (Nat.floor t : ℝ)) ?_ ?_
  · have hfloor_meas : Measurable (fun t : ℝ => (Nat.floor t : ℕ)) := by
      measurability
    have hpc_meas : Measurable (fun n : ℕ => primeCount (n : ℝ)) := by
      exact measurable_of_countable _
    exact (hpc_meas.comp hfloor_meas).aestronglyMeasurable
  · filter_upwards with t
    by_cases ht0 : 0 ≤ t
    · have h := primeCount_on_Ico (Nat.floor t) t (by simpa using (Set.mem_Ico.mpr ⟨Nat.floor_le ht0, Nat.lt_floor_add_one t⟩))
      exact h.symm
    · have hfloor : Nat.floor t = 0 := Nat.floor_eq_zero.mpr (lt_trans (lt_of_not_ge ht0) zero_lt_one)
      unfold primeCount
      rw [hfloor]
      simp [Nat.floor_natCast, Nat.not_prime_zero, Finset.range_one, Finset.mem_singleton]
      rw [show ({x ∈ ({0} : Finset ℕ) | Nat.Prime x ∧ x = 0}) = (∅ : Finset ℕ) from by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro hy
          have hy0 : y = 0 := hy.1
          subst y
          exact (Nat.not_prime_zero hy.2.1).elim
        · intro hy
          cases hy]
      rw [show ({n ∈ ({0} : Finset ℕ) | Nat.Prime n ∧ (n : ℝ) ≤ t}) = (∅ : Finset ℕ) from by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro hy
          have hy0 : y = 0 := hy.1
          subst y
          exact (Nat.not_prime_zero hy.2.1).elim
        · intro hy
          cases hy]

/-- primeCount is integrable on Ioc a b (bounded step function). -/
lemma primeCount_integrableOn_Ioc (a b : ℝ) :
    MeasureTheory.IntegrableOn primeCount (Set.Ioc a b) := by
  refine MeasureTheory.MemLp.integrable (by norm_num : 1 ≤ (1 : ENNReal)) ?_
  refine MeasureTheory.MemLp.of_bound ?_ (∑ k ∈ Finset.range (Nat.floor b + 1), (1 : ℝ)) ?_
  · exact aeStronglyMeasurable_primeCount.mono_measure (MeasureTheory.Measure.restrict_le_self (s := Set.Ioc a b))
  · rw [MeasureTheory.ae_restrict_iff' (by measurability : MeasurableSet (Set.Ioc a b))]
    filter_upwards with t ht
    rw [Real.norm_eq_abs]
    have hnonneg : 0 ≤ primeCount t := by
      unfold primeCount
      exact_mod_cast (Nat.zero_le _)
    rw [abs_of_nonneg hnonneg]
    unfold primeCount
    calc
      (((Finset.range (⌊t⌋₊ + 1)).filter (fun n => Nat.Prime n ∧ (n : ℝ) ≤ t)).card : ℝ) ≤ ((Finset.range (⌊t⌋₊ + 1)).card : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _)
      _ ≤ ∑ k ∈ Finset.range (⌊t⌋₊ + 1), (1 : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (⌊b⌋₊ + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · exact Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono ht.2))
          · intro i _ _
            norm_num

/-- primeCount step function times continuous function is interval-integrable. -/
lemma primeCount_e_intervalIntegrable (a b : ℝ) (β : ℝ) :
    IntervalIntegrable (fun t => (primeCount t : ℂ) * e (β * t)) MeasureTheory.volume a b := by
  have hpc : IntervalIntegrable (fun t => (primeCount t : ℂ)) MeasureTheory.volume a b := by
    exact ⟨Complex.ofRealCLM.integrableOn_comp (primeCount_integrableOn_Ioc a b), Complex.ofRealCLM.integrableOn_comp (primeCount_integrableOn_Ioc b a)⟩
  have hcont : ContinuousOn (fun t => e (β * t)) (Set.uIcc a b) := by
    unfold e
    fun_prop
  exact IntervalIntegrable.mul_continuousOn hpc hcont

/-- Step integral: ∫ₙ^{n+1} π(t)e(βt) = π(n)∫ₙ^{n+1} e(βt). -/
lemma step_integral_prime (n : ℕ) (β : ℝ) :
    (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (primeCount t : ℂ) * e (β * t)) =
      (primeCount (n : ℝ) : ℂ) * (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), e (β * t)) := by
  rw [← intervalIntegral.integral_const_mul ((primeCount (n : ℝ) : ℂ)) (fun t => e (β * t))]
  apply intervalIntegral.integral_congr_ae
  have hneq : ∀ᵐ x : ℝ, x ≠ (n : ℝ) + 1 := by
    rw [MeasureTheory.ae_iff]
    simpa using MeasureTheory.NullSingletonClass.measure_singleton ((n : ℝ) + 1)
  filter_upwards [hneq] with x hx_noteq hx_uioc
  have hxIoc : x ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1) := by
    simpa [Set.uIoc_of_le (by norm_num : (n : ℝ) ≤ ((n : ℝ) + 1))] using hx_uioc
  have hxIco : x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    exact Set.mem_Ico.mpr ⟨le_of_lt hxIoc.1, lt_of_le_of_ne hxIoc.2 hx_noteq⟩
  have h := primeCount_on_Ico n x (by simpa using hxIco)
  rw [h]

/-- Step-function summation: ∑_{n<N} π(n)∫ₙ^{n+1}e(βt) = ∫₀ᴺ π(t)e(βt). -/
lemma step_function_sum_prime (N : ℕ) (β : ℝ) :
    (∑ n ∈ Finset.range N, (primeCount (n : ℝ) : ℂ) * (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), e (β * t))) =
      ∫ t in (0 : ℝ)..(N : ℝ), (primeCount t : ℂ) * e (β * t) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      rw [← step_integral_prime N β]
      exact intervalIntegral.integral_add_adjacent_intervals
        (primeCount_e_intervalIntegrable (0 : ℝ) (N : ℝ) β)
        (primeCount_e_intervalIntegrable (N : ℝ) ((N + 1 : ℕ) : ℝ) β)

/-- Prime-indicator Abel (general weight): ∑ f n ·1ₚ(n) = f N·(∑1ₚ) − ∑(f(n+1)−f n)(∑_{k≤n}1ₚ(k)). -/
lemma prime_indicator_sum_abel (N : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range (N + 1), f n * (if n.Prime then (1 : ℂ) else 0)) =
      f N * (∑ n ∈ Finset.range (N + 1), (if n.Prime then (1 : ℂ) else 0)) - ∑ n ∈ Finset.range N, (f (n + 1) - f n) * (∑ k ∈ Finset.range (n + 1), (if k.Prime then (1 : ℂ) else 0)) := by
  exact (Finset.sum_range_by_parts f (fun i => (if i.Prime then (1 : ℂ) else 0)) (N + 1))

/-- Prime-indicator Abel: ∑_{p≤N} e(pβ) = π(N)e(Nβ) − (2πiβ)∫₀ᴺ π(t)e(βt)dt. -/
lemma prime_sum_abelStieltjes (N : ℕ) (β : ℝ) :
    (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), e (β * (p : ℝ))) =
      (primeCount (N : ℝ) : ℂ) * e ((N : ℝ) * β) - (2 * Real.pi * Complex.I * β) * (∫ t in (0 : ℝ)..(N : ℝ), (primeCount t : ℂ) * e (β * t)) := by
  have hsum : (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), e (β * (p : ℝ))) =
      ∑ n ∈ Finset.range (N + 1), (if n.Prime then (1 : ℂ) else 0) * e (β * (n : ℝ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : n.Prime
    · simp [h]
    · simp [h]
  rw [hsum]
  rw [show (∑ n ∈ Finset.range (N + 1), (if n.Prime then (1 : ℂ) else 0) * e (β * (n : ℝ))) =
      (∑ n ∈ Finset.range (N + 1), e (β * (n : ℝ)) * (if n.Prime then (1 : ℂ) else 0)) from by
    apply Finset.sum_congr rfl
    intro n _
    exact mul_comm _ _]
  have habel := prime_indicator_sum_abel N (fun n => e (β * (n : ℝ)))
  rw [habel]
  have hsumN : (∑ n ∈ Finset.range (N + 1), (if n.Prime then (1 : ℂ) else 0)) = (primeCount (N : ℝ) : ℂ) := by
    unfold primeCount
    simp [Nat.floor_natCast, Finset.sum_boole]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hn; exact ⟨hn.1, hn.2, by omega⟩
    · intro hn; exact ⟨hn.1, hn.2.1⟩
  rw [hsumN]
  have hinner : ∀ n, (∑ k ∈ Finset.range (n + 1), (if k.Prime then (1 : ℂ) else 0)) = (primeCount (n : ℝ) : ℂ) := by
    intro n
    unfold primeCount
    simp [Nat.floor_natCast, Finset.sum_boole]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hk; exact ⟨hk.1, hk.2, by omega⟩
    · intro hk; exact ⟨hk.1, hk.2.1⟩
  have hstep : (∑ n ∈ Finset.range N, (e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ))) * (∑ k ∈ Finset.range (n + 1), (if k.Prime then (1 : ℂ) else 0))) =
      (2 * Real.pi * Complex.I * β) * (∫ t in (0 : ℝ)..(N : ℝ), (primeCount t : ℂ) * e (β * t)) := by
    simp_rw [hinner]
    rw [show (∑ n ∈ Finset.range N, (e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ))) * (primeCount (n : ℝ) : ℂ)) =
        (2 * Real.pi * Complex.I * β) * (∑ n ∈ Finset.range N, (primeCount (n : ℝ) : ℂ) * (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), e (β * t))) from by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [e_step_integral β n]
      ring]
    rw [step_function_sum_prime]
  rw [hstep]
  ring_nf

/-- `1/log t` fourth-order geometric expansion: `1/log t = 1/L + a/L² + a²/L³ + a³/L⁴ + a⁴/(L⁴·log t)`
    (`a = log(N/t)`, for closing the geometric tail `Φ₃/L⁴ + O(N/L⁴)`). -/
lemma inv_log_expansion4 (N : ℕ) (t : ℝ) (hN1 : 1 < N) (ht : 2 ≤ t) :
    1 / Real.log t = 1 / Real.log (N:ℝ) + Real.log ((N:ℝ)/t) / (Real.log (N:ℝ))^2
      + (Real.log ((N:ℝ)/t))^2 / (Real.log (N:ℝ))^3 + (Real.log ((N:ℝ)/t))^3 / (Real.log (N:ℝ))^4
      + (Real.log ((N:ℝ)/t))^4 / ((Real.log (N:ℝ))^4 * Real.log t) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have htpos : (0:ℝ) < t := by linarith [ht]
  have hNne : (N:ℝ) ≠ 0 := ne_of_gt hNpos
  have htne : t ≠ 0 := ne_of_gt htpos
  have hNgt1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast hN1
  have htgt1 : (1:ℝ) < t := by linarith [ht]
  have hL : Real.log (N:ℝ) ≠ 0 := ne_of_gt (Real.log_pos hNgt1)
  have hlog : Real.log t = Real.log (N:ℝ) - Real.log ((N:ℝ)/t) := by
    have h := Real.log_div hNne htne
    linarith
  rw [hlog]
  have ht0 : Real.log (N:ℝ) - Real.log ((N:ℝ)/t) ≠ 0 := by
    rw [← hlog]; exact ne_of_gt (Real.log_pos htgt1)
  field_simp [hL, ht0]
  ring

/-- Logarithmic integral li(x) = ∫₂ˣ dt/log t. -/
def li (x : ℝ) : ℝ := ∫ t in (2:ℝ)..x, 1 / Real.log t

/-- Pointwise fourth-order expansion (ℂ version): `1/log t = 1/L + a/L² + a²/L³ + a³/L⁴ + a⁴/(L⁴·log t)`. -/
lemma inv_log_expansion4_complex (N : ℕ) (t : ℝ) (hN1 : 1 < N) (ht : 2 ≤ t) :
    (1 / Real.log t : ℂ) = (1 / Real.log (N:ℝ) : ℂ)
      + (Real.log ((N:ℝ)/t) / (Real.log (N:ℝ))^2 : ℂ)
      + ((Real.log ((N:ℝ)/t))^2 / (Real.log (N:ℝ))^3 : ℂ)
      + ((Real.log ((N:ℝ)/t))^3 / (Real.log (N:ℝ))^4 : ℂ)
      + ((Real.log ((N:ℝ)/t))^4 / ((Real.log (N:ℝ))^4 * Real.log t) : ℂ) := by
  have h := inv_log_expansion4 N t hN1 ht
  exact_mod_cast h

/-- Geometric expansion (truncated identity): `∫e/log = (1/L)Φ₀ + (1/L²)Φ₁ + (1/L³)Φ₂ + (1/L⁴)Φ₃ + (1/L⁴)∫a⁴e/log`. -/
lemma geometric_expansion (N : ℕ) (β : ℝ) (hN : 2 ≤ N) :
    (∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t))
      = (1 / (logN N : ℂ)) * (∫ t in (2:ℝ)..(N:ℝ), e (β * t))
        + (1 / (logN N : ℂ)^2) * Phi N 1 β
        + (1 / (logN N : ℂ)^3) * Phi N 2 β
        + (1 / (logN N : ℂ)^4) * Phi N 3 β
        + (1 / (logN N : ℂ)^4) * (∫ t in (2:ℝ)..(N:ℝ), ((Real.log ((N:ℝ)/t))^4 / Real.log t : ℝ) * e (β * t)) := by
  have hN1 : 1 < N := by omega
  have hNreal : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hNreal
  unfold logN Phi
  set f1 : ℝ → ℂ := fun t => (1 / Real.log (N:ℝ) : ℂ) * e (β * t) with hf1
  set f2 : ℝ → ℂ := fun t => (1 / (Real.log (N:ℝ))^2 : ℂ) * ((Real.log ((N:ℝ)/t) : ℂ) * e (β * t)) with hf2
  set f3 : ℝ → ℂ := fun t => (1 / (Real.log (N:ℝ))^3 : ℂ) * (((Real.log ((N:ℝ)/t))^2 : ℂ) * e (β * t)) with hf3
  set f4 : ℝ → ℂ := fun t => (1 / (Real.log (N:ℝ))^4 : ℂ) * (((Real.log ((N:ℝ)/t))^3 : ℂ) * e (β * t)) with hf4
  set f5 : ℝ → ℂ := fun t => (1 / (Real.log (N:ℝ))^4 : ℂ) * ((((Real.log ((N:ℝ)/t))^4 / Real.log t : ℝ) : ℂ) * e (β * t)) with hf5
  have hecont : ContinuousOn (fun t : ℝ => e (β * t)) (Set.uIcc (2:ℝ) (N:ℝ)) :=
    (e_continuous.comp (continuous_const.mul continuous_id)).continuousOn
  have hlogcont : ContinuousOn (fun t : ℝ => Real.log ((N:ℝ)/t)) (Set.uIcc (2:ℝ) (N:ℝ)) := by
    rw [Set.uIcc_of_le hNreal]
    refine Real.continuousOn_log.comp ?_ ?_
    · exact continuousOn_const.div continuousOn_id (by
        intro t ht
        exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1))
    · intro t ht
      exact Set.mem_compl_singleton_iff.mpr (div_ne_zero (ne_of_gt hNpos) (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1)))
  have hcc : ContinuousOn (fun t : ℝ => ((Real.log ((N:ℝ)/t) : ℝ) : ℂ)) (Set.uIcc (2:ℝ) (N:ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn hlogcont
  have hlogc : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc (2:ℝ) (N:ℝ)) := by
    rw [Set.uIcc_of_le hNreal]
    exact (Real.continuousOn_log.mono (by
      intro t ht
      exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1))))
  have hF1 : ContinuousOn f1 (Set.uIcc (2:ℝ) (N:ℝ)) := continuousOn_const.mul hecont
  have hF2 : ContinuousOn f2 (Set.uIcc (2:ℝ) (N:ℝ)) := continuousOn_const.mul (hcc.mul hecont)
  have hF3 : ContinuousOn f3 (Set.uIcc (2:ℝ) (N:ℝ)) := continuousOn_const.mul ((hcc.pow 2).mul hecont)
  have hF4 : ContinuousOn f4 (Set.uIcc (2:ℝ) (N:ℝ)) := continuousOn_const.mul ((hcc.pow 3).mul hecont)
  have hF5 : ContinuousOn f5 (Set.uIcc (2:ℝ) (N:ℝ)) := by
    have hdiv : ContinuousOn (fun t : ℝ => (Real.log ((N:ℝ)/t))^4 / Real.log t) (Set.uIcc (2:ℝ) (N:ℝ)) := by
      refine (hlogcont.pow 4).div hlogc ?_
      intro t ht
      have ht2 : 2 ≤ t := by rw [Set.uIcc_of_le hNreal] at ht; exact ht.1
      have ht1 : (1:ℝ) < t := by nlinarith [ht2]
      exact ne_of_gt (Real.log_pos ht1)
    rw [hf5]
    exact continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hdiv).mul hecont)
  have hi1 : IntervalIntegrable f1 MeasureTheory.volume 2 N := hF1.intervalIntegrable
  have hi2 : IntervalIntegrable f2 MeasureTheory.volume 2 N := hF2.intervalIntegrable
  have hi3 : IntervalIntegrable f3 MeasureTheory.volume 2 N := hF3.intervalIntegrable
  have hi4 : IntervalIntegrable f4 MeasureTheory.volume 2 N := hF4.intervalIntegrable
  have hi5 : IntervalIntegrable f5 MeasureTheory.volume 2 N := hF5.intervalIntegrable
  have hA2 : IntervalIntegrable (fun t => f1 t + f2 t) MeasureTheory.volume 2 N := hi1.add hi2
  have hA3 : IntervalIntegrable (fun t => f1 t + f2 t + f3 t) MeasureTheory.volume 2 N := hA2.add hi3
  have hA4 : IntervalIntegrable (fun t => f1 t + f2 t + f3 t + f4 t) MeasureTheory.volume 2 N := hA3.add hi4
  have hpoint : ∀ t ∈ Set.uIcc (2:ℝ) (N:ℝ),
      (1 / Real.log t : ℂ) * e (β * t) = f1 t + f2 t + f3 t + f4 t + f5 t := by
    intro t ht
    rw [Set.uIcc_of_le hNreal] at ht
    have h := inv_log_expansion4_complex N t hN1 ht.1
    simp only [hf1, hf2, hf3, hf4, hf5]
    rw [h]; push_cast; ring_nf
  rw [intervalIntegral.integral_congr hpoint]
  rw [intervalIntegral.integral_add hA4 hi5]
  rw [intervalIntegral.integral_add hA3 hi4]
  rw [intervalIntegral.integral_add hA2 hi3]
  rw [intervalIntegral.integral_add hi1 hi2]
  simp only [hf1, hf2, hf3, hf4, hf5]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [pow_one]

/-- 1/log t is continuous on [2, x] (2≤x). -/
lemma one_div_log_continuousOn (x : ℝ) (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => (1 : ℝ) / Real.log t) (Set.uIcc (2 : ℝ) x) := by
  rw [Set.uIcc_of_le hx]
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact Real.continuousOn_log.mono (by
      intro t ht
      exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_of_lt_of_le (show (0:ℝ) < (2:ℝ) from by norm_num) ht.1)))
  · intro t ht
    exact ne_of_gt (Real.log_pos (lt_of_lt_of_le (show (1:ℝ) < (2:ℝ) from by norm_num) ht.1))

/-- 1/log t is continuous at x>1. -/
lemma one_div_log_continuousAt (x : ℝ) (hx : 1 < x) :
    ContinuousAt (fun t : ℝ => (1 : ℝ) / Real.log t) x := by
  exact continuousAt_const.div
    ((Real.differentiableAt_log (ne_of_gt (lt_trans (show (0:ℝ) < (1:ℝ) from by norm_num) hx))).continuousAt)
    (ne_of_gt (Real.log_pos hx))

/-- (1/log t)' = −(t⁻¹)/(log t)²(t>1). -/
lemma one_div_log_deriv (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => 1 / Real.log s) (-(t⁻¹) / (Real.log t)^2) t := by
  have hlog_ne : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have hderiv_log : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (ne_of_gt (lt_trans (show (0:ℝ) < (1:ℝ) from by norm_num) ht))
  refine (hderiv_log.inv hlog_ne).congr_of_eventuallyEq ?_
  filter_upwards with s
  rw [one_div]
  rfl

/-- li'(x) = 1/log x (2≤x, FTC right derivative). -/
lemma li_hasDerivAt (x : ℝ) (hx : 2 ≤ x) : HasDerivAt li (1 / Real.log x) x := by
  unfold li
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
  · exact (one_div_log_continuousOn x hx).intervalIntegrable
  · exact ContinuousAt.stronglyMeasurableAtFilter (s := Set.Ioi (1 : ℝ)) (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ)))
      (fun t ht => one_div_log_continuousAt t ht) x (show x ∈ Set.Ioi (1 : ℝ) from lt_of_lt_of_le (show (1:ℝ) < (2:ℝ) from by norm_num) hx)
  · exact one_div_log_continuousAt x (lt_of_lt_of_le (show (1:ℝ) < (2:ℝ) from by norm_num) hx)

/-- li(2) = 0. -/
lemma li_two : li (2 : ℝ) = 0 := by
  unfold li
  exact intervalIntegral.integral_same

/-- Derivative of ℂ-valued li: (li t : ℂ)' = (1/log x : ℂ) (2≤x). -/
lemma li_hasDerivAt_complex (x : ℝ) (hx : 2 ≤ x) : HasDerivAt (fun t : ℝ => (li t : ℂ)) ((1 / Real.log x : ℂ)) x := by
  have h : HasDerivAt (fun t : ℝ => (li t : ℂ)) ((1 / Real.log x : ℝ) • (1 : ℂ)) x := by
    refine (HasDerivAt.scomp x (Complex.ofRealCLM.hasDerivAt) (li_hasDerivAt x hx)).congr_of_eventuallyEq ?_
    filter_upwards with t
    rfl
  simpa [Complex.ofRealCLM_apply, div_eq_mul_inv, Complex.ofReal_inv] using h

/-- li is continuous on [2, x] (ℂ-valued). -/
lemma li_continuousOn (x : ℝ) (hx : 2 ≤ x) :
    ContinuousOn (fun t : ℝ => (li t : ℂ)) (Set.uIcc (2 : ℝ) x) := by
  rw [Set.uIcc_of_le hx]
  intro t ht
  have ht2 : 2 ≤ t := ht.1
  exact (HasDerivAt.continuousAt (li_hasDerivAt_complex t ht2)).continuousWithinAt

/-- li integration by parts: li(N)e(Nβ) − 2πiβ∫₂ᴺ li e = ∫₂ᴺ e(βt)/log t dt. -/
lemma li_e_byParts (N : ℕ) (β : ℝ) (hN : 2 ≤ N) :
    (li (N:ℝ) : ℂ) * e ((N:ℝ) * β) - (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), (li t : ℂ) * e (β * t)) = ∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t) := by
  have hN_real : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hderiv_u : ∀ x ∈ Set.uIcc (2:ℝ) (N:ℝ), HasDerivAt (fun t : ℝ => (li t : ℂ)) ((1 / Real.log x : ℂ)) x := by
    intro x hx
    have hx' : x ∈ Set.Icc (2 : ℝ) (N:ℝ) := by simpa [Set.uIcc_of_le hN_real] using hx
    exact li_hasDerivAt_complex x hx'.1
  have hderiv_v : ∀ x ∈ Set.uIcc (2:ℝ) (N:ℝ), HasDerivAt (fun t : ℝ => e (β * t)) ((2 * Real.pi * Complex.I * β) * e (β * x)) x := by
    intro x hx
    have hd : DifferentiableAt ℝ (fun t : ℝ => e (β * t)) x := (e_differentiable (β * x)).comp x (by fun_prop : DifferentiableAt ℝ (fun y : ℝ => β * y) x)
    have h := hd.hasDerivAt
    rw [e_deriv_mul] at h
    simpa [Function.comp_def] using h
  have he_cont : ContinuousOn (fun t : ℝ => e (β * t)) (Set.uIcc (2:ℝ) (N:ℝ)) := by
    exact (e_continuous.comp (continuous_const.mul continuous_id)).continuousOn
  have hint_u : IntervalIntegrable (fun t : ℝ => (1 / Real.log t : ℂ)) MeasureTheory.volume (2:ℝ) (N:ℝ) := by
    have h1log_cont : ContinuousOn (fun t : ℝ => (1 : ℂ) / (Real.log t : ℂ)) (Set.uIcc (2:ℝ) (N:ℝ)) := by
      rw [Set.uIcc_of_le hN_real]
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · exact (Complex.ofRealCLM.continuous.comp_continuousOn (Real.continuousOn_log.mono (by
          intro t ht
          exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_of_lt_of_le (show (0:ℝ) < (2:ℝ) from by norm_num) ht.1)))))
      · intro t ht
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (lt_of_lt_of_le (show (1:ℝ) < (2:ℝ) from by norm_num) ht.1)))
    exact h1log_cont.intervalIntegrable (μ := MeasureTheory.volume)
  have hint_v : IntervalIntegrable (fun t : ℝ => (2 * Real.pi * Complex.I * β) * e (β * t)) MeasureTheory.volume (2:ℝ) (N:ℝ) := by
    exact (continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))).continuousOn.intervalIntegrable (μ := MeasureTheory.volume)
  have hint_ue : IntervalIntegrable (fun t : ℝ => (1 / Real.log t : ℂ) * e (β * t)) MeasureTheory.volume (2:ℝ) (N:ℝ) := by
    exact hint_u.mul_continuousOn he_cont
  have hli_cont : ContinuousOn (fun t : ℝ => (li t : ℂ)) (Set.uIcc (2:ℝ) (N:ℝ)) := li_continuousOn (N:ℝ) hN_real
  have hint_li_const : IntervalIntegrable (fun t : ℝ => (li t : ℂ) * ((2 * Real.pi * Complex.I * β) * e (β * t))) MeasureTheory.volume (2:ℝ) (N:ℝ) := by
    exact (hli_cont.mul (continuousOn_const.mul he_cont)).intervalIntegrable (μ := MeasureTheory.volume)
  have hbp := intervalIntegral.integral_deriv_mul_eq_sub
    (a := (2:ℝ)) (b := (N:ℝ))
    (u := fun t : ℝ => (li t : ℂ)) (v := fun t : ℝ => e (β * t))
    (u' := fun t : ℝ => (1 / Real.log t : ℂ)) (v' := fun t : ℝ => (2 * Real.pi * Complex.I * β) * e (β * t))
    hderiv_u hderiv_v hint_u hint_v
  have hlin : (∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t) + (li t : ℂ) * ((2 * Real.pi * Complex.I * β) * e (β * t))) =
      (∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t)) + (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), (li t : ℂ) * e (β * t)) := by
    rw [intervalIntegral.integral_add hint_ue hint_li_const]
    congr 1
    rw [show (fun t : ℝ => (li t : ℂ) * ((2 * Real.pi * Complex.I * β) * e (β * t))) = (fun t : ℝ => (2 * Real.pi * Complex.I * β) * ((li t : ℂ) * e (β * t))) from by
      funext t
      ring]
    rw [intervalIntegral.integral_const_mul]
  have hmain : (li (N:ℝ) : ℂ) * e ((N:ℝ) * β) = (∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t)) + (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), (li t : ℂ) * e (β * t)) := by
    have hb := hbp.symm.trans hlin
    rw [show (li (2:ℝ) : ℂ) = 0 from by rw [li_two]; rfl] at hb
    simpa [mul_zero, sub_zero, mul_comm] using hb
  rw [hmain]
  ring

/-- li expansion: li(x) = x/log x + ∫₂ˣ 1/log²t dt − 2/log 2 (integration by parts). -/
lemma li_expansion (x : ℝ) (hx : 2 ≤ x) :
    li x = x / Real.log x + (∫ t in (2:ℝ)..x, 1 / (Real.log t)^2) - 2 / Real.log 2 := by
  unfold li
  have hderiv_id : ∀ y ∈ Set.uIcc (2:ℝ) x, HasDerivAt (fun t : ℝ => t) (1 : ℝ) y := by
    intro y hy
    exact hasDerivAt_id y
  have hderiv_invlog : ∀ y ∈ Set.uIcc (2:ℝ) x, HasDerivAt (fun t : ℝ => 1 / Real.log t) (-(y⁻¹) / (Real.log y)^2) y := by
    intro y hy
    have hy' : y ∈ Set.Icc (2:ℝ) x := by simpa [Set.uIcc_of_le hx] using hy
    exact one_div_log_deriv y (lt_of_lt_of_le (show (1:ℝ) < (2:ℝ) from by norm_num) hy'.1)
  have hint_id : IntervalIntegrable (fun t : ℝ => (1 : ℝ)) MeasureTheory.volume (2:ℝ) x := by
    exact continuous_const.intervalIntegrable (2:ℝ) x
  have hcont_invlog : ContinuousOn (fun t : ℝ => -(t⁻¹) / (Real.log t)^2) (Set.uIcc (2:ℝ) x) := by
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((continuousOn_id.inv₀ (by
        intro t ht
        exact ne_of_gt (lt_of_lt_of_le (show (0:ℝ) < (2:ℝ) from by norm_num) ht.1))).neg)
    · exact (Real.continuousOn_log.mono (by
        intro t ht
        exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_of_lt_of_le (show (0:ℝ) < (2:ℝ) from by norm_num) ht.1)))).pow 2
    · intro t ht
      exact pow_ne_zero 2 (ne_of_gt (Real.log_pos (lt_of_lt_of_le (show (1:ℝ) < (2:ℝ) from by norm_num) ht.1)))
  have hint_invlog : IntervalIntegrable (fun t : ℝ => -(t⁻¹) / (Real.log t)^2) MeasureTheory.volume (2:ℝ) x := by
    exact hcont_invlog.intervalIntegrable
  have hbp := intervalIntegral.integral_deriv_mul_eq_sub
    (a := (2:ℝ)) (b := x)
    (u := fun t : ℝ => t) (v := fun t : ℝ => 1 / Real.log t)
    (u' := fun t : ℝ => (1 : ℝ)) (v' := fun t : ℝ => -(t⁻¹) / (Real.log t)^2)
    hderiv_id hderiv_invlog hint_id hint_invlog
  have hint1 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) * (1 / Real.log t)) MeasureTheory.volume (2:ℝ) x := by
    simpa [one_mul] using (one_div_log_continuousOn x hx).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => t * (-(t⁻¹) / (Real.log t)^2)) MeasureTheory.volume (2:ℝ) x := by
    have hcont : ContinuousOn (fun t : ℝ => t * (-(t⁻¹) / (Real.log t)^2)) (Set.uIcc (2:ℝ) x) := by
      exact (continuousOn_id.mono (fun _ _ => trivial)).mul hcont_invlog
    exact hcont.intervalIntegrable
  have hlin : (∫ t in (2:ℝ)..x, (1 : ℝ) * (1 / Real.log t) + t * (-(t⁻¹) / (Real.log t)^2)) = (∫ t in (2:ℝ)..x, 1 / Real.log t) - (∫ t in (2:ℝ)..x, 1 / (Real.log t)^2) := by
    rw [intervalIntegral.integral_add hint1 hint2]
    rw [show (fun t : ℝ => (1 : ℝ) * (1 / Real.log t)) = (fun t : ℝ => 1 / Real.log t) from by
      funext t
      exact one_mul (1 / Real.log t)]
    rw [show (∫ t in (2:ℝ)..x, t * (-(t⁻¹) / (Real.log t)^2)) = -∫ t in (2:ℝ)..x, 1 / (Real.log t)^2 from by
      rw [show (fun t : ℝ => t * (-(t⁻¹) / (Real.log t)^2)) = (fun t : ℝ => -(1 / (Real.log t)^2)) from by
        funext t
        by_cases ht0 : t = 0
        · simp [ht0]
        · by_cases htlog : Real.log t = 0
          · simp [htlog]
          · field_simp [ht0, htlog]]
      rw [intervalIntegral.integral_neg]]
    ring
  have hmain : (∫ t in (2:ℝ)..x, 1 / Real.log t) = x / Real.log x + (∫ t in (2:ℝ)..x, 1 / (Real.log t)^2) - 2 / Real.log 2 := by
    have h := (hbp.symm.trans hlin).symm
    have hxform : x * (1 / Real.log x) = x / Real.log x := by
      ring_nf
    have h2form : 2 * (1 / Real.log 2) = 2 / Real.log 2 := by
      ring_nf
    rw [hxform, h2form] at h
    linarith
  exact hmain

/-- θ Abel (general weight): ∑ log p·1ₚ(n)·f(n) = θ(N)·f(N) − ∑ Δf(n)·θ(n). -/
lemma theta_abel_general (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.range (N + 1), (if n.Prime then Real.log n else 0) * f n) =
      (∑ n ∈ Finset.range (N + 1), (if n.Prime then Real.log n else 0)) * f N
        - ∑ n ∈ Finset.range N, (f (n + 1) - f n) * (∑ k ∈ Finset.range (n + 1), (if k.Prime then Real.log k else 0)) := by
  rw [show (∑ n ∈ Finset.range (N + 1), (if n.Prime then Real.log n else 0) * f n) =
      (∑ n ∈ Finset.range (N + 1), f n * (if n.Prime then Real.log n else 0)) from by
    apply Finset.sum_congr rfl
    intro n _
    exact mul_comm _ _]
  have h := Finset.sum_range_by_parts f (fun i => (if i.Prime then Real.log i else 0)) (N + 1)
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- π-θ discrete Abel: π(N) = θ(N)/log N − ∑ Δ(1/log)(n)·θ(n). -/
lemma pi_theta_abel_discrete (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Finset.range (N + 1), (if n.Prime then (1:ℝ) else 0)) =
      (∑ n ∈ Finset.range (N + 1), (if n.Prime then Real.log n else 0)) * (1 / Real.log N)
        - ∑ n ∈ Finset.range N, ((1 / Real.log (n+1)) - (1 / Real.log n)) * (∑ k ∈ Finset.range (n + 1), (if k.Prime then Real.log k else 0)) := by
  have habel := theta_abel_general N (fun n => 1 / Real.log n)
  rw [show (∑ n ∈ Finset.range (N + 1), (if n.Prime then (1:ℝ) else 0)) =
      (∑ n ∈ Finset.range (N + 1), (if n.Prime then Real.log n else 0) * (1 / Real.log n)) from by
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : n.Prime
    · have hn2 : 2 ≤ n := Nat.Prime.two_le h
      have hlogpos : 0 < Real.log n := Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hn2))
      simp [h, ne_of_gt hlogpos]
    · simp [h]]
  simpa [Nat.cast_add, Nat.cast_one] using habel

/-- θ is constant on [n, n+1). -/
lemma chebyshevTheta_on_Ico (n : ℕ) (t : ℝ) (ht : t ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1)) :
    chebyshevTheta t = chebyshevTheta (n : ℝ) := by
  unfold chebyshevTheta
  rw [Nat.floor_eq_on_Ico n t ht]
  rw [Nat.floor_natCast]

/-- θ is AEStronglyMeasurable. -/
lemma aeStronglyMeasurable_chebyshevTheta : MeasureTheory.AEStronglyMeasurable chebyshevTheta := by
  refine MeasureTheory.AEStronglyMeasurable.congr (f := fun t => chebyshevTheta (Nat.floor t : ℝ)) ?_ ?_
  · have hfloor_meas : Measurable (fun t : ℝ => (Nat.floor t : ℕ)) := by
      measurability
    have hth_meas : Measurable (fun n : ℕ => chebyshevTheta (n : ℝ)) := by
      exact measurable_of_countable _
    exact (hth_meas.comp hfloor_meas).aestronglyMeasurable
  · filter_upwards with t
    by_cases ht0 : 0 ≤ t
    · have h := chebyshevTheta_on_Ico (Nat.floor t) t (Set.mem_Ico.mpr ⟨Nat.floor_le ht0, Nat.lt_floor_add_one t⟩)
      exact h.symm
    · have hfloor : Nat.floor t = 0 := Nat.floor_eq_zero.mpr (lt_trans (lt_of_not_ge ht0) zero_lt_one)
      simpa [hfloor, chebyshevTheta]

/-- θ is bounded integrable on Ioc a b. -/
lemma chebyshevTheta_integrableOn_Ioc (a b : ℝ) :
    MeasureTheory.IntegrableOn chebyshevTheta (Set.Ioc a b) := by
  refine MeasureTheory.MemLp.integrable (by norm_num : 1 ≤ (1 : ENNReal)) ?_
  refine MeasureTheory.MemLp.of_bound ?_ (∑ k ∈ Finset.range (Nat.floor b + 1), |Real.log k|) ?_
  · exact aeStronglyMeasurable_chebyshevTheta.mono_measure (MeasureTheory.Measure.restrict_le_self (s := Set.Ioc a b))
  · rw [MeasureTheory.ae_restrict_iff' (by measurability : MeasurableSet (Set.Ioc a b))]
    filter_upwards with t ht
    rw [Real.norm_eq_abs]
    unfold chebyshevTheta
    calc
      |∑ p ∈ (Finset.range (⌊t⌋₊ + 1)).filter (fun p => p.Prime), Real.log (p : ℝ)| ≤ ∑ p ∈ (Finset.range (⌊t⌋₊ + 1)).filter (fun p => p.Prime), |Real.log (p : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (⌊t⌋₊ + 1), |Real.log k| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro k hk
            exact (Finset.mem_filter.mp hk).1
          · intro k _ _
            exact abs_nonneg _
      _ ≤ ∑ k ∈ Finset.range (⌊b⌋₊ + 1), |Real.log k| := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · exact Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono ht.2))
          · intro i _ _
            exact abs_nonneg _

/-- θ step function times continuous function is interval-integrable. -/
lemma theta_g_intervalIntegrable (a b : ℝ) (g : ℝ → ℂ) (hg : ContinuousOn g (Set.uIcc a b)) :
    IntervalIntegrable (fun t => (chebyshevTheta t : ℂ) * g t) MeasureTheory.volume a b := by
  have htheta : IntervalIntegrable (fun t => (chebyshevTheta t : ℂ)) MeasureTheory.volume a b := by
    exact ⟨Complex.ofRealCLM.integrableOn_comp (chebyshevTheta_integrableOn_Ioc a b), Complex.ofRealCLM.integrableOn_comp (chebyshevTheta_integrableOn_Ioc b a)⟩
  exact IntervalIntegrable.mul_continuousOn htheta hg

/-- Step integral: ∫ₙ^{n+1} θ(t)g(t) dt = θ(n)∫ₙ^{n+1} g(t) dt. -/
lemma step_integral_theta (n : ℕ) (g : ℝ → ℂ) (hg : ContinuousOn g (Set.uIcc (n:ℝ) ((n:ℝ)+1))) :
    (∫ t in (n : ℝ)..((n : ℝ) + 1), (chebyshevTheta t : ℂ) * g t) =
      (chebyshevTheta (n : ℝ) : ℂ) * (∫ t in (n : ℝ)..((n : ℝ) + 1), g t) := by
  rw [← intervalIntegral.integral_const_mul ((chebyshevTheta (n : ℝ) : ℂ)) g]
  apply intervalIntegral.integral_congr_ae
  have hneq : ∀ᵐ x : ℝ, x ≠ (n : ℝ) + 1 := by
    rw [MeasureTheory.ae_iff]
    simpa using MeasureTheory.NullSingletonClass.measure_singleton ((n : ℝ) + 1)
  filter_upwards [hneq] with x hx_noteq hx_uioc
  have hxIoc : x ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1) := by
    simpa [Set.uIoc_of_le (by norm_num : (n : ℝ) ≤ ((n : ℝ) + 1))] using hx_uioc
  have hxIco : x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    exact Set.mem_Ico.mpr ⟨le_of_lt hxIoc.1, lt_of_le_of_ne hxIoc.2 hx_noteq⟩
  have h := chebyshevTheta_on_Ico n x (by simpa using hxIco)
  rw [h]

/-- Step-function summation: ∑_{n<N} θ(n)∫ₙ^{n+1}g = ∫₀ᴺ θ(t)g(t) dt. -/
lemma step_function_sum_theta (N : ℕ) (g : ℝ → ℂ) (hg : ContinuousOn g (Set.Icc (0:ℝ) (N:ℝ))) :
    (∑ n ∈ Finset.range N, (chebyshevTheta (n : ℝ) : ℂ) * (∫ t in (n : ℝ)..((n : ℝ) + 1), g t)) =
      ∫ t in (0 : ℝ)..(N : ℝ), (chebyshevTheta t : ℂ) * g t := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hNsucc : (N:ℝ) ≤ ((N+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ N)
      have h0N : (0:ℝ) ≤ (N:ℝ) := by exact_mod_cast (Nat.zero_le N)
      have hgN : ContinuousOn g (Set.Icc (0:ℝ) (N:ℝ)) := hg.mono (by
        intro t ht
        exact ⟨ht.1, le_trans ht.2 hNsucc⟩)
      have hNsucc1 : ((N:ℝ)+1) ≤ ((N+1:ℕ):ℝ) := by
        simpa [Nat.cast_succ]
      have hsubN : Set.uIcc (N:ℝ) ((N:ℝ)+1) ⊆ Set.Icc (0:ℝ) ((N+1:ℕ):ℝ) := by
        rw [Set.uIcc_of_le (by norm_num : (N:ℝ) ≤ ((N:ℝ)+1))]
        intro t ht
        exact ⟨le_trans h0N ht.1, le_trans ht.2 hNsucc1⟩
      rw [Finset.sum_range_succ]
      rw [ih hgN]
      rw [← step_integral_theta N g (hg.mono hsubN)]
      simpa [Nat.cast_succ] using intervalIntegral.integral_add_adjacent_intervals
        (theta_g_intervalIntegrable (0 : ℝ) (N : ℝ) g (by
          have hsub : Set.uIcc (0:ℝ) (N:ℝ) ⊆ Set.Icc (0:ℝ) ((N+1:ℕ):ℝ) := by
            rw [Set.uIcc_of_le h0N]
            intro t ht
            exact ⟨ht.1, le_trans ht.2 hNsucc⟩
          exact hg.mono hsub))
        (theta_g_intervalIntegrable (N : ℝ) ((N : ℝ) + 1) g (hg.mono hsubN))

/-- FTC:Δ(1/log)(n) = ∫ₙ^{n+1} (1/log t)' dt(n≥2). -/
lemma invlog_diff_eq_integral (n : ℕ) (hn : 2 ≤ n) :
    (1 / Real.log ((n+1:ℕ):ℝ)) - (1 / Real.log (n:ℝ)) = ∫ t in (n:ℝ)..(((n:ℝ)+1)), -(t⁻¹) / (Real.log t)^2 := by
  have hraw : (1 / Real.log ((n:ℝ)+1)) - (1 / Real.log (n:ℝ)) = ∫ t in (n:ℝ)..((n:ℝ)+1), -(t⁻¹) / (Real.log t)^2 := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => 1 / Real.log t)
      (f' := fun t : ℝ => -(t⁻¹) / (Real.log t)^2) (a := (n:ℝ)) (b := (n:ℝ)+1) ?_ ?_).symm
    · intro t ht
      have ht' : t ∈ Set.Icc (n:ℝ) ((n:ℝ)+1) := by
        rwa [Set.uIcc_of_le (by norm_num : (n:ℝ) ≤ ((n:ℝ)+1))] at ht
      have htgt1 : 1 < t := lt_of_lt_of_le (by exact_mod_cast hn : (1:ℝ) < (n:ℝ)) ht'.1
      exact one_div_log_deriv t htgt1
    · have hcont : ContinuousOn (fun t : ℝ => -(t⁻¹) / (Real.log t)^2) (Set.uIcc (n:ℝ) ((n:ℝ)+1)) := by
        rw [Set.uIcc_of_le (by norm_num : (n:ℝ) ≤ ((n:ℝ)+1))]
        refine ContinuousOn.div ?_ ?_ ?_
        · exact ((continuousOn_id.inv₀ (by
            intro t ht
            exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_trans (by exact_mod_cast hn : (2:ℝ) ≤ (n:ℝ)) ht.1)))).neg)
        · exact (Real.continuousOn_log.mono (by
            intro t ht
            exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_trans (by exact_mod_cast hn : (2:ℝ) ≤ (n:ℝ)) ht.1))))).pow 2
        · intro t ht
          exact pow_ne_zero 2 (ne_of_gt (Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_trans (by exact_mod_cast hn : (2:ℝ) ≤ (n:ℝ)) ht.1))))
      exact hcont.intervalIntegrable
  simpa [Nat.cast_add, Nat.cast_one] using hraw

/-- θ(0) = θ(1) = 0. -/
lemma chebyshevTheta_zero_small (n : ℕ) (hn : n < 2) : chebyshevTheta (n : ℝ) = 0 := by
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · unfold chebyshevTheta
    norm_num [Nat.floor_natCast, Finset.range_one]
    rw [show ({x ∈ ({0} : Finset ℕ) | Nat.Prime x}) = (∅ : Finset ℕ) from by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hy
        have hy0 : y = 0 := hy.1
        subst y
        exact (Nat.not_prime_zero hy.2).elim
      · intro hy
        cases hy]
    simp
  · unfold chebyshevTheta
    norm_num [Nat.floor_natCast]
    rw [show ({x ∈ (Finset.range 2) | Nat.Prime x}) = (∅ : Finset ℕ) from by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hy
        have hy' : y = 0 ∨ y = 1 := by omega
        rcases hy' with rfl | rfl
        · exact (Nat.not_prime_zero hy.2).elim
        · exact (Nat.not_prime_one hy.2).elim
      · intro hy
        cases hy]
    simp

/-- θ step times continuous (ℝ version) interval-integrable. -/
lemma theta_g_intervalIntegrable_R (a b : ℝ) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.uIcc a b)) :
    IntervalIntegrable (fun t => chebyshevTheta t * g t) MeasureTheory.volume a b := by
  have htheta : IntervalIntegrable chebyshevTheta MeasureTheory.volume a b := by
    exact ⟨chebyshevTheta_integrableOn_Ioc a b, chebyshevTheta_integrableOn_Ioc b a⟩
  exact IntervalIntegrable.mul_continuousOn htheta hg

/-- Step integral (ℝ version): ∫ₙ^{n+1} θ·g = θ(n)·∫ₙ^{n+1} g. -/
lemma step_integral_theta_R (n : ℕ) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.uIcc (n:ℝ) ((n:ℝ)+1))) :
    (∫ t in (n : ℝ)..((n : ℝ) + 1), chebyshevTheta t * g t) =
      chebyshevTheta (n : ℝ) * (∫ t in (n : ℝ)..((n : ℝ) + 1), g t) := by
  rw [← intervalIntegral.integral_const_mul (chebyshevTheta (n : ℝ)) g]
  apply intervalIntegral.integral_congr_ae
  have hneq : ∀ᵐ x : ℝ, x ≠ (n : ℝ) + 1 := by
    rw [MeasureTheory.ae_iff]
    simpa using MeasureTheory.NullSingletonClass.measure_singleton ((n : ℝ) + 1)
  filter_upwards [hneq] with x hx_noteq hx_uioc
  have hxIoc : x ∈ Set.Ioc (n : ℝ) ((n : ℝ) + 1) := by
    simpa [Set.uIoc_of_le (by norm_num : (n : ℝ) ≤ ((n : ℝ) + 1))] using hx_uioc
  have hxIco : x ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    exact Set.mem_Ico.mpr ⟨le_of_lt hxIoc.1, lt_of_le_of_ne hxIoc.2 hx_noteq⟩
  have h := chebyshevTheta_on_Ico n x (by simpa using hxIco)
  rw [h]

/-- Step summation (ℝ version): ∑_{n<N} θ(n)∫ₙ^{n+1}g = ∫₀ᴺ θ·g. -/
lemma step_function_sum_theta_R (N : ℕ) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (0:ℝ) (N:ℝ))) :
    (∑ n ∈ Finset.range N, chebyshevTheta (n : ℝ) * (∫ t in (n : ℝ)..((n : ℝ) + 1), g t)) =
      ∫ t in (0 : ℝ)..(N : ℝ), chebyshevTheta t * g t := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hNsucc : (N:ℝ) ≤ ((N+1:ℕ):ℝ) := by exact_mod_cast (Nat.le_succ N)
      have h0N : (0:ℝ) ≤ (N:ℝ) := by exact_mod_cast (Nat.zero_le N)
      have hgN : ContinuousOn g (Set.Icc (0:ℝ) (N:ℝ)) := hg.mono (by
        intro t ht
        exact ⟨ht.1, le_trans ht.2 hNsucc⟩)
      have hNsucc1 : ((N:ℝ)+1) ≤ ((N+1:ℕ):ℝ) := by
        simpa [Nat.cast_succ]
      have hsubN : Set.uIcc (N:ℝ) ((N:ℝ)+1) ⊆ Set.Icc (0:ℝ) ((N+1:ℕ):ℝ) := by
        rw [Set.uIcc_of_le (by norm_num : (N:ℝ) ≤ ((N:ℝ)+1))]
        intro t ht
        exact ⟨le_trans h0N ht.1, le_trans ht.2 hNsucc1⟩
      rw [Finset.sum_range_succ]
      rw [ih hgN]
      rw [← step_integral_theta_R N g (hg.mono hsubN)]
      simpa [Nat.cast_succ] using intervalIntegral.integral_add_adjacent_intervals
        (theta_g_intervalIntegrable_R (0 : ℝ) (N : ℝ) g (by
          have hsub : Set.uIcc (0:ℝ) (N:ℝ) ⊆ Set.Icc (0:ℝ) ((N+1:ℕ):ℝ) := by
            rw [Set.uIcc_of_le h0N]
            intro t ht
            exact ⟨ht.1, le_trans ht.2 hNsucc⟩
          exact hg.mono hsub))
        (theta_g_intervalIntegrable_R (N : ℝ) ((N : ℝ) + 1) g (hg.mono hsubN))

/-- Step summation [M,N] version: ∑_{n∈Ico M N} θ(n)∫ₙ^{n+1}g = ∫_M^N θ·g. -/
lemma step_function_sum_theta_Ico (M N : ℕ) (hMN : M ≤ N) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (M:ℝ) (N:ℝ))) :
    (∑ n ∈ Finset.Ico M N, chebyshevTheta (n : ℝ) * (∫ t in (n : ℝ)..((n : ℝ) + 1), g t)) =
      ∫ t in (M : ℝ)..(N : ℝ), chebyshevTheta t * g t := by
  refine Nat.le_induction (P := fun x _ => ContinuousOn g (Set.Icc (M:ℝ) (x:ℝ)) →
    (∑ n ∈ Finset.Ico M x, chebyshevTheta (n : ℝ) * (∫ t in (n : ℝ)..((n : ℝ) + 1), g t)) =
      ∫ t in (M : ℝ)..(x : ℝ), chebyshevTheta t * g t) ?_ ?_ N hMN hg
  · intro hgM
    simp
  · intro k hk ih hgk1
    have hkM : M ≤ k := by omega
    have hgk : ContinuousOn g (Set.Icc (M:ℝ) (k:ℝ)) := hgk1.mono (by
      intro t ht
      exact ⟨ht.1, le_trans ht.2 (by exact_mod_cast (Nat.le_succ k) : (k:ℝ) ≤ ((k+1:ℕ):ℝ))⟩)
    have hksub : Set.uIcc (k:ℝ) ((k:ℝ)+1) ⊆ Set.Icc (M:ℝ) ((k+1:ℕ):ℝ) := by
      rw [Set.uIcc_of_le (by norm_num : (k:ℝ) ≤ ((k:ℝ)+1))]
      intro t ht
      exact ⟨le_trans (by exact_mod_cast hkM : (M:ℝ) ≤ (k:ℝ)) ht.1, le_trans ht.2 (by simpa [Nat.cast_succ])⟩
    rw [Finset.sum_Ico_succ_top (by omega : M ≤ k) (fun n => chebyshevTheta (n : ℝ) * (∫ t in (n : ℝ)..((n : ℝ) + 1), g t))]
    rw [ih hgk]
    rw [← step_integral_theta_R k g (hgk1.mono hksub)]
    simpa [Nat.cast_succ] using intervalIntegral.integral_add_adjacent_intervals
      (theta_g_intervalIntegrable_R (M : ℝ) (k : ℝ) g (by
        have hsub : Set.uIcc (M:ℝ) (k:ℝ) ⊆ Set.Icc (M:ℝ) ((k+1:ℕ):ℝ) := by
          rw [Set.uIcc_of_le (by exact_mod_cast hkM : (M:ℝ) ≤ (k:ℝ))]
          intro t ht
          exact ⟨ht.1, le_trans ht.2 (by exact_mod_cast (Nat.le_succ k) : (k:ℝ) ≤ ((k+1:ℕ):ℝ))⟩
        exact hgk1.mono hsub))
      (theta_g_intervalIntegrable_R (k : ℝ) ((k : ℝ) + 1) g (hgk1.mono hksub))

/-- Continuization: Σ Δ(1/log)(n)·θ(n) = ∫₂ᴺ θ(t)·(1/log t)' dt. -/
lemma sum_diff_invlog_theta (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Finset.range N, ((1 / Real.log ((n+1:ℕ):ℝ)) - (1 / Real.log (n:ℝ))) * chebyshevTheta (n : ℝ)) =
      ∫ t in (2:ℝ)..(N:ℝ), chebyshevTheta t * (-(t⁻¹) / (Real.log t)^2) := by
  rw [show (∑ n ∈ Finset.range N, ((1 / Real.log ((n+1:ℕ):ℝ)) - (1 / Real.log (n:ℝ))) * chebyshevTheta (n : ℝ)) =
      (∑ k ∈ Finset.range (N - 2), ((1 / Real.log ((2+k+1:ℕ):ℝ)) - (1 / Real.log ((2+k:ℕ):ℝ))) * chebyshevTheta ((2+k) : ℝ)) from by
    rw [show N = 2 + (N - 2) from by omega]
    rw [Finset.sum_range_add]
    have hsum2 : (∑ n ∈ Finset.range 2, ((1 / Real.log ((n+1:ℕ):ℝ)) - (1 / Real.log (n:ℝ))) * chebyshevTheta (n : ℝ)) = 0 := by
      norm_num [Finset.sum_range_succ, Finset.range_one]
      have h0 : chebyshevTheta (0 : ℝ) = 0 := by
        simpa using (chebyshevTheta_zero_small 0 (show (0:ℕ) < (2:ℕ) from by omega))
      have h1 : chebyshevTheta (1 : ℝ) = 0 := by
        simpa using (chebyshevTheta_zero_small 1 (show (1:ℕ) < (2:ℕ) from by omega))
      simp [h0, h1]
    rw [hsum2]
    simp]
  rw [show (∑ k ∈ Finset.range (N - 2), ((1 / Real.log ((2+k+1:ℕ):ℝ)) - (1 / Real.log ((2+k:ℕ):ℝ))) * chebyshevTheta ((2+k) : ℝ)) =
      (∑ k ∈ Finset.range (N - 2), chebyshevTheta ((2+k) : ℝ) * (∫ t in ((2+k) : ℝ)..(((2+k) : ℝ) + 1), -(t⁻¹) / (Real.log t)^2)) from by
    apply Finset.sum_congr rfl
    intro k hk
    have h2k : 2 ≤ 2 + k := by omega
    have hftc := invlog_diff_eq_integral (2 + k) h2k
    rw [hftc]
    rw [mul_comm]
    congr 1
    simpa [Nat.cast_add, Nat.cast_one] using (intervalIntegral.integral_congr_ae (by
      filter_upwards with t
      ring_nf))]
  have hsumIco := step_function_sum_theta_Ico 2 N hN (fun t => -(t⁻¹) / (Real.log t)^2) ?hcont
  have hsumRange := Finset.sum_Ico_eq_sum_range (fun n => chebyshevTheta (n : ℝ) * (∫ t in (n : ℝ)..((n : ℝ) + 1), -(t⁻¹) / (Real.log t)^2)) 2 N
  simpa [Nat.cast_add, Nat.cast_one] using (hsumRange.symm.trans hsumIco)
  · intro t ht
    have ht2 : 2 ≤ t := ht.1
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht2
    have htgt1 : 1 < t := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) ht2
    refine (ContinuousAt.div (f := fun s : ℝ => -(s⁻¹)) (g := fun s : ℝ => (Real.log s)^2)
      (ContinuousAt.neg ((continuousAt_id.inv₀ (ne_of_gt htpos)))) ?_ ?_).continuousWithinAt
    · exact ((Real.differentiableAt_log (ne_of_gt htpos)).continuousAt).pow 2
    · exact pow_ne_zero 2 (ne_of_gt (Real.log_pos htgt1))

/-- π-θ relation: π(N) = θ(N)/log N + ∫₂ᴺ θ(t)/(t·log²t) dt. -/
lemma pi_theta_relation (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Finset.range (N + 1), (if n.Prime then (1:ℝ) else 0)) =
      chebyshevTheta (N:ℝ) / Real.log N + (∫ t in (2:ℝ)..(N:ℝ), chebyshevTheta t / (t * (Real.log t)^2)) := by
  have hdiscrete := pi_theta_abel_discrete N hN
  rw [show (∑ n ∈ Finset.range (N + 1), (if n.Prime then Real.log n else 0)) * (1 / Real.log N) = chebyshevTheta (N:ℝ) / Real.log N from by
    rw [show (∑ n ∈ Finset.range (N + 1), (if n.Prime then Real.log n else 0)) = chebyshevTheta (N:ℝ) from by
      unfold chebyshevTheta
      rw [Nat.floor_natCast]
      rw [Finset.sum_filter]]
    ring] at hdiscrete
  have hsum_align : (∑ n ∈ Finset.range N, ((1 / Real.log (n+1)) - (1 / Real.log n)) * (∑ k ∈ Finset.range (n + 1), (if k.Prime then Real.log k else 0))) =
      (∑ n ∈ Finset.range N, ((1 / Real.log ((n+1:ℕ):ℝ)) - (1 / Real.log (n:ℝ))) * chebyshevTheta (n : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using (show (∑ n ∈ Finset.range N, ((1 / Real.log ((n+1:ℕ):ℝ)) - (1 / Real.log (n:ℝ))) * (∑ k ∈ Finset.range (n + 1), (if k.Prime then Real.log k else 0))) =
      (∑ n ∈ Finset.range N, ((1 / Real.log ((n+1:ℕ):ℝ)) - (1 / Real.log (n:ℝ))) * chebyshevTheta (n : ℝ)) from by
        apply Finset.sum_congr rfl
        intro n hn
        congr 1
        unfold chebyshevTheta
        rw [Nat.floor_natCast]
        rw [Finset.sum_filter])
  rw [hsum_align] at hdiscrete
  have hsum := sum_diff_invlog_theta N hN
  rw [hsum] at hdiscrete
  rw [show (∫ t in (2:ℝ)..(N:ℝ), chebyshevTheta t * (-(t⁻¹) / (Real.log t)^2)) = -∫ t in (2:ℝ)..(N:ℝ), chebyshevTheta t / (t * (Real.log t)^2) from by
    rw [show (fun t : ℝ => chebyshevTheta t * (-(t⁻¹) / (Real.log t)^2)) = (fun t : ℝ => -(chebyshevTheta t / (t * (Real.log t)^2))) from by
      funext t
      ring_nf]
    rw [intervalIntegral.integral_neg]] at hdiscrete
  rw [sub_neg_eq_add] at hdiscrete
  exact hdiscrete

/-- Auxiliary: e^{-c√log t} is decreasing on t≥1 (c>0). -/
lemma exp_neg_c_sqrt_log_antitone (c : ℝ) (hc : 0 < c) :
    ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      Real.exp (-c * Real.sqrt (Real.log b)) ≤ Real.exp (-c * Real.sqrt (Real.log a)) := by
  intro a b ha1 hab
  have hapos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log hapos hab
  have hsqrt : Real.sqrt (Real.log a) ≤ Real.sqrt (Real.log b) := Real.sqrt_le_sqrt hlog
  exact Real.exp_le_exp.mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (le_of_lt hc)])

/-- 1/(t·log²t) is continuous on [2, x] (2≤x). -/
lemma one_div_t_log_sq_continuousOn (x : ℝ) (hx : 2 ≤ x) :
    ContinuousOn (fun t => 1 / (t * (Real.log t)^2)) (Set.Icc (2 : ℝ) x) := by
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact continuousOn_id.mul ((Real.continuousOn_log.mono (by
      intro t ht
      exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1)))).pow 2)
  · intro t ht
    exact mul_ne_zero (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1)) (pow_ne_zero 2 (ne_of_gt (Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) ht.1))))

/-- 1/(log t)² is continuous on [2, x] (2≤x). -/
lemma one_div_log_sq_continuousOn (x : ℝ) (hx : 2 ≤ x) :
    ContinuousOn (fun t => 1 / (Real.log t)^2) (Set.Icc (2 : ℝ) x) := by
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact (Real.continuousOn_log.mono (by
      intro t ht
      exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1)))).pow 2
  · intro t ht
    exact pow_ne_zero 2 (ne_of_gt (Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) ht.1)))

/-- Low block: `|∫₂^{√N} (θ−t)/(t log²t)| ≤ 10(C₁+1)·√N`. -/
lemma theta_error_low_block (N : ℕ) (C₁ : ℝ) (hC₁ : 0 < C₁)
    (hψle : ∀ t : ℝ, 1 ≤ t → chebyshevPsi t ≤ C₁ * t) (hN : 16 ≤ N) :
    |∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), (chebyshevTheta t - t) / (t * (Real.log t)^2)|
      ≤ 10 * (C₁ + 1) * Real.sqrt (N:ℝ) := by
  have hNreal : (16:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have h2r : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 from by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge2 : (2:ℝ) ≤ Real.sqrt (N:ℝ) := by
    rw [← h2r]
    exact Real.sqrt_le_sqrt (by linarith : (4:ℝ) ≤ (N:ℝ))
  have hg1 : ContinuousOn (fun t : ℝ => 1 / (t * (Real.log t)^2)) (Set.uIcc (2:ℝ) (Real.sqrt (N:ℝ))) := by
    rw [Set.uIcc_of_le hsqrt_ge2]
    exact one_div_t_log_sq_continuousOn (Real.sqrt (N:ℝ)) hsqrt_ge2
  have hg2 : ContinuousOn (fun t : ℝ => 1 / (Real.log t)^2) (Set.uIcc (2:ℝ) (Real.sqrt (N:ℝ))) := by
    rw [Set.uIcc_of_le hsqrt_ge2]
    exact one_div_log_sq_continuousOn (Real.sqrt (N:ℝ)) hsqrt_ge2
  have h1 : IntervalIntegrable (fun t : ℝ => chebyshevTheta t / (t * (Real.log t)^2)) MeasureTheory.volume 2 (Real.sqrt (N:ℝ)) := by
    simpa [div_eq_mul_inv, mul_inv_rev] using (theta_g_intervalIntegrable_R 2 (Real.sqrt (N:ℝ)) (fun t => 1 / (t * (Real.log t)^2)) hg1)
  have h2 : IntervalIntegrable (fun t : ℝ => t / (t * (Real.log t)^2)) MeasureTheory.volume 2 (Real.sqrt (N:ℝ)) := by
    rw [show (fun t : ℝ => t / (t * (Real.log t)^2)) = fun t => 1 / (Real.log t)^2 from by
      funext t
      by_cases ht : t = 0
      · simp [ht]
      · field_simp [ht]]
    exact hg2.intervalIntegrable
  have hint : IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t)^2)) MeasureTheory.volume 2 (Real.sqrt (N:ℝ)) := by
    simpa [sub_div] using h1.sub h2
  have hpoint : ∀ t ∈ Set.Icc (2:ℝ) (Real.sqrt (N:ℝ)),
      |(chebyshevTheta t - t) / (t * (Real.log t)^2)| ≤ 10 * (C₁ + 1) := by
    intro t ht
    have ht1 : (1:ℝ) ≤ t := by linarith [ht.1]
    have hψ : chebyshevTheta t ≤ C₁ * t := by
      exact (chebyshevTheta_le_chebyshevPsi t).trans (hψle t ht1)
    have hθnn : 0 ≤ chebyshevTheta t := by
      unfold chebyshevTheta
      exact Finset.sum_nonneg (by intro p hp; exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
    have habs : |chebyshevTheta t - t| ≤ (C₁ + 1) * t := by
      have h1 : -((C₁ + 1) * t) ≤ chebyshevTheta t - t := by nlinarith [hθnn, hψ, hC₁]
      have h2 : chebyshevTheta t - t ≤ (C₁ + 1) * t := by nlinarith [hθnn, hψ, hC₁]
      exact abs_le.mpr ⟨h1, h2⟩
    rw [abs_div]
    have hden : |t * (Real.log t)^2| = t * (Real.log t)^2 := by
      rw [abs_of_nonneg (mul_nonneg (le_of_lt (by linarith [ht.1])) (sq_nonneg _))]
    rw [hden]
    have hlogt : (1:ℝ) / 3 ≤ Real.log t := by
      have hlog2gt : (1:ℝ) / 3 < Real.log 2 := lt_trans (by norm_num : (1:ℝ)/3 < 0.6931471803) Real.log_two_gt_d9
      have hlog2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
      exact le_of_lt (lt_of_lt_of_le hlog2gt hlog2)
    have hlog2sq : (1:ℝ) / 10 ≤ (Real.log t)^2 := by
      have hsq : ((1:ℝ) / 3) ^ 2 ≤ (Real.log t) ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3), abs_of_nonneg (le_of_lt (by linarith [hlogt]))]
        exact hlogt
      have hfrac : (1:ℝ) / 10 ≤ ((1:ℝ) / 3) ^ 2 := by norm_num
      exact le_trans hfrac hsq
    calc
      |chebyshevTheta t - t| / (t * (Real.log t)^2) ≤ ((C₁ + 1) * t) / (t * (Real.log t)^2) := by
        gcongr
      _ = (C₁ + 1) / (Real.log t)^2 := by
        have htpos : (0:ℝ) < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1
        have hlogpos : (0:ℝ) < Real.log t := Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) ht.1)
        field_simp [ne_of_gt htpos, ne_of_gt hlogpos]
      _ ≤ 10 * (C₁ + 1) := by
        rw [div_le_iff₀ (by positivity : 0 < (Real.log t)^2)]
        nlinarith [mul_nonneg (le_of_lt hC₁) (by norm_num : (0:ℝ) ≤ 10), hlog2sq]
  calc
    |∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), (chebyshevTheta t - t) / (t * (Real.log t)^2)|
        ≤ ∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), |(chebyshevTheta t - t) / (t * (Real.log t)^2)| := by
          simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm (f := fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t)^2)) hsqrt_ge2)
    _ ≤ ∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), 10 * (C₁ + 1) := by
          exact intervalIntegral.integral_mono_on hsqrt_ge2 (by simpa [abs_div, abs_mul] using hint.norm) intervalIntegrable_const hpoint
    _ = 10 * (C₁ + 1) * (Real.sqrt (N:ℝ) - 2) := by rw [intervalIntegral.integral_const]; ring
    _ ≤ 10 * (C₁ + 1) * Real.sqrt (N:ℝ) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- High block: `|∫_{√N}^N (θ−t)/(t log²t)| ≤ Cθ·N·e^{−cθ√(L/2)}`. -/
lemma theta_error_high_block (N : ℕ) (Cθ cθ xθ : ℝ) (hCθ : 0 < Cθ) (hcθ : 0 < cθ)
    (hθ : ∀ t : ℝ, xθ ≤ t → |chebyshevTheta t - t| ≤ Cθ * t * Real.exp (-cθ * Real.sqrt (Real.log t)))
    (hN : 16 ≤ N) (hNx : xθ ^ 2 ≤ (N:ℝ)) :
    |∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)|
      ≤ Cθ * (N:ℝ) * Real.exp (-cθ * Real.sqrt (Real.log (N:ℝ) / 2)) := by
  have hNreal : (16:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have h4 : Real.sqrt 16 = 4 := by rw [show (16:ℝ) = 4^2 from by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_ge4 : (4:ℝ) ≤ Real.sqrt (N:ℝ) := by rw [← h4]; exact Real.sqrt_le_sqrt hNreal
  have hsqrt_le : Real.sqrt (N:ℝ) ≤ (N:ℝ) := by
    have h1 : Real.sqrt (N:ℝ) ≤ Real.sqrt ((N:ℝ) * (N:ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
    simpa [Real.sqrt_mul_self (le_of_lt hNpos)] using h1
  have hxθ_le : xθ ≤ Real.sqrt (N:ℝ) := by
    by_cases hx : xθ ≤ 0
    · linarith [Real.sqrt_nonneg (N:ℝ)]
    · have hsq : xθ ^ 2 ≤ (Real.sqrt (N:ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt hNpos)]
        exact hNx
      have hsqrt : Real.sqrt (xθ ^ 2) ≤ Real.sqrt ((Real.sqrt (N:ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (le_of_lt (lt_of_not_ge hx)), Real.sqrt_sq (Real.sqrt_nonneg _)] at hsqrt
  have hx2 : (2:ℝ) ≤ (N:ℝ) := (by norm_num : (2:ℝ) ≤ 16).trans hNreal
  have hg1 : ContinuousOn (fun t : ℝ => 1 / (t * (Real.log t)^2)) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) := by
    rw [Set.uIcc_of_le hsqrt_le]
    exact (one_div_t_log_sq_continuousOn (N:ℝ) hx2).mono (by
      intro t ht
      exact ⟨le_trans (by norm_num : (2:ℝ) ≤ 4) (le_trans hsqrt_ge4 ht.1), ht.2⟩)
  have hg2 : ContinuousOn (fun t : ℝ => 1 / (Real.log t)^2) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) := by
    rw [Set.uIcc_of_le hsqrt_le]
    exact (one_div_log_sq_continuousOn (N:ℝ) hx2).mono (by
      intro t ht
      exact ⟨le_trans (by norm_num : (2:ℝ) ≤ 4) (le_trans hsqrt_ge4 ht.1), ht.2⟩)
  have h1 : IntervalIntegrable (fun t : ℝ => chebyshevTheta t / (t * (Real.log t)^2)) MeasureTheory.volume (Real.sqrt (N:ℝ)) N := by
    simpa [div_eq_mul_inv, mul_inv_rev] using (theta_g_intervalIntegrable_R (Real.sqrt (N:ℝ)) N (fun t => 1 / (t * (Real.log t)^2)) hg1)
  have h2 : IntervalIntegrable (fun t : ℝ => t / (t * (Real.log t)^2)) MeasureTheory.volume (Real.sqrt (N:ℝ)) N := by
    rw [show (fun t : ℝ => t / (t * (Real.log t)^2)) = fun t => 1 / (Real.log t)^2 from by
      funext t
      by_cases ht : t = 0
      · simp [ht]
      · field_simp [ht]]
    exact hg2.intervalIntegrable
  have hint : IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t)^2)) MeasureTheory.volume (Real.sqrt (N:ℝ)) N := by
    simpa [sub_div] using h1.sub h2
  have hpoint : ∀ t ∈ Set.Icc (Real.sqrt (N:ℝ)) (N:ℝ),
      |(chebyshevTheta t - t) / (t * (Real.log t)^2)| ≤ Cθ * Real.exp (-cθ * Real.sqrt (Real.log t)) / (Real.log t)^2 := by
    intro t ht
    have htx : xθ ≤ t := le_trans hxθ_le ht.1
    have hθt := hθ t htx
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) (le_trans hsqrt_ge4 ht.1)
    rw [abs_div]
    have hden : |t * (Real.log t)^2| = t * (Real.log t)^2 := by
      rw [abs_of_nonneg (mul_nonneg (le_of_lt htpos) (sq_nonneg _))]
    rw [hden]
    calc
      |chebyshevTheta t - t| / (t * (Real.log t)^2) ≤ (Cθ * t * Real.exp (-cθ * Real.sqrt (Real.log t))) / (t * (Real.log t)^2) := by
        gcongr
      _ = Cθ * Real.exp (-cθ * Real.sqrt (Real.log t)) / (Real.log t)^2 := by
        have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [hsqrt_ge4, ht.1])
        field_simp [ne_of_gt htpos, ne_of_gt hlogpos]
  have hcont : ContinuousOn (fun t : ℝ => Cθ * Real.exp (-cθ * Real.sqrt (Real.log t)) / (Real.log t)^2) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) := by
    have hlogc : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) := by
      rw [Set.uIcc_of_le hsqrt_le]
      exact Real.continuousOn_log.mono (by
        intro t ht
        exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (by linarith [hsqrt_ge4, ht.1] : (0:ℝ) < t)))
    have hsqrtc : ContinuousOn (fun t : ℝ => Real.sqrt (Real.log t)) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) :=
      Real.continuous_sqrt.comp_continuousOn hlogc
    have hexpc : ContinuousOn (fun t : ℝ => Real.exp (-cθ * Real.sqrt (Real.log t))) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hsqrtc)
    refine ContinuousOn.div (continuousOn_const.mul hexpc) (hlogc.pow 2) ?_
    intro t ht
    rw [Set.uIcc_of_le hsqrt_le] at ht
    have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [hsqrt_ge4, ht.1])
    positivity
  have hint2 : IntervalIntegrable (fun t : ℝ => Cθ * Real.exp (-cθ * Real.sqrt (Real.log t)) / (Real.log t)^2) MeasureTheory.volume (Real.sqrt (N:ℝ)) N := hcont.intervalIntegrable
  calc
    |∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)|
        ≤ ∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), |(chebyshevTheta t - t) / (t * (Real.log t)^2)| := by
          simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm (f := fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t)^2)) hsqrt_le)
    _ ≤ ∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), Cθ * Real.exp (-cθ * Real.sqrt (Real.log t)) / (Real.log t)^2 := by
          exact intervalIntegral.integral_mono_on hsqrt_le (by simpa [abs_div, abs_mul] using hint.norm) hint2 hpoint
    _ = Cθ * (∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), Real.exp (-cθ * Real.sqrt (Real.log t)) / (Real.log t)^2) := by
          rw [show (fun t : ℝ => Cθ * Real.exp (-cθ * Real.sqrt (Real.log t)) / (Real.log t)^2) = fun t => Cθ * (Real.exp (-cθ * Real.sqrt (Real.log t)) / (Real.log t)^2) from by
            funext t; ring]
          rw [intervalIntegral.integral_const_mul]
    _ ≤ Cθ * (Real.exp (-cθ * Real.sqrt (Real.log (N:ℝ) / 2)) * (N:ℝ)) := by
          exact mul_le_mul_of_nonneg_left (exp_neg_sqrt_log_high_block N cθ hcθ hN) (le_of_lt hCθ)
    _ = Cθ * (N:ℝ) * Real.exp (-cθ * Real.sqrt (Real.log (N:ℝ) / 2)) := by ring

/-- `√x ≤ x·e^{−c√(log x)}` for x large enough. -/
lemma sqrt_le_N_exp (c : ℝ) (hc : 0 < c) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → Real.sqrt x ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  refine ⟨Real.exp (4 * c ^ 2), ?_⟩
  intro x hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : 4 * c ^ 2 ≤ Real.log x := by
    have hlog : Real.log (Real.exp (4 * c ^ 2)) ≤ Real.log x := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at hlog
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le (by nlinarith [sq_nonneg c, hc] : 0 < 4 * c ^ 2) hlogx
  have h2c : 2 * c ≤ Real.sqrt (Real.log x) := by
    have hsq : Real.sqrt ((2 * c) ^ 2) ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt (by nlinarith [hlogx])
    rwa [Real.sqrt_sq (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_of_lt hc))] at hsq
  have hcle : c * Real.sqrt (Real.log x) ≤ (1:ℝ) / 2 * Real.log x := by
    have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x := by
      simpa [sq] using (Real.sq_sqrt (le_of_lt hlogpos))
    have h := mul_le_mul_of_nonneg_left h2c (Real.sqrt_nonneg (Real.log x))
    rw [hsq] at h
    nlinarith [h]
  have hexp : Real.exp (c * Real.sqrt (Real.log x)) ≤ Real.sqrt x := by
    rw [← Real.exp_log (Real.sqrt_pos.mpr hxpos)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_sqrt (le_of_lt hxpos)]
    nlinarith [hcle]
  calc
    Real.sqrt x = Real.sqrt x * 1 := by ring
    _ ≤ Real.sqrt x * (Real.exp (c * Real.sqrt (Real.log x)) * Real.exp (-c * Real.sqrt (Real.log x))) := by
      exact mul_le_mul_of_nonneg_left (by rw [← Real.exp_add]; simp) (Real.sqrt_nonneg _)
    _ = Real.sqrt x * Real.exp (c * Real.sqrt (Real.log x)) * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
    _ ≤ Real.sqrt x * Real.sqrt x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)) (le_of_lt (Real.exp_pos _))
    _ = x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [Real.mul_self_sqrt (le_of_lt hxpos)]

/-- `e^{−cθ√(L/2)} ≤ e^{−c√L}` when `c ≤ cθ/2` and L > 0. -/
lemma exp_mono_sqrt_half (L cθ c : ℝ) (hcθ : 0 < cθ) (hL : 0 < L) (hcle : c ≤ cθ / 2) :
    Real.exp (-cθ * Real.sqrt (L / 2)) ≤ Real.exp (-c * Real.sqrt L) := by
  apply Real.exp_le_exp.mpr
  have hsqrt_ge : Real.sqrt (L / 2) ≥ Real.sqrt L / 2 := by
    have h1 : Real.sqrt (L / 4) ≤ Real.sqrt (L / 2) := Real.sqrt_le_sqrt (by
      rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) (by norm_num : (0:ℝ) < 2)]
      linarith)
    rwa [show Real.sqrt (L / 4) = Real.sqrt L / 2 from by
      rw [Real.sqrt_div (le_of_lt hL) 4, show Real.sqrt 4 = 2 from by rw [show (4:ℝ) = 2^2 from by norm_num, Real.sqrt_sq (by norm_num)]]] at h1
  have hcle' : c * Real.sqrt L ≤ cθ * (Real.sqrt L / 2) := by
    have h1 := mul_le_mul_of_nonneg_right hcle (Real.sqrt_nonneg L)
    nlinarith [h1]
  have h2 : cθ * (Real.sqrt L / 2) ≤ cθ * Real.sqrt (L / 2) := by
    exact mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hcθ)
  have hle : c * Real.sqrt L ≤ cθ * Real.sqrt (L / 2) := le_trans hcle' h2
  have hneg := neg_le_neg hle
  simpa [neg_mul, mul_assoc] using hneg

/-- Exact identity of R = π − li (E = θ − id). -/
lemma pi_li_error_exact (N : ℕ) (hN : 2 ≤ N) :
    (∑ n ∈ Finset.range (N + 1), (if n.Prime then (1:ℝ) else 0)) - li (N:ℝ) =
      (chebyshevTheta (N:ℝ) - (N:ℝ)) / Real.log N
        + (∫ t in (2:ℝ)..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2))
        + 2 / Real.log 2 := by
  have hNreal : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hpi := pi_theta_relation N hN
  have hli := li_expansion (N:ℝ) hNreal
  have hint_theta : IntervalIntegrable (fun t => chebyshevTheta t / (t * (Real.log t)^2)) MeasureTheory.volume (2:ℝ) (N:ℝ) := by
    have hcont : ContinuousOn (fun t => 1 / (t * (Real.log t)^2)) (Set.uIcc (2:ℝ) (N:ℝ)) := by
      rw [Set.uIcc_of_le hNreal]
      exact one_div_t_log_sq_continuousOn (N:ℝ) hNreal
    simpa [div_eq_mul_inv] using (theta_g_intervalIntegrable_R (2:ℝ) (N:ℝ) (fun t => 1 / (t * (Real.log t)^2)) hcont)
  have hint_one : IntervalIntegrable (fun t => 1 / (Real.log t)^2) MeasureTheory.volume (2:ℝ) (N:ℝ) := by
    have hcont : ContinuousOn (fun t => 1 / (Real.log t)^2) (Set.uIcc (2:ℝ) (N:ℝ)) := by
      rw [Set.uIcc_of_le hNreal]
      exact one_div_log_sq_continuousOn (N:ℝ) hNreal
    exact hcont.intervalIntegrable
  have hsub : (∫ t in (2:ℝ)..(N:ℝ), chebyshevTheta t / (t * (Real.log t)^2)) - (∫ t in (2:ℝ)..(N:ℝ), 1 / (Real.log t)^2) = (∫ t in (2:ℝ)..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)) := by
    rw [← intervalIntegral.integral_sub hint_theta hint_one]
    rw [show (fun t : ℝ => chebyshevTheta t / (t * (Real.log t)^2) - 1 / (Real.log t)^2) = (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t)^2)) from by
      funext t
      by_cases ht0 : t = 0
      · simp [ht0]
      · by_cases htlog : Real.log t = 0
        · simp [htlog]
        · field_simp [ht0, htlog]]
  have hAC : chebyshevTheta (N:ℝ) / Real.log N - (N:ℝ) / Real.log N = (chebyshevTheta (N:ℝ) - (N:ℝ)) / Real.log N := by
    ring
  rw [hpi, hli]
  nlinarith [hsub, hAC]

/-- d/dt log(N/t) = −t⁻¹(t≠0, N≠0). -/
lemma deriv_log_div (N t : ℝ) (ht : t ≠ 0) (hNt : N / t ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.log (N / s)) (-(t⁻¹)) t := by
  have hN0 : N ≠ 0 := by
    intro h
    subst h
    simp at hNt
  have hsub : HasDerivAt (fun s : ℝ => Real.log N - Real.log s) (0 - t⁻¹) t := by
    exact (hasDerivAt_const t (Real.log N)).sub (Real.hasDerivAt_log ht)
  have hcongr : (fun s : ℝ => Real.log (N / s)) =ᶠ[nhds t] (fun s : ℝ => Real.log N - Real.log s) := by
    filter_upwards [eventually_ne_nhds ht] with s hs
    rw [Real.log_div hN0 hs]
  simpa using hsub.congr_of_eventuallyEq hcongr

/-- Derivative of F(t) = t·(log³(N/t)+3log²(N/t)+6log(N/t)+6) is log³(N/t). -/
lemma deriv_log3_antideriv (N t : ℝ) (ht : 0 < t) (hNt : N / t ≠ 0) :
    HasDerivAt (fun s : ℝ => s * ((Real.log (N / s))^3 + 3 * (Real.log (N / s))^2 + 6 * Real.log (N / s) + 6))
      ((Real.log (N / t))^3) t := by
  have hlog : HasDerivAt (fun s : ℝ => Real.log (N / s)) (-(t⁻¹)) t := by
    exact deriv_log_div N t (ne_of_gt ht) hNt
  have h3 : HasDerivAt (fun s : ℝ => (Real.log (N / s))^3) (3 * (Real.log (N / t))^2 * (-(t⁻¹))) t := by
    convert ((hasDerivAt_pow 3 (Real.log (N / t))).comp t hlog) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · norm_num
  have h2 : HasDerivAt (fun s : ℝ => (Real.log (N / s))^2) (2 * (Real.log (N / t)) * (-(t⁻¹))) t := by
    convert ((hasDerivAt_pow 2 (Real.log (N / t))).comp t hlog) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · norm_num
  have h3m : HasDerivAt (fun s : ℝ => 3 * (Real.log (N / s))^2) (3 * (2 * (Real.log (N / t)) * (-(t⁻¹)))) t := by
    convert ((hasDerivAt_const t 3).mul h2) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · ring
  have h6m : HasDerivAt (fun s : ℝ => 6 * Real.log (N / s)) (6 * (-(t⁻¹))) t := by
    convert ((hasDerivAt_const t 6).mul hlog) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · ring
  have hsum : HasDerivAt (fun s : ℝ => (Real.log (N / s))^3 + 3 * (Real.log (N / s))^2 + 6 * Real.log (N / s) + 6) (3 * (Real.log (N / t))^2 * (-(t⁻¹)) + 3 * (2 * (Real.log (N / t)) * (-(t⁻¹))) + 6 * (-(t⁻¹)) + 0) t := by
    convert (h3.add (h3m.add (h6m.add (hasDerivAt_const t 6)))) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp; ring_nf
    · ring
  have hid' : HasDerivAt (fun s : ℝ => s) 1 t := by
    change HasDerivAt id 1 t
    exact hasDerivAt_id t
  have hF : HasDerivAt (fun s : ℝ => s * ((Real.log (N / s))^3 + 3 * (Real.log (N / s))^2 + 6 * Real.log (N / s) + 6)) (((Real.log (N / t))^3 + 3 * (Real.log (N / t))^2 + 6 * Real.log (N / t) + 6) + t * (3 * (Real.log (N / t))^2 * (-(t⁻¹)) + 3 * (2 * (Real.log (N / t)) * (-(t⁻¹))) + 6 * (-(t⁻¹)) + 0)) t := by
    convert (hid'.mul hsum) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · ring
  convert hF using 1
  · ring_nf
    rw [mul_inv_cancel₀ (ne_of_gt ht)]
    ring

/-- ∫₂ᴺ log³(N/t) dt ≤ 6N. -/
lemma integral_log_cube_bound (N : ℕ) (hN : 2 ≤ N) :
    (∫ t in (2:ℝ)..(N:ℝ), (Real.log ((N:ℝ)/t))^3) ≤ 6 * (N:ℝ) := by
  have hNreal : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hNreal
  let F : ℝ → ℝ := fun s => s * ((Real.log ((N:ℝ)/s))^3 + 3 * (Real.log ((N:ℝ)/s))^2 + 6 * Real.log ((N:ℝ)/s) + 6)
  have hderiv : ∀ t ∈ Set.uIcc (2:ℝ) (N:ℝ), HasDerivAt F ((Real.log ((N:ℝ)/t))^3) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (2:ℝ) (N:ℝ) := by rwa [Set.uIcc_of_le hNreal] at ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht'.1
    have hNt : (N:ℝ)/t ≠ 0 := div_ne_zero (ne_of_gt hNpos) (ne_of_gt htpos)
    exact deriv_log3_antideriv (N:ℝ) t htpos hNt
  have hint : IntervalIntegrable (fun t => (Real.log ((N:ℝ)/t))^3) MeasureTheory.volume (2:ℝ) (N:ℝ) := by
    have hcont : ContinuousOn (fun t => (Real.log ((N:ℝ)/t))^3) (Set.uIcc (2:ℝ) (N:ℝ)) := by
      rw [Set.uIcc_of_le hNreal]
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1
      have hNt : (N:ℝ)/t ≠ 0 := div_ne_zero (ne_of_gt hNpos) (ne_of_gt htpos)
      have hcontAt : ContinuousAt (fun s : ℝ => (Real.log ((N:ℝ)/s))^3) t := by
        have hdiv : ContinuousAt (fun s : ℝ => (N:ℝ)/s) t := by
          refine ContinuousAt.div (f := fun _ : ℝ => (N:ℝ)) (g := fun s : ℝ => s) continuousAt_const continuousAt_id (ne_of_gt htpos)
        exact ((Real.continuousAt_log hNt).comp hdiv).pow 3
      exact hcontAt.continuousWithinAt
    exact hcont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := fun t => (Real.log ((N:ℝ)/t))^3) (a := (2:ℝ)) (b := (N:ℝ)) hderiv hint
  calc
    (∫ t in (2:ℝ)..(N:ℝ), (Real.log ((N:ℝ)/t))^3) = F (N:ℝ) - F (2:ℝ) := by
      rw [hFTC]
    _ = 6 * (N:ℝ) - F (2:ℝ) := by
      unfold F
      simp [Real.log_one]
      ring
    _ ≤ 6 * (N:ℝ) := by
      have hF2 : 0 ≤ F (2:ℝ) := by
        unfold F
        have hlog : 0 ≤ Real.log ((N:ℝ)/2) := Real.log_nonneg (by
          have hle : (1:ℝ) ≤ (N:ℝ)/2 := by nlinarith [hNreal]
          exact hle)
        have h : 0 ≤ (Real.log ((N:ℝ)/2))^3 + 3 * (Real.log ((N:ℝ)/2))^2 + 6 * Real.log ((N:ℝ)/2) + 6 := by positivity
        exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h
      linarith

/-- Derivative of F₄(t) = t·(log⁴(N/t)+4log³(N/t)+12log²(N/t)+24log(N/t)+24) is log⁴(N/t). -/
lemma deriv_log4_antideriv (N t : ℝ) (ht : 0 < t) (hNt : N / t ≠ 0) :
    HasDerivAt (fun s : ℝ => s * ((Real.log (N / s))^4 + 4 * (Real.log (N / s))^3 + 12 * (Real.log (N / s))^2 + 24 * Real.log (N / s) + 24))
      ((Real.log (N / t))^4) t := by
  have hlog : HasDerivAt (fun s : ℝ => Real.log (N / s)) (-(t⁻¹)) t := by
    exact deriv_log_div N t (ne_of_gt ht) hNt
  have h4 : HasDerivAt (fun s : ℝ => (Real.log (N / s))^4) (4 * (Real.log (N / t))^3 * (-(t⁻¹))) t := by
    convert ((hasDerivAt_pow 4 (Real.log (N / t))).comp t hlog) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · norm_num
  have h3 : HasDerivAt (fun s : ℝ => (Real.log (N / s))^3) (3 * (Real.log (N / t))^2 * (-(t⁻¹))) t := by
    convert ((hasDerivAt_pow 3 (Real.log (N / t))).comp t hlog) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · norm_num
  have h2 : HasDerivAt (fun s : ℝ => (Real.log (N / s))^2) (2 * (Real.log (N / t)) * (-(t⁻¹))) t := by
    convert ((hasDerivAt_pow 2 (Real.log (N / t))).comp t hlog) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · norm_num
  have h4m : HasDerivAt (fun s : ℝ => 4 * (Real.log (N / s))^3) (4 * (3 * (Real.log (N / t))^2 * (-(t⁻¹)))) t := by
    convert ((hasDerivAt_const t 4).mul h3) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · ring
  have h12m : HasDerivAt (fun s : ℝ => 12 * (Real.log (N / s))^2) (12 * (2 * (Real.log (N / t)) * (-(t⁻¹)))) t := by
    convert ((hasDerivAt_const t 12).mul h2) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · ring
  have h24m : HasDerivAt (fun s : ℝ => 24 * Real.log (N / s)) (24 * (-(t⁻¹))) t := by
    convert ((hasDerivAt_const t 24).mul hlog) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · ring
  have hsum : HasDerivAt (fun s : ℝ => (Real.log (N / s))^4 + 4 * (Real.log (N / s))^3 + 12 * (Real.log (N / s))^2 + 24 * Real.log (N / s) + 24) (4 * (Real.log (N / t))^3 * (-(t⁻¹)) + 4 * (3 * (Real.log (N / t))^2 * (-(t⁻¹))) + 12 * (2 * (Real.log (N / t)) * (-(t⁻¹))) + 24 * (-(t⁻¹)) + 0) t := by
    convert (h4.add (h4m.add (h12m.add (h24m.add (hasDerivAt_const t 24))))) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp; ring_nf
    · ring
  have hid' : HasDerivAt (fun s : ℝ => s) 1 t := by
    change HasDerivAt id 1 t
    exact hasDerivAt_id t
  have hF : HasDerivAt (fun s : ℝ => s * ((Real.log (N / s))^4 + 4 * (Real.log (N / s))^3 + 12 * (Real.log (N / s))^2 + 24 * Real.log (N / s) + 24)) (((Real.log (N / t))^4 + 4 * (Real.log (N / t))^3 + 12 * (Real.log (N / t))^2 + 24 * Real.log (N / t) + 24) + t * (4 * (Real.log (N / t))^3 * (-(t⁻¹)) + 4 * (3 * (Real.log (N / t))^2 * (-(t⁻¹))) + 12 * (2 * (Real.log (N / t)) * (-(t⁻¹))) + 24 * (-(t⁻¹)) + 0)) t := by
    convert (hid'.mul hsum) using 1
    · ext <;> rfl
    · ext <;> rfl
    · funext s; simp
    · ring
  convert hF using 1
  · ring_nf
    rw [mul_inv_cancel₀ (ne_of_gt ht)]
    ring

/-- ∫₂ᴺ log⁴(N/t) dt ≤ 24N. -/
lemma integral_log_four_bound (N : ℕ) (hN : 2 ≤ N) :
    (∫ t in (2:ℝ)..(N:ℝ), (Real.log ((N:ℝ)/t))^4) ≤ 24 * (N:ℝ) := by
  have hNreal : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hNreal
  let F : ℝ → ℝ := fun s => s * ((Real.log ((N:ℝ)/s))^4 + 4 * (Real.log ((N:ℝ)/s))^3 + 12 * (Real.log ((N:ℝ)/s))^2 + 24 * Real.log ((N:ℝ)/s) + 24)
  have hderiv : ∀ t ∈ Set.uIcc (2:ℝ) (N:ℝ), HasDerivAt F ((Real.log ((N:ℝ)/t))^4) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (2:ℝ) (N:ℝ) := by rwa [Set.uIcc_of_le hNreal] at ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht'.1
    have hNt : (N:ℝ)/t ≠ 0 := div_ne_zero (ne_of_gt hNpos) (ne_of_gt htpos)
    exact deriv_log4_antideriv (N:ℝ) t htpos hNt
  have hint : IntervalIntegrable (fun t => (Real.log ((N:ℝ)/t))^4) MeasureTheory.volume (2:ℝ) (N:ℝ) := by
    have hcont : ContinuousOn (fun t => (Real.log ((N:ℝ)/t))^4) (Set.uIcc (2:ℝ) (N:ℝ)) := by
      rw [Set.uIcc_of_le hNreal]
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1
      have hNt : (N:ℝ)/t ≠ 0 := div_ne_zero (ne_of_gt hNpos) (ne_of_gt htpos)
      have hcontAt : ContinuousAt (fun s : ℝ => (Real.log ((N:ℝ)/s))^4) t := by
        have hdiv : ContinuousAt (fun s : ℝ => (N:ℝ)/s) t := by
          refine ContinuousAt.div (f := fun _ : ℝ => (N:ℝ)) (g := fun s : ℝ => s) continuousAt_const continuousAt_id (ne_of_gt htpos)
        exact ((Real.continuousAt_log hNt).comp hdiv).pow 4
      exact hcontAt.continuousWithinAt
    exact hcont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := fun t => (Real.log ((N:ℝ)/t))^4) (a := (2:ℝ)) (b := (N:ℝ)) hderiv hint
  calc
    (∫ t in (2:ℝ)..(N:ℝ), (Real.log ((N:ℝ)/t))^4) = F (N:ℝ) - F (2:ℝ) := by
      rw [hFTC]
    _ = 24 * (N:ℝ) - F (2:ℝ) := by
      unfold F
      simp [Real.log_one]
      ring
    _ ≤ 24 * (N:ℝ) := by
      have hF2 : 0 ≤ F (2:ℝ) := by
        unfold F
        have hlog : 0 ≤ Real.log ((N:ℝ)/2) := Real.log_nonneg (by
          have hle : (1:ℝ) ≤ (N:ℝ)/2 := by nlinarith [hNreal]
          exact hle)
        have h : 0 ≤ (Real.log ((N:ℝ)/2))^4 + 4 * (Real.log ((N:ℝ)/2))^3 + 12 * (Real.log ((N:ℝ)/2))^2 + 24 * Real.log ((N:ℝ)/2) + 24 := by positivity
        exact mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h
      linarith

/-- ‖Φ₃‖ = ‖∫log³·e‖ ≤ ∫log³ ≤ 6N. -/
lemma Phi3_norm_bound (N : ℕ) (β : ℝ) (hN : 2 ≤ N) :
    ‖Phi N 3 β‖ ≤ 6 * (N : ℝ) := by
  unfold Phi
  have hNreal : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hNreal
  calc
    ‖∫ t in (2:ℝ)..(N:ℝ), (Real.log ((N:ℝ)/t))^3 * e (β * t)‖
        ≤ ∫ t in (2:ℝ)..(N:ℝ), ‖(Real.log ((N:ℝ)/t))^3 * e (β * t)‖ := by
      exact intervalIntegral.norm_integral_le_integral_norm (by exact_mod_cast hN : (2:ℝ) ≤ (N:ℝ))
    _ = ∫ t in (2:ℝ)..(N:ℝ), (Real.log ((N:ℝ)/t))^3 := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (2:ℝ) (N:ℝ) := by rwa [Set.uIcc_of_le hNreal] at ht
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht'.1
      have hlog : 0 ≤ Real.log ((N:ℝ)/t) := by
        rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt htpos)]
        exact sub_nonneg.mpr (Real.log_le_log htpos ht'.2)
      simp [norm_mul, norm_ofReal_abs, e_norm, abs_of_nonneg hlog]
    _ ≤ 6 * (N:ℝ) := integral_log_cube_bound N hN

/-- ‖∫₀² e‖ ≤ 2. -/
lemma integral_01_e_bound (β : ℝ) :
    ‖∫ t in (0:ℝ)..(2:ℝ), e (β * t)‖ ≤ 2 := by
  calc
    ‖∫ t in (0:ℝ)..(2:ℝ), e (β * t)‖
        ≤ ∫ t in (0:ℝ)..(2:ℝ), ‖e (β * t)‖ := by
      exact intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ (2:ℝ))
    _ = ∫ t in (0:ℝ)..(2:ℝ), (1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp [e_norm]
    _ = 2 := by norm_num

/-- ‖∫a⁴e/log‖ ≤ 24N/log2. -/
lemma integral_remainder_bound (N : ℕ) (β : ℝ) (hN : 2 ≤ N) :
    ‖∫ t in (2:ℝ)..(N:ℝ), ((Real.log ((N:ℝ)/t))^4 / Real.log t : ℝ) * e (β * t)‖
      ≤ 24 * (N : ℝ) / Real.log 2 := by
  have hNreal : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hNpos : (0:ℝ) < (N:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hNreal
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  calc
    ‖∫ t in (2:ℝ)..(N:ℝ), ((Real.log ((N:ℝ)/t))^4 / Real.log t : ℝ) * e (β * t)‖
        ≤ ∫ t in (2:ℝ)..(N:ℝ), ‖((Real.log ((N:ℝ)/t))^4 / Real.log t : ℝ) * e (β * t)‖ := by
      exact intervalIntegral.norm_integral_le_integral_norm (by exact_mod_cast hN : (2:ℝ) ≤ (N:ℝ))
    _ = ∫ t in (2:ℝ)..(N:ℝ), (Real.log ((N:ℝ)/t))^4 / Real.log t := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ Set.Icc (2:ℝ) (N:ℝ) := by rwa [Set.uIcc_of_le hNreal] at ht
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht'.1
      have hlogpos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) ht'.1)
      have hlog : 0 ≤ Real.log ((N:ℝ)/t) := by
        rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt htpos)]
        exact sub_nonneg.mpr (Real.log_le_log htpos ht'.2)
      simp [norm_mul, norm_ofReal_abs, e_norm, abs_of_nonneg hlog, abs_of_nonneg (le_of_lt hlogpos)]
    _ ≤ ∫ t in (2:ℝ)..(N:ℝ), (Real.log ((N:ℝ)/t))^4 / Real.log 2 := by
      have hlog' : ContinuousOn (fun t : ℝ => Real.log ((N:ℝ)/t)) (Set.uIcc (2:ℝ) (N:ℝ)) := by
        rw [Set.uIcc_of_le hNreal]
        refine Real.continuousOn_log.comp ?_ ?_
        · exact continuousOn_const.div continuousOn_id (by
            intro t ht
            exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1))
        · intro t ht
          exact Set.mem_compl_singleton_iff.mpr (div_ne_zero (ne_of_gt hNpos) (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1)))
      have hlogc : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc (2:ℝ) (N:ℝ)) := by
        rw [Set.uIcc_of_le hNreal]
        exact Real.continuousOn_log.mono (by
          intro t ht
          exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1)))
      have hf : IntervalIntegrable (fun t : ℝ => (Real.log ((N:ℝ)/t))^4 / Real.log t) MeasureTheory.volume 2 N := by
        exact ((hlog'.pow 4).div hlogc (by
          intro t ht
          have ht2 : 2 ≤ t := by rw [Set.uIcc_of_le hNreal] at ht; exact ht.1
          have ht1 : (1:ℝ) < t := by nlinarith [ht2]
          exact ne_of_gt (Real.log_pos ht1))).intervalIntegrable
      have hg : IntervalIntegrable (fun t : ℝ => (Real.log ((N:ℝ)/t))^4 / Real.log 2) MeasureTheory.volume 2 N := by
        rw [show (fun t : ℝ => (Real.log ((N:ℝ)/t))^4 / Real.log 2) = fun t => (Real.log ((N:ℝ)/t))^4 * (Real.log 2)⁻¹ from by
          funext t
          exact div_eq_mul_inv ((Real.log ((N:ℝ)/t))^4) (Real.log 2)]
        exact ((hlog'.pow 4).mul continuousOn_const).intervalIntegrable
      refine intervalIntegral.integral_mono_on hNreal hf hg ?_
      · intro t ht
        have ht' : t ∈ Set.Icc (2:ℝ) (N:ℝ) := ht
        have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht'.1
        have hlogpos : 0 < Real.log t := Real.log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) ht'.1)
        have hlog2_le : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num : (0:ℝ) < 2) ht'.1
        have hlog : 0 ≤ Real.log ((N:ℝ)/t) := by
          rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt htpos)]
          exact sub_nonneg.mpr (Real.log_le_log htpos ht'.2)
        have hpow : 0 ≤ (Real.log ((N:ℝ)/t))^4 := pow_nonneg hlog 4
        have hinv : (Real.log t)⁻¹ ≤ (Real.log 2)⁻¹ := by
          simpa [one_div] using one_div_le_one_div_of_le hlog2pos hlog2_le
        rw [div_eq_mul_inv ((Real.log ((N:ℝ)/t))^4) (Real.log t), div_eq_mul_inv ((Real.log ((N:ℝ)/t))^4) (Real.log 2)]
        exact mul_le_mul_of_nonneg_left hinv hpow
    _ = (1 / Real.log 2) * ∫ t in (2:ℝ)..(N:ℝ), (Real.log ((N:ℝ)/t))^4 := by
      rw [show (fun t : ℝ => (Real.log ((N:ℝ)/t))^4 / Real.log 2) = fun t => (1 / Real.log 2) * (Real.log ((N:ℝ)/t))^4 from by funext t; ring]
      rw [intervalIntegral.integral_const_mul]
    _ ≤ 24 * (N:ℝ) / Real.log 2 := by
      calc
        (1 / Real.log 2) * ∫ t in (2:ℝ)..(N:ℝ), (Real.log ((N:ℝ)/t))^4
            ≤ (1 / Real.log 2) * (24 * (N:ℝ)) := by
              exact mul_le_mul_of_nonneg_left (integral_log_four_bound N hN) (le_of_lt (by positivity : 0 < 1 / Real.log 2))
        _ = 24 * (N:ℝ) / Real.log 2 := by ring

/-- Geometric error bound: ‖∫e/log − (v/L+Φ₁/L²+Φ₂/L³)‖ ≤ 41N/L⁴ + 2/L. -/
lemma geometric_error_bound (N : ℕ) (β : ℝ) (hN : 2 ≤ N) :
    ‖(∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t))
        - (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)‖
      ≤ 41 * (N : ℝ) / (logN N)^4 + 2 / (logN N) := by
  have hN1 : 1 < N := by omega
  have hNreal : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hLpos : 0 < logN N := logN_pos N hN1
  have hecont : Continuous (fun t : ℝ => e (β * t)) := e_continuous.comp (continuous_const.mul continuous_id)
  have hPhi0 : (∫ t in (2:ℝ)..(N:ℝ), e (β * t)) = v N β - (∫ t in (0:ℝ)..(2:ℝ), e (β * t)) := by
    unfold v
    have h : (∫ t in (0:ℝ)..(2:ℝ), e (β * t)) + (∫ t in (2:ℝ)..(N:ℝ), e (β * t)) = (∫ t in (0:ℝ)..(N:ℝ), e (β * t)) := by
      exact intervalIntegral.integral_add_adjacent_intervals (hecont.intervalIntegrable 0 2) (hecont.intervalIntegrable 2 N)
    rw [← h]
    ring
  have hnorm4 : ‖(1 / (logN N : ℂ)^4)‖ = 1 / (logN N)^4 := by
    rw [norm_div, norm_one, norm_pow, norm_ofReal_abs, abs_of_nonneg (le_of_lt hLpos)]
  have hnorm1 : ‖(1 / (logN N : ℂ))‖ = 1 / logN N := by
    rw [norm_div, norm_one, norm_ofReal_abs, abs_of_nonneg (le_of_lt hLpos)]
  have hsplit :
      (∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t))
        - (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)
      = (-(1 / (logN N : ℂ)) * (∫ t in (0:ℝ)..(2:ℝ), e (β * t))
          + (1 / (logN N : ℂ)^4) * Phi N 3 β)
        + (1 / (logN N : ℂ)^4) * (∫ t in (2:ℝ)..(N:ℝ), ((Real.log ((N:ℝ)/t))^4 / Real.log t : ℝ) * e (β * t)) := by
    rw [geometric_expansion N β hN, hPhi0]
    ring_nf
  calc
    ‖(∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t))
        - (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)‖
        = ‖(-(1 / (logN N : ℂ)) * (∫ t in (0:ℝ)..(2:ℝ), e (β * t))
            + (1 / (logN N : ℂ)^4) * Phi N 3 β)
          + (1 / (logN N : ℂ)^4) * (∫ t in (2:ℝ)..(N:ℝ), ((Real.log ((N:ℝ)/t))^4 / Real.log t : ℝ) * e (β * t))‖ := by rw [hsplit]
    _ ≤ ‖-(1 / (logN N : ℂ)) * (∫ t in (0:ℝ)..(2:ℝ), e (β * t))
            + (1 / (logN N : ℂ)^4) * Phi N 3 β‖
        + ‖(1 / (logN N : ℂ)^4) * (∫ t in (2:ℝ)..(N:ℝ), ((Real.log ((N:ℝ)/t))^4 / Real.log t : ℝ) * e (β * t))‖ := by
      exact norm_add_le _ _
    _ ≤ (‖-(1 / (logN N : ℂ)) * (∫ t in (0:ℝ)..(2:ℝ), e (β * t))‖
          + ‖(1 / (logN N : ℂ)^4) * Phi N 3 β‖)
        + ‖(1 / (logN N : ℂ)^4) * (∫ t in (2:ℝ)..(N:ℝ), ((Real.log ((N:ℝ)/t))^4 / Real.log t : ℝ) * e (β * t))‖ := by
      gcongr
      exact norm_add_le _ _
    _ = (1 / logN N) * ‖(∫ t in (0:ℝ)..(2:ℝ), e (β * t))‖
          + (1 / (logN N)^4) * ‖Phi N 3 β‖
          + (1 / (logN N)^4) * ‖(∫ t in (2:ℝ)..(N:ℝ), ((Real.log ((N:ℝ)/t))^4 / Real.log t : ℝ) * e (β * t))‖ := by
      simp only [norm_mul, norm_neg, hnorm4, hnorm1]
    _ ≤ (1 / logN N) * 2
          + (1 / (logN N)^4) * (6 * (N : ℝ))
          + (1 / (logN N)^4) * (24 * (N : ℝ) / Real.log 2) := by
      gcongr
      · exact integral_01_e_bound β
      · exact Phi3_norm_bound N β hN
      · exact integral_remainder_bound N β hN
    _ ≤ 41 * (N : ℝ) / (logN N)^4 + 2 / (logN N) := by
      have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
      have hlog2' : (24:ℝ) ≤ 35 * Real.log 2 := by nlinarith [Real.log_two_gt_d9]
      have hL4 : 0 < (logN N)^4 := by positivity
      have hNnonneg : (0:ℝ) ≤ (N:ℝ) := by positivity
      field_simp
      nlinarith [hlog2', hlog2pos, hLpos, hL4, hNnonneg]


lemma pi_li_error_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ x₀ : ℝ, ∀ N : ℕ, x₀ ≤ (N:ℝ) →
      |(∑ n ∈ Finset.range (N + 1), (if n.Prime then (1:ℝ) else 0)) - li (N:ℝ)|
        ≤ C * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
  rcases chebyshevPsi_le_const_mul with ⟨C₁, hC₁, hψle⟩
  rcases thetaError_bound with ⟨Cθ, cθ, hCθ, hcθ, xθ, hθ⟩
  rcases theta_log_quotient_bound with ⟨Cq, cq, hCq, hcq, xq, hq⟩
  let c : ℝ := min cq (cθ / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  let C : ℝ := 1 + 10 * (C₁ + 1) + Cq + Cθ + 2 / Real.log 2
  have hC : 0 < C := by dsimp [C]; positivity
  rcases sqrt_le_N_exp c hc with ⟨xs, hsqrt⟩
  refine ⟨C, c, hC, hc, max (max xq (max (xθ ^ 2) 16)) (max xs ((2 / Real.log 2) ^ 2)), ?_⟩
  intro N hNx
  have hxq : xq ≤ (N:ℝ) := le_trans (le_max_left xq _) (le_trans (le_max_left _ _) hNx)
  have hxθsq : xθ ^ 2 ≤ (N:ℝ) := le_trans (le_max_left (xθ ^ 2) 16) (le_trans (le_max_right xq (max (xθ ^ 2) 16)) (le_trans (le_max_left _ _) hNx))
  have hN16real : (16:ℝ) ≤ (N:ℝ) := le_trans (le_max_right (xθ ^ 2) 16) (le_trans (le_max_right xq (max (xθ ^ 2) 16)) (le_trans (le_max_left _ _) hNx))
  have hN16' : 16 ≤ N := by exact_mod_cast hN16real
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hsqrtN : Real.sqrt (N:ℝ) ≤ (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := hsqrt (N:ℝ) (le_trans (le_max_left xs ((2 / Real.log 2) ^ 2)) (le_trans (le_max_right _ _) hNx))
  have hsqrt_ge2 : (2:ℝ) ≤ Real.sqrt (N:ℝ) := by
    have h2r : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 from by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2r]
    exact Real.sqrt_le_sqrt (by linarith : (4:ℝ) ≤ (N:ℝ))
  have hsqrt_ge4 : (4:ℝ) ≤ Real.sqrt (N:ℝ) := by
    have h4 : Real.sqrt 16 = 4 := by rw [show (16:ℝ) = 4^2 from by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4]
    exact Real.sqrt_le_sqrt hN16real
  have hsqrt_le_N : Real.sqrt (N:ℝ) ≤ (N:ℝ) := by
    have h1 : Real.sqrt (N:ℝ) ≤ Real.sqrt ((N:ℝ) * (N:ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
    simpa [Real.sqrt_mul_self (le_of_lt hNpos)] using h1
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h2logpos : 0 < 2 / Real.log 2 := div_pos (by norm_num : (0:ℝ) < 2) hlog2pos
  have h2log_le_sqrt : 2 / Real.log 2 ≤ Real.sqrt (N:ℝ) := by
    rw [show 2 / Real.log 2 = Real.sqrt ((2 / Real.log 2) ^ 2) from by
      rw [Real.sqrt_sq (le_of_lt h2logpos)]]
    exact Real.sqrt_le_sqrt (le_trans (le_max_right xs ((2 / Real.log 2) ^ 2)) (le_trans (le_max_right _ _) hNx))
  have hfirst : |(chebyshevTheta (N:ℝ) - (N:ℝ)) / Real.log (N:ℝ)| ≤ Cq * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
    have hq' := hq N hxq
    have hmono : Real.exp (-cq * Real.sqrt (Real.log (N:ℝ))) ≤ Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hle : c ≤ cq := min_le_left cq (cθ / 2)
      have hneg : -(cq * Real.sqrt (Real.log (N:ℝ))) ≤ -(c * Real.sqrt (Real.log (N:ℝ))) := by
        apply neg_le_neg
        exact mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
      simpa [mul_assoc] using hneg
    exact le_trans hq' (mul_le_mul_of_nonneg_left hmono (mul_nonneg (le_of_lt hCq) (le_of_lt hNpos)))
  have hhigh : |∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)|
      ≤ Cθ * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
    have hh := theta_error_high_block N Cθ cθ xθ hCθ hcθ hθ hN16' hxθsq
    have hmono : Real.exp (-cθ * Real.sqrt (Real.log (N:ℝ) / 2)) ≤ Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
      apply exp_mono_sqrt_half (Real.log (N:ℝ)) cθ c hcθ
      · exact Real.log_pos (by linarith [hN16real])
      · exact min_le_right cq (cθ / 2)
    exact le_trans hh (mul_le_mul_of_nonneg_left hmono (mul_nonneg (le_of_lt hCθ) (le_of_lt hNpos)))
  have hlow : |∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), (chebyshevTheta t - t) / (t * (Real.log t)^2)| ≤ 10 * (C₁ + 1) * Real.sqrt (N:ℝ) :=
    theta_error_low_block N C₁ hC₁ hψle hN16'
  have hx2 : (2:ℝ) ≤ (N:ℝ) := (by norm_num : (2:ℝ) ≤ 16).trans hN16real
  have hint_low : IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t)^2)) MeasureTheory.volume 2 (Real.sqrt (N:ℝ)) := by
    have hg1 : ContinuousOn (fun t : ℝ => 1 / (t * (Real.log t)^2)) (Set.uIcc (2:ℝ) (Real.sqrt (N:ℝ))) := by
      rw [Set.uIcc_of_le hsqrt_ge2]
      exact one_div_t_log_sq_continuousOn (Real.sqrt (N:ℝ)) hsqrt_ge2
    have hg2 : ContinuousOn (fun t : ℝ => 1 / (Real.log t)^2) (Set.uIcc (2:ℝ) (Real.sqrt (N:ℝ))) := by
      rw [Set.uIcc_of_le hsqrt_ge2]
      exact one_div_log_sq_continuousOn (Real.sqrt (N:ℝ)) hsqrt_ge2
    have h1 : IntervalIntegrable (fun t : ℝ => chebyshevTheta t / (t * (Real.log t)^2)) MeasureTheory.volume 2 (Real.sqrt (N:ℝ)) := by
      simpa [div_eq_mul_inv, mul_inv_rev] using (theta_g_intervalIntegrable_R 2 (Real.sqrt (N:ℝ)) (fun t => 1 / (t * (Real.log t)^2)) hg1)
    have h2 : IntervalIntegrable (fun t : ℝ => t / (t * (Real.log t)^2)) MeasureTheory.volume 2 (Real.sqrt (N:ℝ)) := by
      rw [show (fun t : ℝ => t / (t * (Real.log t)^2)) = fun t => 1 / (Real.log t)^2 from by
        funext t
        by_cases ht : t = 0
        · simp [ht]
        · field_simp [ht]]
      exact hg2.intervalIntegrable
    simpa [sub_div] using h1.sub h2
  have hint_high : IntervalIntegrable (fun t : ℝ => (chebyshevTheta t - t) / (t * (Real.log t)^2)) MeasureTheory.volume (Real.sqrt (N:ℝ)) N := by
    have hg1 : ContinuousOn (fun t : ℝ => 1 / (t * (Real.log t)^2)) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) := by
      rw [Set.uIcc_of_le hsqrt_le_N]
      exact (one_div_t_log_sq_continuousOn (N:ℝ) hx2).mono (by
        intro t ht
        exact ⟨le_trans (by norm_num : (2:ℝ) ≤ 4) (le_trans hsqrt_ge4 ht.1), ht.2⟩)
    have hg2 : ContinuousOn (fun t : ℝ => 1 / (Real.log t)^2) (Set.uIcc (Real.sqrt (N:ℝ)) (N:ℝ)) := by
      rw [Set.uIcc_of_le hsqrt_le_N]
      exact (one_div_log_sq_continuousOn (N:ℝ) hx2).mono (by
        intro t ht
        exact ⟨le_trans (by norm_num : (2:ℝ) ≤ 4) (le_trans hsqrt_ge4 ht.1), ht.2⟩)
    have h1 : IntervalIntegrable (fun t : ℝ => chebyshevTheta t / (t * (Real.log t)^2)) MeasureTheory.volume (Real.sqrt (N:ℝ)) N := by
      simpa [div_eq_mul_inv, mul_inv_rev] using (theta_g_intervalIntegrable_R (Real.sqrt (N:ℝ)) N (fun t => 1 / (t * (Real.log t)^2)) hg1)
    have h2 : IntervalIntegrable (fun t : ℝ => t / (t * (Real.log t)^2)) MeasureTheory.volume (Real.sqrt (N:ℝ)) N := by
      rw [show (fun t : ℝ => t / (t * (Real.log t)^2)) = fun t => 1 / (Real.log t)^2 from by
        funext t
        by_cases ht : t = 0
        · simp [ht]
        · field_simp [ht]]
      exact hg2.intervalIntegrable
    simpa [sub_div] using h1.sub h2
  have hintegral : |∫ t in (2:ℝ)..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)|
      ≤ (1 + 10 * (C₁ + 1) + Cθ) * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
    have hsplit : (∫ t in (2:ℝ)..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)) =
        (∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), (chebyshevTheta t - t) / (t * (Real.log t)^2)) +
        (∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)) := by
      exact (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) hint_low hint_high).symm
    calc
      |∫ t in (2:ℝ)..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)|
          = |(∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), (chebyshevTheta t - t) / (t * (Real.log t)^2)) + (∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2))| := by
            exact congrArg (fun x : ℝ => |x|) hsplit
      _ ≤ |∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), (chebyshevTheta t - t) / (t * (Real.log t)^2)| + |∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)| := by
        exact abs_add_le (α := ℝ) (∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), (chebyshevTheta t - t) / (t * (Real.log t)^2)) (∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2))
      _ ≤ 10 * (C₁ + 1) * Real.sqrt (N:ℝ) + Cθ * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
        exact add_le_add hlow hhigh
      _ ≤ (1 + 10 * (C₁ + 1) + Cθ) * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
        have hsqrtle : 10 * (C₁ + 1) * Real.sqrt (N:ℝ) ≤ 10 * (C₁ + 1) * ((N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ)))) := by
          apply mul_le_mul_of_nonneg_left hsqrtN (by positivity)
        have hne : 0 ≤ (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := mul_nonneg (le_of_lt hNpos) (Real.exp_nonneg _)
        nlinarith [hsqrtle, hne]
  have hexact := pi_li_error_exact N hN2
  have hmain : |(∑ n ∈ Finset.range (N + 1), (if n.Prime then (1:ℝ) else 0)) - li (N:ℝ)| ≤ C * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
    rw [hexact]
    calc
      |(chebyshevTheta (N:ℝ) - (N:ℝ)) / Real.log N + (∫ t in (2:ℝ)..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)) + 2 / Real.log 2|
          ≤ |(chebyshevTheta (N:ℝ) - (N:ℝ)) / Real.log N| + |∫ t in (2:ℝ)..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)| + |2 / Real.log 2| := by
            let a : ℝ := (chebyshevTheta (N:ℝ) - (N:ℝ)) / Real.log N
            let b : ℝ := ∫ t in (2:ℝ)..(N:ℝ), (chebyshevTheta t - t) / (t * (Real.log t)^2)
            have hab : |a + b| ≤ |a| + |b| := abs_add_le (α := ℝ) a b
            have habc : |a + b + 2 / Real.log 2| ≤ |a + b| + |2 / Real.log 2| := abs_add_le (α := ℝ) (a + b) (2 / Real.log 2)
            nlinarith [hab, habc]
      _ ≤ Cq * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) + (1 + 10 * (C₁ + 1) + Cθ) * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) + 2 / Real.log 2 := by
        exact add_le_add (add_le_add hfirst hintegral) (by rw [abs_of_pos h2logpos])
      _ ≤ C * (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
        dsimp [C]
        have hNne : 1 ≤ (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := by
          have hsqrt1 : 1 ≤ Real.sqrt (N:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 4) hsqrt_ge4
          exact le_trans hsqrt1 (by nlinarith [hsqrtN])
        have hne : 0 ≤ (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ))) := mul_nonneg (le_of_lt hNpos) (Real.exp_nonneg _)
        have h2log : 2 / Real.log 2 ≤ (2 / Real.log 2) * ((N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ)))) := by
          simpa using (mul_le_mul_of_nonneg_left hNne (le_of_lt h2logpos))
        nlinarith [h2log, hne]
  exact hmain


/-- `∫₂^N t·e^{−c√log t} ≤ 2·N²·e^{−c√(L/2)}`. -/
lemma integral_t_exp_neg_sqrt_log (c : ℝ) (hc : 0 < c) :
    ∃ C x₀ : ℝ, 0 < C ∧ ∀ N : ℕ, x₀ ≤ (N:ℝ) →
      ∫ t in (2:ℝ)..(N:ℝ), t * Real.exp (-c * Real.sqrt (Real.log t)) ≤ C * (N:ℝ)^2 * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
  refine ⟨2, max 100 (Real.exp (c ^ 2)), by positivity, ?_⟩
  intro N hNx
  have hN100 : (100:ℝ) ≤ (N:ℝ) := le_trans (le_max_left 100 (Real.exp (c ^ 2))) hNx
  have hNexp : Real.exp (c ^ 2) ≤ (N:ℝ) := le_trans (le_max_right 100 (Real.exp (c ^ 2))) hNx
  have hNpos : (0:ℝ) < (N:ℝ) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 100) hN100
  have hNreal2 : (2:ℝ) ≤ (N:ℝ) := le_trans (by norm_num : (2:ℝ) ≤ 100) hN100
  have hNreal4 : (4:ℝ) ≤ (N:ℝ) := le_trans (by norm_num : (4:ℝ) ≤ 100) hN100
  have hsqrt_ge2 : (2:ℝ) ≤ Real.sqrt (N:ℝ) := by
    have h2r : Real.sqrt 4 = 2 := by rw [show (4:ℝ) = 2^2 from by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2r]
    exact Real.sqrt_le_sqrt hNreal4
  have hsqrt_le_N : Real.sqrt (N:ℝ) ≤ (N:ℝ) := by
    have h1 : Real.sqrt (N:ℝ) ≤ Real.sqrt ((N:ℝ) * (N:ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
    simpa [Real.sqrt_mul_self (le_of_lt hNpos)] using h1
  have hlogc : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc (2:ℝ) (N:ℝ)) := by
    rw [Set.uIcc_of_le hNreal2]
    exact Real.continuousOn_log.mono (by
      intro t ht
      exact Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1)))
  have hcont : ContinuousOn (fun t : ℝ => t * Real.exp (-c * Real.sqrt (Real.log t))) (Set.uIcc (2:ℝ) (N:ℝ)) := by
    have hsqrtc : ContinuousOn (fun t : ℝ => Real.sqrt (Real.log t)) (Set.uIcc (2:ℝ) (N:ℝ)) :=
      Real.continuous_sqrt.comp_continuousOn hlogc
    have hexpc : ContinuousOn (fun t : ℝ => Real.exp (-c * Real.sqrt (Real.log t))) (Set.uIcc (2:ℝ) (N:ℝ)) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hsqrtc)
    exact ContinuousOn.mul continuousOn_id hexpc
  have hint : IntervalIntegrable (fun t : ℝ => t * Real.exp (-c * Real.sqrt (Real.log t))) MeasureTheory.volume 2 N := hcont.intervalIntegrable
  have hint_low : IntervalIntegrable (fun t : ℝ => t * Real.exp (-c * Real.sqrt (Real.log t))) MeasureTheory.volume 2 (Real.sqrt (N:ℝ)) := hint.mono_set (by intro x hx; simp only [Set.uIcc_of_le hsqrt_ge2, Set.uIcc_of_le hNreal2, Set.mem_Icc] at hx ⊢; exact ⟨hx.1, le_trans hx.2 hsqrt_le_N⟩)
  have hint_high : IntervalIntegrable (fun t : ℝ => t * Real.exp (-c * Real.sqrt (Real.log t))) MeasureTheory.volume (Real.sqrt (N:ℝ)) N := hint.mono_set (by intro x hx; simp only [Set.uIcc_of_le hsqrt_le_N, Set.uIcc_of_le hNreal2, Set.mem_Icc] at hx ⊢; exact ⟨le_trans hsqrt_ge2 hx.1, hx.2⟩)
  have hsplit : (∫ t in (2:ℝ)..(N:ℝ), t * Real.exp (-c * Real.sqrt (Real.log t))) =
      (∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), t * Real.exp (-c * Real.sqrt (Real.log t))) +
      (∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), t * Real.exp (-c * Real.sqrt (Real.log t))) := by
    exact (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) hint_low hint_high).symm
  have hlow : ∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), t * Real.exp (-c * Real.sqrt (Real.log t)) ≤ (N:ℝ) / 2 := by
    have hpoint : ∀ t ∈ Set.Icc (2:ℝ) (Real.sqrt (N:ℝ)), t * Real.exp (-c * Real.sqrt (Real.log t)) ≤ t := by
      intro t ht
      have hexp : Real.exp (-c * Real.sqrt (Real.log t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        simpa [neg_mul] using (neg_nonpos.mpr (mul_nonneg (le_of_lt hc) (Real.sqrt_nonneg _)))
      simpa using (mul_le_mul_of_nonneg_left hexp (le_of_lt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ht.1)))
    calc
      ∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), t * Real.exp (-c * Real.sqrt (Real.log t))
          ≤ ∫ t in (2:ℝ)..(Real.sqrt (N:ℝ)), t := by
            exact intervalIntegral.integral_mono_on hsqrt_ge2 hint_low continuousOn_id.intervalIntegrable hpoint
      _ = ((Real.sqrt (N:ℝ)) ^ 2 - 2 ^ 2) / 2 := by rw [integral_id]
      _ = ((N:ℝ) - 4) / 2 := by rw [Real.sq_sqrt (le_of_lt hNpos)]; ring_nf
      _ ≤ (N:ℝ) / 2 := by linarith
  have hhigh : ∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), t * Real.exp (-c * Real.sqrt (Real.log t)) ≤ (N:ℝ)^2 * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
    have hpoint : ∀ t ∈ Set.Icc (Real.sqrt (N:ℝ)) (N:ℝ), t * Real.exp (-c * Real.sqrt (Real.log t)) ≤ (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
      intro t ht
      have htle : t ≤ (N:ℝ) := ht.2
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_trans hsqrt_ge2 ht.1)
      have hexp : Real.exp (-c * Real.sqrt (Real.log t)) ≤ Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
        apply Real.exp_le_exp.mpr
        have hlogt : Real.log (N:ℝ) / 2 ≤ Real.log t := by
          have h1 : Real.log (Real.sqrt (N:ℝ)) ≤ Real.log t := Real.log_le_log (by linarith [hsqrt_ge2, ht.1]) ht.1
          rw [Real.log_sqrt (le_of_lt hNpos)] at h1
          linarith
        have hsqrt : Real.sqrt (Real.log (N:ℝ) / 2) ≤ Real.sqrt (Real.log t) := Real.sqrt_le_sqrt hlogt
        have hcmul := mul_le_mul_of_nonneg_left hsqrt (le_of_lt hc)
        simpa [neg_mul] using (neg_le_neg hcmul)
      exact mul_le_mul htle hexp (le_of_lt (Real.exp_pos _)) (le_of_lt hNpos)
    calc
      ∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), t * Real.exp (-c * Real.sqrt (Real.log t))
          ≤ ∫ t in (Real.sqrt (N:ℝ))..(N:ℝ), (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
            exact intervalIntegral.integral_mono_on hsqrt_le_N hint_high intervalIntegrable_const hpoint
      _ = (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) * ((N:ℝ) - Real.sqrt (N:ℝ)) := by rw [intervalIntegral.integral_const]; ring
      _ ≤ (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) * (N:ℝ) := by
        apply mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (N:ℝ)]) (by positivity)
      _ = (N:ℝ)^2 * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by ring
  have hne : (N:ℝ) / 2 ≤ (N:ℝ)^2 * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
    have hne1 : 1 ≤ (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
      have hlogN : c ^ 2 ≤ Real.log (N:ℝ) := by
        have hlog := Real.log_le_log (Real.exp_pos _) hNexp
        rwa [Real.log_exp] at hlog
      have hlogpos : 0 < Real.log (N:ℝ) := lt_of_lt_of_le (by nlinarith [sq_nonneg c, hc] : 0 < c ^ 2) hlogN
      have hsqrtle : c * Real.sqrt (Real.log (N:ℝ) / 2) ≤ Real.log (N:ℝ) := by
        have hlogdivpos : 0 < Real.log (N:ℝ) / 2 := div_pos hlogpos (by norm_num : (0:ℝ) < 2)
        have hsq : (c * Real.sqrt (Real.log (N:ℝ) / 2)) ^ 2 ≤ (Real.log (N:ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hlogdivpos)]
          nlinarith [hlogN, mul_le_mul_of_nonneg_right hlogN (le_of_lt hlogpos)]
        have habs : |c * Real.sqrt (Real.log (N:ℝ) / 2)| ≤ |Real.log (N:ℝ)| := sq_le_sq.mp hsq
        have hnonneg : 0 ≤ c * Real.sqrt (Real.log (N:ℝ) / 2) := mul_nonneg (le_of_lt hc) (Real.sqrt_nonneg _)
        have hsqrtdiv_nn : 0 ≤ Real.sqrt (Real.log (N:ℝ)) / Real.sqrt 2 := div_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)))
        simpa [abs_mul, abs_of_nonneg (le_of_lt hc), abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (le_of_lt hlogpos), abs_of_nonneg hsqrtdiv_nn, Real.sqrt_div (le_of_lt hlogpos) 2] using habs
      have hNle : Real.exp (c * Real.sqrt (Real.log (N:ℝ) / 2)) ≤ (N:ℝ) := by
        calc
          Real.exp (c * Real.sqrt (Real.log (N:ℝ) / 2)) ≤ Real.exp (Real.log (N:ℝ)) := Real.exp_le_exp.mpr hsqrtle
          _ = (N:ℝ) := Real.exp_log hNpos
      have h1 : (1:ℝ) ≤ Real.exp (c * Real.sqrt (Real.log (N:ℝ) / 2)) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
        rw [← Real.exp_add, show c * Real.sqrt (Real.log (N:ℝ) / 2) + -c * Real.sqrt (Real.log (N:ℝ) / 2) = 0 from by ring, Real.exp_zero]
      have h2 : Real.exp (c * Real.sqrt (Real.log (N:ℝ) / 2)) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) ≤ (N:ℝ) * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
        exact mul_le_mul_of_nonneg_right hNle (le_of_lt (Real.exp_pos (-c * Real.sqrt (Real.log (N:ℝ) / 2))))
      exact le_trans h1 h2
    nlinarith [hne1, hNpos, Real.exp_nonneg (-c * Real.sqrt (Real.log (N:ℝ) / 2))]
  have htotal : ∫ t in (2:ℝ)..(N:ℝ), t * Real.exp (-c * Real.sqrt (Real.log t)) ≤ 2 * (N:ℝ)^2 * Real.exp (-c * Real.sqrt (Real.log (N:ℝ) / 2)) := by
    rw [hsplit]
    nlinarith [hlow, hhigh, hne, mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg (sq_nonneg (N:ℝ)) (Real.exp_nonneg (-c * Real.sqrt (Real.log (N:ℝ) / 2))))]
  exact htotal


/-- primeCount (N:ℝ) = ∑_{m≤N} [m prime]. -/
lemma primeCount_eq_sum (N : ℕ) : primeCount (N:ℝ) = ∑ m ∈ Finset.range (N+1), (if m.Prime then (1:ℝ) else 0) := by
  unfold primeCount
  have hfloor : ⌊(N:ℝ)⌋₊ = N := by exact Nat.floor_natCast N
  rw [hfloor]
  have hfilter : ((Finset.range (N+1)).filter (fun m : ℕ => Nat.Prime m ∧ (m:ℝ) ≤ (N:ℝ))) = (Finset.range (N+1)).filter (fun m : ℕ => Nat.Prime m) := by
    apply Finset.filter_congr
    intro m hm
    have hmle : (m:ℝ) ≤ (N:ℝ) := by
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact_mod_cast hmN
    simp [hmle]
  rw [hfilter]
  rw [Finset.card_eq_sum_ones]
  rw [Finset.sum_filter]
  simp


/-- li(n+1) − li(n) ≤ 1/log n(n ≥ 2). -/
lemma li_increment_bound (n : ℕ) (hn : 2 ≤ n) :
    li ((n:ℝ) + 1) - li (n:ℝ) ≤ 1 / Real.log (n:ℝ) := by
  have hn2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hnn : (n:ℝ) ≤ (n:ℝ) + 1 := by linarith
  have hn1 : (2:ℝ) ≤ (n:ℝ) + 1 := le_trans hn2 hnn
  have hcont : ContinuousOn (fun t => 1 / Real.log t) (Set.uIcc (n:ℝ) ((n:ℝ)+1)) := by
    exact (one_div_log_continuousOn ((n:ℝ)+1) hn1).mono (by
      intro t ht
      rw [Set.uIcc_of_le hn1]
      rw [Set.uIcc_of_le hnn] at ht
      exact ⟨le_trans hn2 ht.1, ht.2⟩)
  have hint : IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume (n:ℝ) ((n:ℝ)+1) := hcont.intervalIntegrable
  have hpoint : ∀ t ∈ Set.Icc (n:ℝ) ((n:ℝ)+1), 1 / Real.log t ≤ 1 / Real.log (n:ℝ) := by
    intro t ht
    have hlog : Real.log (n:ℝ) ≤ Real.log t := Real.log_le_log (by linarith [hn2]) ht.1
    have hlogposn : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith [hn2] : (1:ℝ) < (n:ℝ))
    exact one_div_le_one_div_of_le hlogposn hlog
  calc
    li ((n:ℝ) + 1) - li (n:ℝ) = ∫ t in (n:ℝ)..((n:ℝ)+1), 1 / Real.log t := by
      unfold li
      have hint2 : IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume 2 (n:ℝ) := (one_div_log_continuousOn (n:ℝ) hn2).intervalIntegrable
      have hint3 : IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume 2 ((n:ℝ)+1) := (one_div_log_continuousOn ((n:ℝ)+1) hn1).intervalIntegrable
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) hint2 hint
      rw [← h]
      ring
    _ ≤ ∫ t in (n:ℝ)..((n:ℝ)+1), 1 / Real.log (n:ℝ) := by
      exact intervalIntegral.integral_mono_on hnn hint intervalIntegrable_const hpoint
    _ = 1 / Real.log (n:ℝ) := by rw [intervalIntegral.integral_const]; ring


/-- li is monotone (2 ≤ a ≤ b). -/
lemma li_mono {a b : ℝ} (ha2 : 2 ≤ a) (hab : a ≤ b) : li a ≤ li b := by
  unfold li
  have hint : IntervalIntegrable (fun u => 1 / Real.log u) MeasureTheory.volume a b := by
    have hcont : ContinuousOn (fun u => 1 / Real.log u) (Set.uIcc a b) := by
      exact (one_div_log_continuousOn b (le_trans ha2 hab)).mono (by
        intro u hu
        rw [Set.uIcc_of_le (le_trans ha2 hab)]
        rw [Set.uIcc_of_le hab] at hu
        exact ⟨le_trans ha2 hu.1, hu.2⟩)
    exact hcont.intervalIntegrable
  have hint2 : IntervalIntegrable (fun u => 1 / Real.log u) MeasureTheory.volume 2 a := (one_div_log_continuousOn a ha2).intervalIntegrable
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume) hint2 hint).symm
  rw [hsplit]
  have hnonneg : 0 ≤ ∫ u in a..b, 1 / Real.log u := by
    exact intervalIntegral.integral_nonneg hab (by
      intro u hu
      exact le_of_lt (one_div_pos.mpr (Real.log_pos (by linarith [ha2, hu.1] : (1:ℝ) < u))))
  linarith


set_option maxHeartbeats 1000000 in
/-- Real variable |primeCount t − li t| ≤ C·t·e^{−c√log t}. -/
lemma primeCount_li_error_real :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ x₀ : ℝ, ∀ t : ℝ, x₀ ≤ t →
      |primeCount t - li t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t)) := by
  rcases pi_li_error_bound with ⟨C, c, hC, hc, x₀, h⟩
  let C' : ℝ := 2 * C + 2
  let c' : ℝ := c / 2
  have hC' : 0 < C' := by dsimp [C']; positivity
  have hc' : 0 < c' := by dsimp [c']; positivity
  refine ⟨C', c', hC', hc', max x₀ (max 4 (Real.exp (4 * c ^ 2))), ?_⟩
  intro t ht
  have hx0 : x₀ ≤ t := le_trans (le_max_left x₀ _) ht
  have h4 : (4:ℝ) ≤ t := le_trans (le_max_left 4 (Real.exp (4 * c ^ 2))) (le_trans (le_max_right x₀ (max 4 (Real.exp (4 * c ^ 2)))) ht)
  have hlogt_ge : 4 * c ^ 2 ≤ Real.log t := by
    have hexp : Real.exp (4 * c ^ 2) ≤ t := le_trans (le_max_right 4 (Real.exp (4 * c ^ 2))) (le_trans (le_max_right x₀ (max 4 (Real.exp (4 * c ^ 2)))) ht)
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at hlog
  have htpos : (0:ℝ) ≤ t := by linarith [h4]
  have hlogtpos : 0 < Real.log t := lt_of_lt_of_le (by nlinarith [sq_nonneg c, hc] : 0 < 4 * c ^ 2) hlogt_ge
  have hn_le_t : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le htpos
  have ht_lt : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by simpa [Nat.cast_add] using (Nat.lt_floor_add_one t)
  have hn4 : 4 ≤ ⌊t⌋₊ := by
    have hle : (4:ℝ) ≤ (⌊t⌋₊ : ℝ) := by
      by_contra hn
      have hlt : (⌊t⌋₊ : ℝ) < 4 := lt_of_not_ge hn
      have hnlt : ⌊t⌋₊ < 4 := by exact_mod_cast hlt
      have ht4 : t < 4 := lt_of_lt_of_le ht_lt (by exact_mod_cast (Nat.succ_le_of_lt hnlt))
      linarith [h4, ht4]
    exact_mod_cast hle
  have hn2 : 2 ≤ ⌊t⌋₊ := by omega
  have hpc : primeCount t = primeCount (⌊t⌋₊ : ℝ) := primeCount_on_Ico ⌊t⌋₊ t (by
    exact_mod_cast (show t ∈ Set.Ico (⌊t⌋₊ : ℝ) ((⌊t⌋₊ + 1 : ℕ) : ℝ) from ⟨Nat.floor_le htpos, by simpa [Nat.cast_add] using (Nat.lt_floor_add_one t)⟩))
  have hx0_n1 : x₀ ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) := le_of_lt (lt_of_le_of_lt hx0 ht_lt)
  have hbound := h (⌊t⌋₊ + 1) hx0_n1
  have hbound_pc : |primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ) - li ((⌊t⌋₊ + 1 : ℕ):ℝ)| ≤ C * ((⌊t⌋₊ + 1 : ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((⌊t⌋₊ + 1 : ℕ):ℝ))) := by
    rwa [← primeCount_eq_sum (⌊t⌋₊ + 1)] at hbound
  have hpc_diff : |primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ) - primeCount (⌊t⌋₊ : ℝ)| ≤ 1 := by
    rw [primeCount_eq_sum (⌊t⌋₊ + 1), primeCount_eq_sum ⌊t⌋₊]
    rw [Finset.sum_range_succ]
    ring_nf
    by_cases hprime : (⌊t⌋₊ + 1).Prime
    · have h1n : 1 + ⌊t⌋₊ = ⌊t⌋₊ + 1 := by omega
      simp [hprime, h1n]
    · have h1n : 1 + ⌊t⌋₊ = ⌊t⌋₊ + 1 := by omega
      simp [hprime, h1n]
  have hmono1 : li (⌊t⌋₊ : ℝ) ≤ li t := li_mono (by exact_mod_cast hn2) hn_le_t
  have hmono2 : li t ≤ li ((⌊t⌋₊ + 1 : ℕ):ℝ) := li_mono (le_trans (by norm_num : (2:ℝ) ≤ 4) h4) (le_of_lt ht_lt)
  have hli_diff2 : |li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li t| ≤ 1 / Real.log (⌊t⌋₊ : ℝ) := by
    have hli_inc : li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li (⌊t⌋₊ : ℝ) ≤ 1 / Real.log (⌊t⌋₊ : ℝ) := by
      simpa [Nat.cast_add] using (li_increment_bound ⌊t⌋₊ hn2)
    have hle_abs : |li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li t| = li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li t := abs_of_nonneg (sub_nonneg.mpr hmono2)
    have hle_total : li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li t ≤ li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li (⌊t⌋₊ : ℝ) := by linarith [hmono1]
    rw [hle_abs]
    exact le_trans hle_total hli_inc
  have htotal : |primeCount t - li t| ≤ C * ((⌊t⌋₊ + 1 : ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((⌊t⌋₊ + 1 : ℕ):ℝ))) + 1 + 1 / Real.log (⌊t⌋₊ : ℝ) := by
    rw [hpc]
    calc
      |primeCount (⌊t⌋₊ : ℝ) - li t|
          = |((primeCount (⌊t⌋₊ : ℝ) - primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ)) + (primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ) - li ((⌊t⌋₊ + 1 : ℕ):ℝ))) + (li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li t)| := by
            rw [show primeCount (⌊t⌋₊ : ℝ) - li t = ((primeCount (⌊t⌋₊ : ℝ) - primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ)) + (primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ) - li ((⌊t⌋₊ + 1 : ℕ):ℝ))) + (li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li t) from by ring]
      _ ≤ |(primeCount (⌊t⌋₊ : ℝ) - primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ)) + (primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ) - li ((⌊t⌋₊ + 1 : ℕ):ℝ))| + |li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li t| := abs_add_le (α := ℝ) ((primeCount (⌊t⌋₊ : ℝ) - primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ)) + (primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ) - li ((⌊t⌋₊ + 1 : ℕ):ℝ))) (li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li t)
      _ ≤ (|primeCount (⌊t⌋₊ : ℝ) - primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ)| + |primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ) - li ((⌊t⌋₊ + 1 : ℕ):ℝ)|) + |li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li t| := by
        nlinarith [abs_add_le (α := ℝ) (primeCount (⌊t⌋₊ : ℝ) - primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ)) (primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ) - li ((⌊t⌋₊ + 1 : ℕ):ℝ))]
      _ = |primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ) - li ((⌊t⌋₊ + 1 : ℕ):ℝ)| + |primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ) - primeCount (⌊t⌋₊ : ℝ)| + |li ((⌊t⌋₊ + 1 : ℕ):ℝ) - li t| := by
        rw [abs_sub_comm (primeCount ((⌊t⌋₊ + 1 : ℕ):ℝ)) (primeCount (⌊t⌋₊ : ℝ))]
        simp [add_assoc, add_left_comm, add_comm]
      _ ≤ C * ((⌊t⌋₊ + 1 : ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((⌊t⌋₊ + 1 : ℕ):ℝ))) + 1 + 1 / Real.log (⌊t⌋₊ : ℝ) := by
        exact add_le_add (add_le_add hbound_pc hpc_diff) hli_diff2
  have hne : 1 ≤ t * Real.exp (-(c / 2) * Real.sqrt (Real.log t)) := by
    calc
      1 = Real.exp 0 := by rw [Real.exp_zero]
      _ ≤ Real.exp (Real.log t - (c / 2) * Real.sqrt (Real.log t)) := by
        apply Real.exp_le_exp.mpr
        have hsqrt2 : c / 2 ≤ Real.sqrt (Real.log t) := by
          have hsq : (c / 2) ^ 2 ≤ (Real.sqrt (Real.log t)) ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt hlogtpos)]
            nlinarith [hlogt_ge]
          have hnonneg : 0 ≤ c / 2 := by linarith [hc]
          have habs : |c / 2| ≤ |Real.sqrt (Real.log t)| := sq_le_sq.mp hsq
          simpa [abs_of_nonneg hnonneg, abs_of_nonneg (Real.sqrt_nonneg _)] using habs
        have hmul := mul_le_mul_of_nonneg_left hsqrt2 (Real.sqrt_nonneg (Real.log t))
        have hsqrt_sq : Real.sqrt (Real.log t) * Real.sqrt (Real.log t) = Real.log t := by
          simpa [sq] using (Real.sq_sqrt (le_of_lt hlogtpos))
        rw [hsqrt_sq] at hmul
        linarith [hmul]
      _ = Real.exp (Real.log t) * Real.exp (-(c / 2) * Real.sqrt (Real.log t)) := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      _ = t * Real.exp (-(c / 2) * Real.sqrt (Real.log t)) := by rw [Real.exp_log (by linarith [h4] : (0:ℝ) < t)]
  have habsorb : C * ((⌊t⌋₊ + 1 : ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((⌊t⌋₊ + 1 : ℕ):ℝ))) + 1 + 1 / Real.log (⌊t⌋₊ : ℝ) ≤ C' * t * Real.exp (-c' * Real.sqrt (Real.log t)) := by
    dsimp [C', c']
    have htn : ((⌊t⌋₊ + 1 : ℕ):ℝ) ≤ 2 * t := by
      have hn1_le : ((⌊t⌋₊ + 1 : ℕ):ℝ) ≤ t + 1 := by
        have hcast : ((⌊t⌋₊ + 1 : ℕ):ℝ) = (⌊t⌋₊ : ℝ) + 1 := by simp [Nat.cast_add]
        rw [hcast]
        linarith [hn_le_t]
      nlinarith [hn1_le, h4]
    have hmono_exp : Real.exp (-c * Real.sqrt (Real.log ((⌊t⌋₊ + 1 : ℕ):ℝ))) ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log t)) := by
      apply Real.exp_le_exp.mpr
      have hlog_le : Real.log t ≤ Real.log ((⌊t⌋₊ + 1 : ℕ):ℝ) := Real.log_le_log (by linarith [h4] : (0:ℝ) < t) (le_of_lt ht_lt)
      have hsqrt : Real.sqrt (Real.log t) ≤ Real.sqrt (Real.log ((⌊t⌋₊ + 1 : ℕ):ℝ)) := Real.sqrt_le_sqrt hlog_le
      have hcmul := mul_le_mul_of_nonneg_left hsqrt (le_of_lt hc)
      have hc2 : c / 2 ≤ c := by linarith [hc]
      have hcmul2 := mul_le_mul_of_nonneg_right hc2 (Real.sqrt_nonneg (Real.log t))
      nlinarith [hcmul, hcmul2]
    have h1term : C * ((⌊t⌋₊ + 1 : ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((⌊t⌋₊ + 1 : ℕ):ℝ))) ≤ 2 * C * t * Real.exp (-(c / 2) * Real.sqrt (Real.log t)) := by
      have hle_C : C * ((⌊t⌋₊ + 1 : ℕ):ℝ) ≤ C * (2 * t) := mul_le_mul_of_nonneg_left htn (le_of_lt hC)
      have hmul : (C * ((⌊t⌋₊ + 1 : ℕ):ℝ)) * Real.exp (-c * Real.sqrt (Real.log ((⌊t⌋₊ + 1 : ℕ):ℝ))) ≤ (C * (2 * t)) * Real.exp (-(c / 2) * Real.sqrt (Real.log t)) :=
        mul_le_mul hle_C hmono_exp (le_of_lt (Real.exp_pos _)) (mul_nonneg (le_of_lt hC) (by linarith [h4]))
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    have h2term : 1 + 1 / Real.log (⌊t⌋₊ : ℝ) ≤ 2 * t * Real.exp (-(c / 2) * Real.sqrt (Real.log t)) := by
      have hlogpos : 0 < Real.log (⌊t⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < ⌊t⌋₊ from by omega))
      have h1 : 1 / Real.log (⌊t⌋₊ : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hlogpos]
        have hlog1 : (1:ℝ) ≤ Real.log (⌊t⌋₊ : ℝ) := by
          have hlog3 : (1:ℝ) < Real.log 3 := by simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos 1) Real.exp_one_lt_three)
          have hlog3le : Real.log 3 ≤ Real.log (⌊t⌋₊ : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ ⌊t⌋₊))
          linarith [hlog3, hlog3le]
        linarith
      nlinarith [h1, hne]
    calc
      C * ((⌊t⌋₊ + 1 : ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((⌊t⌋₊ + 1 : ℕ):ℝ))) + 1 + 1 / Real.log (⌊t⌋₊ : ℝ)
          ≤ 2 * C * t * Real.exp (-(c / 2) * Real.sqrt (Real.log t)) + 2 * t * Real.exp (-(c / 2) * Real.sqrt (Real.log t)) := by nlinarith [h1term, h2term]
      _ = C' * t * Real.exp (-c' * Real.sqrt (Real.log t)) := by dsimp [C', c']; ring
  exact le_trans htotal habsorb


set_option maxHeartbeats 1000000 in
/-- e^{−c√L} ≤ 1/L⁴ (large-L absorption). -/
lemma exp_neg_sqrt_le_inv_pow4 (c : ℝ) (hc : 0 < c) :
    ∃ x₀ : ℝ, ∀ L : ℝ, x₀ ≤ L → Real.exp (-c * Real.sqrt L) ≤ 1 / L ^ 4 := by
  let q : ℝ := 1 / 4
  have hq : 0 < q := by dsimp [q]; norm_num
  refine ⟨max 1 ((16 / c) ^ 4), ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := le_trans (le_max_left 1 ((16 / c) ^ 4)) hL
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hL1
  have hlog4 : Real.log L ≤ 4 * L ^ q := by
    have hpos : 0 < L ^ q := Real.rpow_pos_of_pos hLpos q
    have hsqrt : Real.log (L ^ q) ≤ L ^ q - 1 := Real.log_le_sub_one_of_pos hpos
    have hlogL : Real.log L = 4 * Real.log (L ^ q) := by
      rw [Real.log_rpow hLpos q]
      dsimp [q]
      ring
    rw [hlogL]
    nlinarith [hsqrt]
  have hcle : 4 * Real.log L ≤ c * Real.sqrt L := by
    have hL4 : 16 / c ≤ L ^ q := by
      have h16 : (16 / c) ^ 4 ≤ L := le_trans (le_max_right 1 ((16 / c) ^ 4)) hL
      have hpow : ((16 / c) ^ 4) ^ q ≤ L ^ q := by
        exact Real.rpow_le_rpow (by positivity : 0 ≤ (16 / c) ^ 4) h16 (by dsimp [q]; norm_num : 0 ≤ q)
      have hpow_eq : ((16 / c) ^ 4) ^ q = 16 / c := by
        calc
          ((16 / c) ^ 4) ^ q = (16 / c) ^ (4 * q) := by
            rw [← Real.rpow_natCast]
            exact (Real.rpow_mul (by positivity : 0 ≤ 16 / c) (4 : ℝ) q).symm
          _ = 16 / c := by dsimp [q]; norm_num [Real.rpow_one]
      rwa [hpow_eq] at hpow
    have hcL : 16 ≤ c * L ^ q := by
      have hmul := mul_le_mul_of_nonneg_left hL4 (le_of_lt hc)
      have hcancel : c * (16 / c) = 16 := by field_simp [ne_of_gt hc]
      nlinarith [hmul, hcancel]
    have hsqrt_mul : Real.sqrt L = L ^ q * L ^ q := by
      rw [Real.sqrt_eq_rpow]
      dsimp [q]
      rw [show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num]
      rw [Real.rpow_add hLpos (1 / 4) (1 / 4)]
    rw [hsqrt_mul]
    have hcLmul : 16 * L ^ q ≤ c * (L ^ q * L ^ q) := by
      have hnonneg : 0 ≤ L ^ q := le_of_lt (Real.rpow_pos_of_pos hLpos q)
      nlinarith [hcL, hnonneg]
    nlinarith [hlog4, hcLmul]
  have hle_exp : -c * Real.sqrt L ≤ -4 * Real.log L := by nlinarith [hcle]
  have hexp := Real.exp_le_exp.mpr hle_exp
  have hL4eq : Real.exp (-4 * Real.log L) = 1 / L ^ 4 := by
    rw [neg_mul 4 (Real.log L), Real.exp_neg]
    rw [mul_comm 4 (Real.log L), Real.exp_mul (Real.log L) 4]
    rw [Real.exp_log hLpos]
    norm_num [Real.rpow_natCast]
  rwa [hL4eq] at hexp


set_option maxHeartbeats 1000000 in
/-- e^{L^{1/4} − c√(L/2)} ≤ e^{−c'√L} (c' < c/√2, large-L absorption). -/
lemma exp_pow_four_sub_le (c c' : ℝ) (hc : 0 < c) (hc' : c' < c / Real.sqrt 2) :
    ∃ x₀ : ℝ, ∀ L : ℝ, x₀ ≤ L → Real.exp (L ^ (1 / 4 : ℝ) - c * Real.sqrt (L / 2)) ≤ Real.exp (-c' * Real.sqrt L) := by
  let q : ℝ := 1 / 4
  let d : ℝ := c / Real.sqrt 2 - c'
  have hd : 0 < d := by
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num : 0 < (2:ℝ))
    dsimp [d]
    nlinarith [hc', hsqrt2, hc]
  refine ⟨(1 / d) ^ 4, ?_⟩
  intro L hL
  have hLpos : 0 < L := by
    have hdpos : 0 < (1/d)^4 := pow_pos (one_div_pos.mpr hd) 4
    linarith
  apply Real.exp_le_exp.mpr
  have hsqrt_div : Real.sqrt (L / 2) = Real.sqrt L / Real.sqrt 2 := by
    rw [Real.sqrt_div (by linarith : 0 ≤ L) (2 : ℝ)]
  have hcd : c * Real.sqrt (L / 2) = (c / Real.sqrt 2) * Real.sqrt L := by
    rw [hsqrt_div]
    ring
  have hLpow : 1 / d ≤ L ^ q := by
    have hL4 : (1 / d) ^ 4 ≤ L := hL
    have hpow : ((1 / d) ^ 4) ^ q ≤ L ^ q := Real.rpow_le_rpow (by positivity : 0 ≤ (1/d)^4) hL4 (by dsimp [q]; norm_num : 0 ≤ q)
    have hpow_eq : ((1 / d) ^ 4) ^ q = 1 / d := by
      calc
        ((1 / d) ^ 4) ^ q = (1 / d) ^ (4 * q) := by
          rw [← Real.rpow_natCast]
          exact (Real.rpow_mul (by positivity : 0 ≤ 1 / d) (4 : ℝ) q).symm
        _ = 1 / d := by dsimp [q]; norm_num [Real.rpow_one]
    rwa [hpow_eq] at hpow
  have hone : 1 ≤ d * L ^ q := by
    have hmul := mul_le_mul_of_nonneg_left hLpow (le_of_lt hd)
    have hcancel : d * (1 / d) = 1 := mul_one_div_cancel (ne_of_gt hd)
    nlinarith [hmul, hcancel]
  have hpow12 : L ^ q * L ^ q = L ^ (1 / 2 : ℝ) := by
    dsimp [q]
    rw [← Real.rpow_add hLpos (1 / 4) (1 / 4)]
    norm_num
  have hle : L ^ q ≤ d * Real.sqrt L := by
    have hsqrt_eq : Real.sqrt L = L ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow L
    rw [hsqrt_eq]
    have hnonneg : 0 ≤ L ^ q := le_of_lt (Real.rpow_pos_of_pos hLpos q)
    nlinarith [hone, hpow12, hnonneg]
  rw [hcd]
  dsimp [q, d] at hle
  calc
    L ^ (1 / 4) - (c / Real.sqrt 2) * Real.sqrt L
        ≤ (c / Real.sqrt 2 - c') * Real.sqrt L - (c / Real.sqrt 2) * Real.sqrt L := sub_le_sub_right hle _
    _ = -c' * Real.sqrt L := by ring


set_option maxHeartbeats 1000000 in
/-- e^{L^{1/4} − L} ≤ 1/L⁴ (large-L absorption, L ≥ 256). -/
lemma exp_pow_four_minus_L_le_inv_pow4 :
    ∃ x₀ : ℝ, ∀ L : ℝ, x₀ ≤ L → Real.exp (L ^ (1 / 4 : ℝ) - L) ≤ 1 / L ^ 4 := by
  refine ⟨256, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := by nlinarith [hL]
  have hLpos : 0 < L := by nlinarith
  have hL4eq : (1 / L ^ 4 : ℝ) = Real.exp (-4 * Real.log L) := by
    rw [neg_mul 4 (Real.log L), Real.exp_neg]
    rw [mul_comm 4 (Real.log L), Real.exp_mul (Real.log L) 4, Real.exp_log hLpos]
    norm_num [Real.rpow_natCast]
  rw [hL4eq]
  apply Real.exp_le_exp.mpr
  have hpow4 : L ^ (1 / 4 : ℝ) ≤ L / 2 := by
    have hL4 : (2 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
      have h16 : (16 : ℝ) ≤ L := by nlinarith [hL]
      have hpow := Real.rpow_le_rpow (by norm_num : 0 ≤ (16:ℝ)) h16 (by norm_num : 0 ≤ (1/4 : ℝ))
      have h16eq : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        norm_num [Real.rpow_def_of_pos (by norm_num : 0 < (16:ℝ))]
      rwa [h16eq] at hpow
    have hL34 : (2 : ℝ) ≤ L ^ (3 / 4 : ℝ) := by
      have hle_exp : L ^ (1 / 4 : ℝ) ≤ L ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1/4 : ℝ) ≤ (3/4 : ℝ))
      exact le_trans hL4 hle_exp
    have hL13 : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by
      rw [← Real.rpow_add hLpos (1 / 4) (3 / 4)]
      norm_num [Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left hL34 (le_of_lt (Real.rpow_pos_of_pos hLpos (1 / 4)))
    nlinarith [hmul, hL13]
  have hlog : Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by
    have hsqrt : Real.log (L ^ (1 / 2 : ℝ)) ≤ L ^ (1 / 2 : ℝ) - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 2))
    have hlogL : Real.log L = 2 * Real.log (L ^ (1 / 2 : ℝ)) := by
      rw [Real.log_rpow hLpos (1 / 2)]
      ring
    rw [hlogL]
    nlinarith [hsqrt]
  have hLhalf : 4 * Real.log L ≤ L / 2 := by
    have hsqrt16 : L ^ (1 / 2 : ℝ) ≤ L / 16 := by
      have hL256 : (256 : ℝ) ≤ L := by nlinarith [hL]
      have hsqrt := Real.sqrt_le_sqrt hL256
      have hsqrt256 : Real.sqrt (256 : ℝ) = 16 := by norm_num
      have hsqrt_eq : Real.sqrt L = L ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow L
      rw [hsqrt_eq, hsqrt256] at hsqrt
      have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
        rw [← Real.rpow_add hLpos (1 / 2) (1 / 2)]
        norm_num [Real.rpow_one]
      have hmul := mul_le_mul_of_nonneg_left hsqrt (le_of_lt (Real.rpow_pos_of_pos hLpos (1 / 2)))
      rw [hsq] at hmul
      nlinarith [hmul]
    nlinarith [hlog, hsqrt16]
  calc
    L ^ (1 / 4 : ℝ) - L ≤ L / 2 - L := sub_le_sub_right hpow4 L
    _ ≤ -4 * Real.log L := by
      change L / 2 - L ≤ -4 * Real.log L
      rw [show L / 2 - L = -(L / 2) from by ring]
      rw [show -4 * Real.log L = -(4 * Real.log L) from neg_mul 4 (Real.log L)]
      exact neg_le_neg hLhalf


set_option maxHeartbeats 2000000 in
/-- transfer bound (paper (9.7)): ‖R(N)e − 2πiβ∫₀²πe − 2πiβ∫₂ᴺRe‖ ≤ C·N/L⁴. -/
lemma transfer_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ →
      ‖((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β)
        - (2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t))
        - (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t))‖
        ≤ C * (N : ℝ) / (logN N)^4 := by
  rcases pi_li_error_bound with ⟨Cπ, cπ, hCπ, hcπ, xπ, hπ⟩
  rcases primeCount_li_error_real with ⟨Cr, cr, hCr, hcr, xr, hr⟩
  rcases integral_t_exp_neg_sqrt_log cr hcr with ⟨Ci, xi, hCi, hi⟩
  rcases exp_neg_sqrt_le_inv_pow4 cπ hcπ with ⟨x1, h1⟩
  let ctarget : ℝ := cr / (2 * Real.sqrt 2)
  have hctarget : ctarget < cr / Real.sqrt 2 := by
    dsimp [ctarget]
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hpos : 0 < cr / Real.sqrt 2 := div_pos hcr hsqrt2
    rw [show cr / (2 * Real.sqrt 2) = (cr / Real.sqrt 2) / 2 by ring]
    nlinarith [hpos]
  have hctargetpos : 0 < ctarget := by dsimp [ctarget]; exact div_pos hcr (by positivity)
  rcases exp_pow_four_sub_le cr ctarget hcr hctarget with ⟨x2, h2⟩
  rcases exp_neg_sqrt_le_inv_pow4 ctarget hctargetpos with ⟨x3, h3⟩
  rcases exp_pow_four_minus_L_le_inv_pow4 with ⟨x4, h4⟩
  let B : ℝ := 3 * (max 2 xr) + 1
  let C : ℝ := Cπ + 12 * Real.pi + 2 * Real.pi * Cr * Ci + 2 * Real.pi * B
  have hC : 0 < C := by dsimp [C]; positivity
  have hBpos : 0 ≤ B := by dsimp [B]; positivity
  let xabs : ℝ := 4 * cr ^ 2 + 2 * Real.log (xr + 1) + 8
  let xlog : ℝ := max x1 (max x2 (max x3 (max x4 (max 256 xabs))))
  let xN : ℝ := max (max (max xπ xr) xi) (Real.exp xlog)
  let N₀ : ℕ := Nat.ceil (max 4 xN)
  refine ⟨C, hC, N₀, ?_⟩
  intro N hN β hβ
  have hle : max 4 xN ≤ (N:ℝ) := le_trans (Nat.le_ceil (max 4 xN)) (by exact_mod_cast hN)
  have hN4 : 4 ≤ N := by exact_mod_cast (le_trans (le_max_left 4 xN) hle : (4:ℝ) ≤ (N:ℝ))
  have hN1 : 1 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hLpos : 0 < logN N := logN_pos N hN1
  have hxNle : xN ≤ (N:ℝ) := le_trans (le_max_right 4 xN) hle
  have hxπ : xπ ≤ (N:ℝ) := by
    have h : xπ ≤ max xπ xr := le_max_left xπ xr
    have h2 : max xπ xr ≤ max (max xπ xr) xi := le_max_left (max xπ xr) xi
    have h3 : max (max xπ xr) xi ≤ xN := le_max_left (max (max xπ xr) xi) (Real.exp xlog)
    nlinarith [h, h2, h3, hxNle]
  have hxr : xr ≤ (N:ℝ) := by
    have h : xr ≤ max xπ xr := le_max_right xπ xr
    have h2 : max xπ xr ≤ max (max xπ xr) xi := le_max_left (max xπ xr) xi
    have h3 : max (max xπ xr) xi ≤ xN := le_max_left (max (max xπ xr) xi) (Real.exp xlog)
    nlinarith [h, h2, h3, hxNle]
  have hxi : xi ≤ (N:ℝ) := by
    have h : xi ≤ max (max xπ xr) xi := le_max_right (max xπ xr) xi
    have h3 : max (max xπ xr) xi ≤ xN := le_max_left (max (max xπ xr) xi) (Real.exp xlog)
    nlinarith [h, h3, hxNle]
  have hxlog_le : Real.exp xlog ≤ (N:ℝ) := by
    have h : Real.exp xlog ≤ xN := le_max_right (max (max xπ xr) xi) (Real.exp xlog)
    nlinarith [h, hxNle]
  have hx1 : x1 ≤ logN N := by
    have hx1le : x1 ≤ xlog := le_max_left x1 (max x2 (max x3 (max x4 (max 256 (xabs)))))
    have hexpN : Real.exp x1 ≤ (N:ℝ) := le_trans (Real.exp_le_exp.mpr hx1le) hxlog_le
    have hlog := Real.log_le_log (Real.exp_pos x1) hexpN
    simpa [logN, Real.log_exp] using hlog
  have hx2 : x2 ≤ logN N := by
    have hx2le1 : x2 ≤ max x2 (max x3 (max x4 (max 256 xabs))) := le_max_left x2 (max x3 (max x4 (max 256 xabs)))
    have hx2le : x2 ≤ xlog := le_trans hx2le1 (le_max_right x1 (max x2 (max x3 (max x4 (max 256 xabs)))))
    have hexpN : Real.exp x2 ≤ (N:ℝ) := le_trans (Real.exp_le_exp.mpr hx2le) hxlog_le
    have hlog := Real.log_le_log (Real.exp_pos x2) hexpN
    simpa [logN, Real.log_exp] using hlog
  have hx3 : x3 ≤ logN N := by
    have hx3le1 : x3 ≤ max x3 (max x4 (max 256 xabs)) := le_max_left x3 (max x4 (max 256 xabs))
    have hx3le2 : max x3 (max x4 (max 256 xabs)) ≤ max x2 (max x3 (max x4 (max 256 xabs))) := le_max_right x2 (max x3 (max x4 (max 256 xabs)))
    have hx3le : x3 ≤ xlog := le_trans (le_trans hx3le1 hx3le2) (le_max_right x1 (max x2 (max x3 (max x4 (max 256 xabs)))))
    have hexpN : Real.exp x3 ≤ (N:ℝ) := le_trans (Real.exp_le_exp.mpr hx3le) hxlog_le
    have hlog := Real.log_le_log (Real.exp_pos x3) hexpN
    simpa [logN, Real.log_exp] using hlog
  have hx4 : x4 ≤ logN N := by
    have hx4le1 : x4 ≤ max x4 (max 256 xabs) := le_max_left x4 (max 256 xabs)
    have hx4le2 : max x4 (max 256 xabs) ≤ max x3 (max x4 (max 256 xabs)) := le_max_right x3 (max x4 (max 256 xabs))
    have hx4le3 : max x3 (max x4 (max 256 xabs)) ≤ max x2 (max x3 (max x4 (max 256 xabs))) := le_max_right x2 (max x3 (max x4 (max 256 xabs)))
    have hx4le : x4 ≤ xlog := le_trans (le_trans (le_trans hx4le1 hx4le2) hx4le3) (le_max_right x1 (max x2 (max x3 (max x4 (max 256 xabs)))))
    have hexpN : Real.exp x4 ≤ (N:ℝ) := le_trans (Real.exp_le_exp.mpr hx4le) hxlog_le
    have hlog := Real.log_le_log (Real.exp_pos x4) hexpN
    simpa [logN, Real.log_exp] using hlog
  have h256L : max 256 (xabs) ≤ logN N := by
    have hle1 : max 256 (xabs) ≤ max x4 (max 256 (xabs)) := le_max_right x4 (max 256 (xabs))
    have hle2 : max x4 (max 256 xabs) ≤ max x3 (max x4 (max 256 xabs)) := le_max_right x3 (max x4 (max 256 xabs))
    have hle3 : max x3 (max x4 (max 256 xabs)) ≤ max x2 (max x3 (max x4 (max 256 xabs))) := le_max_right x2 (max x3 (max x4 (max 256 xabs)))
    have hle4 : max x2 (max x3 (max x4 (max 256 xabs))) ≤ xlog := le_max_right x1 (max x2 (max x3 (max x4 (max 256 xabs))))
    have hle_log : max 256 (xabs) ≤ xlog := le_trans (le_trans (le_trans hle1 hle2) hle3) hle4
    have hexpN : Real.exp (max 256 (xabs)) ≤ (N:ℝ) := le_trans (Real.exp_le_exp.mpr hle_log) hxlog_le
    have hlog := Real.log_le_log (Real.exp_pos (max 256 (xabs))) hexpN
    simpa [logN, Real.log_exp] using hlog
  -- R(N) bound
  have hR : |primeCount (N:ℝ) - li (N:ℝ)| ≤ Cπ * (N:ℝ) * Real.exp (-cπ * Real.sqrt (logN N)) := by
    have hπN := hπ N (by exact_mod_cast hxπ)
    simpa [logN, primeCount_eq_sum] using hπN
  have hRsmall : |primeCount (N:ℝ) - li (N:ℝ)| ≤ Cπ * (N:ℝ) / (logN N)^4 := by
    have h1N := h1 (logN N) hx1
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hmul := mul_le_mul_of_nonneg_left h1N (mul_nonneg (le_of_lt hCπ) (le_of_lt hNpos))
    have hmul' : Cπ * (N:ℝ) * (1 / (logN N)^4) = Cπ * (N:ℝ) / (logN N)^4 := by ring
    nlinarith [hR, hmul, hmul']
  -- ∫₀² term
  have hπ0 : ‖∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t)‖ ≤ 6 := by
    have hpoint : ∀ t ∈ Set.Icc (0:ℝ) 2, ‖(primeCount t : ℂ) * e (β * t)‖ ≤ (3:ℝ) := by
      intro t ht
      rw [norm_mul, norm_ofReal_abs, e_norm, mul_one]
      have hpc : primeCount t ≤ (3:ℝ) := by
        unfold primeCount
        have hcard := Finset.card_le_card (Finset.filter_subset (fun m : ℕ => Nat.Prime m ∧ (m:ℝ) ≤ t) (Finset.range (⌊t⌋₊ + 1)))
        rw [Finset.card_range] at hcard
        have hfloor : ⌊t⌋₊ ≤ 2 := by
          simpa [Nat.floor_natCast] using (Nat.floor_mono ht.2 : ⌊t⌋₊ ≤ ⌊(2:ℝ)⌋₊)
        have hle3 : ⌊t⌋₊ + 1 ≤ 3 := by omega
        exact_mod_cast (le_trans hcard hle3)
      have hnonneg : 0 ≤ primeCount t := by unfold primeCount; exact_mod_cast (Nat.zero_le _)
      rw [abs_of_nonneg hnonneg]
      exact hpc
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (E := ℂ) (f := fun t => (primeCount t : ℂ) * e (β * t)) (by norm_num : (0:ℝ) ≤ (2:ℝ))
    have hnorm_int : IntervalIntegrable (fun t => ‖(primeCount t : ℂ) * e (β * t)‖) MeasureTheory.volume 0 2 := (primeCount_e_intervalIntegrable 0 2 β).norm
    have hle : ∫ t in (0:ℝ)..(2:ℝ), ‖(primeCount t : ℂ) * e (β * t)‖ ≤ 6 := by
      have hm := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2) hnorm_int intervalIntegrable_const hpoint
      rw [intervalIntegral.integral_const] at hm
      norm_num at hm
      simpa [norm_mul] using hm
    exact le_trans hnorm hle
  -- |β|N ≤ e^{L^{1/4}}
  have hβN : |β| * (N:ℝ) ≤ Real.exp ((logN N) ^ (1 / 4 : ℝ)) := by
    have harc : (arcScale N)⁻¹ = Real.exp ((logN N) ^ (1 / 4 : ℝ)) / (N:ℝ) := by
      rw [arcScale, inv_div, arcCutoff, logN]
    have h := le_trans hβ (by rw [harc])
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hdiv : (Real.exp ((logN N) ^ (1 / 4 : ℝ)) / (N:ℝ)) * (N:ℝ) = Real.exp ((logN N) ^ (1 / 4 : ℝ)) := by
      field_simp [ne_of_gt hNpos]
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hNpos)
    nlinarith [hmul, hdiv]
  -- ∫₂ᴺ term (split [2, xr] ∪ [xr, N])
  have hRint : ‖∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t)‖ ≤ Cr * Ci * (N:ℝ)^2 * Real.exp (-cr * Real.sqrt (logN N / 2)) + B * (N:ℝ) := by
    have hint : IntervalIntegrable (fun t : ℝ => ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t)) MeasureTheory.volume 2 N := by
      have hpc := primeCount_e_intervalIntegrable 2 N β
      have hli_int : IntervalIntegrable (fun t : ℝ => (li t : ℂ) * e (β * t)) MeasureTheory.volume 2 N := by
        have hcont : ContinuousOn (fun t : ℝ => (li t : ℂ) * e (β * t)) (Set.uIcc (2:ℝ) (N:ℝ)) :=
          (li_continuousOn (N:ℝ) (by exact_mod_cast hN2)).mul (e_continuous.comp (continuous_const.mul continuous_id)).continuousOn
        exact hcont.intervalIntegrable
      have hsub := hpc.sub hli_int
      simpa [sub_mul] using hsub
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (E := ℂ) (f := fun t => ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t)) (by exact_mod_cast hN2 : (2:ℝ) ≤ (N:ℝ))
    have hnorm_int : ∫ t in (2:ℝ)..(N:ℝ), ‖((primeCount t : ℂ) - (li t : ℂ)) * e (β * t)‖ = ∫ t in (2:ℝ)..(N:ℝ), |primeCount t - li t| := by
      apply intervalIntegral.integral_congr
      intro t ht
      change ‖((primeCount t : ℂ) - (li t : ℂ)) * e (β * t)‖ = |primeCount t - li t|
      rw [norm_mul, norm_ofReal_sub, e_norm, mul_one]
    rw [hnorm_int] at hnorm
    have hpoint : ∀ t ∈ Set.Icc (2:ℝ) (N:ℝ), |primeCount t - li t| ≤ Cr * t * Real.exp (-cr * Real.sqrt (Real.log t)) + B := by
      intro t ht
      by_cases htx : xr ≤ t
      · have hrt := hr t htx
        nlinarith [hrt, hBpos]
      · have htlt : t < xr := lt_of_not_ge htx
        have hpc : primeCount t ≤ max 2 xr + 1 := by
          unfold primeCount
          have hcard := Finset.card_le_card (Finset.filter_subset (fun m : ℕ => Nat.Prime m ∧ (m:ℝ) ≤ t) (Finset.range (⌊t⌋₊ + 1)))
          rw [Finset.card_range] at hcard
          have hfloor : (⌊t⌋₊ : ℝ) ≤ max 2 xr := by
            have hmono := Nat.floor_mono (le_of_lt htlt)
            have hmono' : (⌊t⌋₊ : ℝ) ≤ (⌊xr⌋₊ : ℝ) := by exact_mod_cast hmono
            have hle' : (⌊xr⌋₊ : ℝ) ≤ (⌊max 2 xr⌋₊ : ℝ) := by exact_mod_cast (Nat.floor_mono (le_max_right 2 xr))
            have hle : (⌊max 2 xr⌋₊ : ℝ) ≤ max 2 xr := Nat.floor_le (le_trans (by norm_num : (0:ℝ) ≤ 2) (le_max_left 2 xr))
            linarith
          have hcard' : (((Finset.range (⌊t⌋₊ + 1)).filter (fun m : ℕ => Nat.Prime m ∧ (m:ℝ) ≤ t)).card : ℝ) ≤ (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
          nlinarith [hcard', hfloor]
        have hli : |li t| ≤ 2 * (max 2 xr) := by
          have hmono := li_mono (by exact_mod_cast (by linarith [ht.1] : (2:ℝ) ≤ t)) (le_trans (le_of_lt htlt) (le_max_right 2 xr))
          have hnonneg : 0 ≤ li t := by
            have hli2 := li_mono (by norm_num : (2:ℝ) ≤ 2) (by exact_mod_cast (by linarith [ht.1] : (2:ℝ) ≤ t))
            have hli2eq : li (2:ℝ) = 0 := by unfold li; rw [intervalIntegral.integral_same]
            nlinarith [hli2, hli2eq]
          rw [abs_of_nonneg hnonneg]
          have hli_xr : li (max 2 xr) ≤ 2 * (max 2 xr) := by
            unfold li
            have hint := (one_div_log_continuousOn (max 2 xr) (le_max_left 2 xr)).intervalIntegrable (μ := MeasureTheory.volume)
            have hle : ∫ u in (2:ℝ)..(max 2 xr), 1 / Real.log u ≤ ∫ u in (2:ℝ)..(max 2 xr), 2 := by
              exact intervalIntegral.integral_mono_on (le_max_left 2 xr) hint intervalIntegrable_const (by
                intro u hu
                have hlog : (1:ℝ) / 2 < Real.log u := by
                  have hlog2 : (1:ℝ) / 2 < Real.log 2 := by nlinarith [Real.log_two_gt_d9]
                  exact lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) (by linarith [hu.1]))
                have hle : 1 / Real.log u ≤ 2 := by
                  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) (le_of_lt hlog)
                  norm_num at h ⊢
                  exact h
                exact hle)
            rw [intervalIntegral.integral_const] at hle
            calc
              ∫ t in (2:ℝ)..(max 2 xr), 1 / Real.log t ≤ (max 2 xr - 2) * 2 := by simpa using hle
              _ ≤ 2 * (max 2 xr) := by nlinarith
          exact le_trans hmono hli_xr
        dsimp [B] at hBpos ⊢
        have hCrte : 0 ≤ Cr * t * Real.exp (-cr * Real.sqrt (Real.log t)) := by
          exact mul_nonneg (mul_nonneg (le_of_lt hCr) (le_of_lt (by exact_mod_cast (by linarith [ht.1] : (0:ℝ) < t)))) (le_of_lt (Real.exp_pos _))
        have htri_abs : |primeCount t - li t| ≤ primeCount t + |li t| := by
          have hnorm := norm_sub_le (primeCount t) (li t)
          have hpc_nonneg : 0 ≤ primeCount t := by unfold primeCount; exact_mod_cast (Nat.zero_le _)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpc_nonneg] at hnorm
          exact hnorm
        nlinarith [hpc, hli, hBpos, hCrte, htri_abs]
    have hle_int : ∫ t in (2:ℝ)..(N:ℝ), |primeCount t - li t| ≤ Cr * Ci * (N:ℝ)^2 * Real.exp (-cr * Real.sqrt (logN N / 2)) + B * (N:ℝ) := by
      have hmain : ∫ t in (2:ℝ)..(N:ℝ), Cr * t * Real.exp (-cr * Real.sqrt (Real.log t)) ≤ Cr * Ci * (N:ℝ)^2 * Real.exp (-cr * Real.sqrt (logN N / 2)) := by
        have hi' := hi N (by exact_mod_cast hxi)
        have hmono := mul_le_mul_of_nonneg_left hi' (le_of_lt hCr)
        rw [← intervalIntegral.integral_const_mul] at hmono
        simpa [mul_assoc, mul_left_comm, mul_comm, logN] using hmono
      have hB : ∫ t in (2:ℝ)..(N:ℝ), B ≤ B * (N:ℝ) := by
        rw [intervalIntegral.integral_const]
        have h2N : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN2
        have hle : (N:ℝ) - 2 ≤ (N:ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hle hBpos
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
      have h1 : IntervalIntegrable (fun t => Cr * t * Real.exp (-cr * Real.sqrt (Real.log t))) MeasureTheory.volume 2 N := by
        have hcont : ContinuousOn (fun t => Cr * t * Real.exp (-cr * Real.sqrt (Real.log t))) (Set.uIcc (2:ℝ) (N:ℝ)) := by
          have hlog : ContinuousOn Real.log (Set.uIcc (2:ℝ) (N:ℝ)) := Real.continuousOn_log.mono (by
            intro t ht
            rw [Set.uIcc_of_le (by exact_mod_cast hN2)] at ht
            exact ne_of_gt (by linarith [ht.1]))
          have hsqrt : ContinuousOn (fun t => Real.sqrt (Real.log t)) (Set.uIcc (2:ℝ) (N:ℝ)) :=
            Real.continuous_sqrt.comp_continuousOn hlog
          have hneg : ContinuousOn (fun t => -cr * Real.sqrt (Real.log t)) (Set.uIcc (2:ℝ) (N:ℝ)) :=
            continuous_const.continuousOn.mul hsqrt
          have hexp : ContinuousOn (fun t => Real.exp (-cr * Real.sqrt (Real.log t))) (Set.uIcc (2:ℝ) (N:ℝ)) :=
            Real.continuous_exp.comp_continuousOn hneg
          exact ((continuous_const.continuousOn.mul continuous_id.continuousOn).mul hexp)
        exact hcont.intervalIntegrable
      have hptint : ∫ t in (2:ℝ)..(N:ℝ), |primeCount t - li t| ≤ ∫ t in (2:ℝ)..(N:ℝ), (Cr * t * Real.exp (-cr * Real.sqrt (Real.log t)) + B) := by
        have hf : IntervalIntegrable (fun t => |primeCount t - li t|) MeasureTheory.volume 2 N := by
          simpa [norm_mul, norm_ofReal_sub, e_norm] using hint.norm
        have hg : IntervalIntegrable (fun t => Cr * t * Real.exp (-cr * Real.sqrt (Real.log t)) + B) MeasureTheory.volume 2 N := h1.add intervalIntegrable_const
        exact intervalIntegral.integral_mono_on (by exact_mod_cast hN2) hf hg hpoint
      have hsum : ∫ t in (2:ℝ)..(N:ℝ), (Cr * t * Real.exp (-cr * Real.sqrt (Real.log t)) + B) = (∫ t in (2:ℝ)..(N:ℝ), Cr * t * Real.exp (-cr * Real.sqrt (Real.log t))) + (∫ t in (2:ℝ)..(N:ℝ), B) := by
        exact intervalIntegral.integral_add h1 intervalIntegrable_const
      nlinarith [hptint, hmain, hB, hsum]
    exact le_trans hnorm hle_int
  -- triangle inequality + absorption
  have htri : ‖((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β)
      - (2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t))
      - (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t))‖
      ≤ |primeCount (N:ℝ) - li (N:ℝ)| + 2 * Real.pi * |β| * 6 + 2 * Real.pi * |β| * (Cr * Ci * (N:ℝ)^2 * Real.exp (-cr * Real.sqrt (logN N / 2)) + B * (N:ℝ)) := by
    have h1 := norm_sub_le (((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β) - (2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t))) ((2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t)))
    have h2 := norm_sub_le (((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β)) ((2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t)))
    have ha : ‖((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β)‖ = |primeCount (N:ℝ) - li (N:ℝ)| := by
      rw [norm_mul, norm_ofReal_sub, e_norm, mul_one]
    have hb : ‖(2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t))‖ ≤ 2 * Real.pi * |β| * 6 := by
      rw [norm_mul]
      have hnorm : ‖2 * Real.pi * Complex.I * β‖ = 2 * Real.pi * |β| := by
        rw [show 2 * Real.pi * Complex.I * β = ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I by
          norm_num; ring]
        rw [norm_mul, Complex.norm_I, mul_one, norm_ofReal_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left hπ0 (by positivity : 0 ≤ 2 * Real.pi * |β|)
    have hc : ‖(2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t))‖ ≤ 2 * Real.pi * |β| * (Cr * Ci * (N:ℝ)^2 * Real.exp (-cr * Real.sqrt (logN N / 2)) + B * (N:ℝ)) := by
      rw [norm_mul]
      have hnorm : ‖2 * Real.pi * Complex.I * β‖ = 2 * Real.pi * |β| := by
        rw [show 2 * Real.pi * Complex.I * β = ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I by
          norm_num; ring]
        rw [norm_mul, Complex.norm_I, mul_one, norm_ofReal_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left hRint (by positivity : 0 ≤ 2 * Real.pi * |β|)
    nlinarith [h1, h2, ha, hb, hc]
  -- absorption
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h4L := h4 (logN N) hx4
  have h2L := h2 (logN N) hx2
  have h3L := h3 (logN N) hx3
  have h4div : Real.exp ((logN N) ^ (1 / 4 : ℝ)) / (N:ℝ) ≤ 1 / (logN N)^4 := by
    have heq : Real.exp ((logN N) ^ (1 / 4 : ℝ)) / (N:ℝ) = Real.exp ((logN N) ^ (1 / 4 : ℝ) - logN N) := by
      rw [logN]
      have h := (show Real.exp (Real.log (N:ℝ) ^ (1 / 4 : ℝ)) / Real.exp (Real.log (N:ℝ)) = Real.exp (Real.log (N:ℝ) ^ (1 / 4 : ℝ) - Real.log (N:ℝ)) from by rw [← Real.exp_sub])
      simpa [Real.exp_log hNpos] using h
    rw [heq]
    exact h4L
  have hβe : |β| ≤ Real.exp ((logN N) ^ (1 / 4 : ℝ)) / (N:ℝ) := by
    have hdiv : (Real.exp ((logN N) ^ (1 / 4 : ℝ)) / (N:ℝ)) * (N:ℝ) = Real.exp ((logN N) ^ (1 / 4 : ℝ)) := by
      field_simp [ne_of_gt hNpos]
    nlinarith [hβN, hdiv]
  have hβL : |β| ≤ 1 / (logN N)^4 := le_trans hβe h4div
  have hT1 : |primeCount (N:ℝ) - li (N:ℝ)| ≤ Cπ * (N:ℝ) / (logN N)^4 := hRsmall
  have hT2 : 2 * Real.pi * |β| * 6 ≤ 12 * Real.pi * (N:ℝ) / (logN N)^4 := by
    have hle : 2 * Real.pi * |β| * 6 ≤ 12 * Real.pi * (1 / (logN N)^4) := by
      have hmul := mul_le_mul_of_nonneg_left hβL (by positivity : 0 ≤ 12 * Real.pi)
      nlinarith [hmul]
    have hle2 : 12 * Real.pi * (1 / (logN N)^4) ≤ 12 * Real.pi * ((N:ℝ) / (logN N)^4) := by
      have hdiv : 1 / (logN N)^4 ≤ (N:ℝ) / (logN N)^4 := by
        have hpos : 0 < (logN N)^4 := by positivity
        exact (div_le_div_iff_of_pos_right hpos).mpr (by exact_mod_cast (by omega : 1 ≤ N) : (1:ℝ) ≤ (N:ℝ))
      exact mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 12 * Real.pi)
    have hdiv2 : 12 * Real.pi * ((N:ℝ) / (logN N)^4) = 12 * Real.pi * (N:ℝ) / (logN N)^4 := by ring
    nlinarith [hle, hle2, hdiv2]
  have hT3 : 2 * Real.pi * |β| * (Cr * Ci * (N:ℝ)^2 * Real.exp (-cr * Real.sqrt (logN N / 2))) ≤ 2 * Real.pi * Cr * Ci * (N:ℝ) / (logN N)^4 := by
    have hβN2 : |β| * ((N:ℝ)^2) ≤ Real.exp ((logN N) ^ (1 / 4 : ℝ)) * (N:ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hβN (le_of_lt hNpos)
      simpa [pow_two, mul_assoc] using hmul
    have hmain : 2 * Real.pi * |β| * (Cr * Ci * (N:ℝ)^2 * Real.exp (-cr * Real.sqrt (logN N / 2))) ≤ 2 * Real.pi * Cr * Ci * (N:ℝ) * Real.exp ((logN N) ^ (1 / 4 : ℝ) - cr * Real.sqrt (logN N / 2)) := by
      have hle : |β| * (Cr * Ci * (N:ℝ)^2 * Real.exp (-cr * Real.sqrt (logN N / 2))) ≤ Cr * Ci * (Real.exp ((logN N) ^ (1 / 4 : ℝ)) * (N:ℝ)) * Real.exp (-cr * Real.sqrt (logN N / 2)) := by
        have h1 := mul_le_mul_of_nonneg_right hβN2 (le_of_lt (Real.exp_pos (-cr * Real.sqrt (logN N / 2))))
        have hCrCi : 0 ≤ Cr * Ci := mul_nonneg (le_of_lt hCr) (le_of_lt hCi)
        have h2 := mul_le_mul_of_nonneg_left h1 hCrCi
        nlinarith [h2]
      have hexp : Real.exp ((logN N) ^ (1 / 4 : ℝ) - cr * Real.sqrt (logN N / 2)) = Real.exp ((logN N) ^ (1 / 4 : ℝ)) * Real.exp (-cr * Real.sqrt (logN N / 2)) := by
        calc
          Real.exp ((logN N) ^ (1 / 4 : ℝ) - cr * Real.sqrt (logN N / 2)) = Real.exp ((logN N) ^ (1 / 4 : ℝ)) / Real.exp (cr * Real.sqrt (logN N / 2)) := by rw [Real.exp_sub]
          _ = Real.exp ((logN N) ^ (1 / 4 : ℝ)) * (Real.exp (cr * Real.sqrt (logN N / 2)))⁻¹ := by rw [div_eq_mul_inv]
          _ = Real.exp ((logN N) ^ (1 / 4 : ℝ)) * Real.exp (-(cr * Real.sqrt (logN N / 2))) := by rw [Real.exp_neg (cr * Real.sqrt (logN N / 2))]
          _ = Real.exp ((logN N) ^ (1 / 4 : ℝ)) * Real.exp (-cr * Real.sqrt (logN N / 2)) := by ring_nf
      rw [hexp]
      have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * Real.pi)
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
    have hmono : Real.exp ((logN N) ^ (1 / 4 : ℝ) - cr * Real.sqrt (logN N / 2)) ≤ 1 / (logN N)^4 := le_trans h2L h3L
    have hfin : 2 * Real.pi * Cr * Ci * (N:ℝ) * Real.exp ((logN N) ^ (1 / 4 : ℝ) - cr * Real.sqrt (logN N / 2)) ≤ 2 * Real.pi * Cr * Ci * (N:ℝ) / (logN N)^4 := by
      have h1 := mul_le_mul_of_nonneg_left hmono (mul_nonneg (by positivity : 0 ≤ 2 * Real.pi * Cr * Ci) (le_of_lt hNpos))
      simpa [div_eq_mul_inv, mul_assoc, mul_comm] using h1
    nlinarith [hmain, hfin]
  have hT4 : 2 * Real.pi * |β| * (B * (N:ℝ)) ≤ 2 * Real.pi * B * (N:ℝ) / (logN N)^4 := by
    have hβN' : |β| * (N:ℝ) ≤ Real.exp ((logN N) ^ (1 / 4 : ℝ)) := hβN
    have h4N : Real.exp ((logN N) ^ (1 / 4 : ℝ)) ≤ (N:ℝ) / (logN N)^4 := by
      have hexpL : Real.exp (logN N) = (N:ℝ) := by rw [logN]; exact Real.exp_log hNpos
      have hcalc : Real.exp ((logN N) ^ (1 / 4 : ℝ)) = Real.exp ((logN N) ^ (1 / 4 : ℝ) - logN N) * Real.exp (logN N) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hcalc, hexpL]
      have hmul := mul_le_mul_of_nonneg_right h4L (le_of_lt hNpos)
      simpa [div_eq_mul_inv, mul_comm] using hmul
    have hmain : |β| * (B * (N:ℝ)) ≤ B * (N:ℝ) / (logN N)^4 := by
      have h1 : |β| * (B * (N:ℝ)) ≤ B * Real.exp ((logN N) ^ (1 / 4 : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hβN' hBpos
        have hcomm : |β| * (B * (N:ℝ)) = B * (|β| * (N:ℝ)) := by ring
        rw [hcomm]
        exact hmul
      have h2 : B * Real.exp ((logN N) ^ (1 / 4 : ℝ)) ≤ B * ((N:ℝ) / (logN N)^4) := by
        exact mul_le_mul_of_nonneg_left h4N hBpos
      have h3 : B * ((N:ℝ) / (logN N)^4) = B * (N:ℝ) / (logN N)^4 := by ring
      exact le_trans h1 (le_trans h2 (le_of_eq h3))
    have hfin : 2 * Real.pi * |β| * (B * (N:ℝ)) ≤ 2 * Real.pi * (B * (N:ℝ) / (logN N)^4) := by
      have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 2 * Real.pi)
      simpa [mul_assoc] using hmul
    have hdiv : 2 * Real.pi * (B * (N:ℝ) / (logN N)^4) = 2 * Real.pi * B * (N:ℝ) / (logN N)^4 := by
      field_simp [ne_of_gt (by positivity : 0 < (logN N)^4)]
    exact le_trans hfin (le_of_eq hdiv)
  rw [mul_add] at htri
  calc
    ‖((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β)
        - (2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t))
        - (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t))‖
        ≤ |primeCount (N:ℝ) - li (N:ℝ)| + 2 * Real.pi * |β| * 6 + (2 * Real.pi * |β| * (Cr * Ci * (N:ℝ)^2 * Real.exp (-cr * Real.sqrt (logN N / 2))) + 2 * Real.pi * |β| * (B * (N:ℝ))) := htri
    _ ≤ C * (N:ℝ) / (logN N)^4 := by
      dsimp [C]
      ring_nf at hT1 hT2 hT3 hT4 ⊢
      nlinarith [hT1, hT2, hT3, hT4]

/-- Transfer identity: `∑e − ∫₂ᴺe/log = R(N)e − 2πiβ∫₀²π·e − 2πiβ∫₂ᴺR·e` (R = π − li). -/
lemma transfer_identity (N : ℕ) (β : ℝ) (hN : 2 ≤ N) :
    (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), e (β * (p : ℝ)))
        - (∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t))
      = ((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β)
        - (2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t))
        - (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t)) := by
  have hNreal : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  rw [prime_sum_abelStieltjes N β]
  rw [← li_e_byParts N β hN]
  have hsplit : (∫ t in (0:ℝ)..(N:ℝ), (primeCount t : ℂ) * e (β * t))
      = (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t))
        + (∫ t in (2:ℝ)..(N:ℝ), (primeCount t : ℂ) * e (β * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals (primeCount_e_intervalIntegrable 0 2 β) (primeCount_e_intervalIntegrable 2 N β)).symm
  have hecont : ContinuousOn (fun t : ℝ => e (β * t)) (Set.uIcc (2:ℝ) (N:ℝ)) :=
    (e_continuous.comp (continuous_const.mul continuous_id)).continuousOn
  have hlicont : ContinuousOn (fun t : ℝ => ((li t : ℝ) : ℂ)) (Set.uIcc (2:ℝ) (N:ℝ)) :=
    li_continuousOn (N:ℝ) hNreal
  have hli_int : IntervalIntegrable (fun t : ℝ => (li t : ℂ) * e (β * t)) MeasureTheory.volume 2 N :=
    (hlicont.mul hecont).intervalIntegrable
  have hsub : (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t))
      = (∫ t in (2:ℝ)..(N:ℝ), (primeCount t : ℂ) * e (β * t))
        - (∫ t in (2:ℝ)..(N:ℝ), (li t : ℂ) * e (β * t)) := by
    rw [show (fun t : ℝ => ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t)) = (fun t : ℝ => (primeCount t : ℂ) * e (β * t) - (li t : ℂ) * e (β * t)) from by
      funext t; ring]
    exact intervalIntegral.integral_sub (primeCount_e_intervalIntegrable 2 N β) hli_int
  rw [hsplit, hsub]
  ring


/-- Assembly identity: transfer+geometric decomposition of Σ e − (v/L + Φ₁/L² + Φ₂/L³). -/
lemma prime_sum_expansion_identity (N : ℕ) (β : ℝ) (hN : 2 ≤ N) :
    (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), e (β * (p : ℝ)))
        - (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)
      = ((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β)
        - (2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t))
        - (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t))
        + ((∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t))
            - (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)) := by
  have htrans' : (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), e (β * (p : ℝ)))
        = (∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t))
            + (((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β)
              - (2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t))
              - (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t))) := by
    have htrans := transfer_identity N β hN
    rw [sub_eq_iff_eq_add.mp htrans]
    ring
  rw [htrans']
  ring

/-- Lemma 9.5 third-order: sum_p e(pβ) = v/L + Φ₁/L² + Φ₂/L³ + O(N/L⁴) (asymptotic form, faithful to the paper's (9.6)). -/
lemma prime_sum_expansion :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ →
      ‖(∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), e (β * (p : ℝ)))
          - (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)‖
        ≤ C₀ * (N : ℝ) / (logN N)^4 := by
  rcases transfer_bound with ⟨C, hC, N₀T, hT⟩
  refine ⟨C + 95, by positivity, ?_⟩
  refine ⟨max N₀T 3, by omega, ?_⟩
  intro N hN β hβ
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 < N := by omega
  have hNT : N₀T ≤ N := le_trans (le_max_left N₀T 3) hN
  have hTbound := hT N hNT β hβ
  have hgeom := geometric_error_bound N β hN2
  have hid := prime_sum_expansion_identity N β hN2
  have hLpos : 0 < logN N := logN_pos N hN1
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2L : 2 / logN N ≤ 54 * (N:ℝ) / (logN N)^4 := by
    have hlog_le : logN N ≤ 3 * (N:ℝ) ^ (1 / 3 : ℝ) := by
      have h := Real.log_le_self (show (0:ℝ) ≤ (N:ℝ) ^ (1 / 3 : ℝ) from Real.rpow_nonneg (le_of_lt hNpos) _)
      have h3 := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)
      rw [Real.log_rpow hNpos (1 / 3 : ℝ)] at h3
      simpa [logN] using h3
    have hcube : (logN N)^3 ≤ 27 * (N:ℝ) := by
      have h3cube : (3 * (N:ℝ) ^ (1 / 3 : ℝ))^3 = 27 * (N:ℝ) := by
        rw [mul_pow]
        have hrpow : ((N:ℝ) ^ (1 / 3 : ℝ))^3 = (N:ℝ) := by
          rw [pow_three]
          rw [← Real.rpow_add hNpos (1 / 3 : ℝ) (1 / 3 : ℝ)]
          norm_num
          rw [← Real.rpow_add hNpos (1 / 3 : ℝ) (2 / 3 : ℝ)]
          norm_num
        rw [hrpow]
        norm_num
      nlinarith [pow_le_pow_left₀ (le_of_lt hLpos) hlog_le 3, h3cube]
    have hL4 : (logN N)^4 = (logN N) * (logN N)^3 := by ring
    calc
      2 / logN N = 2 * (logN N)^3 / (logN N)^4 := by
        rw [hL4]
        field_simp [ne_of_gt hLpos]
      _ ≤ 2 * (27 * (N:ℝ)) / (logN N)^4 := by
        exact (div_le_div_iff_of_pos_right (by positivity : 0 < (logN N)^4)).mpr
          (mul_le_mul_of_nonneg_left hcube (by norm_num : (0:ℝ) ≤ 2))
      _ = 54 * (N:ℝ) / (logN N)^4 := by ring
  rw [hid]
  have htri := norm_add_le (((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β) - (2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t)) - (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t))) ((∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t)) - (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3))
  have hsum : C * (N:ℝ) / (logN N)^4 + (41 * (N:ℝ) / (logN N)^4 + 2 / logN N) ≤ (C + 95) * (N:ℝ) / (logN N)^4 := by
    field_simp [ne_of_gt (by positivity : 0 < (logN N)^4)] at h2L ⊢
    nlinarith [h2L]
  calc
    ‖(((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β) - (2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t)) - (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t))) + ((∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t)) - (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3))‖
        ≤ ‖((primeCount (N:ℝ) : ℂ) - (li (N:ℝ) : ℂ)) * e ((N:ℝ) * β) - (2 * Real.pi * Complex.I * β) * (∫ t in (0:ℝ)..(2:ℝ), (primeCount t : ℂ) * e (β * t)) - (2 * Real.pi * Complex.I * β) * (∫ t in (2:ℝ)..(N:ℝ), ((primeCount t : ℂ) - (li t : ℂ)) * e (β * t))‖ + ‖((∫ t in (2:ℝ)..(N:ℝ), (1 / Real.log t : ℂ) * e (β * t)) - (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3))‖ := htri
    _ ≤ C * (N:ℝ) / (logN N)^4 + (41 * (N:ℝ) / (logN N)^4 + 2 / logN N) := add_le_add hTbound hgeom
    _ ≤ (C + 95) * (N:ℝ) / (logN N)^4 := hsum

lemma weight_sub (N p : ℕ) (hN1 : 1 < N) (hp : 0 < p) :
    weight N p = 1 - Real.log (p : ℝ) / Real.log (N : ℝ) := by
  unfold weight
  rw [Real.log_div (by exact_mod_cast (ne_of_gt (by omega : 0 < N)) : (N:ℝ) ≠ 0) (by exact_mod_cast (ne_of_gt hp) : (p:ℝ) ≠ 0)]
  field_simp [show (Real.log (N:ℝ)) ≠ 0 from ne_of_gt (Real.log_pos (by exact_mod_cast hN1 : (1:ℝ) < (N:ℝ)))]

lemma weight_abel (N : ℕ) (β : ℝ) :
    (∑ n ∈ Finset.range (N + 1), (weight N n : ℂ) * e (β * (n : ℝ)) * (vonMangoldt n : ℂ)) =
      (weight N N : ℂ) * e (β * (N : ℝ)) * chebyshevPsi (N : ℝ)
        - ∑ n ∈ Finset.range N, (((weight N (n + 1) : ℂ) * e (β * ((n + 1) : ℝ))) - (weight N n : ℂ) * e (β * (n : ℝ))) * chebyshevPsi (n : ℝ) := by
  have habel := vonMangoldt_sum_abel N (fun n => (weight N n : ℂ) * e (β * (n : ℝ)))
  -- align chebyshevPsi
  simpa [chebyshevPsi, Nat.floor_natCast, mul_assoc, mul_comm, mul_left_comm] using habel

lemma log_one_add_le (x : ℝ) (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos hpos
  simpa using h

lemma log_diff_le (n : ℕ) (hn : 0 < n) :
    |Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)| ≤ 1 / (n : ℝ) := by
  have hlt : Real.log (n : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_lt_log (by exact_mod_cast hn : (0:ℝ) < (n:ℝ)) (by exact_mod_cast (Nat.lt_succ_self n))
  rw [abs_of_neg (sub_neg.mpr hlt)]
  rw [neg_sub]
  rw [show Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) from by
    rw [← Real.log_div (by exact_mod_cast (ne_of_gt (by omega : 0 < n+1)) : ((n+1:ℕ):ℝ) ≠ 0) (by exact_mod_cast (ne_of_gt hn) : (n:ℝ) ≠ 0)]
    rw [show ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) from by field_simp [show (n:ℝ) ≠ 0 from by exact_mod_cast (ne_of_gt hn)]; norm_num [Nat.cast_add, Nat.cast_one]]]
  exact log_one_add_le (1 / (n : ℝ)) (by positivity : 0 ≤ 1 / (n : ℝ))

lemma weight_diff_le (N n : ℕ) (hN1 : 1 < N) (hn : 0 < n) :
    |weight N (n + 1) - weight N n| ≤ 1 / ((n : ℝ) * Real.log (N : ℝ)) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1 : (1:ℝ) < (N:ℝ))
  have hw1 := weight_sub N (n+1) hN1 (by omega : 0 < n+1)
  have hw2 := weight_sub N n hN1 hn
  rw [hw1, hw2]
  have hdiff : (1 - Real.log ((n + 1 : ℕ) : ℝ) / Real.log (N : ℝ)) - (1 - Real.log (n : ℝ) / Real.log (N : ℝ))
      = (Real.log (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) / Real.log (N : ℝ) := by ring
  rw [hdiff]
  rw [abs_div]
  rw [abs_of_nonneg (le_of_lt hlogN_pos)]
  have hld := log_diff_le n hn
  have hdiv := div_le_div_of_nonneg_right hld (le_of_lt hlogN_pos)
  rwa [show (1 / (n : ℝ)) / Real.log (N : ℝ) = 1 / ((n : ℝ) * Real.log (N : ℝ)) from by
    field_simp [show (n:ℝ) ≠ 0 from by exact_mod_cast (ne_of_gt hn), show (Real.log (N:ℝ)) ≠ 0 from ne_of_gt hlogN_pos]] at hdiv

/-- |weight N n| ≤ 1(N>1, 0<n≤N). -/
lemma weight_abs_le_one (N n : ℕ) (hN1 : 1 < N) (hn : 0 < n) (hnN : n ≤ N) : |weight N n| ≤ 1 := by
  rw [abs_of_nonneg (weight_nonneg N n hN1 hn hnN)]
  rw [weight_sub N n hN1 hn]
  have hlog_n : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ (n:ℝ))
  have hlog_N_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1 : (1:ℝ) < (N:ℝ))
  have hle : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast hn : (0:ℝ) < (n:ℝ)) (by exact_mod_cast hnN : (n:ℝ) ≤ (N:ℝ))
  have hratio : Real.log (n : ℝ) / Real.log (N : ℝ) ≤ 1 := by rw [div_le_iff₀ hlog_N_pos]; simpa using hle
  have hnonneg : 0 ≤ Real.log (n : ℝ) / Real.log (N : ℝ) := div_nonneg hlog_n (le_of_lt hlog_N_pos)
  linarith



/-- ‖e x − e y‖ ≤ 4π|x−y|(2π|x−y| ≤ 1). -/
lemma e_norm_sub_le (x y : ℝ) (h : 2 * Real.pi * |x - y| ≤ 1) :
    ‖e x - e y‖ ≤ 4 * Real.pi * |x - y| := by
  have hfac : e x - e y = e y * (e (x - y) - 1) := by
    have hx : e x = e y * e (x - y) := by
      unfold e
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hx]
    ring
  rw [hfac, norm_mul, e_norm, one_mul]
  have hnorm : ‖2 * Real.pi * Complex.I * (x - y)‖ = 2 * Real.pi * |x - y| := by
    rw [norm_mul]
    rw [show ‖2 * Real.pi * Complex.I‖ = 2 * Real.pi from by norm_num [Complex.norm_I, Real.pi_pos.le]]
    rw [norm_ofReal_sub]
  have hx := Complex.norm_exp_sub_one_le (by rw [hnorm]; exact h)
  rw [hnorm] at hx
  rw [show (2 : ℝ) * (2 * Real.pi * |x - y|) = 4 * Real.pi * |x - y| from by ring] at hx
  simpa [e, Complex.ofReal_sub] using hx



/-- ‖f(n+1) − f(n)‖ ≤ 1/(n·log N) + 4π|β|,f n = weight N n · e(βn). -/
lemma weight_e_diff_le (N n : ℕ) (hN1 : 1 < N) (hn : 0 < n) (hnN : n ≤ N) (β : ℝ) (hβ : 2 * Real.pi * |β| ≤ 1) :
    ‖(weight N (n+1) : ℂ) * e (β * ((n+1 : ℕ) : ℝ)) - (weight N n : ℂ) * e (β * (n : ℝ))‖
      ≤ 1 / ((n : ℝ) * Real.log (N : ℝ)) + 4 * Real.pi * |β| := by
  have hdecomp : (weight N (n+1) : ℂ) * e (β * ((n+1 : ℕ) : ℝ)) - (weight N n : ℂ) * e (β * (n : ℝ))
      = ((weight N (n+1) - weight N n : ℝ) : ℂ) * e (β * ((n+1 : ℕ) : ℝ)) + (weight N n : ℂ) * (e (β * ((n+1 : ℕ) : ℝ)) - e (β * (n : ℝ))) := by
    push_cast
    ring
  rw [hdecomp]
  have htri := norm_add_le (((weight N (n+1) - weight N n : ℝ) : ℂ) * e (β * ((n+1 : ℕ) : ℝ))) ((weight N n : ℂ) * (e (β * ((n+1 : ℕ) : ℝ)) - e (β * (n : ℝ))))
  have h1 : ‖((weight N (n+1) - weight N n : ℝ) : ℂ) * e (β * ((n+1 : ℕ) : ℝ))‖ ≤ 1 / ((n : ℝ) * Real.log (N : ℝ)) := by
    rw [norm_mul, norm_ofReal_abs, e_norm, mul_one]
    exact weight_diff_le N n hN1 hn
  have hw : ‖(weight N n : ℂ)‖ ≤ 1 := by
    rw [norm_ofReal_abs]
    exact weight_abs_le_one N n hN1 hn hnN
  have hsub : |β * ((n : ℝ) + 1) - β * (n : ℝ)| = |β| := by
    rw [← mul_sub]
    rw [show ((n : ℝ) + 1) - (n : ℝ) = 1 from by ring]
    rw [mul_one]
  have he : ‖e (β * ((n+1 : ℕ) : ℝ)) - e (β * (n : ℝ))‖ ≤ 4 * Real.pi * |β| := by
    have h := e_norm_sub_le (β * ((n : ℝ) + 1)) (β * (n : ℝ)) (by simpa [hsub] using hβ)
    simpa [show ((n+1 : ℕ) : ℝ) = (n : ℝ) + 1 from by norm_num [Nat.cast_add, Nat.cast_one], hsub] using h
  have h2 : ‖(weight N n : ℂ) * (e (β * ((n+1 : ℕ) : ℝ)) - e (β * (n : ℝ)))‖ ≤ 4 * Real.pi * |β| := by
    rw [norm_mul]
    have h2a := mul_le_mul_of_nonneg_left he (norm_nonneg (weight N n : ℂ))
    have h2b := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 4 * Real.pi * |β|)
    nlinarith [h2a, h2b]
  linarith [htri, h1, h2]

lemma sum_chebyshevPsi_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ N : ℕ, (∑ n ∈ Finset.range N, chebyshevPsi (n : ℝ)) ≤ C₁ * (N : ℝ) ^ 2 := by
  rcases chebyshevPsi_le_const_mul with ⟨C₁, hC₁, hψle⟩
  refine ⟨C₁, hC₁, ?_⟩
  intro N
  have hsum : (∑ n ∈ Finset.range N, chebyshevPsi (n : ℝ)) ≤ ∑ n ∈ Finset.range N, C₁ * (n : ℝ) := by
    exact Finset.sum_le_sum (fun n hn => by
      by_cases hn0 : n = 0
      · subst n; simp [chebyshevPsi, vonMangoldt, mul_nonneg (le_of_lt hC₁) (by norm_num : (0:ℝ) ≤ 0)]
      · have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hn0))
        exact hψle (n : ℝ) hn1)
  have hsum2 : (∑ n ∈ Finset.range N, C₁ * (n : ℝ)) = C₁ * (∑ n ∈ Finset.range N, (n : ℝ)) := by
    rw [Finset.mul_sum]
  have hsum3 : (∑ n ∈ Finset.range N, (n : ℝ)) ≤ (N : ℝ)^2 := by
    have h : (∑ n ∈ Finset.range N, (n : ℝ)) ≤ ∑ n ∈ Finset.range N, (N : ℝ) := by
      exact Finset.sum_le_sum (fun n hn => by exact_mod_cast (le_of_lt (Finset.mem_range.mp hn)))
    have h2 : (∑ n ∈ Finset.range N, (N : ℝ)) = (N : ℝ) * (N : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h2] at h
    simpa [pow_two] using h
  nlinarith [hsum, hsum2, hsum3, hC₁]

lemma sum_chebyshevPsi_div_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ N : ℕ, (∑ n ∈ Finset.range N, chebyshevPsi (n : ℝ) / (n : ℝ)) ≤ C₁ * (N : ℝ) := by
  rcases chebyshevPsi_le_const_mul with ⟨C₁, hC₁, hψle⟩
  refine ⟨C₁, hC₁, ?_⟩
  intro N
  have hsum : (∑ n ∈ Finset.range N, chebyshevPsi (n : ℝ) / (n : ℝ)) ≤ ∑ n ∈ Finset.range N, C₁ := by
    exact Finset.sum_le_sum (fun n hn => by
      by_cases hn0 : n = 0
      · subst n
        simp [chebyshevPsi, vonMangoldt]
        exact le_of_lt hC₁
      · have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hn0))
        have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
        have h := hψle (n : ℝ) hn1
        exact (div_le_iff₀ hnpos).mpr (by simpa [mul_comm] using h))
  have hsum2 : (∑ n ∈ Finset.range N, C₁) = C₁ * (N : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_comm]
  nlinarith [hsum, hsum2]

lemma weight_e_diff_uniform_le (N n : ℕ) (hN1 : 1 < N) (hn : 0 < n) (hnN : n ≤ N) (β : ℝ) (hβ : 2 * Real.pi * |β| ≤ 1) :
    ‖(weight N (n+1) : ℂ) * e (β * ((n+1 : ℕ) : ℝ)) - (weight N n : ℂ) * e (β * (n : ℝ))‖
      ≤ 1 / Real.log (N : ℝ) + 4 * Real.pi * |β| := by
  have h := weight_e_diff_le N n hN1 hn hnN β hβ
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1 : (1:ℝ) < (N:ℝ))
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
  have hmul : Real.log (N : ℝ) ≤ (n : ℝ) * Real.log (N : ℝ) := by
    simpa [one_mul] using (mul_le_mul_of_nonneg_right hn1 (le_of_lt hlogN_pos))
  have hle : 1 / ((n : ℝ) * Real.log (N : ℝ)) ≤ 1 / Real.log (N : ℝ) := one_div_le_one_div_of_le hlogN_pos hmul
  nlinarith [h, hle]

lemma weight_abel_error_le (N : ℕ) (hN1 : 1 < N) (β : ℝ) (hβ : 2 * Real.pi * |β| ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      (∑ n ∈ Finset.range N, ‖((weight N (n+1) : ℂ) * e (β * ((n+1 : ℕ) : ℝ)) - (weight N n : ℂ) * e (β * (n : ℝ)))‖ * chebyshevPsi (n : ℝ))
        ≤ (1 / Real.log (N : ℝ) + 4 * Real.pi * |β|) * C * (N : ℝ)^2 := by
  rcases sum_chebyshevPsi_le with ⟨C, hC, hsumψ⟩
  refine ⟨C, hC, ?_⟩
  have hsum : (∑ n ∈ Finset.range N, ‖((weight N (n+1) : ℂ) * e (β * ((n+1 : ℕ) : ℝ)) - (weight N n : ℂ) * e (β * (n : ℝ)))‖ * chebyshevPsi (n : ℝ))
      ≤ ∑ n ∈ Finset.range N, (1 / Real.log (N : ℝ) + 4 * Real.pi * |β|) * chebyshevPsi (n : ℝ) := by
    exact Finset.sum_le_sum (fun n hn => by
      by_cases hn0 : n = 0
      · subst n
        simp [chebyshevPsi, vonMangoldt]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        have hnN : n ≤ N := le_of_lt (Finset.mem_range.mp hn)
        have h := weight_e_diff_uniform_le N n hN1 hnpos hnN β hβ
        have hnn : 0 ≤ chebyshevPsi (n : ℝ) := by
          unfold chebyshevPsi
          exact Finset.sum_nonneg (fun k _ => vonMangoldt_nonneg k)
        exact mul_le_mul_of_nonneg_right h hnn)
  have hsum2 : (∑ n ∈ Finset.range N, (1 / Real.log (N : ℝ) + 4 * Real.pi * |β|) * chebyshevPsi (n : ℝ))
      = (1 / Real.log (N : ℝ) + 4 * Real.pi * |β|) * (∑ n ∈ Finset.range N, chebyshevPsi (n : ℝ)) := by
    rw [Finset.mul_sum]
  have hnonneg : 0 ≤ 1 / Real.log (N : ℝ) + 4 * Real.pi * |β| := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hsumψ N) hnonneg
  nlinarith [hsum, hsum2, hmul]

lemma weight_e_boundary (N : ℕ) (hN1 : 1 < N) (β : ℝ) :
    (weight N N : ℂ) * e (β * (N : ℝ)) * chebyshevPsi (N : ℝ) = 0 := by
  rw [weight_self N hN1]
  simp

lemma log_div_deriv (N : ℕ) (t : ℝ) (ht : 0 < t) (hN : 0 < N) :
    HasDerivAt (fun s : ℝ => Real.log ((N : ℝ) / s)) (-(1 / t)) t := by
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => Real.log ((N : ℝ) / s)) t := by
    exact (Real.differentiableAt_log (by
      rw [div_ne_zero_iff]
      exact ⟨by exact_mod_cast (ne_of_gt hN), ne_of_gt ht⟩)).comp t ((differentiableAt_const (N : ℝ)).div differentiableAt_id (ne_of_gt ht))
  have hderiv : deriv (fun s : ℝ => Real.log ((N : ℝ) / s)) t = -(1 / t) := by
    have hfun : (fun s : ℝ => Real.log ((N : ℝ) / s)) =ᶠ[nhds t] (fun s : ℝ => Real.log (N : ℝ) - Real.log s) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [Real.log_div (by exact_mod_cast (ne_of_gt hN) : (N:ℝ) ≠ 0) (ne_of_gt hs)]
    rw [Filter.EventuallyEq.deriv_eq hfun]
    change deriv ((fun _ : ℝ => Real.log (N : ℝ)) - Real.log) t = -(1 / t)
    rw [deriv_sub (differentiableAt_const (Real.log (N:ℝ))) (Real.differentiableAt_log (by exact_mod_cast (ne_of_gt ht) : (t:ℝ) ≠ 0))]
    rw [deriv_const, Real.deriv_log]
    simp
  simpa [hderiv] using hdiff.hasDerivAt

lemma weightR_deriv (N : ℕ) (hN1 : 1 < N) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Real.log ((N : ℝ) / s) / Real.log (N : ℝ)) (-(1 / (t * Real.log (N : ℝ)))) t := by
  have hlogN_ne : Real.log (N : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast hN1 : (1:ℝ) < (N:ℝ)))
  have hmain := log_div_deriv N t ht (by omega : 0 < N)
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => Real.log ((N : ℝ) / s) / Real.log (N : ℝ)) t := by
    exact hmain.differentiableAt.div_const (Real.log (N : ℝ))
  have hderiv : deriv (fun s : ℝ => Real.log ((N : ℝ) / s) / Real.log (N : ℝ)) t = -(1 / (t * Real.log (N : ℝ))) := by
    rw [deriv_div_const (Real.log (N : ℝ))]
    rw [hmain.deriv]
    field_simp [ne_of_gt ht, hlogN_ne]
  simpa [hderiv] using hdiff.hasDerivAt



/-- ℂ derivative of weightC: deriv (log(N/t)/log N : ℂ) = (−1/(t·log N) : ℂ). -/
lemma weightC_deriv (N : ℕ) (hN1 : 1 < N) (t : ℝ) (ht : 0 < t) :
    deriv (fun s : ℝ => (Real.log ((N : ℝ) / s) / Real.log (N : ℝ) : ℂ)) t = ((-(1 / (t * Real.log (N : ℝ)))) : ℂ) := by
  have hfun : (fun s : ℝ => (Real.log ((N : ℝ) / s) / Real.log (N : ℝ) : ℂ)) = ⇑Complex.ofRealCLM ∘ (fun s : ℝ => Real.log ((N : ℝ) / s) / Real.log (N : ℝ)) := by
    funext s
    rw [← Complex.ofReal_div]
    rfl
  rw [hfun]
  have hclm_diff : DifferentiableAt ℝ (⇑Complex.ofRealCLM) (Real.log ((N : ℝ) / t) / Real.log (N : ℝ)) := Complex.ofRealCLM.differentiableAt
  rw [deriv.scomp t hclm_diff ((weightR_deriv N hN1 t ht).differentiableAt)]
  rw [ContinuousLinearMap.deriv Complex.ofRealCLM]
  rw [(weightR_deriv N hN1 t ht).deriv]
  simp

lemma weight_e_diff_integral (N n : ℕ) (β : ℝ) :
    (weight N (n+1) : ℂ) * e (β * ((n+1 : ℕ) : ℝ)) - (weight N n : ℂ) * e (β * (n : ℝ))
      = ((weight N (n+1) - weight N n : ℝ) : ℂ) * e (β * ((n+1 : ℕ) : ℝ))
        + (weight N n : ℂ) * (2 * Real.pi * Complex.I * β) * (∫ t in (n : ℝ)..((n+1 : ℕ) : ℝ), e (β * t)) := by
  rw [show (weight N (n+1) : ℂ) * e (β * ((n+1 : ℕ) : ℝ)) - (weight N n : ℂ) * e (β * (n : ℝ))
      = ((weight N (n+1) - weight N n : ℝ) : ℂ) * e (β * ((n+1 : ℕ) : ℝ)) + (weight N n : ℂ) * (e (β * ((n+1 : ℕ) : ℝ)) - e (β * (n : ℝ))) from by
    push_cast
    ring]
  rw [e_step_integral β n]
  ring

lemma weight_mul_logN (N n : ℕ) (hN1 : 1 < N) (hn : 0 < n) (hnN : n ≤ N) :
    weight N n * Real.log (N : ℝ) = Real.log ((N : ℝ) / (n : ℝ)) := by
  unfold weight
  field_simp [show (Real.log (N:ℝ)) ≠ 0 from ne_of_gt (Real.log_pos (by exact_mod_cast hN1 : (1:ℝ) < (N:ℝ)))]

lemma e_interval_integral_norm_le (β : ℝ) (n : ℕ) :
    ‖∫ t in (n : ℝ)..((n+1 : ℕ) : ℝ), e (β * t)‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => e (β * x)) (a := (n:ℝ)) (b := ((n+1:ℕ):ℝ)) (C := 1) (fun x hx => by
    rw [e_norm])
  simpa [Nat.cast_add, Nat.cast_one] using h

lemma chebyshevPsi_eq_add_pntError (t : ℝ) : chebyshevPsi t = t + pntError t := by
  unfold pntError
  ring

lemma sum_interval_integral_e (N : ℕ) (β : ℝ) :
    (∑ n ∈ Finset.range N, ∫ t in (n : ℝ)..((n+1 : ℕ) : ℝ), e (β * t)) = ∫ t in (0 : ℝ)..(N : ℝ), e (β * t) := by
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun t => e (β * t)) MeasureTheory.volume a b := fun a b => by
    simpa [Function.comp_def] using (e_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      rw [intervalIntegral.integral_add_adjacent_intervals (hI (0:ℝ) (N:ℝ)) (hI (N:ℝ) ((N+1:ℕ):ℝ))]

lemma sum_weight_eq_div (N : ℕ) (β : ℝ) (hN1 : 1 < N) :
    (∑ n ∈ Finset.range (N+1), (weight N n : ℂ) * e (β * (n : ℝ))) 
      = ((1 : ℂ) / (Real.log (N:ℝ) : ℂ)) * (∑ n ∈ Finset.range (N+1), (Real.log ((N:ℝ)/(n:ℝ)) : ℂ) * e (β * (n : ℝ))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  unfold weight
  have hlogN_ne : (Real.log (N:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by exact_mod_cast hN1 : (1:ℝ) < (N:ℝ))))
  rw [Complex.ofReal_div, div_eq_mul_inv, div_eq_mul_inv]
  ring

lemma sum_logWeight_eq_mul (N : ℕ) (β : ℝ) (hN1 : 1 < N) :
    (∑ n ∈ Finset.range (N + 1), (Real.log ((N : ℝ) / (n : ℝ)) : ℂ) * e (β * (n : ℝ)) * (vonMangoldt n : ℂ))
      = (Real.log (N : ℝ) : ℂ) * (∑ n ∈ Finset.range (N + 1), (weight N n : ℂ) * e (β * (n : ℝ)) * (vonMangoldt n : ℂ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hn0 : n = 0
  · subst n
    simp [weight, vonMangoldt, Real.log_zero]
  · rw [← weight_mul_logN N n hN1 (Nat.pos_of_ne_zero hn0) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    rw [Complex.ofReal_mul]
    ring

lemma logWeight_diff_le (N n : ℕ) (hN1 : 1 < N) (hn : 0 < n) :
    |Real.log ((N : ℝ) / ((n+1 : ℕ) : ℝ)) - Real.log ((N : ℝ) / (n : ℝ))| ≤ 1 / (n : ℝ) := by
  have hdiff : Real.log ((N : ℝ) / ((n+1 : ℕ) : ℝ)) - Real.log ((N : ℝ) / (n : ℝ)) = Real.log (n : ℝ) - Real.log ((n+1 : ℕ) : ℝ) := by
    rw [Real.log_div (by exact_mod_cast (ne_of_gt (by omega : 0 < N)) : (N:ℝ) ≠ 0) (by exact_mod_cast (ne_of_gt (by omega : 0 < n+1)) : ((n+1:ℕ):ℝ) ≠ 0)]
    rw [Real.log_div (by exact_mod_cast (ne_of_gt (by omega : 0 < N)) : (N:ℝ) ≠ 0) (by exact_mod_cast (ne_of_gt hn) : (n:ℝ) ≠ 0)]
    ring
  rw [hdiff]
  exact log_diff_le n hn

lemma sum_interval_integral_e_eq_v (N : ℕ) (β : ℝ) :
    (∑ n ∈ Finset.range N, ∫ t in (n : ℝ)..((n+1 : ℕ) : ℝ), e (β * t)) = v N β := by
  rw [sum_interval_integral_e]
  rfl

/-- v main term of the log-weighted prime sum: ΣΛ(n)e(βn) = v(β) + O(Ne^{−c√L}) (Abel partial summation + pnt_error_abel). -/
lemma vonMangoldt_exp_sum_eq_v :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ →
      ‖(∑ n ∈ Finset.range (N + 1), (vonMangoldt n : ℂ) * e (β * (n : ℝ))) - v N β‖
        ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
  rcases pnt_error_abel with ⟨c, hc, N₀, habel⟩
  refine ⟨c, hc, N₀, ?_⟩
  intro N hN β hβ
  rw [abelStieltjes_partial_summation N β]
  rw [smooth_approx_identity N β]
  exact habel N hN β hβ

/-- ψ − θ = Σ_{p^k, k≥2} log p ≤ √N·log²N (prime-power contribution, N ≥ 4). -/
lemma psi_minus_theta_bound (N : ℕ) (hN : 4 ≤ N) :
    chebyshevPsi (N : ℝ) - chebyshevTheta (N : ℝ) ≤ 16 * (Real.sqrt (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by
  unfold chebyshevPsi chebyshevTheta
  simp only [Nat.floor_natCast]
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN4 : (4:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  -- ψ − θ = Σ_{n non-prime} Λ(n)
  have hdiff : (∑ n ∈ Finset.range (N + 1), vonMangoldt n) - (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), Real.log (p : ℝ))
      = ∑ n ∈ Finset.range (N + 1), (if n.Prime then (0:ℝ) else vonMangoldt n) := by
    rw [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hnp : n.Prime
    · simp [hnp, vonMangoldt_prime n hnp]
    · simp [hnp]
  rw [hdiff]
  -- for each non-prime n, Λ(n) is either 0 or log(minFac) (prime power exp≥2, n≥4, minFac≤√n≤√N)
  have hle : (∑ n ∈ Finset.range (N + 1), (if n.Prime then (0:ℝ) else vonMangoldt n)) ≤ 16 * (Real.sqrt (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by
    have hfilter : (∑ n ∈ Finset.range (N + 1), (if n.Prime then (0:ℝ) else vonMangoldt n)) = ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime ∧ vonMangoldt n ≠ 0), vonMangoldt n := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hnp : n.Prime
      · simp [hnp]
      · by_cases hΛ : vonMangoldt n = 0
        · simp [hnp, hΛ]
        · simp [hnp, hΛ]
    rw [hfilter]
    have hper : ∀ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime ∧ vonMangoldt n ≠ 0), vonMangoldt n ≤ Real.log (N : ℝ) := by
      intro n hn
      have hnN : n ≤ N := by
        have h := (Finset.mem_filter.mp hn).1
        have h' := Finset.mem_range.mp h
        omega
      have hnpos : 0 < n := by
        have hnΛ : vonMangoldt n ≠ 0 := (Finset.mem_filter.mp hn).2.2
        by_contra h
        have hn0 : n = 0 := by omega
        rw [hn0] at hnΛ
        exact hnΛ vonMangoldt_zero
      exact le_trans (vonMangoldt_le_log n) (Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hnN))
    have hcard : ((Finset.range (N + 1)).filter (fun n => ¬ n.Prime ∧ vonMangoldt n ≠ 0)).card ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
      classical
      have h := Finset.card_le_card_of_injOn (s := (Finset.range (N + 1)).filter (fun n => ¬ n.Prime ∧ vonMangoldt n ≠ 0)) (t := (Finset.range (Nat.sqrt N + 1)).product (Finset.range (Nat.log 2 N + 1))) (fun n => (Nat.minFac n, Nat.log (Nat.minFac n) n)) ?_ ?_
      · simpa [Finset.card_product] using h
      · intro n hn
        have hnp : ¬ n.Prime := (Finset.mem_filter.mp hn).2.1
        have hnΛ : vonMangoldt n ≠ 0 := (Finset.mem_filter.mp hn).2.2
        have hn1 : 1 < n := by
          by_contra h
          have hnle : n ≤ 1 := by omega
          have h0 : vonMangoldt n = 0 := by unfold vonMangoldt; simp [hnle]
          exact hnΛ h0
        have hpp : ∃ k : ℕ, 0 < k ∧ (Nat.minFac n) ^ k = n := by
          by_contra h
          unfold vonMangoldt at hnΛ
          simp [show ¬ n ≤ 1 from by omega, h] at hnΛ
        rcases hpp with ⟨k, hkpos, hkeq⟩
        have hkge2 : 2 ≤ k := by
          by_cases hk1 : k = 1
          · subst k; simp at hkeq; exact (hnp (by rw [← hkeq]; exact Nat.minFac_prime (by omega : n ≠ 1))).elim
          · omega
        have hnN : n ≤ N := by
          have h := (Finset.mem_filter.mp hn).1
          have h' := Finset.mem_range.mp h
          omega
        have hmin_le : Nat.minFac n ≤ Nat.sqrt N := by
          have hmin2 : (Nat.minFac n)^2 ≤ n := by
            have hpos : 0 < Nat.minFac n := by
              have h2 : (2 : ℕ) ≤ Nat.minFac n := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
              omega
            calc (Nat.minFac n)^2 ≤ (Nat.minFac n)^k := Nat.pow_le_pow_right hpos hkge2
              _ = n := hkeq
          have h := Nat.sqrt_le_sqrt (le_trans hmin2 hnN)
          simpa [pow_two, Nat.sqrt_eq] using h
        have hlog2 : Nat.log (Nat.minFac n) n ≤ Nat.log 2 N := by
          have hpow : (Nat.minFac n) ^ (Nat.log (Nat.minFac n) n) ≤ n := Nat.pow_log_le_self (Nat.minFac n) (by omega : n ≠ 0)
          have h2 : (2:ℕ) ≤ Nat.minFac n := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
          have h2k : 2 ^ (Nat.log (Nat.minFac n) n) ≤ (Nat.minFac n) ^ (Nat.log (Nat.minFac n) n) := Nat.pow_le_pow_left h2 _
          have h2N : 2 ^ (Nat.log (Nat.minFac n) n) ≤ N := le_trans h2k (le_trans hpow hnN)
          exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2N
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmin_le), Finset.mem_range.mpr (Nat.lt_succ_of_le hlog2)⟩
      · intro a ha b hb hab
        have ha1 : 1 < a := by
          have hnΛ : vonMangoldt a ≠ 0 := (Finset.mem_filter.mp ha).2.2
          by_contra h; have hle : a ≤ 1 := by omega
          have h0 : vonMangoldt a = 0 := by unfold vonMangoldt; simp [hle]
          exact hnΛ h0
        have hb1 : 1 < b := by
          have hnΛ : vonMangoldt b ≠ 0 := (Finset.mem_filter.mp hb).2.2
          by_contra h; have hle : b ≤ 1 := by omega
          have h0 : vonMangoldt b = 0 := by unfold vonMangoldt; simp [hle]
          exact hnΛ h0
        have ha2 : (2:ℕ) ≤ Nat.minFac a := (Nat.minFac_prime (by omega : a ≠ 1)).two_le
        have hb2 : (2:ℕ) ≤ Nat.minFac b := (Nat.minFac_prime (by omega : b ≠ 1)).two_le
        have hmin : Nat.minFac a = Nat.minFac b := by
          have h := congrArg Prod.fst hab
          exact h
        have hlog : Nat.log (Nat.minFac a) a = Nat.log (Nat.minFac b) b := by
          have h := congrArg Prod.snd hab
          exact h
        have ha_pow : a = (Nat.minFac a) ^ (Nat.log (Nat.minFac a) a) := by
          have hnΛ : vonMangoldt a ≠ 0 := (Finset.mem_filter.mp ha).2.2
          have hpp : ∃ k : ℕ, 0 < k ∧ (Nat.minFac a) ^ k = a := by
            by_contra h
            unfold vonMangoldt at hnΛ
            simp [show ¬ a ≤ 1 from by omega, h] at hnΛ
          rcases hpp with ⟨k, hkpos, hkeq⟩
          have hpow_le : (Nat.minFac a) ^ (Nat.log (Nat.minFac a) a) ≤ a := Nat.pow_log_le_self (Nat.minFac a) (by omega : a ≠ 0)
          have hk_le : k ≤ Nat.log (Nat.minFac a) a := Nat.le_log_of_pow_le (by omega : 1 < Nat.minFac a) hkeq.le
          have hpow_ge : a ≤ (Nat.minFac a) ^ (Nat.log (Nat.minFac a) a) := by
            calc a = (Nat.minFac a)^k := hkeq.symm
              _ ≤ (Nat.minFac a) ^ (Nat.log (Nat.minFac a) a) := Nat.pow_le_pow_right (by omega : 0 < Nat.minFac a) hk_le
          exact le_antisymm hpow_ge hpow_le
        have hb_pow : b = (Nat.minFac b) ^ (Nat.log (Nat.minFac b) b) := by
          have hnΛ : vonMangoldt b ≠ 0 := (Finset.mem_filter.mp hb).2.2
          have hpp : ∃ k : ℕ, 0 < k ∧ (Nat.minFac b) ^ k = b := by
            by_contra h
            unfold vonMangoldt at hnΛ
            simp [show ¬ b ≤ 1 from by omega, h] at hnΛ
          rcases hpp with ⟨k, hkpos, hkeq⟩
          have hpow_le : (Nat.minFac b) ^ (Nat.log (Nat.minFac b) b) ≤ b := Nat.pow_log_le_self (Nat.minFac b) (by omega : b ≠ 0)
          have hk_le : k ≤ Nat.log (Nat.minFac b) b := Nat.le_log_of_pow_le (by omega : 1 < Nat.minFac b) hkeq.le
          have hpow_ge : b ≤ (Nat.minFac b) ^ (Nat.log (Nat.minFac b) b) := by
            calc b = (Nat.minFac b)^k := hkeq.symm
              _ ≤ (Nat.minFac b) ^ (Nat.log (Nat.minFac b) b) := Nat.pow_le_pow_right (by omega : 0 < Nat.minFac b) hk_le
          exact le_antisymm hpow_ge hpow_le
        calc a = (Nat.minFac a) ^ (Nat.log (Nat.minFac a) a) := ha_pow
          _ = (Nat.minFac b) ^ (Nat.log (Nat.minFac b) b) := by rw [hlog, hmin]
          _ = b := hb_pow.symm
    calc
      ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Prime ∧ vonMangoldt n ≠ 0), vonMangoldt n
          ≤ (((Finset.range (N + 1)).filter (fun n => ¬ n.Prime ∧ vonMangoldt n ≠ 0)).card : ℝ) * Real.log (N : ℝ) := by
            simpa using (Finset.sum_le_card_nsmul ((Finset.range (N + 1)).filter (fun n => ¬ n.Prime ∧ vonMangoldt n ≠ 0)) (fun n => vonMangoldt n) (Real.log (N : ℝ)) hper)
      _ ≤ ((Nat.sqrt N + 1) * (Nat.log 2 N + 1) : ℝ) * Real.log (N : ℝ) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ 16 * (Real.sqrt (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by
        have hsq : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (by positivity : 0 ≤ ((Nat.sqrt N : ℕ) : ℝ)) (by positivity : 0 ≤ (N : ℝ))]
          rw [← Nat.cast_pow]
          exact_mod_cast (show (Nat.sqrt N)^2 ≤ N from by simpa [pow_two] using Nat.sqrt_le N)
        have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have hexp : Real.exp (1 / 2) ≤ 2 := by
            have hsq' : (Real.exp (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
              rw [show (Real.exp (1 / 2)) ^ 2 = Real.exp 1 from by rw [pow_two, ← Real.exp_add]; norm_num]
              nlinarith [Real.exp_one_lt_d9]
            simpa [abs_of_nonneg (Real.exp_nonneg (1 / 2))] using (sq_le_sq.mp hsq')
          have hlog := Real.log_le_log (by positivity : 0 < Real.exp (1 / 2)) hexp
          simpa [Real.log_exp] using hlog
        have hlg : ((Nat.log 2 N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
          have h := natLog_mul_log_le 2 N (by norm_num) (by omega : 0 < N)
          have hnonneg : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hhalf hnonneg
          have hle : (Nat.log 2 N : ℝ) * (1 / 2) ≤ Real.log (N : ℝ) := le_trans hmul (by simpa using h)
          nlinarith
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have h := Real.sqrt_le_sqrt h4
          have h2 : Real.sqrt (4 : ℝ) = 2 := by norm_num
          nlinarith [h, h2]
        have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
          have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have h := Real.log_le_log (by norm_num : 0 < (4:ℝ)) h4
          have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
            have hlog4eq : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4:ℝ) = (2:ℝ)^2 from by norm_num, Real.log_pow]
              norm_num
            nlinarith [hhalf, hlog4eq]
          nlinarith [h, hlog4]
        have hs' : ((Nat.sqrt N + 1) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by nlinarith [hsq, hsqrt1]
        have hl' : ((Nat.log 2 N + 1) : ℝ) ≤ 3 * Real.log (N : ℝ) := by nlinarith [hlg, hlog1]
        have hprod : ((Nat.sqrt N + 1) * (Nat.log 2 N + 1) : ℝ) ≤ 6 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
          nlinarith [mul_le_mul hs' hl' (by positivity : 0 ≤ ((Nat.log 2 N + 1) : ℝ)) (by positivity : 0 ≤ (2 * Real.sqrt (N : ℝ)))]
        nlinarith [hprod, mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (sq_nonneg (Real.log (N:ℝ)))]
  exact hle


/-- At β=0, T_χ(0) = dirichletCharLSum χ N (non-coprime term χ=0). -/
lemma Tchi_zero_eq_dirichletCharLSum (N q i : ℕ) (hq : 0 < q) :
    Tchi N q i 0 = dirichletCharLSum (chiValue q i) (N : ℝ) := by
  unfold Tchi dirichletCharLSum
  have he : ∀ n, chiValue q i n * (vonMangoldt n : ℂ) * e (0 * (n : ℝ)) = chiValue q i n * (vonMangoldt n : ℂ) := by
    intro n
    simp [e]
  have hχ0 : ∀ n, ¬ Nat.Coprime n q → chiValue q i n = 0 := by
    intro n hnc
    rw [chiValue_eq_chiChar q i n hq]
    exact MulChar.map_nonunit (chiChar q i) (fun hunit => hnc ((ZMod.isUnit_iff_coprime n q).mp hunit))
  rw [Finset.sum_congr rfl (fun n hn => he n)]
  rw [Nat.floor_natCast]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun n => Nat.Coprime n q) (fun n => chiValue q i n * (vonMangoldt n : ℂ))]
  have h0 : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), chiValue q i n * (vonMangoldt n : ℂ)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hnc : ¬ Nat.Coprime n q := (Finset.mem_filter.mp hn).2
    rw [hχ0 n hnc, zero_mul]
  rw [h0, add_zero]

lemma exp_decay_tendsto (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => Real.exp (-c * (Real.log x) ^ (1/3:ℝ) / (Real.log (Real.log x)) ^ (1/3:ℝ))) Filter.atTop (nhds 0) := by
  have ho : (fun x : ℝ => Real.log (Real.log x)) =o[Filter.atTop] (fun x : ℝ => Real.log x) :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hdiv0 : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) Filter.atTop (nhds 0) :=
    ho.tendsto_div_nhds_zero
  have hpos : Filter.Eventually (fun x : ℝ => Real.log (Real.log x) / Real.log x ∈ Set.Ioi 0) Filter.atTop := by
    filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with x hx
    have hlogx : 1 < Real.log x := by
      have h := Real.log_lt_log (Real.exp_pos 1) hx
      rwa [Real.log_exp] at h
    have hloglog : 0 < Real.log (Real.log x) := Real.log_pos hlogx
    exact div_pos hloglog (lt_trans zero_lt_one hlogx)
  have hdiv0pos : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hdiv0, hpos⟩
  have hratio : Filter.Tendsto (fun x : ℝ => (Real.log x) / (Real.log (Real.log x))) Filter.atTop Filter.atTop := by
    have h := tendsto_inv_nhdsGT_zero.comp hdiv0pos
    refine h.congr' ?_
    filter_upwards [] with x
    change (Real.log (Real.log x) / Real.log x)⁻¹ = Real.log x / Real.log (Real.log x)
    rw [inv_div]
  have hpow : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ (1/3:ℝ) / (Real.log (Real.log x)) ^ (1/3:ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun x : ℝ => ((Real.log x) / (Real.log (Real.log x))) ^ (1/3:ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hratio
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with x hx
    have hlogx : 1 < Real.log x := by
      have h := Real.log_lt_log (Real.exp_pos 1) hx
      rwa [Real.log_exp] at h
    have hloglog : 0 < Real.log (Real.log x) := Real.log_pos hlogx
    rw [Real.div_rpow (le_of_lt (lt_trans zero_lt_one hlogx)) (le_of_lt hloglog)]
  have hneg : Filter.Tendsto (fun x : ℝ => -c * (Real.log x) ^ (1/3:ℝ) / (Real.log (Real.log x)) ^ (1/3:ℝ)) Filter.atTop Filter.atBot := by
    have hcmul : Filter.Tendsto (fun x : ℝ => c * ((Real.log x) ^ (1/3:ℝ) / (Real.log (Real.log x)) ^ (1/3:ℝ))) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc hpow
    have hneg' : Filter.Tendsto (fun x : ℝ => -(c * ((Real.log x) ^ (1/3:ℝ) / (Real.log (Real.log x)) ^ (1/3:ℝ)))) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hcmul
    refine hneg'.congr' ?_
    filter_upwards [] with x
    ring_nf
  exact Real.tendsto_exp_atBot.comp hneg


/-! ## §9.5 Note

There used to be a demonstrative lemma here, `nonprincipal_char_bound` (for `chiValue 3 1`),
which relied on the deleted over-broad VK axiom (the old version held for every `χ`, and is false for the principal character).
For the faithful form of VK see `Chapter9a_VKUniform.lean`; for the formal bounds in the `T_χ` chain see `Chapter9b`–`9f`.
-/



end
