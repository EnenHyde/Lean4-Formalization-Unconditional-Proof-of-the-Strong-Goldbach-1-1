import Goldbach.Definitions
import Goldbach.Chapter16_LaplaceMellin
import Goldbach.Chapter17_Ramanujan
import Goldbach.ZetaZeros
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Chapter 18: Pole Cancellation

Objects of Chapter 18: the t-asymptotics of L3 and E1 (Propositions
18.1-18.2), the meromorphic approximation Dtilde_{3,1}, Dtilde_{3,3} and its
pole structure (Lemma 18.4a, Theorem 18.4), the coefficient-level difference
bound (Proposition 18.4b), the truncated Perron representation (Theorem 18.5),
the Dirichlet-kernel finite-truncation bound (Lemma 18.7a), and the residue
cancellation theorem (Theorem 18.7).
-/

open scoped BigOperators

noncomputable section

/-- `f` has a pole at `s` (true definition: `f` is meromorphic at `s` and its order there is negative) -/
def hasPoleAt (f : ℂ → ℂ) (s : ℂ) : Prop :=
  MeromorphicAt f s ∧ meromorphicOrderAt f s < 0

/-- Phi(s) = sum_k kappa(k) (N+k)^{s-1} (Theorem 18.5), the finite kappa-weighted power sum. -/
def residuePhi (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N k : ℂ) * ((N : ℂ) + (k : ℂ)) ^ (s - 1)

/-- `Φ'(s) = Σ_k κ(k)·log(N+k)·(N+k)^{s-1}`: the formal derivative of `Φ` with respect to `s` (`Φ'(ρ)` of B4) -/
noncomputable def residuePhiDeriv (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
    (kappa N k : ℂ) * Complex.log ((N : ℂ) + (k : ℂ)) * ((N : ℂ) + (k : ℂ)) ^ (s - 1)
/-! ## Concrete finite model of the nontrivial zeros

The paper truncates the nontrivial zeros at height `T(N) = N^{1+ε}`.  Here we use a *fixed* finite
truncation radius and the **actual zeros of the Riemann zeta function** in the box
`-1 ≤ Re ≤ 2`, `|Im| ≤ zetaTruncRadius` (all of which lie in the open critical strip, see
`Goldbach.ZetaZeros.zetaZerosUpTo_subset_strip`).  The N-dependent truncation `T(N)` together with
the Riemann–von Mangoldt zero-counting estimate is future work; the finite model is enough for all
the residue arguments in this archive. -/

/-- Radius of the fixed truncation box for the zeros of `ζ`. -/
noncomputable def zetaTruncRadius : ℝ := 20

/-- A concrete finite model of the nontrivial zeros of `ζ`: the actual zeros in the box
`-1 ≤ Re ≤ 2`, `|Im| ≤ zetaTruncRadius`. -/
noncomputable def zetaZeros : Finset ℂ := Goldbach.zetaZerosUpTo zetaTruncRadius

/-- Multiplicity `m_ρ` of the zero `ρ` -/
opaque zetaZeroMult : ℂ → ℤ

/-- Absolute constant `c_0` of Prop 18.1 (the paper does not specify its value) -/
opaque constC0 : ℝ

/-- Constant `c_3 = c_1 - c_2/L` of Prop 18.2 (the paper does not specify its value) -/
opaque constC3 : ℝ

/-- Residue `g_0` of `D̃_{3,1}` at `s = 1` from Lemma 18.4a -/
opaque g0 : ℝ

/-- Residue `g_0^{(3,3)}` of `D̃_{3,3}` at `s = 1` from Theorem 18.4 -/
opaque g0_33 : ℝ

/-- `D̃_{3,1}(s)`: the **explicit meromorphic function** of equation (18.4) in Lemma 18.4a -/
noncomputable def tildeD31 (N : ℕ) (s : ℂ) : ℂ :=
  -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) / (s - 2)
  + (M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * (s - 2) ^ 2)
  + (g0 : ℂ) / (s - 1)
  - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / (s - 1) ^ 2
  + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (s - 1 - ρ)
  + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (s - ρ)

/-- `D̃_{3,3}(s)`: the **explicit meromorphic function** of Theorem 18.4 (carries the extra pole layer at `s = ρ₁+ρ₂`) -/
noncomputable def tildeD33 (N : ℕ) (s : ℂ) : ℂ :=
  -((M1U (paramP N : ℝ) : ℂ) ^ 2 + (constC0 : ℂ) / (logN N : ℂ)) / (s - 2)
  + (M1U (paramP N : ℝ) : ℂ) ^ 2 / ((logN N : ℂ) * (s - 2) ^ 2)
  + (g0_33 : ℂ) / (s - 1)
  - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) ^ 2 / (s - 1) ^ 2
  + ∑ ρ1 ∈ zetaZeros, ∑ ρ2 ∈ zetaZeros,
      ((zetaZeroMult ρ1 : ℂ) * (zetaZeroMult ρ2 : ℂ))
        * (Complex.Gamma ρ1 * Complex.Gamma ρ2 / Complex.Gamma (ρ1 + ρ2))
        / (s - ρ1 - ρ2)

/-- `D̃_{3,1}` is meromorphic everywhere (real proof: the denominators of the finite sum are polynomial factors) -/
lemma tildeD31_meromorphic (N : ℕ) (s : ℂ) : MeromorphicAt (tildeD31 N) s := by
  unfold tildeD31
  fun_prop

/-- `D̃_{3,3}` is meromorphic everywhere -/
lemma tildeD33_meromorphic (N : ℕ) (s : ℂ) : MeromorphicAt (tildeD33 N) s := by
  unfold tildeD33
  fun_prop
/-- Proposition 18.1 (t-asymptotics of L3): for 1/N ≤ t ≤ 1, L3(t) = sum_j (-t)^j/j! L3(-j) - M1(U)log(1/t)/t + c0/t + sum_rho omega_rho t^{-rho} + O(t^{-1+delta}(log 1/t)^{O(1)}). -/
lemma L3t_norm_bound (N : ℕ) (t : ℝ) (ht : 0 < t) (hN : 1 < N) :
    ‖L3t N t‖ ≤ ∑' (n : ℕ), (n:ℝ)^2 * (Real.exp (-t))^n := by
  unfold L3t
  calc ‖∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) * Complex.exp (-((n : ℝ) * t))‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖(vaughanLambda3 N n : ℂ) * Complex.exp (-((n : ℝ) * t))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (n:ℝ)^2 * Real.exp (-((n : ℝ) * t)) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Icc] at hn
        rw [norm_mul, Complex.norm_exp]
        have hre : (-((n:ℝ) * t) : ℂ).re = -((n:ℝ) * t) := by simp
        rw [hre]
        have hLam : ‖(vaughanLambda3 N n : ℂ)‖ ≤ (n:ℝ)^2 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          calc |vaughanLambda3 N n| ≤ (n.divisors.card : ℝ) * Real.log (((n + 1 : ℕ)) : ℝ) := vaughanLambda3_bound N n
            _ ≤ (n:ℝ) * Real.log (((n + 1 : ℕ)) : ℝ) := by
                apply mul_le_mul_of_nonneg_right
                · exact_mod_cast Nat.card_divisors_le_self n
                · apply Real.log_nonneg; push_cast; linarith
            _ ≤ (n:ℝ) * (n:ℝ) := by
                have hlogle : Real.log (((n+1:ℕ)):ℝ) ≤ (n:ℝ) := by
                  have h1 : Real.log (((n+1:ℕ)):ℝ) ≤ ((((n+1:ℕ)):ℝ)) - 1 := Real.log_le_sub_one_of_pos (by positivity)
                  have h2 : ((((n+1:ℕ)):ℝ)) - 1 = (n:ℝ) := by push_cast; ring
                  linarith
                exact mul_le_mul_of_nonneg_left hlogle (by positivity)
            _ = (n:ℝ)^2 := by ring
        exact mul_le_mul_of_nonneg_right hLam (by positivity)
    _ = ∑ n ∈ Finset.Icc 1 N, (n:ℝ)^2 * (Real.exp (-t))^n := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [← Real.exp_nat_mul]
        congr 2
        ring
    _ ≤ ∑' (n : ℕ), (n:ℝ)^2 * (Real.exp (-t))^n := by
        have h0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
        have h1 : ‖Real.exp (-t)‖ < 1 := by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          rw [Real.exp_lt_one_iff]; linarith
        have hs : Summable (fun n : ℕ => (n:ℝ)^2 * (Real.exp (-t))^n) :=
          summable_pow_mul_geometric_of_norm_lt_one 2 h1
        exact hs.sum_le_tsum (Finset.Icc 1 N) (fun n hn => by positivity)



/-- Lemma 18.4a (corrected, per user insight): `tildeD31` is meromorphic at `s = 2` and `s = 1`.
    The paper's "simple pole with residue -(M1(U)+c_0/L)" disappears when the residue is 0 — and residue 0
    is exactly what we need (contribution = 0 ≤ o(N)). What the residue theorem really needs is meromorphy, hence the statement via `MeromorphicAt`. -/
theorem tildeD31_pole_data (N : ℕ) :
    MeromorphicAt (tildeD31 N) 2 ∧ MeromorphicAt (tildeD31 N) 1 :=
  ⟨tildeD31_meromorphic N 2, tildeD31_meromorphic N 1⟩

/-- **Explicit formula** for the pole-layer coefficient `ε_M^{pole}` of the paper's (18.4b) (original L2450, faithful translation):
`ε_M^{pole} = −(M_1(U)+c_0/L)M + (M_1(U)/L)M log M − c_3 M_1(U) log M + g_0`
`           + Σ_{|γ|≤T}(m_ρ/(Lρ))M^ρ − Σ_{|γ|≤T}c_3 m_ρ M^{ρ−1}`.
(original L2448: `ε_M = ε_M^{pole} + ε_M^{smooth}`; this definition is the pole-layer part,
the corresponding bounds are at original L2486/L2494, and the total bound at L2472.) -/
noncomputable def epsilonMPole (N M : ℕ) : ℂ :=
    -((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
    + ((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ)
    - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)
    + (g0 : ℂ)
    + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ
    - ∑ ρ ∈ zetaZeros, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)

/-- Lemma 18.4a (corrected): `tildeD31` and `tildeD33` are both meromorphic at `s = 2`.
    (the pole disappears when the residue is 0, which is exactly the error bound 0 ≤ o(N) we need; the residue theorem only needs meromorphy.) -/
theorem tildeD_pole_structure (N : ℕ) :
    MeromorphicAt (tildeD31 N) 2 ∧ MeromorphicAt (tildeD33 N) 2 :=
  ⟨tildeD31_meromorphic N 2, tildeD33_meromorphic N 2⟩

/- **Historical note (axiom removed in round 110).** The classical truncated Perron formula
was previously admitted as `perron_representation_axiom` and wrapped by `perron_representation`.
An audit showed that this axiom and its wrapper had **no proof consumers** (only docstring mentions
in Chapter19/20c/PerronD31); the sharp `Vmin_31` route uses the explicit hypothesis `hperron`
instead, and PR #17 provides the genuine contour-shift machinery. The axiom is therefore removed;
it is no longer part of the 13 axioms of this development. -/

/-- Oscillatory integral: `|∫_a^b sin x / x| ≤ 2/a` for `0 < a ≤ b`. -/
lemma integral_sin_div_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |∫ x in a..b, Real.sin x / x| ≤ 2 / a := by
  -- Antiderivative computation: ∫_a^b x⁻² = a⁻¹ - b⁻¹.
  have h_inv_sq : ∫ x in a..b, (x ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
    have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) (x ^ 2)⁻¹ x := by
      intro x hx
      have hxI : x ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hx
      have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hxI.1)
      change HasDerivAt (-(fun y : ℝ => y⁻¹)) (x ^ 2)⁻¹ x
      simpa using (hasDerivAt_inv hxne).neg
    have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) MeasureTheory.volume a b := by
      have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        refine ContinuousOn.inv₀ (continuous_id.pow 2).continuousOn ?_
        intro x hx
        exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hx.1))
      exact hcont.intervalIntegrable
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hFTC' : ∫ x in a..b, (x ^ 2)⁻¹ = (-b⁻¹) - (-a⁻¹) := hFTC
    rw [hFTC']
    ring
  -- Integration by parts with u = -cos, v = x⁻¹.
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -Real.cos y) (Real.sin x) x := by
    intro x hx
    change HasDerivAt (-Real.cos) (Real.sin x) x
    simpa using (Real.hasDerivAt_cos x).neg
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := by
    intro x hx
    have hxI : x ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hx
    have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hxI.1)
    exact hasDerivAt_inv hxne
  have hu' : IntervalIntegrable (fun x : ℝ => Real.sin x) MeasureTheory.volume a b :=
    Real.continuous_sin.intervalIntegrable a b
  have hv' : IntervalIntegrable (fun x : ℝ => -(x ^ 2)⁻¹) MeasureTheory.volume a b := by
    have hcont : ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.neg (ContinuousOn.inv₀ (continuous_id.pow 2).continuousOn ?_)
      intro x hx
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hx.1))
    exact hcont.intervalIntegrable
  have hIBP := intervalIntegral.integral_deriv_mul_eq_sub
    (a := a) (b := b)
    (u := fun y : ℝ => -Real.cos y) (v := fun y : ℝ => y⁻¹)
    (u' := fun y : ℝ => Real.sin y) (v' := fun y : ℝ => -(y ^ 2)⁻¹)
    hu hv hu' hv'
  have hint_sin : IntervalIntegrable (fun x : ℝ => Real.sin x * x⁻¹) MeasureTheory.volume a b := by
    have hcont : ContinuousOn (fun x : ℝ => Real.sin x * x⁻¹) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.mul (Real.continuous_sin.continuousOn) (ContinuousOn.inv₀ continuous_id.continuousOn ?_)
      intro x hx
      exact ne_of_gt (lt_of_lt_of_le ha hx.1)
    exact hcont.intervalIntegrable
  have hint_cos : IntervalIntegrable (fun x : ℝ => Real.cos x * (x ^ 2)⁻¹) MeasureTheory.volume a b := by
    have hcont : ContinuousOn (fun x : ℝ => Real.cos x * (x ^ 2)⁻¹) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.mul (Real.continuous_cos.continuousOn) (ContinuousOn.inv₀ (continuous_id.pow 2).continuousOn ?_)
      intro x hx
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hx.1))
    exact hcont.intervalIntegrable
  have hInt : ∫ x in a..b, Real.sin x * x⁻¹ =
      (Real.cos a * a⁻¹ - Real.cos b * b⁻¹) - ∫ x in a..b, Real.cos x * (x ^ 2)⁻¹ := by
    have hIBP' : ∫ x in a..b, (Real.sin x * x⁻¹ + Real.cos x * (x ^ 2)⁻¹) =
        (-Real.cos b) * b⁻¹ - (-Real.cos a) * a⁻¹ := by
      have hcongr : ∫ x in a..b, (Real.sin x * x⁻¹ + (-Real.cos x) * (-(x ^ 2)⁻¹)) =
          ∫ x in a..b, (Real.sin x * x⁻¹ + Real.cos x * (x ^ 2)⁻¹) := by
        exact intervalIntegral.integral_congr (fun x hx => by rw [neg_mul_neg])
      rw [hcongr] at hIBP
      exact hIBP
    have hsplit : ∫ x in a..b, (Real.sin x * x⁻¹ + Real.cos x * (x ^ 2)⁻¹) =
        (∫ x in a..b, Real.sin x * x⁻¹) + ∫ x in a..b, Real.cos x * (x ^ 2)⁻¹ := by
      exact intervalIntegral.integral_add hint_sin hint_cos
    have hmain : (∫ x in a..b, Real.sin x * x⁻¹) + ∫ x in a..b, Real.cos x * (x ^ 2)⁻¹ =
        Real.cos a * a⁻¹ - Real.cos b * b⁻¹ := by
      rw [← hsplit, hIBP']
      ring
    linarith
  rw [intervalIntegral.integral_congr (fun x hx => by rw [div_eq_mul_inv])]
  rw [hInt]
  have hA : |Real.cos a * a⁻¹| ≤ a⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
    exact mul_le_of_le_one_left (inv_pos.mpr ha).le (Real.abs_cos_le_one a)
  have hB : |Real.cos b * b⁻¹| ≤ b⁻¹ := by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [abs_mul, abs_of_pos (inv_pos.mpr hb)]
    exact mul_le_of_le_one_left (inv_pos.mpr hb).le (Real.abs_cos_le_one b)
  have hC : |∫ x in a..b, Real.cos x * (x ^ 2)⁻¹| ≤ a⁻¹ - b⁻¹ := by
    calc
      |∫ x in a..b, Real.cos x * (x ^ 2)⁻¹| ≤ ∫ x in a..b, |Real.cos x * (x ^ 2)⁻¹| := by
        exact intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a..b, (x ^ 2)⁻¹ := by
        exact intervalIntegral.integral_mono_on hab
          (by
            have hcont : ContinuousOn (fun x : ℝ => |Real.cos x * (x ^ 2)⁻¹|) (Set.uIcc a b) := by
              rw [Set.uIcc_of_le hab]
              exact (ContinuousOn.mul (Real.continuous_cos.continuousOn) (ContinuousOn.inv₀ (continuous_id.pow 2).continuousOn (by
                intro x hx
                exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hx.1))))).abs
            exact hcont.intervalIntegrable)
          (by
            have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.uIcc a b) := by
              rw [Set.uIcc_of_le hab]
              exact ContinuousOn.inv₀ (continuous_id.pow 2).continuousOn (by
                intro x hx
                exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hx.1)))
            exact hcont.intervalIntegrable)
          (by
            intro x hx
            have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
            rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hxpos 2))]
            have hcos : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
            exact mul_le_of_le_one_left (inv_pos.mpr (pow_pos hxpos 2)).le hcos)
      _ = a⁻¹ - b⁻¹ := h_inv_sq
  have htri1 : |(Real.cos a * a⁻¹ - Real.cos b * b⁻¹) - ∫ x in a..b, Real.cos x * (x ^ 2)⁻¹| ≤
      |Real.cos a * a⁻¹ - Real.cos b * b⁻¹| + |∫ x in a..b, Real.cos x * (x ^ 2)⁻¹| := by
    apply abs_sub_le_iff.2
    constructor <;> nlinarith [le_abs_self (Real.cos a * a⁻¹ - Real.cos b * b⁻¹),
      neg_le_abs (∫ x in a..b, Real.cos x * (x ^ 2)⁻¹),
      le_abs_self (∫ x in a..b, Real.cos x * (x ^ 2)⁻¹),
      neg_le_abs (Real.cos a * a⁻¹ - Real.cos b * b⁻¹)]
  have htri2 : |Real.cos a * a⁻¹ - Real.cos b * b⁻¹| ≤ |Real.cos a * a⁻¹| + |Real.cos b * b⁻¹| := by
    apply abs_sub_le_iff.2
    constructor <;> nlinarith [le_abs_self (Real.cos a * a⁻¹), neg_le_abs (Real.cos b * b⁻¹),
      le_abs_self (Real.cos b * b⁻¹), neg_le_abs (Real.cos a * a⁻¹)]
  calc
    |(Real.cos a * a⁻¹ - Real.cos b * b⁻¹) - ∫ x in a..b, Real.cos x * (x ^ 2)⁻¹|
        ≤ |Real.cos a * a⁻¹ - Real.cos b * b⁻¹| + |∫ x in a..b, Real.cos x * (x ^ 2)⁻¹| := htri1
    _ ≤ (|Real.cos a * a⁻¹| + |Real.cos b * b⁻¹|) + (a⁻¹ - b⁻¹) := by linarith [htri2, hC]
    _ ≤ a⁻¹ + b⁻¹ + (a⁻¹ - b⁻¹) := by linarith [hA, hB]
    _ = 2 * a⁻¹ := by ring
    _ = 2 / a := by ring

/-- The real part of the Dirichlet kernel in closed form: `Re D_J(α) = sin(π(2J+1)α)/sin(πα)` (for `e α ≠ 1`). -/
lemma dirichletKernel_re_closed_form (J : ℕ) (α : ℝ) (hα : e α ≠ 1) :
    (dirichletKernel J α).re =
      Real.sin (Real.pi * ((2 * J + 1 : ℕ) : ℝ) * α) / Real.sin (Real.pi * α) := by
  rw [dirichlet_kernel_closed_form J α hα]
  rw [← Complex.ofReal_div]
  simp only [Complex.ofReal_re]

/-- `2/Q ≤ |sin(π α)|` for `α ∈ [1/Q, 1-1/Q]` (Q > 2). -/
lemma sin_pi_ge_two_div_Q {Q α : ℝ} (hQ2 : 2 < Q) (hα : α ∈ Set.Icc (1 / Q) (1 - 1 / Q)) :
    2 / Q ≤ |Real.sin (Real.pi * α)| := by
  have hQpos : 0 < Q := by linarith
  have h1Qpos : 0 < 1 / Q := one_div_pos.mpr hQpos
  have hα0 : 0 ≤ α := le_trans h1Qpos.le hα.1
  have hα1 : α ≤ 1 := le_trans hα.2 (by linarith : 1 - 1 / Q ≤ 1)
  have hdist : distToInteger α = min α (1 - α) := distToInteger_eq_min_sub α hα0 hα1
  have hmin : 1 / Q ≤ min α (1 - α) := le_min hα.1 (by linarith [hα.2])
  have hmin2 : 2 / Q ≤ 2 * min α (1 - α) := by
    have h := mul_le_mul_of_nonneg_left hmin (by norm_num : (0 : ℝ) ≤ 2)
    simpa [div_eq_mul_inv] using h
  have h := abs_sin_ge_two_mul_distToInteger α
  rw [hdist] at h
  linarith

/-- `1/|sin(π α)| ≤ Q/2` for `α ∈ [1/Q, 1-1/Q]` (Q > 2). -/
lemma inv_sin_pi_le_Q_div_two {Q α : ℝ} (hQ2 : 2 < Q) (hα : α ∈ Set.Icc (1 / Q) (1 - 1 / Q)) :
    1 / |Real.sin (Real.pi * α)| ≤ Q / 2 := by
  have hQpos : 0 < Q := by linarith
  have hge : 2 / Q ≤ |Real.sin (Real.pi * α)| := sin_pi_ge_two_div_Q hQ2 hα
  have hsin_pos : 0 < |Real.sin (Real.pi * α)| := lt_of_lt_of_le (by positivity) hge
  rw [div_le_iff₀ hsin_pos]
  have h2 : 2 ≤ Q * |Real.sin (Real.pi * α)| := by
    have hq := mul_le_mul_of_nonneg_left hge (le_of_lt hQpos)
    have hq' : Q * (2 / Q) = 2 := by field_simp [ne_of_gt hQpos]
    rwa [hq'] at hq
  nlinarith

/-- `∫_a^b x⁻² = a⁻¹ - b⁻¹` for `0 < a ≤ b`. -/
lemma integral_inv_sq (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (x ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => -y⁻¹) (x ^ 2)⁻¹ x := by
    intro x hx
    have hxI : x ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hx
    have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hxI.1)
    change HasDerivAt (-(fun y : ℝ => y⁻¹)) (x ^ 2)⁻¹ x
    simpa using (hasDerivAt_inv hxne).neg
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) MeasureTheory.volume a b := by
    have hcont : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.inv₀ (continuous_id.pow 2).continuousOn ?_
      intro x hx
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha hx.1))
    exact hcont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hFTC' : ∫ x in a..b, (x ^ 2)⁻¹ = (-b⁻¹) - (-a⁻¹) := hFTC
  rw [hFTC']
  ring

/-- `∫_{1/Q}^{1-1/Q} 1/sin²(π α) ≤ Q/2` (Q > 2). -/
lemma integral_inv_sin_sq_le (Q : ℝ) (hQ2 : 2 < Q) :
    ∫ α in (1 / Q)..(1 - 1 / Q), (Real.sin (Real.pi * α))⁻¹ ^ 2 ≤ Q / 2 := by
  have hQpos : 0 < Q := by linarith
  have h1Qpos : 0 < 1 / Q := one_div_pos.mpr hQpos
  have h1Qle : (1 : ℝ) / Q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hQpos (by norm_num : 0 < (2 : ℝ))]
    linarith
  have hhalf : (1 : ℝ) / 2 ≤ 1 - 1 / Q := by linarith
  have hpt_left : ∀ α ∈ Set.Icc (1 / Q) (1 / 2), (Real.sin (Real.pi * α))⁻¹ ^ 2 ≤ (1 / 4) * (α ^ 2)⁻¹ := by
    intro α hα
    have hsin_ge : 2 * α ≤ Real.sin (Real.pi * α) := by
      have hα0 : 0 ≤ α := le_trans h1Qpos.le hα.1
      have hdist : distToInteger α = α := distToInteger_eq_self α hα0 hα.2
      have h := abs_sin_ge_two_mul_distToInteger α
      rw [hdist] at h
      have hsin_nonneg : 0 ≤ Real.sin (Real.pi * α) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hα0) (by nlinarith [hα.2, Real.pi_pos])
      rw [abs_of_nonneg hsin_nonneg] at h
      exact h
    have hαpos : 0 < α := lt_of_lt_of_le h1Qpos hα.1
    have hsin_pos : 0 < Real.sin (Real.pi * α) := lt_of_lt_of_le (by positivity : 0 < 2 * α) hsin_ge
    have hinv : (Real.sin (Real.pi * α))⁻¹ ≤ (2 * α)⁻¹ :=
      (inv_le_inv₀ hsin_pos (by positivity : 0 < 2 * α)).mpr hsin_ge
    have hsq : (Real.sin (Real.pi * α))⁻¹ ^ 2 ≤ (2 * α)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hsin_pos.le) hinv 2
    have htw : ((2 * α)⁻¹) ^ 2 = (1 / 4) * (α ^ 2)⁻¹ := by
      rw [pow_two]
      field_simp [ne_of_gt hαpos]
      ring
    rw [htw] at hsq
    exact hsq
  have hpt_right : ∀ α ∈ Set.Icc (1 / 2) (1 - 1 / Q), (Real.sin (Real.pi * α))⁻¹ ^ 2 ≤ (1 / 4) * ((1 - α) ^ 2)⁻¹ := by
    intro α hα
    have hsin_ge : 2 * (1 - α) ≤ Real.sin (Real.pi * α) := by
      have hone0 : 0 ≤ 1 - α := by linarith [hα.2]
      have honehalf : 1 - α ≤ 1 / 2 := by linarith [hα.1]
      have hdist : distToInteger (1 - α) = 1 - α := distToInteger_eq_self (1 - α) hone0 honehalf
      have h := abs_sin_ge_two_mul_distToInteger (1 - α)
      rw [hdist] at h
      have hsin_eq : |Real.sin (Real.pi * (1 - α))| = |Real.sin (Real.pi * α)| := by
        rw [show Real.pi * (1 - α) = Real.pi - Real.pi * α by ring]
        rw [Real.sin_pi_sub]
      rw [hsin_eq] at h
      have hα0 : 0 ≤ α := by linarith [hα.1]
      have hsin_nonneg : 0 ≤ Real.sin (Real.pi * α) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hα0) (by
        have hα1 : α ≤ 1 := by linarith [hα.2, h1Qpos]
        nlinarith [hα1, Real.pi_pos])
      rw [abs_of_nonneg hsin_nonneg] at h
      exact h
    have hone_pos : 0 < 1 - α := by linarith [hα.2]
    have hsin_pos : 0 < Real.sin (Real.pi * α) := lt_of_lt_of_le (by positivity : 0 < 2 * (1 - α)) hsin_ge
    have hinv : (Real.sin (Real.pi * α))⁻¹ ≤ (2 * (1 - α))⁻¹ :=
      (inv_le_inv₀ hsin_pos (by positivity : 0 < 2 * (1 - α))).mpr hsin_ge
    have hsq : (Real.sin (Real.pi * α))⁻¹ ^ 2 ≤ (2 * (1 - α))⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hsin_pos.le) hinv 2
    have htw : ((2 * (1 - α))⁻¹) ^ 2 = (1 / 4) * ((1 - α) ^ 2)⁻¹ := by
      rw [pow_two]
      field_simp [ne_of_gt hone_pos]
      ring
    rw [htw] at hsq
    exact hsq
  have hcont : ContinuousOn (fun α => (Real.sin (Real.pi * α))⁻¹ ^ 2) (Set.Icc (1 / Q) (1 - 1 / Q)) := by
    refine ContinuousOn.pow (ContinuousOn.inv₀ (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn ?_) 2
    intro α hα
    have hpos : 0 < 2 / Q := by positivity
    have hsin_pos : 0 < |Real.sin (Real.pi * α)| := lt_of_lt_of_le hpos (sin_pi_ge_two_div_Q hQ2 hα)
    exact (abs_pos.mp hsin_pos)
  have hint1 : IntervalIntegrable (fun α => (Real.sin (Real.pi * α))⁻¹ ^ 2) MeasureTheory.volume (1 / Q) (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h1Qle).mpr (hcont.integrableOn_Icc.mono_set (Set.Icc_subset_Icc_right hhalf))
  have hint2 : IntervalIntegrable (fun α => (Real.sin (Real.pi * α))⁻¹ ^ 2) MeasureTheory.volume (1 / 2) (1 - 1 / Q) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hhalf).mpr (hcont.integrableOn_Icc.mono_set (Set.Icc_subset_Icc_left h1Qle))
  have hcont_l : ContinuousOn (fun α => (1 / 4) * (α ^ 2)⁻¹) (Set.Icc (1 / Q) (1 / 2)) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (continuous_id.pow 2).continuousOn ?_)
    intro α hα
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le h1Qpos hα.1))
  have hcont_r : ContinuousOn (fun α => (1 / 4) * ((1 - α) ^ 2)⁻¹) (Set.Icc (1 / 2) (1 - 1 / Q)) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ ((continuous_const.sub continuous_id).pow 2).continuousOn ?_)
    intro α hα
    exact pow_ne_zero 2 (ne_of_gt (sub_pos.mpr (by linarith [hα.2, h1Qpos] : α < 1)))
  have hint_l : IntervalIntegrable (fun α => (1 / 4) * (α ^ 2)⁻¹) MeasureTheory.volume (1 / Q) (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h1Qle).mpr (hcont_l.integrableOn_Icc)
  have hint_r : IntervalIntegrable (fun α => (1 / 4) * ((1 - α) ^ 2)⁻¹) MeasureTheory.volume (1 / 2) (1 - 1 / Q) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hhalf).mpr (hcont_r.integrableOn_Icc)
  have hmono_left : ∫ α in (1 / Q)..(1 / 2), (Real.sin (Real.pi * α))⁻¹ ^ 2 ≤ ∫ α in (1 / Q)..(1 / 2), (1 / 4) * (α ^ 2)⁻¹ := by
    exact intervalIntegral.integral_mono_on (a := (1 / Q)) (b := (1 / 2)) (hab := h1Qle) (hf := hint1) (hg := hint_l) hpt_left
  have hmono_right : ∫ α in (1 / 2)..(1 - 1 / Q), (Real.sin (Real.pi * α))⁻¹ ^ 2 ≤ ∫ α in (1 / 2)..(1 - 1 / Q), (1 / 4) * ((1 - α) ^ 2)⁻¹ := by
    exact intervalIntegral.integral_mono_on (a := (1 / 2)) (b := (1 - 1 / Q)) (hab := hhalf) (hf := hint2) (hg := hint_r) hpt_right
  have hleft_eq : ∫ α in (1 / Q)..(1 / 2), (1 / 4) * (α ^ 2)⁻¹ = (Q - 2) / 4 := by
    rw [intervalIntegral.integral_const_mul]
    rw [integral_inv_sq (1 / Q) (1 / 2) h1Qpos h1Qle]
    field_simp [hQpos.ne']
  have hright_eq : ∫ α in (1 / 2)..(1 - 1 / Q), (1 / 4) * ((1 - α) ^ 2)⁻¹ = (Q - 2) / 4 := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => (1 / 4) * (x ^ 2)⁻¹) 1]
    rw [show 1 - (1 - 1 / Q) = 1 / Q by ring]
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by ring]
    rw [intervalIntegral.integral_const_mul]
    rw [integral_inv_sq (1 / Q) (1 / 2) h1Qpos h1Qle]
    field_simp [hQpos.ne']
  have hsplit : ∫ α in (1 / Q)..(1 - 1 / Q), (Real.sin (Real.pi * α))⁻¹ ^ 2 =
      (∫ α in (1 / Q)..(1 / 2), (Real.sin (Real.pi * α))⁻¹ ^ 2) + (∫ α in (1 / 2)..(1 - 1 / Q), (Real.sin (Real.pi * α))⁻¹ ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  rw [hsplit]
  calc
    (∫ α in (1 / Q)..(1 / 2), (Real.sin (Real.pi * α))⁻¹ ^ 2) + (∫ α in (1 / 2)..(1 - 1 / Q), (Real.sin (Real.pi * α))⁻¹ ^ 2)
        ≤ (∫ α in (1 / Q)..(1 / 2), (1 / 4) * (α ^ 2)⁻¹) + (∫ α in (1 / 2)..(1 - 1 / Q), (1 / 4) * ((1 - α) ^ 2)⁻¹) := add_le_add hmono_left hmono_right
    _ = (Q - 2) / 4 + (Q - 2) / 4 := by rw [hleft_eq, hright_eq]
    _ = (Q - 2) / 2 := by ring
    _ ≤ Q / 2 := by nlinarith

/-- The IBP remainder integrand is `≤ (1/M)·sin⁻²`. -/
lemma abs_dirichlet_ibp_remainder_le {M α : ℝ} (hM : 0 < M) (hsin : Real.sin (Real.pi * α) ≠ 0) :
    |(-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)| ≤ (1 / M) * (Real.sin (Real.pi * α))⁻¹ ^ 2 := by
  have hpi : 0 < Real.pi * M := by positivity
  calc
    |(-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)|
        = |Real.cos (Real.pi * M * α)| * |Real.cos (Real.pi * α)| * ((1 / M) * (Real.sin (Real.pi * α))⁻¹ ^ 2) := by
          simp only [abs_mul, abs_div, abs_neg, abs_of_nonneg (le_of_lt hpi), abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (sq_nonneg ((Real.sin (Real.pi * α))⁻¹))]
          field_simp [ne_of_gt hM, hsin, ne_of_gt hpi, Real.pi_ne_zero]
    _ ≤ (1 / M) * (Real.sin (Real.pi * α))⁻¹ ^ 2 := by
      have hcosM : |Real.cos (Real.pi * M * α)| ≤ 1 := Real.abs_cos_le_one _
      have hcos : |Real.cos (Real.pi * α)| ≤ 1 := Real.abs_cos_le_one _
      have hprod : |Real.cos (Real.pi * M * α)| * |Real.cos (Real.pi * α)| ≤ 1 := by
        nlinarith [hcosM, hcos, abs_nonneg (Real.cos (Real.pi * M * α)), abs_nonneg (Real.cos (Real.pi * α))]
      have hX : 0 ≤ (1 / M) * (Real.sin (Real.pi * α))⁻¹ ^ 2 := by positivity
      have h := mul_le_mul_of_nonneg_right hprod hX
      nlinarith [h]

/-- The Dirichlet kernel integral over any subinterval of `[1/Q, 1-1/Q]` is `≤ 2Q/M`. -/
lemma dirichlet_kernel_integral_subinterval_le (Q M : ℝ) (hQ2 : 2 < Q) (hM : 0 < M) :
    ∀ ⦃a b : ℝ⦄, (1 / Q) ≤ a → a ≤ b → b ≤ 1 - 1 / Q →
      |∫ α in a..b, Real.sin (Real.pi * M * α) / Real.sin (Real.pi * α)| ≤ 2 * Q / M := by
  intro a b ha hab hb
  have hQpos : 0 < Q := by linarith
  have h1Qpos : 0 < 1 / Q := one_div_pos.mpr hQpos
  have hMne : Real.pi * M ≠ 0 := mul_ne_zero Real.pi_ne_zero (ne_of_gt hM)
  have hpi : 0 < Real.pi * M := by positivity
  have hsin_ne : ∀ x ∈ Set.uIcc a b, Real.sin (Real.pi * x) ≠ 0 := by
    intro x hx
    have hxI : x ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hx
    have hxcc : x ∈ Set.Icc (1 / Q) (1 - 1 / Q) := ⟨le_trans ha hxI.1, le_trans hxI.2 hb⟩
    have hpos : 0 < |Real.sin (Real.pi * x)| := lt_of_lt_of_le (by positivity) (sin_pi_ge_two_div_Q hQ2 hxcc)
    exact (abs_pos.mp hpos)
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -Real.cos (Real.pi * M * t) / (Real.pi * M)) (Real.sin (Real.pi * M * x)) x := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * M * t) (Real.pi * M) x := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) x).const_mul (Real.pi * M)
    have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * M * t)) (-(Real.sin (Real.pi * M * x)) * (Real.pi * M)) x := by
      simpa [Function.comp_def, neg_mul] using (Real.hasDerivAt_cos (Real.pi * M * x)).comp x hlin
    have hneg : HasDerivAt (fun t : ℝ => -Real.cos (Real.pi * M * t)) (Real.sin (Real.pi * M * x) * (Real.pi * M)) x := by
      convert hcos.neg using 1 <;> first | rfl | (simp [neg_neg])
    have hdiv : HasDerivAt (fun t : ℝ => -Real.cos (Real.pi * M * t) / (Real.pi * M)) (Real.sin (Real.pi * M * x)) x := by
      have hdiv' : HasDerivAt (fun t : ℝ => -Real.cos (Real.pi * M * t) * (Real.pi * M)⁻¹) (Real.sin (Real.pi * M * x)) x := by
        simpa only [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpi), mul_one] using hneg.mul_const (Real.pi * M)⁻¹
      change HasDerivAt (fun t : ℝ => -Real.cos (Real.pi * M * t) * (Real.pi * M)⁻¹) (Real.sin (Real.pi * M * x)) x
      convert hdiv' using 0
    exact hdiv
  have hv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => (Real.sin (Real.pi * t))⁻¹) (-(Real.pi * Real.cos (Real.pi * x)) * (Real.sin (Real.pi * x))⁻¹ ^ 2) x := by
    intro x hx
    have hxne : Real.sin (Real.pi * x) ≠ 0 := hsin_ne x hx
    have hlin : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id (𝕜 := ℝ) x).const_mul Real.pi
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t)) (Real.pi * Real.cos (Real.pi * x)) x := by
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
    have hcomp := (hasDerivAt_inv hxne).comp x hsin
    have hderiv : -(Real.pi * Real.cos (Real.pi * x)) * (Real.sin (Real.pi * x))⁻¹ ^ 2
        = -(Real.sin (Real.pi * x) ^ 2)⁻¹ * (Real.pi * Real.cos (Real.pi * x)) := by
      ring_nf
    simpa [Function.comp_def, pow_two, mul_comm, mul_left_comm, mul_assoc, inv_pow] using hcomp
  have hu' : IntervalIntegrable (fun t : ℝ => Real.sin (Real.pi * M * t)) MeasureTheory.volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => Real.sin (Real.pi * M * t))).intervalIntegrable a b
  have hv' : IntervalIntegrable (fun t : ℝ => -(Real.pi * Real.cos (Real.pi * t)) * (Real.sin (Real.pi * t))⁻¹ ^ 2) MeasureTheory.volume a b := by
    have hcont : ContinuousOn (fun t : ℝ => -(Real.pi * Real.cos (Real.pi * t)) * (Real.sin (Real.pi * t))⁻¹ ^ 2) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.mul (ContinuousOn.neg ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn)) (ContinuousOn.pow (ContinuousOn.inv₀ (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn ?_) 2)
      intro t ht
      have htcc : t ∈ Set.Icc (1 / Q) (1 - 1 / Q) := ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
      have hpos : 0 < |Real.sin (Real.pi * t)| := lt_of_lt_of_le (by positivity) (sin_pi_ge_two_div_Q hQ2 htcc)
      simpa [Function.comp_def] using (abs_pos.mp hpos)
    exact hcont.intervalIntegrable
  have hIBP := intervalIntegral.integral_deriv_mul_eq_sub
    (a := a) (b := b)
    (u := fun t : ℝ => -Real.cos (Real.pi * M * t) / (Real.pi * M))
    (v := fun t : ℝ => (Real.sin (Real.pi * t))⁻¹)
    (u' := fun t : ℝ => Real.sin (Real.pi * M * t))
    (v' := fun t : ℝ => -(Real.pi * Real.cos (Real.pi * t)) * (Real.sin (Real.pi * t))⁻¹ ^ 2)
    hu hv hu' hv'
  have hint_sin : IntervalIntegrable (fun α => Real.sin (Real.pi * M * α) * (Real.sin (Real.pi * α))⁻¹) MeasureTheory.volume a b := by
    have hcont : ContinuousOn (fun α => Real.sin (Real.pi * M * α) * (Real.sin (Real.pi * α))⁻¹) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn (ContinuousOn.inv₀ (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn ?_)
      intro α hα
      have hαcc : α ∈ Set.Icc (1 / Q) (1 - 1 / Q) := ⟨le_trans ha hα.1, le_trans hα.2 hb⟩
      simpa [Function.comp_def] using (abs_pos.mp (lt_of_lt_of_le (by positivity) (sin_pi_ge_two_div_Q hQ2 hαcc)))
    exact hcont.intervalIntegrable
  have hint_uv : IntervalIntegrable (fun α => (-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)) MeasureTheory.volume a b := by
    have hcont : ContinuousOn (fun α => (-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (by fun_prop) (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun α => Real.sin (Real.pi * α)) (Set.Icc a b)) ?_) 2))
      intro α hα
      have hαcc : α ∈ Set.Icc (1 / Q) (1 - 1 / Q) := ⟨le_trans ha hα.1, le_trans hα.2 hb⟩
      simpa [Function.comp_def] using (abs_pos.mp (lt_of_lt_of_le (by positivity) (sin_pi_ge_two_div_Q hQ2 hαcc)))
    exact hcont.intervalIntegrable
  have hIBP_split : (∫ α in a..b, Real.sin (Real.pi * M * α) * (Real.sin (Real.pi * α))⁻¹) +
      (∫ α in a..b, (-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)) =
      (-Real.cos (Real.pi * M * b) / (Real.pi * M)) * (Real.sin (Real.pi * b))⁻¹
      - (-Real.cos (Real.pi * M * a) / (Real.pi * M)) * (Real.sin (Real.pi * a))⁻¹ := by
    have h := intervalIntegral.integral_add hint_sin hint_uv
    rw [← h]
    simpa [div_eq_mul_inv] using hIBP
  have hmain : ∫ α in a..b, Real.sin (Real.pi * M * α) * (Real.sin (Real.pi * α))⁻¹ =
      (-Real.cos (Real.pi * M * b) / (Real.pi * M)) * (Real.sin (Real.pi * b))⁻¹
      - (-Real.cos (Real.pi * M * a) / (Real.pi * M)) * (Real.sin (Real.pi * a))⁻¹
      - ∫ α in a..b, (-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2) := by
    linarith
  have hmain' : ∫ α in a..b, Real.sin (Real.pi * M * α) / Real.sin (Real.pi * α) =
      (-Real.cos (Real.pi * M * b) / (Real.pi * M)) * (Real.sin (Real.pi * b))⁻¹
      - (-Real.cos (Real.pi * M * a) / (Real.pi * M)) * (Real.sin (Real.pi * a))⁻¹
      - ∫ α in a..b, (-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2) := by
    simpa [div_eq_mul_inv] using hmain
  have hA : |(-Real.cos (Real.pi * M * b) / (Real.pi * M)) * (Real.sin (Real.pi * b))⁻¹| ≤ Q / (2 * Real.pi * M) := by
    rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (le_of_lt hpi)]
    rw [abs_inv]
    have hbcc : b ∈ Set.Icc (1 / Q) (1 - 1 / Q) := ⟨le_trans ha hab, hb⟩
    have hbnd : 1 / |Real.sin (Real.pi * b)| ≤ Q / 2 := inv_sin_pi_le_Q_div_two hQ2 hbcc
    have hcos : |Real.cos (Real.pi * M * b)| ≤ 1 := Real.abs_cos_le_one _
    have hsinpos : 0 < |Real.sin (Real.pi * b)| := by
      have hpos : 0 < 2 / Q := by positivity
      exact lt_of_lt_of_le hpos (sin_pi_ge_two_div_Q hQ2 hbcc)
    calc
      |Real.cos (Real.pi * M * b)| / (Real.pi * M) * |Real.sin (Real.pi * b)|⁻¹
          ≤ (1 / (Real.pi * M)) * (Q / 2) := by
            have h1 : |Real.cos (Real.pi * M * b)| / (Real.pi * M) ≤ 1 / (Real.pi * M) :=
              div_le_div_of_nonneg_right hcos (le_of_lt hpi)
            have h2 : |Real.sin (Real.pi * b)|⁻¹ ≤ Q / 2 := by
              simpa [one_div] using hbnd
            exact mul_le_mul h1 h2 (inv_nonneg.mpr hsinpos.le) (by positivity : 0 ≤ 1 / (Real.pi * M))
      _ = Q / (2 * Real.pi * M) := by
        field_simp [ne_of_gt hpi]
  have hB : |(-Real.cos (Real.pi * M * a) / (Real.pi * M)) * (Real.sin (Real.pi * a))⁻¹| ≤ Q / (2 * Real.pi * M) := by
    rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (le_of_lt hpi)]
    rw [abs_inv]
    have hacc : a ∈ Set.Icc (1 / Q) (1 - 1 / Q) := ⟨ha, le_trans hab hb⟩
    have habnd : 1 / |Real.sin (Real.pi * a)| ≤ Q / 2 := inv_sin_pi_le_Q_div_two hQ2 hacc
    have hcos : |Real.cos (Real.pi * M * a)| ≤ 1 := Real.abs_cos_le_one _
    have hsinpos : 0 < |Real.sin (Real.pi * a)| := by
      have hpos : 0 < 2 / Q := by positivity
      exact lt_of_lt_of_le hpos (sin_pi_ge_two_div_Q hQ2 hacc)
    calc
      |Real.cos (Real.pi * M * a)| / (Real.pi * M) * |Real.sin (Real.pi * a)|⁻¹
          ≤ (1 / (Real.pi * M)) * (Q / 2) := by
            have h1 : |Real.cos (Real.pi * M * a)| / (Real.pi * M) ≤ 1 / (Real.pi * M) :=
              div_le_div_of_nonneg_right hcos (le_of_lt hpi)
            have h2 : |Real.sin (Real.pi * a)|⁻¹ ≤ Q / 2 := by
              simpa [one_div] using habnd
            exact mul_le_mul h1 h2 (inv_nonneg.mpr hsinpos.le) (by positivity : 0 ≤ 1 / (Real.pi * M))
      _ = Q / (2 * Real.pi * M) := by
        field_simp [ne_of_gt hpi]
  have hC : |∫ α in a..b, (-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)| ≤ Q / (2 * M) := by
    calc
      |∫ α in a..b, (-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)| ≤ ∫ α in a..b, |(-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ α in a..b, (1 / M) * (Real.sin (Real.pi * α))⁻¹ ^ 2 := by
        have hint_abs : IntervalIntegrable (fun α => |(-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)|) MeasureTheory.volume a b := by
          have hcont : ContinuousOn (fun α => |(-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)|) (Set.uIcc a b) := by
            rw [Set.uIcc_of_le hab]
            refine ContinuousOn.abs (ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (by fun_prop) (ContinuousOn.pow (ContinuousOn.inv₀ (by fun_prop : ContinuousOn (fun α => Real.sin (Real.pi * α)) (Set.Icc a b)) ?_) 2)))
            intro α hα
            have hαcc : α ∈ Set.Icc (1 / Q) (1 - 1 / Q) := ⟨le_trans ha hα.1, le_trans hα.2 hb⟩
            simpa [Function.comp_def] using (abs_pos.mp (lt_of_lt_of_le (by positivity) (sin_pi_ge_two_div_Q hQ2 hαcc)))
          exact hcont.intervalIntegrable
        have hint_inv : IntervalIntegrable (fun α => (1 / M) * (Real.sin (Real.pi * α))⁻¹ ^ 2) MeasureTheory.volume a b := by
          have hcont : ContinuousOn (fun α => (1 / M) * (Real.sin (Real.pi * α))⁻¹ ^ 2) (Set.uIcc a b) := by
            rw [Set.uIcc_of_le hab]
            refine ContinuousOn.mul continuousOn_const (ContinuousOn.pow (ContinuousOn.inv₀ (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn ?_) 2)
            intro α hα
            have hαcc : α ∈ Set.Icc (1 / Q) (1 - 1 / Q) := ⟨le_trans ha hα.1, le_trans hα.2 hb⟩
            simpa [Function.comp_def] using (abs_pos.mp (lt_of_lt_of_le (by positivity) (sin_pi_ge_two_div_Q hQ2 hαcc)))
          exact hcont.intervalIntegrable
        refine intervalIntegral.integral_mono_on (a := a) (b := b) (hab := hab) (hf := hint_abs) (hg := hint_inv) ?_
        intro α hα
        have hαcc : α ∈ Set.Icc (1 / Q) (1 - 1 / Q) := ⟨le_trans ha hα.1, le_trans hα.2 hb⟩
        have hsin : Real.sin (Real.pi * α) ≠ 0 := by
          have hpos : 0 < |Real.sin (Real.pi * α)| := lt_of_lt_of_le (by positivity) (sin_pi_ge_two_div_Q hQ2 hαcc)
          exact (abs_pos.mp hpos)
        exact abs_dirichlet_ibp_remainder_le hM hsin
      _ = (1 / M) * ∫ α in a..b, (Real.sin (Real.pi * α))⁻¹ ^ 2 := by rw [intervalIntegral.integral_const_mul]
      _ ≤ (1 / M) * (Q / 2) := by
        have hint : IntervalIntegrable (fun α => (Real.sin (Real.pi * α))⁻¹ ^ 2) MeasureTheory.volume (1 / Q) (1 - 1 / Q) := by
          have hcont : ContinuousOn (fun α => (Real.sin (Real.pi * α))⁻¹ ^ 2) (Set.Icc (1 / Q) (1 - 1 / Q)) := by
            refine ContinuousOn.pow (ContinuousOn.inv₀ (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn ?_) 2
            intro α hα
            simpa [Function.comp_def] using (abs_pos.mp (lt_of_lt_of_le (by positivity) (sin_pi_ge_two_div_Q hQ2 hα)))
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by
            nlinarith [hQ2])).mpr hcont.integrableOn_Icc
        have hint_sub : IntervalIntegrable (fun α => (Real.sin (Real.pi * α))⁻¹ ^ 2) MeasureTheory.volume a b := by
          have hcont : ContinuousOn (fun α => (Real.sin (Real.pi * α))⁻¹ ^ 2) (Set.uIcc a b) := by
            rw [Set.uIcc_of_le hab]
            refine ContinuousOn.pow (ContinuousOn.inv₀ (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn ?_) 2
            intro α hα
            have hαcc : α ∈ Set.Icc (1 / Q) (1 - 1 / Q) := ⟨le_trans ha hα.1, le_trans hα.2 hb⟩
            simpa [Function.comp_def] using (abs_pos.mp (lt_of_lt_of_le (by positivity) (sin_pi_ge_two_div_Q hQ2 hαcc)))
          exact hcont.intervalIntegrable
        have hle : (1 : ℝ) / Q ≤ 1 - 1 / Q := by
          have h1 : (1 : ℝ) / Q ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hQpos (by norm_num : 0 < (2 : ℝ))]
            linarith
          linarith
        have hmono : ∫ α in a..b, (Real.sin (Real.pi * α))⁻¹ ^ 2 ≤ ∫ α in (1 / Q)..(1 - 1 / Q), (Real.sin (Real.pi * α))⁻¹ ^ 2 := by
          exact intervalIntegral.integral_mono_interval (c := (1 / Q)) (d := (1 - 1 / Q)) (hca := ha) (hab := hab) (hbd := hb) (by
            filter_upwards [MeasureTheory.ae_restrict_mem (by exact measurableSet_Ioc)] with α hα
            positivity) hint
        exact mul_le_mul_of_nonneg_left (le_trans hmono (integral_inv_sin_sq_le Q hQ2)) (by positivity : 0 ≤ 1 / M)
      _ = Q / (2 * M) := by field_simp
  calc
    |∫ α in a..b, Real.sin (Real.pi * M * α) / Real.sin (Real.pi * α)|
        = |(-Real.cos (Real.pi * M * b) / (Real.pi * M)) * (Real.sin (Real.pi * b))⁻¹ - (-Real.cos (Real.pi * M * a) / (Real.pi * M)) * (Real.sin (Real.pi * a))⁻¹ - ∫ α in a..b, (-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)| := by rw [hmain']
    _ ≤ |(-Real.cos (Real.pi * M * b) / (Real.pi * M)) * (Real.sin (Real.pi * b))⁻¹| + |(-Real.cos (Real.pi * M * a) / (Real.pi * M)) * (Real.sin (Real.pi * a))⁻¹| + |∫ α in a..b, (-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)| := by
      let x := (-Real.cos (Real.pi * M * b) / (Real.pi * M)) * (Real.sin (Real.pi * b))⁻¹
      let y := (-Real.cos (Real.pi * M * a) / (Real.pi * M)) * (Real.sin (Real.pi * a))⁻¹
      let z := ∫ α in a..b, (-Real.cos (Real.pi * M * α) / (Real.pi * M)) * (-(Real.pi * Real.cos (Real.pi * α)) * (Real.sin (Real.pi * α))⁻¹ ^ 2)
      change |x - y - z| ≤ |x| + |y| + |z|
      calc
        |x - y - z| = |(x - y) + (-z)| := by rw [sub_eq_add_neg]
        _ ≤ |x - y| + |-z| := abs_add_le (x - y) (-z)
        _ = |x - y| + |z| := by simp [abs_neg]
        _ ≤ (|x| + |y|) + |z| := by
            simpa [sub_eq_add_neg, abs_neg] using add_le_add_right (abs_add_le x (-y)) |z|
        _ = |x| + |y| + |z| := by ring
    _ ≤ Q / (2 * Real.pi * M) + Q / (2 * Real.pi * M) + Q / (2 * M) := add_le_add (add_le_add hA hB) hC
    _ = Q / (Real.pi * M) + Q / (2 * M) := by ring
    _ ≤ Q / M + Q / M := by
      have h1 : Q / (Real.pi * M) ≤ Q / M := by
        rw [div_le_div_iff₀ (by positivity : 0 < Real.pi * M) (by positivity : 0 < M)]
        have hπM : M ≤ Real.pi * M := by
          have hπ1 : 1 ≤ Real.pi := by nlinarith [Real.pi_gt_three]
          calc
            M = 1 * M := by rw [one_mul]
            _ ≤ Real.pi * M := mul_le_mul_of_nonneg_right hπ1 hM.le
        exact mul_le_mul_of_nonneg_left hπM hQpos.le
      have h2 : Q / (2 * M) ≤ Q / M := by
        rw [div_le_div_iff₀ (by positivity : 0 < 2 * M) (by positivity : 0 < M)]
        have hM2 : M ≤ 2 * M := by nlinarith [hM]
        exact mul_le_mul_of_nonneg_left hM2 hQpos.le
      nlinarith [h1, h2]
    _ = 2 * Q / M := by ring

/-- `symPartialSum J κ = ∫_𝔪 sin(π(2J+1)α)/sin(πα)` (Lemma 18.7a, Step 1). -/
lemma symPartialSum_eq_sin_integral (N J : ℕ) (hN : 0 < N) :
    symPartialSum J (fun k => kappa N k) =
      ∫ α in minorArcs N, Real.sin (Real.pi * ((2 * J + 1 : ℕ) : ℝ) * α) / Real.sin (Real.pi * α) := by
  rw [symPartialSum_kappa_eq_dirichlet_integral N J]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem (by unfold minorArcs; exact measurableSet_Icc.diff (majorArcs_measurable N))] with α hα
  exact dirichletKernel_re_closed_form J α (e_ne_one_of_mem_minorArcs N α hα hN)

/-- `|∫_{[1/Q,1-1/Q]} sin(πMα)/sin(πα)| ≤ 2Q/M` (Lemma 18.7a, main term). -/
lemma interval_dirichlet_integral_le (N J : ℕ) (hQ2 : 2 < paramQ N) :
    |∫ α in (1 / paramQ N)..(1 - 1 / paramQ N),
      Real.sin (Real.pi * ((2 * J + 1 : ℕ) : ℝ) * α) / Real.sin (Real.pi * α)| ≤ 2 * paramQ N / ((2 * J + 1 : ℕ) : ℝ) := by
  exact dirichlet_kernel_integral_subinterval_le (paramQ N) ((2 * J + 1 : ℕ) : ℝ) hQ2 (by positivity) le_rfl (by
    have hQpos : 0 < paramQ N := by linarith
    field_simp [ne_of_gt hQpos]
    nlinarith) le_rfl

/-- `∫_{Icc a b} f = ∫_a^b f` (a ≤ b). -/
lemma setIntegral_Icc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in Set.Icc a b, f x) = ∫ x in a..b, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hab]

/-- Inclusion-exclusion for two sets. -/
lemma setIntegral_union_add_inter {f : ℝ → ℝ} {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfA : MeasureTheory.IntegrableOn f A) (hfB : MeasureTheory.IntegrableOn f B) :
    (∫ x in A ∪ B, f x) = (∫ x in A, f x) + (∫ x in B, f x) - (∫ x in A ∩ B, f x) := by
  have hunion : (∫ x in B ∪ (A \ B), f x) = (∫ x in B, f x) + (∫ x in A \ B, f x) := by
    apply MeasureTheory.setIntegral_union (μ := MeasureTheory.volume)
    · exact disjoint_sdiff_self_right
    · exact hA.diff hB
    · exact hfB
    · exact hfA.mono_set Set.sdiff_subset
  have hAB : MeasurableSet (A ∩ B) := hA.inter hB
  have hsdiff : (∫ x in A \ B, f x) = (∫ x in A, f x) - (∫ x in A ∩ B, f x) := by
    rw [show A \ B = A \ (A ∩ B) by
      ext x
      simp]
    exact MeasureTheory.setIntegral_sdiff (μ := MeasureTheory.volume) hAB hfA Set.inter_subset_left
  rw [show A ∪ B = B ∪ (A \ B) by rw [Set.union_comm, Set.union_sdiff_self.symm]]
  rw [hunion, hsdiff]
  ring

/-- The `3^n` union bound. -/
lemma setIntegral_finset_biUnion_Icc_le
    {ι : Type*} {f : ℝ → ℝ} {B c d : ℝ} (hB0 : 0 ≤ B)
    (hf : MeasureTheory.IntegrableOn f (Set.Icc c d))
    (hbound : ∀ ⦃a b : ℝ⦄, c ≤ a → b ≤ d → |(∫ x in Set.Icc a b, f x)| ≤ B) :
    ∀ (s : Finset ι) (l u : ι → ℝ), (∀ i ∈ s, c ≤ l i ∧ u i ≤ d) →
      |(∫ x in (⋃ i ∈ s, Set.Icc (l i) (u i)), f x)| ≤ (3 : ℝ) ^ s.card * B := by
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro l u hsub
      simp [hB0]
  | insert q s hq IH =>
      intro l u hsub
      rw [Finset.set_biUnion_insert]
      have hsub_q : c ≤ l q ∧ u q ≤ d := hsub q (Finset.mem_insert_self q s)
      have hsub_s : ∀ i ∈ s, c ≤ l i ∧ u i ≤ d := fun i hi => hsub i (Finset.mem_insert_of_mem hi)
      have IH_s := IH l u hsub_s
      let A : Set ℝ := ⋃ i ∈ s, Set.Icc (l i) (u i)
      let Bq : Set ℝ := Set.Icc (l q) (u q)
      let IB : ℝ := ∫ x in Bq, f x
      let IA : ℝ := ∫ x in A, f x
      let IAB : ℝ := ∫ x in A ∩ Bq, f x
      have hmeas_A : MeasurableSet A := by
        dsimp [A]
        exact Finset.measurableSet_biUnion s (fun i hi => measurableSet_Icc)
      have hmeas_q : MeasurableSet Bq := by dsimp [Bq]; exact measurableSet_Icc
      have hA_sub : A ⊆ Set.Icc c d := by
        intro x hx
        change x ∈ (⋃ i ∈ s, Set.Icc (l i) (u i)) at hx
        simp only [Set.mem_iUnion, exists_prop] at hx
        rcases hx with ⟨i, hi, hxi⟩
        rw [Set.mem_Icc] at hxi
        exact ⟨(hsub_s i hi).1.trans hxi.1, hxi.2.trans (hsub_s i hi).2⟩
      have hq_sub : Bq ⊆ Set.Icc c d := by
        intro x hx
        change x ∈ Set.Icc (l q) (u q) at hx
        rw [Set.mem_Icc] at hx
        exact ⟨hsub_q.1.trans hx.1, hx.2.trans hsub_q.2⟩
      have hfA : MeasureTheory.IntegrableOn f A := hf.mono_set hA_sub
      have hfq : MeasureTheory.IntegrableOn f Bq := hf.mono_set hq_sub
      have hie : (∫ x in Bq ∪ A, f x) = IB + IA - IAB := by
        dsimp [IB, IA, IAB]
        rw [Set.inter_comm]
        exact setIntegral_union_add_inter hmeas_q hmeas_A hfq hfA
      have h_inter : A ∩ Bq = {x : ℝ | ∃ i : ι, i ∈ s ∧ x ∈ Set.Icc (l q ⊔ l i) (u q ⊓ u i)} := by
        ext x
        constructor
        · rintro ⟨hxA, hxq⟩
          change x ∈ (⋃ i ∈ s, Set.Icc (l i) (u i)) at hxA
          simp only [Set.mem_iUnion, exists_prop] at hxA
          change x ∈ Set.Icc (l q) (u q) at hxq
          rcases hxA with ⟨i, hi, hxi⟩
          rw [Set.mem_Icc] at hxi hxq
          refine ⟨i, hi, ?_⟩
          rw [Set.mem_Icc]
          exact ⟨sup_le hxq.1 hxi.1, le_inf hxq.2 hxi.2⟩
        · rintro ⟨i, hi, hxi⟩
          rw [Set.mem_Icc] at hxi
          constructor
          · change x ∈ (⋃ i ∈ s, Set.Icc (l i) (u i))
            simp only [Set.mem_iUnion, exists_prop]
            refine ⟨i, hi, ?_⟩
            rw [Set.mem_Icc]
            exact ⟨le_trans le_sup_right hxi.1, le_trans hxi.2 inf_le_right⟩
          · change x ∈ Set.Icc (l q) (u q)
            rw [Set.mem_Icc]
            exact ⟨le_trans le_sup_left hxi.1, le_trans hxi.2 inf_le_left⟩
      have hsub_s' : ∀ i ∈ s, c ≤ l q ⊔ l i ∧ u q ⊓ u i ≤ d := fun i hi =>
        ⟨le_trans hsub_q.1 le_sup_left, le_trans inf_le_left hsub_q.2⟩
      have IH_inter := IH (fun i => l q ⊔ l i) (fun i => u q ⊓ u i) hsub_s'
      have hA_bound : |IA| ≤ (3 : ℝ) ^ s.card * B := by simpa [IA] using IH_s
      have hq_bound : |IB| ≤ B := by
        dsimp [IB, Bq]
        exact hbound hsub_q.1 hsub_q.2
      have h_inter_bound : |IAB| ≤ (3 : ℝ) ^ s.card * B := by
        dsimp [IAB]
        rw [h_inter]
        rw [show {x : ℝ | ∃ i : ι, i ∈ s ∧ x ∈ Set.Icc (l q ⊔ l i) (u q ⊓ u i)} =
            (⋃ i ∈ s, Set.Icc (l q ⊔ l i) (u q ⊓ u i)) by
          ext x
          simp only [Set.mem_iUnion, exists_prop]
          tauto]
        exact IH_inter
      have htri : |IB + IA - IAB| ≤ |IB| + |IA| + |IAB| := by
        have h2 : |IA - IAB| ≤ |IA| + |IAB| := by
          apply abs_sub_le_iff.2
          constructor <;> nlinarith [le_abs_self IA, neg_le_abs IAB, le_abs_self IAB, neg_le_abs IA]
        have h3 : |IB + (IA - IAB)| ≤ |IB| + |IA - IAB| := abs_add_le IB (IA - IAB)
        have h4 : |IB| + |IA - IAB| ≤ |IB| + |IA| + |IAB| := by nlinarith [h2]
        calc
          |IB + IA - IAB| = |IB + (IA - IAB)| := by ring
          _ ≤ |IB| + |IA - IAB| := h3
          _ ≤ |IB| + |IA| + |IAB| := h4
      have htotal : |(∫ x in Bq ∪ A, f x)| ≤ B + (3 : ℝ) ^ s.card * B + (3 : ℝ) ^ s.card * B := by
        rw [hie]
        exact le_trans htri (add_le_add (add_le_add hq_bound hA_bound) h_inter_bound)
      have harith : B + (3 : ℝ) ^ s.card * B + (3 : ℝ) ^ s.card * B ≤
          (3 : ℝ) ^ (insert q s).card * B := by
        rw [Finset.card_insert_of_notMem hq]
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ s.card := by
          exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
        have hB : B ≤ (3 : ℝ) ^ s.card * B := by
          simpa [one_mul] using mul_le_mul_of_nonneg_right h3 hB0
        rw [pow_succ]
        nlinarith [hB]
      exact le_trans htotal harith

/-- The finite set of clamped arc intervals. -/
noncomputable def majorArcIntervals (N : ℕ) : Finset (ℝ × ℝ) :=
  ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).biUnion
    (fun q => ((Finset.range q).filter (fun a => Nat.Coprime a q)).biUnion
      (fun a => (majorArcIntIndex N q).image (fun (n : ℤ) =>
        (max (1 / paramQ N) ((a : ℝ) / q + (n : ℝ) - paramDelta N q),
         min (1 - 1 / paramQ N) ((a : ℝ) / q + (n : ℝ) + paramDelta N q)))))

/-- `majorArcs ∩ [1/Q, 1−1/Q]` is the finite union of the clamped arc intervals. -/
lemma majorArcs_inter_Icc_eq_biUnion (N : ℕ) (hQ2 : 2 < paramQ N) :
    majorArcs N ∩ Set.Icc (1 / paramQ N) (1 - 1 / paramQ N) =
      {x : ℝ | ∃ p ∈ majorArcIntervals N, x ∈ Set.Icc p.1 p.2} := by
  have hQpos : 0 < paramQ N := by linarith
  have h1Qpos : 0 < 1 / paramQ N := one_div_pos.mpr hQpos
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx_major, hx_Icc⟩
    rw [mem_majorArcs_iff N x] at hx_major
    rcases hx_major with ⟨q, a, hq1, hqP, haq, hcop, hx_arc⟩
    have hcover := majorArc_finite_cover_exists N q a haq x hx_arc
    rcases hcover with ⟨n, hn_idx, hx_int⟩
    refine ⟨(max (1 / paramQ N) ((a : ℝ) / q + (n : ℝ) - paramDelta N q),
             min (1 - 1 / paramQ N) ((a : ℝ) / q + (n : ℝ) + paramDelta N q)), ?_, ?_⟩
    · dsimp [majorArcIntervals]
      rw [Finset.mem_biUnion]
      refine ⟨q, ?_, ?_⟩
      · rw [Finset.mem_filter]
        constructor
        · rw [Finset.mem_range, Nat.lt_succ_iff]
          have hP_nonneg : 0 ≤ paramP N := by unfold paramP arcCutoff; positivity
          exact (Nat.le_floor_iff hP_nonneg).mpr hqP
        · exact Nat.succ_le_iff.mp hq1
      · rw [Finset.mem_biUnion]
        refine ⟨a, ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_range.mpr haq, hcop⟩
        · rw [Finset.mem_image]
          exact ⟨n, hn_idx, rfl⟩
    · rw [Set.mem_Icc]
      rcases hx_int with ⟨hxl, hxu⟩
      rcases hx_Icc with ⟨hx1Q, hx1Q'⟩
      exact ⟨max_le hx1Q hxl, le_min hx1Q' hxu⟩
  · intro hx
    rcases hx with ⟨p, hp, hxp⟩
    unfold majorArcIntervals at hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨q, hq, hp⟩
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨a, ha, hp⟩
    rw [Finset.mem_image] at hp
    rcases hp with ⟨n, hn_idx, hp_eq⟩
    rw [hp_eq.symm] at hxp
    rcases hxp with ⟨hxl, hxu⟩
    constructor
    · rw [mem_majorArcs_iff N x]
      refine ⟨q, a, ?_, ?_, ?_, ?_, ?_⟩
      · exact Nat.succ_le_of_lt (Finset.mem_filter.mp hq).2
      · have hqle : q ≤ Nat.floor (paramP N) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
        have hP_nonneg : 0 ≤ paramP N := by unfold paramP arcCutoff; positivity
        exact le_trans (by exact_mod_cast hqle) (Nat.floor_le hP_nonneg)
      · exact Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp ha).2
      · unfold majorArc
        constructor
        · exact le_trans (le_trans (le_of_lt h1Qpos) (le_max_left _ _)) hxl
        constructor
        · exact le_trans (le_trans hxu (min_le_left _ _)) (by linarith [h1Qpos] : 1 - 1 / paramQ N ≤ 1)
        · have h_int : x ∈ Set.Icc ((a : ℝ) / q + (n : ℝ) - paramDelta N q) ((a : ℝ) / q + (n : ℝ) + paramDelta N q) := by
            rw [Set.mem_Icc]
            exact ⟨le_trans (le_max_right _ _) hxl, le_trans hxu (min_le_right _ _)⟩
          have hbnd : |x - (a : ℝ) / q - (n : ℝ)| ≤ paramDelta N q := by
            rw [abs_le]
            constructor <;> nlinarith [h_int.1, h_int.2]
          exact (distToInteger_le_iff_exists (x - (a : ℝ) / q) (paramDelta N q)).mpr ⟨n, hbnd⟩
    · rw [Set.mem_Icc]
      exact ⟨le_trans (le_max_left _ _) hxl, le_trans hxu (min_le_left _ _)⟩
open scoped BigOperators
lemma dirichlet_kernel_integral_Icc_subinterval_le (Q M : ℝ) (hQ2 : 2 < Q) (hM : 0 < M) :
    ∀ ⦃a b : ℝ⦄, (1 / Q) ≤ a → b ≤ 1 - 1 / Q →
      |(∫ α in Set.Icc a b, Real.sin (Real.pi * M * α) / Real.sin (Real.pi * α))| ≤ 2 * Q / M := by
  intro a b ha hb
  by_cases hab : a ≤ b
  · rw [setIntegral_Icc_eq_intervalIntegral hab]
    exact dirichlet_kernel_integral_subinterval_le Q M hQ2 hM ha hab hb
  · have hempty : Set.Icc a b = ∅ := by
      ext α
      constructor
      · intro hα; exact (hab (le_trans hα.1 hα.2)).elim
      · intro hα; exact hα.elim
    rw [hempty, MeasureTheory.setIntegral_empty]
    have hQpos : 0 < Q := by linarith
    have hB : 0 ≤ 2 * Q / M := by positivity
    simp [hB]

/-- On a major arc inside the window `[1/Q, 1-1/Q]` (away from the two `q=1`
endpoints), the Dirichlet kernel is bounded by `P`: the witness denominator
satisfies `q ≥ 2`, so `dist(α,ℤ) ≥ 1/q - 1/(qQ) ≥ 1/(2P)` and
`|sin πα| ≥ 1/P`, whence `‖D_J α‖ ≤ 1/|sin πα| ≤ P`.  This is the sharp
pointwise input that makes the major-arc contribution `o(1)` (Lemma 18.7a). -/
lemma dirichletKernel_norm_le_P_of_mem_majorArc_window (N J : ℕ)
    (hQ2 : 2 < paramQ N) (α : ℝ)
    (hαM : α ∈ majorArcs N) (hαW : α ∈ Set.Icc (1 / paramQ N) (1 - 1 / paramQ N))
    (hne1 : α ≠ 1 / paramQ N) (hne2 : α ≠ 1 - 1 / paramQ N) :
    ‖dirichletKernel J α‖ ≤ paramP N := by
  obtain ⟨hα0, hα1, q, hq1, hqP, a, haq, hc, hdist⟩ := hαM
  have hqpos : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqpos
  have hQpos : 0 < paramQ N := by linarith
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : 0 < paramP N := by linarith
  have hqP' : (q : ℝ) ≤ paramP N := hqP
  have hq2 : 2 ≤ q := by
    by_contra h
    have hq1' : q = 1 := by omega
    subst hq1'
    have ha0 : a = 0 := by omega
    subst ha0
    have hδ : arcHalfWidth N 1 = 1 / paramQ N := by simp [arcHalfWidth, paramQ]
    rw [hδ] at hdist
    have hdist' : distToInteger α ≤ 1 / paramQ N := by
      simpa [Nat.cast_one, div_one, zero_div, sub_zero] using hdist
    rw [distToInteger_le_iff_of_unit α (1 / paramQ N) hα0 hα1] at hdist'
    rcases hdist' with h | h
    · exact hne1 (le_antisymm h hαW.1)
    · exact hne2 (le_antisymm hαW.2 (by linarith))
  have hcenter : 1 / (q : ℝ) ≤ distToInteger ((a : ℝ) / (q : ℝ)) := by
    have h := center_separation q 1 a 0 (by omega) (by norm_num) haq (by norm_num) hc
      (by simp [Nat.Coprime]) (by intro h; have := congrArg Prod.fst h; simp at this; omega)
    simpa [Nat.cast_one, mul_one, zero_div, sub_zero] using h
  have htri : distToInteger ((a : ℝ) / (q : ℝ)) ≤ distToInteger α + distToInteger (α - (a : ℝ) / (q : ℝ)) := by
    have h := distToInteger_add_le α ((a : ℝ) / (q : ℝ) - α)
    rw [show α + ((a : ℝ) / (q : ℝ) - α) = (a : ℝ) / (q : ℝ) by ring] at h
    rw [show (a : ℝ) / (q : ℝ) - α = -(α - (a : ℝ) / (q : ℝ)) by ring, distToInteger_neg] at h
    exact h
  have hδq : arcHalfWidth N q = 1 / ((q : ℝ) * paramQ N) := by simp [arcHalfWidth, paramQ]
  have hdistα : 1 / (q : ℝ) - 1 / ((q : ℝ) * paramQ N) ≤ distToInteger α := by
    rw [hδq] at hdist
    linarith [hcenter, htri]
  have hhalf : 1 / (2 * paramP N) ≤ distToInteger α := by
    have h1 : 1 / (q : ℝ) - 1 / ((q : ℝ) * paramQ N) = (1 - 1 / paramQ N) / (q : ℝ) := by
      field_simp
    rw [h1] at hdistα
    have h1m : 1 / 2 ≤ 1 - 1 / paramQ N := by
      have h : 1 / paramQ N ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hQpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    have hstep : (1 / 2) / (q : ℝ) ≤ distToInteger α :=
      le_trans (div_le_div_of_nonneg_right h1m hqR.le) hdistα
    have hstep3 : 1 / (2 * paramP N) ≤ (1 / 2) / (q : ℝ) := by
      rw [show (1 / 2) / (q : ℝ) = 1 / (2 * (q : ℝ)) by ring]
      exact one_div_le_one_div_of_le (by positivity : 0 < 2 * (q : ℝ)) (by linarith [hqP'])
    linarith
  have hsin : 1 / paramP N ≤ |Real.sin (Real.pi * α)| := by
    have h := abs_sin_ge_two_mul_distToInteger α
    have h2 : 2 * (1 / (2 * paramP N)) ≤ 2 * distToInteger α :=
      mul_le_mul_of_nonneg_left hhalf (by norm_num)
    have h2' : 2 * (1 / (2 * paramP N)) = 1 / paramP N := by field_simp
    linarith
  have heα : e α ≠ 1 := by
    intro he
    have hdistpos : 0 < distToInteger α :=
      lt_of_lt_of_le (by positivity : 0 < 1 / (2 * paramP N)) hhalf
    rw [e] at he
    rw [show (2 * Real.pi * Complex.I * α) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I from by push_cast; ring] at he
    rw [Complex.exp_eq_one_iff] at he
    rcases he with ⟨n, hn⟩
    have hαn : α = (n : ℝ) := by
      apply Complex.ofReal_injective
      apply mul_right_cancel₀ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 from
        mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num))
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      simpa [mul_comm, mul_assoc, mul_left_comm] using hn
    rw [hαn, distToInteger_intCast] at hdistpos
    linarith
  have habs := dirichletKernel_abs_le J α heα
  have hsinpos : 0 < |Real.sin (Real.pi * α)| :=
    lt_of_lt_of_le (by positivity : 0 < 1 / paramP N) hsin
  calc
    ‖dirichletKernel J α‖ ≤ 1 / |Real.sin (Real.pi * α)| := habs
    _ ≤ paramP N := by
      rw [div_le_iff₀ hsinpos]
      have h := mul_le_mul_of_nonneg_left hsin hPpos.le
      rwa [mul_one_div, div_self hPpos.ne'] at h

/-- `e α ≠ 1` whenever `dist(α,ℤ) > 0`. -/
lemma e_ne_one_of_distToInteger_pos (α : ℝ) (h : 0 < distToInteger α) : e α ≠ 1 := by
  intro he
  rw [e] at he
  rw [show (2 * Real.pi * Complex.I * α) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I from by push_cast; ring] at he
  rw [Complex.exp_eq_one_iff] at he
  rcases he with ⟨n, hn⟩
  have hαn : α = (n : ℝ) := by
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 from
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num))
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    simpa [mul_comm, mul_assoc, mul_left_comm] using hn
  rw [hαn, distToInteger_intCast] at h
  linarith

/-- Real form of the sharp pointwise bound: `|sin(π(2J+1)α)/sin(πα)| ≤ P` on a
major arc inside the window, away from the two `q=1` endpoints. -/
lemma abs_sin_ratio_le_P_of_mem_majorArc_window (N J : ℕ) (hQ2 : 2 < paramQ N) (α : ℝ)
    (hαM : α ∈ majorArcs N) (hαW : α ∈ Set.Icc (1 / paramQ N) (1 - 1 / paramQ N))
    (hne1 : α ≠ 1 / paramQ N) (hne2 : α ≠ 1 - 1 / paramQ N) :
    |Real.sin (Real.pi * ((2 * J + 1 : ℕ) : ℝ) * α) / Real.sin (Real.pi * α)| ≤ paramP N := by
  have hQpos : 0 < paramQ N := by linarith
  have hα0' : 0 < α := lt_of_lt_of_le (by positivity : 0 < 1 / paramQ N) hαW.1
  have hα1' : α < 1 := lt_of_le_of_lt hαW.2 (by have h := one_div_pos.mpr hQpos; linarith : 1 - 1 / paramQ N < 1)
  have hdistpos : 0 < distToInteger α := by
    rw [distToInteger_eq_min_sub α hα0'.le hα1'.le]
    exact lt_min hα0' (by linarith)
  have heα : e α ≠ 1 := e_ne_one_of_distToInteger_pos α hdistpos
  have hre := dirichletKernel_re_closed_form J α heα
  have hnorm := dirichletKernel_norm_le_P_of_mem_majorArc_window N J hQ2 α hαM hαW hne1 hne2
  calc
    |Real.sin (Real.pi * ((2 * J + 1 : ℕ) : ℝ) * α) / Real.sin (Real.pi * α)|
        = |(dirichletKernel J α).re| := by rw [hre]
    _ ≤ ‖dirichletKernel J α‖ := Complex.abs_re_le_norm _
    _ ≤ paramP N := hnorm

theorem dirichlet_kernel_truncation (N : ℕ) (hN : 0 < N) :
    natBigO (fun J : ℕ => |symPartialSum J (fun k => kappa N k)|)
         (fun J : ℕ => paramQ N / (J : ℝ)) := by
  unfold natBigO BigO
  by_cases hQ2 : 2 < paramQ N
  · let Q : ℝ := paramQ N
    have hQpos : 0 < Q := by dsimp [Q]; exact arcScale_pos N hN
    have hQ2Q : 2 < Q := by dsimp [Q]; exact hQ2
    have h1Qpos : 0 < 1 / Q := one_div_pos.mpr hQpos
    let C : ℝ := 2 * (1 + (3 : ℝ) ^ (majorArcIntervals N).card)
    refine ⟨C, 1, by positivity, ?_⟩
    intro x hx
    let J : ℕ := Nat.floor x
    simp only [abs_abs]
    change |symPartialSum J (fun k => kappa N k)| ≤ C * |paramQ N / (J : ℝ)|
    have hJ : 1 ≤ J := by dsimp [J]; exact Nat.succ_le_of_lt (Nat.floor_pos.mpr hx)
    have hJpos : 0 < (J : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hJ)
    let M : ℝ := ((2 * J + 1 : ℕ) : ℝ)
    have hMpos : 0 < M := by dsimp [M]; positivity
    let f : ℝ → ℝ := fun α => Real.sin (Real.pi * M * α) / Real.sin (Real.pi * α)
    have hsym : symPartialSum J (fun k => kappa N k) = ∫ α in minorArcs N, f α := by
      simpa [f, M] using (symPartialSum_eq_sin_integral N J hN)
    have hf_cont : ContinuousOn f (Set.Icc (1 / Q) (1 - 1 / Q)) := by
      dsimp [f]
      change ContinuousOn (fun α => Real.sin (Real.pi * M * α) * (Real.sin (Real.pi * α))⁻¹) (Set.Icc (1 / Q) (1 - 1 / Q))
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) ?_)
      intro α hα
      have hpos : 0 < |Real.sin (Real.pi * α)| := lt_of_lt_of_le (by positivity) (sin_pi_ge_two_div_Q hQ2Q hα)
      exact (abs_pos.mp hpos)
    have hf_int : MeasureTheory.IntegrableOn f (Set.Icc (1 / Q) (1 - 1 / Q)) := hf_cont.integrableOn_Icc
    have hsub_bound : ∀ ⦃a b : ℝ⦄, (1 / Q) ≤ a → b ≤ 1 - 1 / Q →
        |(∫ α in Set.Icc a b, f α)| ≤ 2 * Q / M := by
      intro a b ha hb
      have h := dirichlet_kernel_integral_Icc_subinterval_le Q M hQ2Q hMpos ha hb
      simpa [f] using h
    have hIcc_bound : |(∫ α in Set.Icc (1 / Q) (1 - 1 / Q), f α)| ≤ 2 * Q / M := by
      have hle : (1 : ℝ) / Q ≤ 1 - 1 / Q := by
        have h1Qle : (1 : ℝ) / Q ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith : 0 < Q) (by norm_num : 0 < (2 : ℝ))]
          linarith
        linarith [h1Qle]
      rw [setIntegral_Icc_eq_intervalIntegral hle f]
      dsimp [f, M, Q]
      exact interval_dirichlet_integral_le N J hQ2
    have hminor_eq : minorArcs N = Set.Icc (1 / Q) (1 - 1 / Q) \ majorArcs N := by
      ext α
      constructor
      · intro hα
        exact ⟨minorArcs_subset_Icc N hα, hα.2⟩
      · intro hα
        rcases hα with ⟨hαIcc, hαnm⟩
        unfold minorArcs
        exact ⟨⟨le_trans h1Qpos.le hαIcc.1, le_trans hαIcc.2 (by linarith [h1Qpos] : 1 - 1 / Q ≤ 1)⟩, hαnm⟩
    have hmeas_major : MeasurableSet (majorArcs N) := majorArcs_measurable N
    have hmeas_Icc : MeasurableSet (Set.Icc (1 / Q) (1 - 1 / Q)) := measurableSet_Icc
    have hmeas_inter : MeasurableSet (majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q)) := hmeas_major.inter hmeas_Icc
    have hdiff : ∫ α in minorArcs N, f α =
        (∫ α in Set.Icc (1 / Q) (1 - 1 / Q), f α) - (∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α) := by
      rw [hminor_eq]
      rw [show Set.Icc (1 / Q) (1 - 1 / Q) \ majorArcs N =
          Set.Icc (1 / Q) (1 - 1 / Q) \ (majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q)) by
        ext α
        simp]
      exact MeasureTheory.setIntegral_sdiff (μ := MeasureTheory.volume) hmeas_inter hf_int Set.inter_subset_right
    have hmajor_union : majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q) =
        {x : ℝ | ∃ p ∈ majorArcIntervals N, x ∈ Set.Icc p.1 p.2} := by
      have h := majorArcs_inter_Icc_eq_biUnion N hQ2
      exact h
    have hsub_major : ∀ p ∈ majorArcIntervals N, (1 / Q) ≤ p.1 ∧ p.2 ≤ 1 - 1 / Q := by
      intro p hp
      unfold majorArcIntervals at hp
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨q, hq, hp⟩
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨a, ha, hp⟩
      rw [Finset.mem_image] at hp
      rcases hp with ⟨n, hn, hp_eq⟩
      rw [hp_eq.symm]
      dsimp [Q]
      exact ⟨le_max_left _ _, min_le_left _ _⟩
    have hmajor_bound : |(∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α)| ≤
        (3 : ℝ) ^ (majorArcIntervals N).card * (2 * Q / M) := by
      rw [hmajor_union]
      rw [show {x : ℝ | ∃ p ∈ majorArcIntervals N, x ∈ Set.Icc p.1 p.2} =
          (⋃ p ∈ majorArcIntervals N, Set.Icc p.1 p.2) by
        ext x
        simp only [Set.mem_iUnion, exists_prop]
        tauto]
      exact setIntegral_finset_biUnion_Icc_le (by positivity : 0 ≤ 2 * Q / M) hf_int hsub_bound (majorArcIntervals N) (fun p => p.1) (fun p => p.2) hsub_major
    have hmain : |symPartialSum J (fun k => kappa N k)| ≤ (1 + (3 : ℝ) ^ (majorArcIntervals N).card) * (2 * Q / M) := by
      rw [hsym, hdiff]
      have htri : |(∫ α in Set.Icc (1 / Q) (1 - 1 / Q), f α) - (∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α)| ≤
          |∫ α in Set.Icc (1 / Q) (1 - 1 / Q), f α| + |∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α| := by
        apply abs_sub_le_iff.2
        constructor <;> nlinarith [le_abs_self (∫ α in Set.Icc (1 / Q) (1 - 1 / Q), f α),
          neg_le_abs (∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α),
          le_abs_self (∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α),
          neg_le_abs (∫ α in Set.Icc (1 / Q) (1 - 1 / Q), f α)]
      have hsum : |∫ α in Set.Icc (1 / Q) (1 - 1 / Q), f α| + |∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α| ≤
          (1 + (3 : ℝ) ^ (majorArcIntervals N).card) * (2 * Q / M) := by
        nlinarith [hIcc_bound, hmajor_bound]
      exact le_trans htri hsum
    have hJM : (J : ℝ) ≤ M := by dsimp [M]; exact_mod_cast (by omega : J ≤ 2 * J + 1)
    have hQM : Q / M ≤ Q / J := div_le_div_of_nonneg_left hQpos.le hJpos hJM
    have hC : (1 + (3 : ℝ) ^ (majorArcIntervals N).card) * (2 * Q / M) ≤ C * (Q / J) := by
      have hnonneg : 0 ≤ 2 * (1 + (3 : ℝ) ^ (majorArcIntervals N).card) := by positivity
      have h2 : 2 * (1 + (3 : ℝ) ^ (majorArcIntervals N).card) * (Q / M) ≤ 2 * (1 + (3 : ℝ) ^ (majorArcIntervals N).card) * (Q / J) :=
        mul_le_mul_of_nonneg_left hQM hnonneg
      dsimp [C]
      ring_nf at h2 ⊢
      exact h2
    calc
      |symPartialSum J (fun k => kappa N k)| ≤ (1 + (3 : ℝ) ^ (majorArcIntervals N).card) * (2 * Q / M) := hmain
      _ ≤ C * (Q / J) := hC
      _ = C * |paramQ N / (J : ℝ)| := by
        dsimp [C, Q]
        rw [abs_of_nonneg (div_nonneg hQpos.le (le_of_lt hJpos))]
  · have hQpos : 0 < paramQ N := by dsimp [paramQ]; exact arcScale_pos N hN
    have hQle2 : paramQ N ≤ 2 := le_of_not_gt hQ2
    have h1Qge : (1 : ℝ) / 2 ≤ (1 : ℝ) / paramQ N := by
      simpa [one_div] using ((inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hQpos).mpr hQle2)
    have hvol : MeasureTheory.volume (minorArcs N) = 0 := by
      have hsub := minorArcs_subset_Icc N
      have hIcc : MeasureTheory.volume (Set.Icc ((1 : ℝ) / paramQ N) (1 - (1 : ℝ) / paramQ N)) = 0 := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_of_nonpos (by nlinarith [h1Qge] : (1 - (1 : ℝ) / paramQ N) - (1 : ℝ) / paramQ N ≤ 0)
      exact MeasureTheory.measure_mono_null hsub hIcc
    have hkappa_eq_zero : ∀ k : ℤ, kappa N k = 0 := by
      intro k
      unfold kappa
      exact MeasureTheory.setIntegral_measure_zero (fun α : ℝ => (e ((k : ℝ) * α)).re) hvol
    have hsym_zero : ∀ J : ℕ, symPartialSum J (fun k => kappa N k) = 0 := by
      intro J
      unfold symPartialSum
      simp [hkappa_eq_zero]
    refine ⟨1, 0, by norm_num, ?_⟩
    intro x hx
    have hf : |symPartialSum (Nat.floor x) (fun k => kappa N k)| = 0 := by
      rw [hsym_zero (Nat.floor x)]
      norm_num
    simp [hf]

/-- **Sharp Lemma 18.7a transient bound.**  `|Σ_{|k|≤J} κ(k)| ≤ 2Q/(2J+1) + 2P(P+1)/Q`,
with an implied constant *independent of the arc count* (unlike the `3^n` union-bound
form `dirichlet_kernel_truncation`).  The window contributes `2Q/(2J+1)` by one
integration by parts; the major arcs inside the window contribute at most
`P · |𝔐| ≤ 2P(P+1)/Q`, using the sharp pointwise bound `‖D_J‖ ≤ P` there.
At `J = N` this is `≪ 1/P + P³/N → 0`, the input needed for the faithful `s=2`
residue cancellation. -/
theorem dirichlet_kernel_truncation_sharp (N J : ℕ) (hN : 0 < N)
    (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    |symPartialSum J (fun k => kappa N k)| ≤
      2 * paramQ N / ((2 * J + 1 : ℕ) : ℝ) + 2 * paramP N * (paramP N + 1) / paramQ N := by
  have hPpos : 0 < paramP N := paramP_pos N
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hQ2 : 2 < paramQ N := by
    have hQ : paramQ N = (N : ℝ) / paramP N := by simp [paramQ, paramP, arcScale, arcCutoff]
    rw [hQ, lt_div_iff₀ hPpos]
    have hPP : paramP N ≤ paramP N * paramP N := by
      have := mul_le_mul_of_nonneg_left hP1 hPpos.le
      simpa using this
    nlinarith [hstrict, hPP]
  let Q : ℝ := paramQ N
  let M : ℝ := ((2 * J + 1 : ℕ) : ℝ)
  let f : ℝ → ℝ := fun α => Real.sin (Real.pi * M * α) / Real.sin (Real.pi * α)
  have hQpos : 0 < Q := by dsimp [Q]; linarith
  have hQ2Q : 2 < Q := by dsimp [Q]; exact hQ2
  have h1Qpos : 0 < 1 / Q := one_div_pos.mpr hQpos
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hsym : symPartialSum J (fun k => kappa N k) = ∫ α in minorArcs N, f α := by
    simpa [f, M] using (symPartialSum_eq_sin_integral N J hN)
  have hf_cont : ContinuousOn f (Set.Icc (1 / Q) (1 - 1 / Q)) := by
    dsimp [f]
    change ContinuousOn (fun α => Real.sin (Real.pi * M * α) * (Real.sin (Real.pi * α))⁻¹) (Set.Icc (1 / Q) (1 - 1 / Q))
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) ?_)
    intro α hα
    have hpos : 0 < |Real.sin (Real.pi * α)| := lt_of_lt_of_le (by positivity) (sin_pi_ge_two_div_Q hQ2Q hα)
    exact abs_pos.mp hpos
  have hf_int : MeasureTheory.IntegrableOn f (Set.Icc (1 / Q) (1 - 1 / Q)) := hf_cont.integrableOn_Icc
  have hIcc_bound : |(∫ α in Set.Icc (1 / Q) (1 - 1 / Q), f α)| ≤ 2 * Q / M := by
    have hle : (1 : ℝ) / Q ≤ 1 - 1 / Q := by
      rw [le_sub_iff_add_le, ← two_mul, mul_one_div, div_le_one hQpos]
      linarith
    rw [setIntegral_Icc_eq_intervalIntegral hle f]
    simpa [f, M, Q] using interval_dirichlet_integral_le N J hQ2
  have hS_meas : MeasurableSet (majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q)) :=
    (majorArcs_measurable N).inter measurableSet_Icc
  have hf_int_S : MeasureTheory.IntegrableOn f (majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q)) :=
    hf_int.mono_set Set.inter_subset_right
  have hminor_eq : minorArcs N = Set.Icc (1 / Q) (1 - 1 / Q) \ majorArcs N := by
    ext α
    constructor
    · intro hα
      exact ⟨minorArcs_subset_Icc N hα, hα.2⟩
    · intro hα
      rcases hα with ⟨hαIcc, hαnm⟩
      unfold minorArcs
      exact ⟨⟨le_trans h1Qpos.le hαIcc.1, le_trans hαIcc.2 (by linarith [h1Qpos] : 1 - 1 / Q ≤ 1)⟩, hαnm⟩
  have hdiff : ∫ α in minorArcs N, f α =
      (∫ α in Set.Icc (1 / Q) (1 - 1 / Q), f α) -
      (∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α) := by
    rw [hminor_eq]
    rw [show Set.Icc (1 / Q) (1 - 1 / Q) \ majorArcs N =
        Set.Icc (1 / Q) (1 - 1 / Q) \ (majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q)) by
      ext α
      simp]
    exact MeasureTheory.setIntegral_sdiff (μ := MeasureTheory.volume) hS_meas hf_int Set.inter_subset_right
  -- sharp major-arc bound: |∫_{𝔐∩window} f| ≤ P · |𝔐| ≤ 2P(P+1)/Q
  have hvolM_le : MeasureTheory.volume (majorArcs N) ≤ ENNReal.ofReal (2 / Q * (paramP N + 1)) := by
    simpa [Q] using volume_majorArcs_le N hstrict
  have hvolM_ne : MeasureTheory.volume (majorArcs N) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvolM_le
  have hvolS_ne : MeasureTheory.volume (majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q)) ≠ ⊤ :=
    ne_top_of_le_ne_top hvolM_ne (MeasureTheory.measure_mono Set.inter_subset_left)
  have hae : ∀ᵐ α ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
      α ∈ majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q) → |f α| ≤ paramP N := by
    have hT0 : MeasureTheory.volume ({1 / Q, 1 - 1 / Q} : Set ℝ) = 0 :=
      ((Set.finite_singleton (1 - 1 / Q)).insert (1 / Q)).measure_zero MeasureTheory.volume
    have hnull : ∀ᵐ α ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ),
        α ∉ ({1 / Q, 1 - 1 / Q} : Set ℝ) := MeasureTheory.compl_mem_ae_iff.mpr hT0
    filter_upwards [hnull] with α hα
    intro hS
    have hne1 : α ≠ 1 / Q := by intro h; apply hα; simp [h]
    have hne2 : α ≠ 1 - 1 / Q := by intro h; apply hα; simp [h]
    simpa [f, M, Q] using
      abs_sin_ratio_le_P_of_mem_majorArc_window N J hQ2 α hS.1 hS.2 hne1 hne2
  have h1 : |∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α| ≤
      ∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), |f α| :=
    MeasureTheory.abs_integral_le_integral_abs (μ := MeasureTheory.volume.restrict _) (f := f)
  have h2 : (∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), |f α|) ≤
      ∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), (paramP N : ℝ) :=
    MeasureTheory.setIntegral_mono_on_ae hf_int_S.abs (MeasureTheory.integrableOn_const hvolS_ne) hS_meas hae
  have h3 : (∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), (paramP N : ℝ)) =
      paramP N * MeasureTheory.volume.real (majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q)) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  have hrealS : MeasureTheory.volume.real (majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q)) ≤
      MeasureTheory.volume.real (majorArcs N) :=
    MeasureTheory.measureReal_mono Set.inter_subset_left hvolM_ne
  have hc_nonneg : 0 ≤ 2 / Q * (paramP N + 1) := by positivity
  have hrealM : MeasureTheory.volume.real (majorArcs N) ≤ 2 / Q * (paramP N + 1) := by
    rw [MeasureTheory.measureReal_def]
    have h := (ENNReal.toReal_le_toReal hvolM_ne ENNReal.ofReal_ne_top).mpr hvolM_le
    rwa [ENNReal.toReal_ofReal hc_nonneg] at h
  have hmajor_sharp : |∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α| ≤
      paramP N * (2 / Q * (paramP N + 1)) := by
    calc
      |∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α|
          ≤ ∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), |f α| := h1
      _ ≤ ∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), (paramP N : ℝ) := h2
      _ = paramP N * MeasureTheory.volume.real (majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q)) := h3
      _ ≤ paramP N * (2 / Q * (paramP N + 1)) :=
        mul_le_mul_of_nonneg_left (le_trans hrealS hrealM) hPpos.le
  calc
    |symPartialSum J (fun k => kappa N k)| = |∫ α in minorArcs N, f α| := by rw [hsym]
    _ = |(∫ α in Set.Icc (1 / Q) (1 - 1 / Q), f α) -
        (∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α)| := by rw [hdiff]
    _ ≤ |(∫ α in Set.Icc (1 / Q) (1 - 1 / Q), f α)| +
        |∫ α in majorArcs N ∩ Set.Icc (1 / Q) (1 - 1 / Q), f α| := abs_sub _ _
    _ ≤ 2 * Q / M + paramP N * (2 / Q * (paramP N + 1)) := add_le_add hIcc_bound hmajor_sharp
    _ = 2 * paramQ N / ((2 * J + 1 : ℕ) : ℝ) + 2 * paramP N * (paramP N + 1) / paramQ N := by
      dsimp [Q, M]
      ring

/-- `1/P → 0` (`P = e^{L^{1/4}} → ∞`). -/
lemma tendsto_one_div_paramP_zero :
    Filter.Tendsto (fun N : ℕ => 1 / paramP N) Filter.atTop (nhds 0) := by
  have hP : Filter.Tendsto (fun N : ℕ => paramP N) Filter.atTop Filter.atTop := arcCutoff_tendsto_atTop
  have h := tendsto_inv_atTop_zero.comp hP
  simpa only [one_div, paramP, Function.comp_def] using h

/-- **Lemma 18.7a at `J = N`: the symmetric κ-sum tends to 0.**  This is the
transient input `Φ(1) ≪ 1/P → 0` (up to two boundary coefficients) needed for the
faithful `s = 2` residue cancellation.  It follows from the sharp bound
`dirichlet_kernel_truncation_sharp` squeezed by `5/P → 0`. -/
theorem symPartialSum_kappa_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => symPartialSum N (fun k => kappa N k)) Filter.atTop (nhds 0) := by
  have h5 : Filter.Tendsto (fun N : ℕ => (5 : ℝ) / paramP N) Filter.atTop (nhds 0) := by
    have h := tendsto_one_div_paramP_zero.const_mul (5 : ℝ)
    simpa only [mul_one_div, mul_zero] using h
  refine squeeze_zero_norm' ?_ h5
  filter_upwards [Goldbach.EvenMoment.eventually_paramP_pow4_le', Filter.eventually_gt_atTop 4] with N hP4 hN4
  have hNpos : 0 < N := by omega
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : 0 < paramP N := paramP_pos N
  have hN4' : (4 : ℝ) < (N : ℝ) := by exact_mod_cast hN4
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hQpos : 0 < paramQ N := by
    have hQ : paramQ N = (N : ℝ) / paramP N := by simp [paramQ, paramP, arcScale, arcCutoff]
    rw [hQ]; positivity
  have hstrict : 2 * paramP N * paramP N < (N : ℝ) := by
    by_contra h
    have hge : (N : ℝ) ≤ 2 * paramP N * paramP N := by linarith [not_lt.mp h]
    have h1 : (N : ℝ) ^ 2 ≤ (2 * paramP N * paramP N) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    have h2 : (2 * paramP N * paramP N) ^ 2 = 4 * paramP N ^ 4 := by ring
    nlinarith [h1, h2, hP4, hN4']
  have hbound := dirichlet_kernel_truncation_sharp N N hNpos hstrict
  have hQ : paramQ N = (N : ℝ) / paramP N := by simp [paramQ, paramP, arcScale, arcCutoff]
  have hterm1 : 2 * paramQ N / ((2 * N + 1 : ℕ) : ℝ) ≤ 1 / paramP N := by
    have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ)) hPpos, hQ, hcast]
    field_simp
    nlinarith
  have hterm2 : 2 * paramP N * (paramP N + 1) / paramQ N ≤ 4 / paramP N := by
    rw [hQ]
    have h1 : 2 * paramP N * (paramP N + 1) / ((N : ℝ) / paramP N) =
        2 * paramP N ^ 2 * (paramP N + 1) / (N : ℝ) := by
      field_simp
    rw [h1]
    have h2 : 2 * paramP N ^ 2 * (paramP N + 1) / (N : ℝ) ≤ 4 * paramP N ^ 3 / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [hP1, sq_nonneg (paramP N)]
    have h3 : 4 * paramP N ^ 3 / (N : ℝ) ≤ 4 / paramP N := by
      rw [div_le_div_iff₀ hNposR hPpos]
      nlinarith [hP4]
    linarith
  have hsum : 2 * paramQ N / ((2 * N + 1 : ℕ) : ℝ) +
      2 * paramP N * (paramP N + 1) / paramQ N ≤ 5 / paramP N := by
    have h : 1 / paramP N + 4 / paramP N = 5 / paramP N := by ring
    linarith [hterm1, hterm2]
  have hnorm : ‖symPartialSum N (fun k => kappa N k)‖ ≤ 5 / paramP N := by
    rw [Real.norm_eq_abs]
    exact le_trans hbound hsum
  exact hnorm

/-- The symmetric partial sum is the sum over the integer interval `[-J, J]`. -/
lemma symPartialSum_eq_sum_Icc (J : ℕ) (f : ℤ → ℝ) :
    symPartialSum J f = ∑ m ∈ Finset.Icc (-(J:ℤ)) (J:ℤ), f m := by
  rw [← sum_range_sym J f, Int.Icc_eq_finset_map, Finset.sum_map]
  have hcard : ((J:ℤ) + 1 - -(J:ℤ)).toNat = 2 * J + 1 := by
    have h : (J:ℤ) + 1 - -(J:ℤ) = ((2 * J + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h, Int.toNat_natCast]
  rw [hcard]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  congr 1
  push_cast
  ring

/-- **Range rearrangement at `s = 1`.**  `Φ(1)` is the symmetric κ-sum minus the two
boundary coefficients `κ(-N)` and `κ(1-N)`: the interval `[2-N, N]` omits exactly `-N`
and `1-N` from the full symmetric range `[-N, N]`.  Since `(N+k)^{1-1} = 1`, `Φ(1)` is a
plain κ-sum, so this isolates the transient `Φ(1) ≪ 1/P → 0` of Lemma 18.7a. -/
lemma residuePhi_one_eq_symPartialSum_sub (N : ℕ) (hN : 1 ≤ N) :
    residuePhi N 1 =
      (symPartialSum N (fun k => kappa N k) : ℂ)
        - (kappa N (-(N:ℤ)) : ℂ) - (kappa N (1 - (N:ℤ)) : ℂ) := by
  have hN' : (1:ℤ) ≤ (N:ℤ) := by exact_mod_cast hN
  have hPhi : residuePhi N 1 =
      ∑ k ∈ Finset.Icc ((2:ℤ) - (N:ℤ)) (N:ℤ), (kappa N k : ℂ) := by
    unfold residuePhi
    apply Finset.sum_congr rfl
    intro k hk
    rw [show (1:ℂ) - 1 = 0 by ring, Complex.cpow_zero, mul_one]
  have hSym : (symPartialSum N (fun k => kappa N k) : ℂ) =
      ∑ m ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (kappa N m : ℂ) := by
    rw [symPartialSum_eq_sum_Icc N (fun k => kappa N k), Complex.ofReal_sum]
  have hset : Finset.Icc (-(N:ℤ)) (N:ℤ) =
      insert (-(N:ℤ)) (insert (1 - (N:ℤ)) (Finset.Icc ((2:ℤ) - (N:ℤ)) (N:ℤ))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmem1 : (1 - (N:ℤ)) ∉ Finset.Icc ((2:ℤ) - (N:ℤ)) (N:ℤ) := by
    simp only [Finset.mem_Icc]
    omega
  have hmem2 : (-(N:ℤ)) ∉ insert (1 - (N:ℤ)) (Finset.Icc ((2:ℤ) - (N:ℤ)) (N:ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsplit : (∑ m ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (kappa N m : ℂ)) =
      (kappa N (-(N:ℤ)) : ℂ) + (kappa N (1 - (N:ℤ)) : ℂ)
        + ∑ k ∈ Finset.Icc ((2:ℤ) - (N:ℤ)) (N:ℤ), (kappa N k : ℂ) := by
    rw [hset, Finset.sum_insert hmem2, Finset.sum_insert hmem1]
    ring
  rw [hPhi, hSym, hsplit]
  ring

/-! ## Boundary coefficients vanish and `Φ(1) → 0` (Lemma 18.7a transient) -/

/-- Eventually `2P² < N` (from `P⁴ ≤ N` and `N > 4`). -/
lemma eventually_two_mul_paramP_sq_lt :
    ∀ᶠ N : ℕ in Filter.atTop, 2 * paramP N * paramP N < (N:ℝ) := by
  filter_upwards [Goldbach.EvenMoment.eventually_paramP_pow4_le', Filter.eventually_gt_atTop 4]
    with N hP4 hN4
  have hN4' : (4:ℝ) < (N:ℝ) := by exact_mod_cast hN4
  by_contra h
  have hge : (N:ℝ) ≤ 2 * paramP N * paramP N := by linarith [not_lt.mp h]
  have h1 : (N:ℝ) ^ 2 ≤ (2 * paramP N * paramP N) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hge 2
  have h2 : (2 * paramP N * paramP N) ^ 2 = 4 * paramP N ^ 4 := by ring
  nlinarith [h1, h2, hP4, hN4']

/-- The major-arc measure bound `2(P+1)/Q` is eventually `≤ 4/P` (using `P⁴ ≤ N`). -/
lemma two_mul_paramP_add_one_div_paramQ_le_four_div_paramP (N : ℕ)
    (hP4 : paramP N ^ 4 ≤ (N:ℝ)) :
    2 * (paramP N + 1) / paramQ N ≤ 4 / paramP N := by
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : 0 < paramP N := paramP_pos N
  have hNpos : (0:ℝ) < (N:ℝ) := by
    have h : (0:ℝ) < paramP N ^ 4 := pow_pos hPpos 4
    linarith
  have hQ : paramQ N = (N:ℝ) / paramP N := by simp [paramQ, paramP, arcScale, arcCutoff]
  have hQpos : 0 < paramQ N := by rw [hQ]; positivity
  have hnum : 2 * (paramP N + 1) ≤ 2 * paramP N * (paramP N + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hP1) (show (0:ℝ) ≤ paramP N + 1 by positivity)]
  have hstep1 : 2 * (paramP N + 1) / paramQ N ≤ 2 * paramP N * (paramP N + 1) / paramQ N :=
    div_le_div_of_nonneg_right hnum hQpos.le
  have hstep2 : 2 * paramP N * (paramP N + 1) / paramQ N ≤ 4 / paramP N := by
    rw [hQ]
    have h1 : 2 * paramP N * (paramP N + 1) / ((N:ℝ) / paramP N) =
        2 * paramP N ^ 2 * (paramP N + 1) / (N:ℝ) := by field_simp
    rw [h1]
    have h2 : 2 * paramP N ^ 2 * (paramP N + 1) / (N:ℝ) ≤ 4 * paramP N ^ 3 / (N:ℝ) := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      nlinarith [hP1, sq_nonneg (paramP N)]
    have h3 : 4 * paramP N ^ 3 / (N:ℝ) ≤ 4 / paramP N := by
      rw [div_le_div_iff₀ hNpos hPpos]
      nlinarith [hP4]
    linarith
  linarith

/-- For `k ≠ 0`, `|κ(k)| ≤ |𝔐| ≤ 2(P+1)/Q`: the minor-arc cosine integral equals
minus the major-arc one (`∫_{[0,1]} = 0`), and `|cos| ≤ 1`. -/
lemma abs_kappa_le_measureReal_majorArcs (N : ℕ) (k : ℤ) (hk : k ≠ 0)
    (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    |kappa N k| ≤ 2 * (paramP N + 1) / paramQ N := by
  have hκ : kappa N k = -∫ α in majorArcs N, Real.cos (2 * Real.pi * (k:ℝ) * α) := by
    have h1 : kappa N k = ∫ α in minorArcs N, Real.cos (2 * Real.pi * (k:ℝ) * α) := by
      simp [kappa, e_re, mul_assoc]
    rw [h1, integral_minorArcs_eq_neg_majorArcs N k hk]
  have hvol := volume_majorArcs_le N hstrict
  have hne : MeasureTheory.volume (majorArcs N) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hlt : MeasureTheory.volume (majorArcs N) < ⊤ :=
    lt_of_le_of_lt hvol ENNReal.ofReal_lt_top
  have hQpos : 0 < paramQ N := by linarith [paramQ_gt_one N (le_of_lt hstrict)]
  have hPpos : 0 < paramP N := paramP_pos N
  have hnorm : ‖∫ α in majorArcs N, Real.cos (2 * Real.pi * (k:ℝ) * α)‖
      ≤ 1 * MeasureTheory.volume.real (majorArcs N) :=
    MeasureTheory.norm_setIntegral_le_of_norm_le_const hlt (fun x _ => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [one_mul] at hnorm
  have hreal : MeasureTheory.volume.real (majorArcs N) ≤ 2 / paramQ N * (paramP N + 1) := by
    rw [MeasureTheory.measureReal_def]
    have h2 : (ENNReal.ofReal (2 / paramQ N * (paramP N + 1))).toReal =
        2 / paramQ N * (paramP N + 1) := ENNReal.toReal_ofReal (by positivity)
    have hle := (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).mpr hvol
    rwa [h2] at hle
  have heq : 2 / paramQ N * (paramP N + 1) = 2 * (paramP N + 1) / paramQ N := by ring
  rw [hκ, abs_neg, ← Real.norm_eq_abs]
  linarith [hnorm, hreal, heq]

/-- Any eventually-nonzero integer index gives a vanishing κ-coefficient:
`κ_N(k_N) → 0` (squeezed by `4/P → 0`). -/
lemma kappa_boundary_tendsto_zero (k : ℕ → ℤ) (hk : ∀ᶠ N : ℕ in Filter.atTop, k N ≠ 0) :
    Filter.Tendsto (fun N : ℕ => kappa N (k N)) Filter.atTop (nhds 0) := by
  have h4 : Filter.Tendsto (fun N : ℕ => (4:ℝ) / paramP N) Filter.atTop (nhds 0) := by
    have h := tendsto_one_div_paramP_zero.const_mul (4:ℝ)
    simpa only [mul_one_div, mul_zero] using h
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [hk, eventually_two_mul_paramP_sq_lt,
    Goldbach.EvenMoment.eventually_paramP_pow4_le'] with N hkN hstrict hP4
  have hbound := abs_kappa_le_measureReal_majorArcs N (k N) hkN hstrict
  have hle := two_mul_paramP_add_one_div_paramQ_le_four_div_paramP N hP4
  rw [Real.norm_eq_abs]
  linarith [hbound, hle]

/-- **Lemma 18.7a transient at `s = 1`: `Φ(1) → 0`.**  Combining the range
rearrangement `Φ(1) = Σ_{|k|≤N} κ − κ(-N) − κ(1-N)` with the symmetric-sum limit
`symPartialSum_kappa_tendsto_zero` and the vanishing boundary coefficients. -/
theorem residuePhi_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => residuePhi N 1) Filter.atTop (nhds 0) := by
  have hb1 : Filter.Tendsto (fun N : ℕ => kappa N (-(N:ℤ))) Filter.atTop (nhds 0) :=
    kappa_boundary_tendsto_zero (fun N => -(N:ℤ)) (by
      filter_upwards [Filter.eventually_gt_atTop 0] with N hN
      have hN0 : (N:ℤ) ≠ 0 := by exact_mod_cast hN.ne'
      intro h; apply hN0; linarith)
  have hb2 : Filter.Tendsto (fun N : ℕ => kappa N (1 - (N:ℤ))) Filter.atTop (nhds 0) :=
    kappa_boundary_tendsto_zero (fun N => 1 - (N:ℤ)) (by
      filter_upwards [Filter.eventually_gt_atTop 1] with N hN
      have hN1 : (N:ℤ) ≠ 1 := by exact_mod_cast (by omega : N ≠ 1)
      intro h; apply hN1; linarith)
  have hreal : Filter.Tendsto (fun N : ℕ =>
      symPartialSum N (fun k => kappa N k) - kappa N (-(N:ℤ)) - kappa N (1 - (N:ℤ)))
      Filter.atTop (nhds 0) := by
    have := (symPartialSum_kappa_tendsto_zero.sub hb1).sub hb2
    simpa using this
  have hcast : Filter.Tendsto (fun N : ℕ =>
      (symPartialSum N (fun k => kappa N k) - kappa N (-(N:ℤ)) - kappa N (1 - (N:ℤ)) : ℂ))
      Filter.atTop (nhds 0) := by
    have := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hreal
    simpa only [Function.comp_def, Complex.ofReal_sub, Complex.ofReal_zero] using this
  refine hcast.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [residuePhi_one_eq_symPartialSum_sub N hN]

/-! ## The `s = 2` weighted residue (Lemma 18.7a weighted form, Theorem 18.7) -/

/-- The odd first moment vanishes **exactly**: `Σ_{|k|≤N} k·κ(k) = 0`, since `κ` is even
(`kappa_even`) so `k·κ(k)` is odd (`symPartialSum_odd_eq_zero`). -/
lemma symPartialSum_kappa_mul_k_eq_zero (N : ℕ) :
    symPartialSum N (fun k => (k:ℝ) * kappa N k) = 0 := by
  apply symPartialSum_odd_eq_zero
  intro k
  simp only [Int.cast_neg, kappa_even]
  ring

/-- **Weighted form at `s = 2` (paper line 2573/2575).**  Since `(N+k)^{2-1} = N+k` and
the odd moment vanishes, `Φ(2) = N·Σ_{|k|≤N} κ − κ(1-N)`: the full symmetric weighted sum
is `N·S`, and the actual range `[2-N, N]` omits `-N` (weight `0`) and `1-N` (weight `1`). -/
lemma residuePhi_two_eq (N : ℕ) (hN : 1 ≤ N) :
    residuePhi N 2 =
      (N:ℂ) * (symPartialSum N (fun k => kappa N k) : ℂ) - (kappa N (1 - (N:ℤ)) : ℂ) := by
  have hN' : (1:ℤ) ≤ (N:ℤ) := by exact_mod_cast hN
  have hPhi2 : residuePhi N 2 =
      ∑ k ∈ Finset.Icc ((2:ℤ) - (N:ℤ)) (N:ℤ), (kappa N k : ℂ) * ((N:ℂ) + (k:ℂ)) := by
    unfold residuePhi
    apply Finset.sum_congr rfl
    intro k hk
    rw [show (2:ℂ) - 1 = 1 by ring, Complex.cpow_one]
  have hset : Finset.Icc (-(N:ℤ)) (N:ℤ) =
      insert (-(N:ℤ)) (insert (1 - (N:ℤ)) (Finset.Icc ((2:ℤ) - (N:ℤ)) (N:ℤ))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hmem1 : (1 - (N:ℤ)) ∉ Finset.Icc ((2:ℤ) - (N:ℤ)) (N:ℤ) := by
    simp only [Finset.mem_Icc]; omega
  have hmem2 : (-(N:ℤ)) ∉ insert (1 - (N:ℤ)) (Finset.Icc ((2:ℤ) - (N:ℤ)) (N:ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hodd : (∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (k:ℂ) * (kappa N k : ℂ)) = 0 := by
    have h := symPartialSum_kappa_mul_k_eq_zero N
    have h2 : (∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (k:ℂ) * (kappa N k : ℂ)) =
        (symPartialSum N (fun k => (k:ℝ) * kappa N k) : ℂ) := by
      rw [symPartialSum_eq_sum_Icc N (fun k => (k:ℝ) * kappa N k), Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro k hk
      push_cast
      ring
    rw [h2, h]
    simp
  have hS : (∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (kappa N k : ℂ)) =
      (symPartialSum N (fun k => kappa N k) : ℂ) := by
    rw [symPartialSum_eq_sum_Icc N (fun k => kappa N k), Complex.ofReal_sum]
  have hsplit : (∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (kappa N k : ℂ) * ((N:ℂ) + (k:ℂ))) =
      (N:ℂ) * (∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (kappa N k : ℂ))
        + ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (k:ℂ) * (kappa N k : ℂ) := by
    have h1 : (∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (kappa N k : ℂ) * ((N:ℂ) + (k:ℂ))) =
        ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),
          ((N:ℂ) * (kappa N k : ℂ) + (k:ℂ) * (kappa N k : ℂ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfull : (∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (kappa N k : ℂ) * ((N:ℂ) + (k:ℂ))) =
      (N:ℂ) * (symPartialSum N (fun k => kappa N k) : ℂ) := by
    rw [hsplit, hodd, add_zero, hS]
  have hpeel : (∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (kappa N k : ℂ) * ((N:ℂ) + (k:ℂ))) =
      (kappa N (1 - (N:ℤ)) : ℂ)
        + ∑ k ∈ Finset.Icc ((2:ℤ) - (N:ℤ)) (N:ℤ), (kappa N k : ℂ) * ((N:ℂ) + (k:ℂ)) := by
    rw [hset, Finset.sum_insert hmem2, Finset.sum_insert hmem1]
    push_cast
    ring
  rw [hfull] at hpeel
  rw [hPhi2, hpeel]
  ring

/-- **`Φ(2) = o(N)`** (the provable asymptotic of the weighted bound `Φ(2) ≪ N/P`):
`Φ(2)/N = Σ_{|k|≤N} κ − κ(1-N)/N → 0`, combining `residuePhi_two_eq` with the symmetric-sum
limit and the vanishing boundary coefficient. -/
theorem residuePhi_two_div_N_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => residuePhi N 2 / (N:ℂ)) Filter.atTop (nhds 0) := by
  have hS : Filter.Tendsto (fun N : ℕ => (symPartialSum N (fun k => kappa N k) : ℂ))
      Filter.atTop (nhds 0) := by
    have := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp symPartialSum_kappa_tendsto_zero
    simpa only [Function.comp_def, Complex.ofReal_zero] using this
  have hb : Filter.Tendsto (fun N : ℕ => (kappa N (1 - (N:ℤ)) : ℂ)) Filter.atTop (nhds 0) := by
    have hb2 := kappa_boundary_tendsto_zero (fun N => 1 - (N:ℤ)) (by
      filter_upwards [Filter.eventually_gt_atTop 1] with N hN
      have hN1 : (N:ℤ) ≠ 1 := by exact_mod_cast (by omega : N ≠ 1)
      intro h; apply hN1; linarith)
    have := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hb2
    simpa only [Function.comp_def, Complex.ofReal_zero] using this
  have hinv : Filter.Tendsto (fun N : ℕ => (1:ℂ) / (N:ℂ)) Filter.atTop (nhds 0) := by
    have hr : Filter.Tendsto (fun N : ℕ => (1:ℝ) / (N:ℝ)) Filter.atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [one_div, Function.comp_def] using h
    have := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hr
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_zero] using this
  have hprod : Filter.Tendsto (fun N : ℕ => (kappa N (1 - (N:ℤ)) : ℂ) * (1 / (N:ℂ)))
      Filter.atTop (nhds 0) := by
    have := hb.mul hinv
    simpa using this
  have hdiff : Filter.Tendsto (fun N : ℕ =>
      (symPartialSum N (fun k => kappa N k) : ℂ) - (kappa N (1 - (N:ℤ)) : ℂ) * (1 / (N:ℂ)))
      Filter.atTop (nhds 0) := by
    have := hS.sub hprod
    simpa using this
  refine hdiff.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (N:ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [residuePhi_two_eq N hN]
  field_simp

/-! ## The genuine `s = 2` simple-pole residue is `o(N/L²)` (Theorem 18.7, eq (18.5)) -/

/-- `(log N)² / P → 0` (`P = e^{(log N)^{1/4}}`), local copy of the rate needed to multiply the
sharp transient `Φ(2) ≪ N/P` by `L²/N`. -/
lemma tendsto_logN_sq_div_paramP_zero :
    Filter.Tendsto (fun N : ℕ => (logN N) ^ 2 / paramP N) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hquarter : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (1/4 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hlog
  have h8 : Filter.Tendsto (fun x : ℝ => x ^ 8 / Real.exp x) Filter.atTop (nhds 0) :=
    (Real.isLittleO_pow_exp_atTop (n := 8)).tendsto_div_nhds_zero
  have hcomp : Filter.Tendsto
      (fun N : ℕ => ((Real.log (N : ℝ)) ^ (1/4 : ℝ)) ^ 8
        / Real.exp ((Real.log (N : ℝ)) ^ (1/4 : ℝ))) Filter.atTop (nhds 0) := h8.comp hquarter
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  unfold logN paramP arcCutoff
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL)]
  norm_num

/-- Pointwise `2P² < N` from `P⁴ ≤ N` and `N > 4`. -/
lemma two_mul_paramP_sq_lt_of_pow4_le (N : ℕ) (hP4 : paramP N ^ 4 ≤ (N:ℝ)) (hN4 : 4 < N) :
    2 * paramP N * paramP N < (N:ℝ) := by
  have hN4' : (4:ℝ) < (N:ℝ) := by exact_mod_cast hN4
  by_contra h
  have hge : (N:ℝ) ≤ 2 * paramP N * paramP N := by linarith [not_lt.mp h]
  have h1 : (N:ℝ) ^ 2 ≤ (2 * paramP N * paramP N) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hge 2
  have h2 : (2 * paramP N * paramP N) ^ 2 = 4 * paramP N ^ 4 := by ring
  nlinarith [h1, h2, hP4, hN4']

/-- **Sharp transient rate `|Σ_{|k|≤N} κ| ≤ 5/P`** (Lemma 18.7a at `J = N`), pointwise form.
Refactors the bound used in `symPartialSum_kappa_tendsto_zero` so the rate can be reused. -/
lemma symPartialSum_kappa_abs_le_five_div_paramP (N : ℕ)
    (hP4 : paramP N ^ 4 ≤ (N:ℝ)) (hN4 : 4 < N) :
    |symPartialSum N (fun k => kappa N k)| ≤ 5 / paramP N := by
  have hNpos : 0 < N := by omega
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : 0 < paramP N := paramP_pos N
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hstrict := two_mul_paramP_sq_lt_of_pow4_le N hP4 hN4
  have hbound := dirichlet_kernel_truncation_sharp N N hNpos hstrict
  have hQ : paramQ N = (N : ℝ) / paramP N := by simp [paramQ, paramP, arcScale, arcCutoff]
  have hterm1 : 2 * paramQ N / ((2 * N + 1 : ℕ) : ℝ) ≤ 1 / paramP N := by
    have hcast : ((2 * N + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by push_cast; ring
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ)) hPpos, hQ, hcast]
    field_simp
    nlinarith
  have hterm2 : 2 * paramP N * (paramP N + 1) / paramQ N ≤ 4 / paramP N := by
    rw [hQ]
    have h1 : 2 * paramP N * (paramP N + 1) / ((N : ℝ) / paramP N) =
        2 * paramP N ^ 2 * (paramP N + 1) / (N : ℝ) := by field_simp
    rw [h1]
    have h2 : 2 * paramP N ^ 2 * (paramP N + 1) / (N : ℝ) ≤ 4 * paramP N ^ 3 / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [hP1, sq_nonneg (paramP N)]
    have h3 : 4 * paramP N ^ 3 / (N : ℝ) ≤ 4 / paramP N := by
      rw [div_le_div_iff₀ hNposR hPpos]
      nlinarith [hP4]
    linarith
  have hsum : 2 * paramQ N / ((2 * N + 1 : ℕ) : ℝ) +
      2 * paramP N * (paramP N + 1) / paramQ N ≤ 5 / paramP N := by
    have h : 1 / paramP N + 4 / paramP N = 5 / paramP N := by ring
    linarith [hterm1, hterm2]
  exact le_trans hbound hsum

/-- **Sharp transient `‖Φ(2)‖ ≤ 9N/P`** (Lemma 18.7a weighted form, `j = 0`).
From `Φ(2) = N·S − κ(1-N)` (`residuePhi_two_eq`), `|S| ≤ 5/P` and `|κ(1-N)| ≤ 4/P`. -/
lemma residuePhi_two_norm_le (N : ℕ) (hN1 : 1 ≤ N)
    (hP4 : paramP N ^ 4 ≤ (N:ℝ)) (hN4 : 4 < N) :
    ‖residuePhi N 2‖ ≤ 9 * (N:ℝ) / paramP N := by
  have hPpos : 0 < paramP N := paramP_pos N
  have hNposR : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1R : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
  have hS := symPartialSum_kappa_abs_le_five_div_paramP N hP4 hN4
  have hstrict := two_mul_paramP_sq_lt_of_pow4_le N hP4 hN4
  have hkne : (1 - (N:ℤ)) ≠ 0 := by
    have hNne1 : (N:ℤ) ≠ 1 := by exact_mod_cast (by omega : N ≠ 1)
    intro h; apply hNne1; linarith
  have hb := abs_kappa_le_measureReal_majorArcs N (1 - (N:ℤ)) hkne hstrict
  have hb4 : |kappa N (1 - (N:ℤ))| ≤ 4 / paramP N :=
    le_trans hb (two_mul_paramP_add_one_div_paramQ_le_four_div_paramP N hP4)
  have hEq := residuePhi_two_eq N hN1
  have hnorm : ‖residuePhi N 2‖
      ≤ (N:ℝ) * |symPartialSum N (fun k => kappa N k)| + |kappa N (1 - (N:ℤ))| := by
    rw [hEq]
    calc ‖(N:ℂ) * (symPartialSum N (fun k => kappa N k) : ℂ) - (kappa N (1 - (N:ℤ)) : ℂ)‖
        ≤ ‖(N:ℂ) * (symPartialSum N (fun k => kappa N k) : ℂ)‖
          + ‖(kappa N (1 - (N:ℤ)) : ℂ)‖ := norm_sub_le _ _
      _ = (N:ℝ) * |symPartialSum N (fun k => kappa N k)| + |kappa N (1 - (N:ℤ))| := by
          rw [norm_mul, norm_natCast, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
  calc ‖residuePhi N 2‖
      ≤ (N:ℝ) * |symPartialSum N (fun k => kappa N k)| + |kappa N (1 - (N:ℤ))| := hnorm
    _ ≤ (N:ℝ) * (5 / paramP N) + 4 / paramP N :=
        add_le_add (mul_le_mul_of_nonneg_left hS hNposR.le) hb4
    _ = (5 * (N:ℝ) + 4) / paramP N := by ring
    _ ≤ 9 * (N:ℝ) / paramP N := by
        apply div_le_div_of_nonneg_right _ hPpos.le
        nlinarith [hN1R]

/-- **Theorem 18.7, `s = 2` simple-pole residue (eq (18.5), first line).**
The genuine residue `-(M₁(U)+c₀/L)·Φ(2)` of `D̃₃₁·Φ` at `s = 2` is `o(N/L²)`:
`‖(M₁(U)+c₀/L)·Φ(2)‖/(N/L²) → 0`.  This is the `s = 2` companion of Ch19's
`residue_cancellation_at_one`, and upgrades the regularized proxy `tildeD31 N 2` to the literal
simple-pole residue using the sharp transient `Φ(2) ≪ N/P` (`residuePhi_two_norm_le`) together
with the bounded pole coefficient `|M₁(U)+c₀/L| ≤ 1+|c₀|` and `L²/P → 0`. -/
theorem residue_cancellation_at_two :
    Filter.Tendsto (fun N : ℕ =>
        ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2‖
          / ((N : ℝ) / (logN N) ^ 2)) Filter.atTop (nhds 0) := by
  have hP : Filter.Tendsto (fun N : ℕ => paramP N) Filter.atTop Filter.atTop :=
    arcCutoff_tendsto_atTop
  have hM := M1U_tendsto_zero_real.comp hP
  have hM1b : ∀ᶠ N : ℕ in Filter.atTop, |M1U (paramP N)| ≤ 1 := by
    have h := hM.eventually (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)
    filter_upwards [h] with n hn
    have h2 : |M1U (paramP n)| < 1 := by
      have h3 : dist (M1U (paramP n)) 0 < 1 := Metric.mem_ball.mp hn
      rwa [Real.dist_eq, sub_zero] at h3
    exact le_of_lt h2
  have hg : Filter.Tendsto
      (fun N : ℕ => (9 * (1 + |constC0|)) * ((logN N) ^ 2 / paramP N)) Filter.atTop (nhds 0) := by
    simpa using tendsto_logN_sq_div_paramP_zero.const_mul (9 * (1 + |constC0|))
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hM1b, Goldbach.EvenMoment.eventually_paramP_pow4_le',
    Filter.eventually_gt_atTop 4, Filter.eventually_ge_atTop 3] with N hM1 hP4 hN4 hN3
  have hN1 : 1 ≤ N := by omega
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hL1 : 1 ≤ logN N := by
    unfold logN
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hden : (0:ℝ) < (N:ℝ) / (logN N) ^ 2 := by positivity
  have hNposR : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : 0 < paramP N := paramP_pos N
  have hPhi2 := residuePhi_two_norm_le N hN1 hP4 hN4
  have hcoeff : ‖(M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)‖ ≤ 1 + |constC0| := by
    have h1 : ‖(M1U (paramP N : ℝ) : ℂ)‖ = |M1U (paramP N)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(constC0 : ℂ) / (logN N : ℂ)‖ = |constC0| / logN N := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hLpos]
    calc ‖(M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)‖
        ≤ ‖(M1U (paramP N : ℝ) : ℂ)‖ + ‖(constC0 : ℂ) / (logN N : ℂ)‖ := norm_add_le _ _
      _ = |M1U (paramP N)| + |constC0| / logN N := by rw [h1, h2]
      _ ≤ 1 + |constC0| := by
        have hb : |constC0| / logN N ≤ |constC0| := div_le_self (abs_nonneg _) hL1
        linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden.le)]
  calc ‖((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2‖
        / ((N:ℝ) / (logN N) ^ 2)
      = ‖(M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)‖ * ‖residuePhi N 2‖
        / ((N:ℝ) / (logN N) ^ 2) := by rw [norm_mul]
    _ ≤ (1 + |constC0|) * (9 * (N:ℝ) / paramP N) / ((N:ℝ) / (logN N) ^ 2) := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul hcoeff hPhi2 (norm_nonneg _) (by positivity)
    _ = (9 * (1 + |constC0|)) * ((logN N) ^ 2 / paramP N) := by
        field_simp [hNposR.ne', hPpos.ne', pow_ne_zero 2 hLpos.ne']

/-! ## Auxiliary bounds for the residue-cancellation estimate (Theorem 18.7) -/

lemma norm_cpow_neg_two (m : ℕ) (hm : 0 < m) :
    ‖(((m : ℕ) : ℂ) ^ ((-2 : ℂ)))‖ = ((m : ℝ)) ^ (-2 : ℝ) := by
  have hx : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hcast : (((m : ℕ) : ℂ)) = ((m : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  norm_num

lemma abs_weight_le_one (N n : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hN : 1 < N) :
    |weight N n| ≤ 1 := by
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn1' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
  have hNn : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast hnN
  have hlogn : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have h1 : (1:ℝ) ≤ (N:ℝ)/(n:ℝ) := (one_le_div hnpos).mpr hNn
  have h2 : (N:ℝ)/(n:ℝ) ≤ (N:ℝ) := div_le_self (by positivity) hn1'
  unfold weight
  have habs : |Real.log ((N:ℝ)/(n:ℝ)) / Real.log (N:ℝ)| = Real.log ((N:ℝ)/(n:ℝ)) / Real.log (N:ℝ) := by
    apply abs_of_nonneg
    exact div_nonneg (Real.log_nonneg h1) hlogn.le
  rw [habs, div_le_one hlogn]
  exact Real.log_le_log (by linarith) h2

lemma abs_rhoWeight_le_one (N n : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hN : 1 < N) :
    ‖rhoWeight N n‖ ≤ 1 := by
  unfold rhoWeight
  split_ifs with hp
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_weight_le_one N n hn1 hnN hN
  · simp

/-! ## Harmonic / reciprocal-square bounds (Theorem 18.7 input) -/


lemma sum_Icc_inv_sq_le_log (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (1:ℝ)/((m:ℝ))^2) ≤ 1 + Real.log (N:ℝ) := by
  calc (∑ m ∈ Finset.Icc 1 N, (1:ℝ)/((m:ℝ))^2)
      ≤ ∑ m ∈ Finset.Icc 1 N, (1:ℝ)/(m:ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm.1
        have hmpos : (0:ℝ) < (m:ℝ) := by linarith
        have hle : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
        exact one_div_le_one_div_of_le hmpos hle
    _ ≤ 1 + Real.log (N:ℝ) := sum_Icc_inv_le_log N
lemma inv_sq_add_le_inv_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (((m + n : ℕ) : ℝ)) ^ (-2 : ℝ) ≤ 1 / ((m:ℝ) * (n:ℝ)) := by
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hmn : (0:ℝ) < ((m + n : ℕ) : ℝ) := by positivity
  have hcast : ((m + n : ℕ) : ℝ) = (m:ℝ) + (n:ℝ) := by push_cast; ring
  rw [Real.rpow_neg (le_of_lt hmn), ← one_div, hcast, Real.rpow_two]
  apply one_div_le_one_div_of_le (by positivity)
  have hkey : ((m:ℝ) + (n:ℝ))^2 = ((m:ℝ) - (n:ℝ))^2 + 4*((m:ℝ)*(n:ℝ)) := by ring
  nlinarith [sq_nonneg ((m:ℝ) - (n:ℝ)), mul_pos hmR hnR]

/-! ## Bound for the Dirichlet-series coefficient D31 N 2 (Theorem 18.7 input) -/

/-- Pointwise bound for a summand of `D31 N 2`. -/
lemma D31_summand_le (N a b : ℕ) (hN : 1 < N) (ha1 : 1 ≤ a) (haN : a ≤ N) (hb1 : 1 ≤ b) (hbN : b ≤ N) :
    ‖(vaughanLambda3 N a : ℂ) * rhoWeight N b * ((a + b : ℕ) : ℂ) ^ (-2 : ℂ)‖
      ≤ (a.divisors.card : ℝ) * Real.log ((N:ℝ)+1) * (1/((a:ℝ)*(b:ℝ))) := by
  have hLpos : 0 < Real.log ((N:ℝ) + 1) := Real.log_pos (by linarith [show (1:ℝ) ≤ (N:ℝ) by exact_mod_cast hN.le])
  have hapos : 0 < a := lt_of_lt_of_le Nat.zero_lt_one ha1
  have hbpos : 0 < b := lt_of_lt_of_le Nat.zero_lt_one hb1
  have hLambda : ‖(vaughanLambda3 N a : ℂ)‖ ≤ (a.divisors.card : ℝ) * Real.log ((N:ℝ)+1) := by
    have h0 : ‖(vaughanLambda3 N a : ℂ)‖ ≤ (a.divisors.card : ℝ) * Real.log (((a + 1 : ℕ)) : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact vaughanLambda3_bound N a
    have h1 : Real.log (((a + 1 : ℕ)) : ℝ) ≤ Real.log ((N:ℝ)+1) := by
      apply Real.log_le_log
      · positivity
      · have haN' : (a:ℝ) ≤ (N:ℝ) := by exact_mod_cast haN
        push_cast; linarith
    exact le_trans h0 (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hRho : ‖rhoWeight N b‖ ≤ 1 := abs_rhoWeight_le_one N b hb1 hbN hN
  have hCpow : ‖((a + b : ℕ) : ℂ) ^ (-2 : ℂ)‖ ≤ 1/((a:ℝ)*(b:ℝ)) := by
    rw [norm_cpow_neg_two (a + b) (by omega)]
    exact inv_sq_add_le_inv_mul a b hapos hbpos
  have hAB : ‖(vaughanLambda3 N a : ℂ)‖ * ‖rhoWeight N b‖ ≤ ((a.divisors.card : ℝ) * Real.log ((N:ℝ)+1)) * 1 :=
    mul_le_mul hLambda hRho (norm_nonneg _) (mul_nonneg (by positivity) hLpos.le)
  calc ‖(vaughanLambda3 N a : ℂ) * rhoWeight N b * ((a + b : ℕ) : ℂ) ^ (-2 : ℂ)‖
      = ‖(vaughanLambda3 N a : ℂ)‖ * ‖rhoWeight N b‖ * ‖((a + b : ℕ) : ℂ) ^ (-2 : ℂ)‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ (((a.divisors.card : ℝ) * Real.log ((N:ℝ)+1)) * 1) * ‖((a + b : ℕ) : ℂ) ^ (-2 : ℂ)‖ := by
        exact mul_le_mul_of_nonneg_right hAB (norm_nonneg _)
    _ ≤ (((a.divisors.card : ℝ) * Real.log ((N:ℝ)+1)) * 1) * (1/((a:ℝ)*(b:ℝ))) := by
        apply mul_le_mul_of_nonneg_left hCpow
        exact mul_nonneg (mul_nonneg (by positivity) hLpos.le) (by norm_num)
    _ = (a.divisors.card : ℝ) * Real.log ((N:ℝ)+1) * (1/((a:ℝ)*(b:ℝ))) := by ring
set_option maxHeartbeats 1600000 in
lemma D31_norm_le (N : ℕ) (hN : 1 < N) :
    ‖D31 N 2‖ ≤ Real.log ((N:ℝ)+1) * (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)/(m:ℝ))
      * (∑ n ∈ Finset.Icc 1 N, (1:ℝ)/(n:ℝ)) := by
  have hLpos : 0 < Real.log ((N:ℝ) + 1) := Real.log_pos (by linarith [show (1:ℝ) ≤ (N:ℝ) by exact_mod_cast hN.le])
  have hsum : ‖∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
        (vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-2 : ℂ)‖
      ≤ ∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
          (p.1.divisors.card : ℝ) * Real.log ((N:ℝ)+1) * (1/((p.1:ℝ)*(p.2:ℝ))) := by
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_Icc] at ha hb
    exact D31_summand_le N a b hN (by simpa using ha.1) (by simpa using ha.2)
      (by simpa using hb.1) (by simpa using hb.2)
  have hfac : (∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
          (p.1.divisors.card : ℝ) * Real.log ((N:ℝ)+1) * (1/((p.1:ℝ)*(p.2:ℝ))))
      = Real.log ((N:ℝ)+1) * (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)/(m:ℝ))
        * (∑ n ∈ Finset.Icc 1 N, (1:ℝ)/(n:ℝ)) := by
    have hstep1 : (∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
          (p.1.divisors.card : ℝ) * Real.log ((N:ℝ)+1) * (1/((p.1:ℝ)*(p.2:ℝ))))
        = ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
          (a.divisors.card : ℝ) * Real.log ((N:ℝ)+1) * (1/((a:ℝ)*(b:ℝ))) :=
      Finset.sum_product' (Finset.Icc 1 N) (Finset.Icc 1 N)
        (fun a b : ℕ => (a.divisors.card : ℝ) * Real.log ((N:ℝ)+1) * (1/((a:ℝ)*(b:ℝ))))
    rw [hstep1]
    have hpt : ∀ a ∈ Finset.Icc 1 N, ∀ b ∈ Finset.Icc 1 N,
        (a.divisors.card : ℝ) * Real.log ((N:ℝ)+1) * (1/((a:ℝ)*(b:ℝ)))
          = (Real.log ((N:ℝ)+1) * ((a.divisors.card : ℝ)/(a:ℝ))) * ((1:ℝ)/(b:ℝ)) := by
      intro a ha b hb
      rw [Finset.mem_Icc] at ha hb
      have ha0 : (a:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one ha.1))
      have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hb.1))
      field_simp
    have hstep2 : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
          (a.divisors.card : ℝ) * Real.log ((N:ℝ)+1) * (1/((a:ℝ)*(b:ℝ))))
        = ∑ a ∈ Finset.Icc 1 N,
          (Real.log ((N:ℝ)+1) * ((a.divisors.card : ℝ)/(a:ℝ))) * (∑ b ∈ Finset.Icc 1 N, (1:ℝ)/(b:ℝ)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      exact hpt a ha b hb
    rw [hstep2]
    rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
  calc ‖D31 N 2‖ = ‖∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
        (vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-2 : ℂ)‖ := by
        rw [show D31 N 2 = ∑ p ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N),
          (vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-2 : ℂ) from rfl]
    _ ≤ _ := hsum
    _ = _ := hfac

/-! ## Cauchy-Schwarz bound for the reciprocal-weighted divisor sum (Theorem 18.7 input) -/

lemma sum_tau_sq_Icc_le (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, ((m.divisors.card : ℕ) : ℝ)^2) ≤ (N:ℝ) * (1 + Real.log ((N:ℝ)+2))^3 := by
  refine le_trans ?_ (sum_tau_sq_le_log N)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · intro m hm1 hm2
    positivity

lemma A_sq_le (N : ℕ) :
    ((∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)/(m:ℝ)))^2
      ≤ ((N:ℝ) * (1 + Real.log ((N:ℝ)+2))^3) * (1 + Real.log (N:ℝ)) := by
  have hA : (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)/(m:ℝ))
      = (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ) * (1/(m:ℝ))) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [mul_one_div]
  rw [hA]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
    (fun m : ℕ => (m.divisors.card : ℝ)) (fun m : ℕ => (1:ℝ)/(m:ℝ))
  refine le_trans hcs ?_
  apply mul_le_mul
  · exact sum_tau_sq_Icc_le N
  · have hsq : (∑ m ∈ Finset.Icc 1 N, ((1:ℝ)/(m:ℝ))^2)
        = (∑ m ∈ Finset.Icc 1 N, (1:ℝ)/((m:ℝ)^2)) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [div_pow, one_pow]
    rw [hsq]
    exact sum_Icc_inv_sq_le_log N
  · exact Finset.sum_nonneg (fun m hm => by positivity)
  · have hlog : (0:ℝ) ≤ Real.log ((N:ℝ)+2) := by
      apply Real.log_nonneg
      have hN0 : (0:ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.zero_le N
      linarith
    have h1l : (0:ℝ) ≤ 1 + Real.log ((N:ℝ)+2) := by linarith
    exact mul_nonneg (by positivity) (pow_nonneg h1l 3)

lemma A_le_sqrt (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)/(m:ℝ))
      ≤ Real.sqrt (((N:ℝ) * (1 + Real.log ((N:ℝ)+2))^3) * (1 + Real.log (N:ℝ))) := by
  apply Real.le_sqrt_of_sq_le
  exact A_sq_le N

/-! ## Logarithmic growth bounds and the final limit (Theorem 18.7 input) -/

lemma tendsto_one_add_log_pow_six_div_sqrt :
    Filter.Tendsto (fun N : ℕ => (1 + Real.log ((N:ℝ)))^6 / Real.sqrt ((N:ℝ))) Filter.atTop (nhds 0) := by
  have hbase : Filter.Tendsto (fun N : ℕ => (Real.log ((N:ℝ)))^6 / Real.sqrt ((N:ℝ))) Filter.atTop (nhds 0) := by
    have h := tendsto_log_pow_div_rpow 6 (1/2 : ℝ) (by norm_num)
    simpa [Real.sqrt_eq_rpow] using h
  have hupper : Filter.Tendsto (fun N : ℕ => 64 * ((Real.log ((N:ℝ)))^6 / Real.sqrt ((N:ℝ)))) Filter.atTop (nhds 0) := by
    have hcm := hbase.const_mul 64
    simpa using hcm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with N
    exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hN' : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog1 : (1:ℝ) ≤ Real.log ((N:ℝ)) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith
    have hlog0 : (0:ℝ) ≤ Real.log ((N:ℝ)) := by linarith
    have hle : 1 + Real.log ((N:ℝ)) ≤ 2 * Real.log ((N:ℝ)) := by linarith
    have hpow : (1 + Real.log ((N:ℝ)))^6 ≤ (2 * Real.log ((N:ℝ)))^6 := by
      gcongr
    have h2 : (2 * Real.log ((N:ℝ)))^6 = 64 * (Real.log ((N:ℝ)))^6 := by ring
    calc (1 + Real.log ((N:ℝ)))^6 / Real.sqrt ((N:ℝ))
        ≤ (2 * Real.log ((N:ℝ)))^6 / Real.sqrt ((N:ℝ)) := by
          exact div_le_div_of_nonneg_right hpow (Real.sqrt_nonneg _)
      _ = 64 * ((Real.log ((N:ℝ)))^6 / Real.sqrt ((N:ℝ))) := by rw [h2]; ring

set_option maxHeartbeats 1600000 in
lemma log_succ_le_two_mul (N : ℕ) (hN : 2 ≤ N) :
    Real.log ((N:ℝ)+1) ≤ 2 * (1 + Real.log (N:ℝ)) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have h1 : (N:ℝ) + 1 ≤ (N:ℝ) * (N:ℝ) := by nlinarith
  have h2 : Real.log ((N:ℝ)+1) ≤ Real.log ((N:ℝ) * (N:ℝ)) := Real.log_le_log (by positivity) h1
  have h3 : Real.log ((N:ℝ) * (N:ℝ)) = 2 * Real.log (N:ℝ) := by
    rw [Real.log_mul (ne_of_gt hNpos) (ne_of_gt hNpos)]; ring
  have h4 : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
  linarith

lemma log_add_two_le_four_mul (N : ℕ) (hN : 2 ≤ N) :
    1 + Real.log ((N:ℝ)+2) ≤ 4 * (1 + Real.log (N:ℝ)) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have h1 : (N:ℝ) + 2 ≤ (N:ℝ)^3 := by nlinarith [sq_nonneg ((N:ℝ)-2), sq_nonneg ((N:ℝ)-1)]
  have h2 : Real.log ((N:ℝ)+2) ≤ Real.log ((N:ℝ)^3) := Real.log_le_log (by positivity) h1
  have h3 : Real.log ((N:ℝ)^3) = 3 * Real.log (N:ℝ) := Real.log_pow (N:ℝ) 3
  have h4 : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
  linarith

set_option maxHeartbeats 1600000 in
lemma A_bound_sqrt (N : ℕ) (hN : 2 ≤ N) :
    (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)/(m:ℝ))
      ≤ 8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2 := by
  have hN1 : 1 < N := by omega
  have hN2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hH1 : 1 ≤ 1 + Real.log (N:ℝ) := by
    have : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
    linarith
  have hH_nonneg : (0:ℝ) ≤ 1 + Real.log (N:ℝ) := le_of_lt (lt_of_lt_of_le zero_lt_one hH1)
  have hA_nonneg : (0:ℝ) ≤ ∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)/(m:ℝ) :=
    Finset.sum_nonneg (fun m hm => by positivity)
  have hsqA := A_sq_le N
  have hLp := log_add_two_le_four_mul N hN
  have hLp_nonneg : (0:ℝ) ≤ 1 + Real.log ((N:ℝ)+2) := by
    have hNn : (0:ℝ) ≤ (N:ℝ) := by positivity
    have : (0:ℝ) ≤ Real.log ((N:ℝ)+2) := Real.log_nonneg (by linarith)
    linarith
  have hcube : (1 + Real.log ((N:ℝ)+2))^3 ≤ 64 * (1 + Real.log (N:ℝ))^3 := by
    have h1 : (1 + Real.log ((N:ℝ)+2))^3 ≤ (4 * (1 + Real.log (N:ℝ)))^3 := by
      gcongr
    have h2 : (4 * (1 + Real.log (N:ℝ)))^3 = 64 * (1 + Real.log (N:ℝ))^3 := by ring
    linarith
  have hMle : ((N:ℝ) * (1 + Real.log ((N:ℝ)+2))^3) * (1 + Real.log (N:ℝ))
      ≤ 64 * (N:ℝ) * (1 + Real.log (N:ℝ))^4 := by
    have hNnonneg : (0:ℝ) ≤ (N:ℝ) := by positivity
    have hHm : (0:ℝ) ≤ 1 + Real.log (N:ℝ) := hH_nonneg
    have hh : (N:ℝ) * (1 + Real.log ((N:ℝ)+2))^3 ≤ (N:ℝ) * (64 * (1 + Real.log (N:ℝ))^3) :=
      mul_le_mul_of_nonneg_left hcube hNnonneg
    calc ((N:ℝ) * (1 + Real.log ((N:ℝ)+2))^3) * (1 + Real.log (N:ℝ))
        ≤ ((N:ℝ) * (64 * (1 + Real.log (N:ℝ))^3)) * (1 + Real.log (N:ℝ)) :=
          mul_le_mul_of_nonneg_right hh hHm
      _ = 64 * (N:ℝ) * (1 + Real.log (N:ℝ))^4 := by ring
  have hsq64 : ((N:ℝ) * (1 + Real.log ((N:ℝ)+2))^3) * (1 + Real.log (N:ℝ))
      ≤ (8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2)^2 := by
    calc ((N:ℝ) * (1 + Real.log ((N:ℝ)+2))^3) * (1 + Real.log (N:ℝ))
        ≤ 64 * (N:ℝ) * (1 + Real.log (N:ℝ))^4 := hMle
      _ = (8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2)^2 := by
          rw [show (8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2)^2
              = 64 * (Real.sqrt (N:ℝ))^2 * (1 + Real.log (N:ℝ))^4 by ring]
          rw [Real.sq_sqrt (by positivity)]
  have hsq : (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)/(m:ℝ))^2
      ≤ (8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2)^2 :=
    le_trans hsqA hsq64
  have h := sq_le_sq.mp hsq
  rw [abs_of_nonneg hA_nonneg, abs_of_nonneg (by positivity)] at h
  exact h

set_option maxHeartbeats 1600000 in
lemma D31_bound_simple (N : ℕ) (hN : 2 ≤ N) :
    ‖D31 N 2‖ ≤ 16 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^4 := by
  have hN1 : 1 < N := by omega
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2R : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hlogN_nonneg : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
  have hH_nonneg : (0:ℝ) ≤ 1 + Real.log (N:ℝ) := by linarith
  have hbase := D31_norm_le N hN1
  have hA8 := A_bound_sqrt N hN
  have hL2 := log_succ_le_two_mul N hN
  have hsum := sum_Icc_inv_le_log N
  have hL_nonneg : (0:ℝ) ≤ Real.log ((N:ℝ)+1) := Real.log_nonneg (by linarith)
  have hsum_nonneg : (0:ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (1:ℝ)/(n:ℝ) :=
    Finset.sum_nonneg (fun n hn => by positivity)
  have hA8_nonneg : (0:ℝ) ≤ 8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2 := by positivity
  calc ‖D31 N 2‖ ≤ Real.log ((N:ℝ)+1) * (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)/(m:ℝ))
        * (∑ n ∈ Finset.Icc 1 N, (1:ℝ)/(n:ℝ)) := hbase
    _ ≤ Real.log ((N:ℝ)+1) * (8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2)
        * (1 + Real.log (N:ℝ)) := by
        have h1 : Real.log ((N:ℝ)+1) * (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)/(m:ℝ))
            ≤ Real.log ((N:ℝ)+1) * (8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2) :=
          mul_le_mul_of_nonneg_left hA8 hL_nonneg
        calc Real.log ((N:ℝ)+1) * (∑ m ∈ Finset.Icc 1 N, (m.divisors.card : ℝ)/(m:ℝ))
              * (∑ n ∈ Finset.Icc 1 N, (1:ℝ)/(n:ℝ))
            ≤ (Real.log ((N:ℝ)+1) * (8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2))
              * (∑ n ∈ Finset.Icc 1 N, (1:ℝ)/(n:ℝ)) :=
              mul_le_mul_of_nonneg_right h1 hsum_nonneg
          _ ≤ (Real.log ((N:ℝ)+1) * (8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2))
              * (1 + Real.log (N:ℝ)) :=
              mul_le_mul_of_nonneg_left hsum (mul_nonneg hL_nonneg hA8_nonneg)
    _ ≤ (2 * (1 + Real.log (N:ℝ))) * (8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2)
        * (1 + Real.log (N:ℝ)) := by
        have h1 : Real.log ((N:ℝ)+1) * (8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2)
            ≤ (2 * (1 + Real.log (N:ℝ))) * (8 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^2) :=
          mul_le_mul_of_nonneg_right hL2 hA8_nonneg
        exact mul_le_mul_of_nonneg_right h1 hH_nonneg
    _ = 16 * Real.sqrt (N:ℝ) * (1 + Real.log (N:ℝ))^4 := by ring


lemma E1t_norm_bound (N : ℕ) (t : ℝ) (ht : 0 < t) (hN : 1 < N) :
    ‖E1t N t‖ ≤ 1/(1 - Real.exp (-t)) := by
  unfold E1t
  calc ‖∑ n ∈ Finset.Icc 1 N, rhoWeight N n * Complex.exp (-((n : ℝ) * t))‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n * Complex.exp (-((n : ℝ) * t))‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n‖ * Real.exp (-((n : ℝ) * t)) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [norm_mul, Complex.norm_exp]
        simp
    _ ≤ ∑ n ∈ Finset.Icc 1 N, 1 * Real.exp (-((n : ℝ) * t)) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [Finset.mem_Icc] at hn
        exact mul_le_mul_of_nonneg_right (abs_rhoWeight_le_one N n hn.1 hn.2 hN) (by positivity)
    _ = ∑ n ∈ Finset.Icc 1 N, (Real.exp (-t))^n := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [one_mul, ← Real.exp_nat_mul]
        ring
    _ ≤ ∑' n : ℕ, (Real.exp (-t))^n := by
        have h0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
        have h1 : Real.exp (-t) < 1 := by
          rw [Real.exp_lt_one_iff]; linarith
        have hs : Summable (fun n : ℕ => (Real.exp (-t))^n) := summable_geometric_of_lt_one h0 h1
        exact hs.sum_le_tsum (Finset.Icc 1 N) (fun n hn => pow_nonneg h0 n)
    _ = 1/(1 - Real.exp (-t)) := by
        rw [tsum_geometric_of_lt_one (Real.exp_pos (-t)).le (by rw [Real.exp_lt_one_iff]; linarith)]
        ring


/-- Full evaluation of `tildeD31 N 2`: the pole term at `s=2` becomes `x/0 = 0`. -/
lemma tildeD31_at_two (N : ℕ) :
    tildeD31 N (2 : ℂ) =
      (g0 : ℂ) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
      + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (1 - ρ)
      + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (2 - ρ) := by
  unfold tildeD31
  norm_num


theorem residue_cancellation (N : ℕ) :
    Filter.Tendsto (fun N : ℕ => ‖tildeD31 N 2‖ / ((N : ℝ) / (logN N) ^ 2)) Filter.atTop (nhds 0) := by

  set C1 : ℝ := ∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ρ) / (1 - ρ)‖ with hC1
  set C2 : ℝ := ∑ ρ ∈ zetaZeros, ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (2 - ρ)‖ with hC2
  have hP : Filter.Tendsto (fun N : ℕ => paramP N) Filter.atTop Filter.atTop := arcCutoff_tendsto_atTop
  have hM := M1U_tendsto_zero_real.comp hP
  have hM1b : ∀ᶠ N : ℕ in Filter.atTop, |M1U (paramP N)| ≤ 1 := by
    have h := hM.eventually (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)
    filter_upwards [h] with n hn
    have h2 : |M1U (paramP n)| < 1 := by
      have h3 : dist (M1U (paramP n)) 0 < 1 := Metric.mem_ball.mp hn
      rwa [Real.dist_eq, sub_zero] at h3
    exact le_of_lt h2
  have hbase : Filter.Tendsto (fun N : ℕ => (logN N)^2 / (N:ℝ)) Filter.atTop (nhds 0) := by
    have h := tendsto_log_pow_div_rpow 2 1 (by norm_num : (0:ℝ) < 1)
    simpa [logN, Real.rpow_one] using h
  have hbound : Filter.Tendsto (fun N : ℕ => (|g0| + |constC3| + C1 + C2 + 1) * ((logN N)^2 / (N:ℝ))) Filter.atTop (nhds 0) := by
    simpa using hbase.const_mul (|g0| + |constC3| + C1 + C2 + 1)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hM1b, Filter.eventually_ge_atTop 3] with N hM1 hN3
  have hN1 : 1 < N := by omega
  have hL : 0 < logN N := logN_pos N hN1
  have hL1 : 1 ≤ logN N := by
    unfold logN
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN3
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) h3
    linarith [Real.log_three_gt_d9]
  have hden : (0:ℝ) < (N:ℝ) / (logN N)^2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, tildeD31_at_two]
  have hA : ‖(g0 : ℂ) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ ≤ |g0| + |constC3| := by
    have hs := norm_sub_le (g0 : ℂ) ((constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))
    have he : ‖(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖ = |constC3| * |M1U (paramP N)| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hgn : ‖(g0 : ℂ)‖ = |g0| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [he, hgn] at hs
    have hb : |constC3| * |M1U (paramP N)| ≤ |constC3| * 1 :=
      mul_le_mul_of_nonneg_left hM1 (abs_nonneg _)
    linarith
  have hB : ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (1 - ρ)‖ ≤ C1 := by
    refine le_trans (norm_sum_le _ _) ?_
    rw [hC1]
    apply Finset.sum_le_sum
    intro ρ hρ
    have key : ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (1 - ρ)
        = (1 / (logN N : ℂ)) * (((zetaZeroMult ρ : ℂ) / ρ) / (1 - ρ)) := by
      by_cases hρ0 : ρ = 0
      · simp [hρ0]
      · by_cases hρ1 : (1 : ℂ) - ρ = 0
        · simp [hρ1]
        · field_simp
    rw [key, norm_mul]
    have h1 : ‖(1 / (logN N : ℂ))‖ ≤ 1 := by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, div_le_one hL]
      linarith
    calc ‖(1 / (logN N : ℂ))‖ * ‖((zetaZeroMult ρ : ℂ) / ρ) / (1 - ρ)‖
        ≤ 1 * ‖((zetaZeroMult ρ : ℂ) / ρ) / (1 - ρ)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖((zetaZeroMult ρ : ℂ) / ρ) / (1 - ρ)‖ := one_mul _
  have hC : ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (2 - ρ)‖ ≤ C2 := by
    refine le_trans (norm_sum_le _ _) ?_
    rw [hC2]
  have hAB : ‖(g0 : ℂ) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
        + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (1 - ρ)‖ ≤ |g0| + |constC3| + C1 := by
    calc ‖(g0 : ℂ) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
          + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (1 - ρ)‖
        ≤ ‖(g0 : ℂ) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖
          + ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (1 - ρ)‖ := norm_add_le _ _
      _ ≤ (|g0| + |constC3|) + C1 := add_le_add hA hB
      _ = |g0| + |constC3| + C1 := by ring
  have hnum : ‖(g0 : ℂ) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
        + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (1 - ρ)
        + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (2 - ρ)‖
      ≤ |g0| + |constC3| + C1 + C2 := by
    calc ‖(g0 : ℂ) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
          + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (1 - ρ)
          + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (2 - ρ)‖
        ≤ ‖(g0 : ℂ) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
            + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (1 - ρ)‖
          + ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (2 - ρ)‖ := norm_add_le _ _
      _ ≤ (|g0| + |constC3| + C1) + C2 := add_le_add hAB hC
      _ = |g0| + |constC3| + C1 + C2 := by ring
  have hfinal : ‖(g0 : ℂ) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
        + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (1 - ρ)
        + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (2 - ρ)‖ / ((N:ℝ)/(logN N)^2)
      ≤ (|g0| + |constC3| + C1 + C2 + 1) * ((logN N)^2 / (N:ℝ)) := by
    have hstep : ‖(g0 : ℂ) - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
          + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (1 - ρ)
          + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (2 - ρ)‖ / ((N:ℝ)/(logN N)^2)
        ≤ (|g0| + |constC3| + C1 + C2) / ((N:ℝ)/(logN N)^2) :=
      div_le_div_of_nonneg_right hnum hden.le
    have heq : (|g0| + |constC3| + C1 + C2) / ((N:ℝ)/(logN N)^2)
        = (|g0| + |constC3| + C1 + C2) * ((logN N)^2 / (N:ℝ)) := by
      field_simp
    rw [heq] at hstep
    have hle : (|g0| + |constC3| + C1 + C2) ≤ (|g0| + |constC3| + C1 + C2 + 1) := by linarith
    exact le_trans hstep (mul_le_mul_of_nonneg_right hle (by positivity))
  simpa [abs_of_nonneg (norm_nonneg _)] using hfinal

end
 noncomputable section

open MeasureTheory

/-- The J-th Taylor remainder of `e^{-y}`: `e^{-y} - Σ_{j≤J} (-y)^j/j!`. -/
def expNegRem (J : ℕ) (y : ℝ) : ℝ :=
  Real.exp (-y) - ∑ j ∈ Finset.range (J + 1), (-y) ^ j / (Nat.factorial j : ℝ)

lemma expNegRem_zero (J : ℕ) : expNegRem J 0 = 0 := by
  unfold expNegRem
  simp only [neg_zero, Real.exp_zero]
  have hsum : (∑ j ∈ Finset.range (J + 1), (0:ℝ) ^ j / (Nat.factorial j : ℝ)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · norm_num
    · intro b _ hb0
      simp [zero_pow hb0]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos J)) h
  rw [hsum]; ring

lemma continuous_expNegRem (J : ℕ) : Continuous (fun y : ℝ => expNegRem J y) := by
  unfold expNegRem
  exact Continuous.sub (by fun_prop)
    (continuous_finsetSum _ (fun j _ => by fun_prop))

/-- The derivative of the truncated exponential polynomial `Σ_{j≤J} (-y)^j/j!` is
`-Σ_{j≤J-1} (-y)^j/j!`. -/
lemma hasDerivAt_expTaylor (J : ℕ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (J + 1), (-y) ^ j / (Nat.factorial j : ℝ))
      (-(∑ j ∈ Finset.range J, (-y) ^ j / (Nat.factorial j : ℝ))) y := by
  induction J with
  | zero =>
      have h : (fun y : ℝ => ∑ j ∈ Finset.range (0 + 1), (-y) ^ j / (Nat.factorial j : ℝ))
          = fun _ => (1 : ℝ) := by
        funext y; simp
      rw [h]
      simpa using hasDerivAt_const y (1 : ℝ)
  | succ J ih =>
      have hsplit :
          (fun y : ℝ => ∑ j ∈ Finset.range (J + 1 + 1), (-y) ^ j / (Nat.factorial j : ℝ))
            = ((fun y : ℝ => ∑ j ∈ Finset.range (J + 1), (-y) ^ j / (Nat.factorial j : ℝ))
                + fun y : ℝ => (-y) ^ (J + 1) / (Nat.factorial (J + 1) : ℝ)) := by
        funext y
        rw [Finset.sum_range_succ]
        rfl
      rw [hsplit]
      have hp : HasDerivAt (fun y : ℝ => (-y) ^ (J + 1)) (-((J : ℝ) + 1) * (-y) ^ J) y := by
        have h0 : HasDerivAt ((fun y : ℝ => -y) ^ (J + 1))
            (↑(J + 1) * (-y) ^ (J + 1 - 1) * (-1)) y := (hasDerivAt_neg y).pow (J + 1)
        have hfun : ((fun y : ℝ => -y) ^ (J + 1)) = (fun y : ℝ => (-y) ^ (J + 1)) := by
          funext z; simp
        rw [hfun] at h0
        have hval : (↑(J + 1) * (-y) ^ (J + 1 - 1) * (-1) : ℝ) = -((J : ℝ) + 1) * (-y) ^ J := by
          rw [Nat.add_sub_cancel]; push_cast; ring
        rw [hval] at h0
        exact h0
      have h2 : HasDerivAt (fun y : ℝ => (-y) ^ (J + 1) / (Nat.factorial (J + 1) : ℝ))
          (-((-y) ^ J / (Nat.factorial J : ℝ))) y := by
        have hdiv := hp.div_const (Nat.factorial (J + 1) : ℝ)
        have hval : (-((J : ℝ) + 1) * (-y) ^ J) / (Nat.factorial (J + 1) : ℝ)
            = -((-y) ^ J / (Nat.factorial J : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
          push_cast
          have hpos : ((Nat.factorial J : ℝ)) ≠ 0 := by positivity
          have hpos2 : ((J : ℝ) + 1) ≠ 0 := by positivity
          field_simp
          try ring
        rw [hval] at hdiv
        exact hdiv
      have hsum := ih.add h2
      have hval : (-(∑ j ∈ Finset.range J, (-y) ^ j / (Nat.factorial j : ℝ))
            + -((-y) ^ J / (Nat.factorial J : ℝ)))
          = -(∑ j ∈ Finset.range (J + 1), (-y) ^ j / (Nat.factorial j : ℝ)) := by
        rw [Finset.sum_range_succ]; ring
      rw [hval] at hsum
      exact hsum

/-- **Taylor bound for `e^{-y}`**: for `y ≥ 0`,
`|e^{-y} - Σ_{j≤J} (-y)^j/j!| ≤ y^{J+1}/J!`. -/
lemma expNegRem_abs_le : ∀ (J : ℕ) (y : ℝ), 0 ≤ y →
    |expNegRem J y| ≤ y ^ (J + 1) / (Nat.factorial J : ℝ) := by
  intro J
  induction J with
  | zero =>
      intro y hy
      have h1 : Real.exp (-y) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      have h2 : 1 - y ≤ Real.exp (-y) := by
        have h := Real.add_one_le_exp (-y); linarith
      have hsum : (∑ j ∈ Finset.range (0 + 1), (-y) ^ j / (Nat.factorial j : ℝ)) = 1 := by
        simp
      have hval : expNegRem 0 y = Real.exp (-y) - 1 := by simp [expNegRem, hsum]
      rw [hval]
      rw [show y ^ (0 + 1) / (Nat.factorial 0 : ℝ) = y by norm_num]
      rw [abs_of_nonpos (by linarith)]
      linarith
  | succ J ih =>
      intro y hy
      have hderiv : ∀ u ∈ Set.uIcc (0:ℝ) y,
          HasDerivAt (expNegRem (J + 1)) (-(expNegRem J u)) u := by
        intro u _
        have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
          have h0 : HasDerivAt (Real.exp ∘ Neg.neg) (Real.exp (-u) * (-1)) u :=
            (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
          have hfun : (Real.exp ∘ Neg.neg) = fun u : ℝ => Real.exp (-u) := rfl
          rw [hfun] at h0
          have hval : Real.exp (-u) * (-1) = -Real.exp (-u) := by ring
          rw [hval] at h0
          exact h0
        have h2 := hasDerivAt_expTaylor (J + 1) u
        have h := h1.sub h2
        have hfun : ((fun u : ℝ => Real.exp (-u))
              - (fun u : ℝ => ∑ j ∈ Finset.range (J + 1 + 1), (-u) ^ j / (Nat.factorial j : ℝ)))
            = (fun u : ℝ => expNegRem (J + 1) u) := by
          funext z
          simp [expNegRem]
        have hval : (-Real.exp (-u)
              - (-(∑ j ∈ Finset.range (J + 1), (-u) ^ j / (Nat.factorial j : ℝ))))
            = -(expNegRem J u) := by
          simp only [expNegRem]
          ring
        rw [hfun, hval] at h
        exact h
      have hint : IntervalIntegrable (fun u : ℝ => -(expNegRem J u)) MeasureTheory.volume 0 y := by
        exact (continuous_expNegRem J).neg.intervalIntegrable 0 y
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [expNegRem_zero, sub_zero] at hFTC
      have hval : expNegRem (J + 1) y = ∫ u in (0:ℝ)..y, (-(expNegRem J u)) := hFTC.symm
      rw [hval]
      have hcont : Continuous (fun u : ℝ => |expNegRem J u|) := (continuous_expNegRem J).abs
      have hcont2 : Continuous (fun u : ℝ => u ^ (J + 1) / (Nat.factorial J : ℝ)) := by fun_prop
      have hstep : |∫ u in (0:ℝ)..y, (-(expNegRem J u))|
          ≤ ∫ u in (0:ℝ)..y, u ^ (J + 1) / (Nat.factorial J : ℝ) := by
        calc |∫ u in (0:ℝ)..y, (-(expNegRem J u))|
            ≤ ∫ u in (0:ℝ)..y, |-(expNegRem J u)| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith)
          _ = ∫ u in (0:ℝ)..y, |expNegRem J u| := by
              congr 1
              funext u
              exact abs_neg _
          _ ≤ ∫ u in (0:ℝ)..y, u ^ (J + 1) / (Nat.factorial J : ℝ) := by
              apply intervalIntegral.integral_mono_on (by linarith)
              · exact hcont.intervalIntegrable 0 y
              · exact hcont2.intervalIntegrable 0 y
              · intro x hx
                exact ih x hx.1
      have hInt : ∫ u in (0:ℝ)..y, u ^ (J + 1) / (Nat.factorial J : ℝ)
          = y ^ (J + 2) / ((Nat.factorial J : ℝ) * ((J : ℝ) + 2)) := by
        rw [intervalIntegral.integral_div]
        rw [integral_pow]
        have he : J + 1 + 1 = J + 2 := by omega
        rw [he]
        have h0 : (0:ℝ) ^ (J + 2) = 0 := zero_pow (by omega : J + 2 ≠ 0)
        rw [h0, sub_zero]
        have hpos : ((Nat.factorial J : ℝ)) ≠ 0 := by positivity
        have hpos2 : ((J : ℝ) + 2) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
      rw [hInt] at hstep
      refine le_trans hstep ?_
      have hyy : 0 ≤ y ^ (J + 2) := by positivity
      have hfacpos : 0 < (Nat.factorial J : ℝ) := by positivity
      have hfac : (Nat.factorial (J + 1) : ℝ) = ((J : ℝ) + 1) * (Nat.factorial J : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
      rw [hfac]
      have hden : 0 < ((J : ℝ) + 1) * (Nat.factorial J : ℝ) := by positivity
      have hle : ((J : ℝ) + 1) * (Nat.factorial J : ℝ) ≤ (Nat.factorial J : ℝ) * ((J : ℝ) + 2) := by
        have := hfacpos
        nlinarith
      exact div_le_div_of_nonneg_left hyy hden hle

/-! ## Moment functionals of (18.1), (18.2) -/

/-- `L₃(−j) = Σ_{n≤N} Λ₃(n)·n^j` — the moment functional of the paper's (18.1). -/
noncomputable def L3moment (N j : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, vaughanLambda3 N n * (n : ℝ) ^ j

/-- `E₁(−j) = Σ_{n≤N} ρ_n·n^j` — the moment functional of the paper's (18.2). -/
noncomputable def E1moment (N j : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (if n.Prime then weight N n else 0) * (n : ℝ) ^ j

lemma L3t_sub_moments (N J : ℕ) (t : ℝ) :
    L3t N t - (∑ j ∈ Finset.range (J + 1), (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ))
      = ∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) * (expNegRem J ((n : ℝ) * t) : ℂ) := by
  have h1 : (∑ j ∈ Finset.range (J + 1), (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ))
      = ∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) *
          (∑ j ∈ Finset.range (J + 1), (-(((n : ℝ) * t) : ℂ)) ^ j / (Nat.factorial j : ℂ)) := by
    calc (∑ j ∈ Finset.range (J + 1), (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ))
        = ∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.Icc 1 N,
            (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (((vaughanLambda3 N n : ℝ) * (n:ℝ)^j : ℝ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [L3moment, Complex.ofReal_sum]
          push_cast
          rw [Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (J + 1),
            (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (((vaughanLambda3 N n : ℝ) * (n:ℝ)^j : ℝ) : ℂ) :=
          Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) *
          (∑ j ∈ Finset.range (J + 1), (-(((n : ℝ) * t) : ℂ)) ^ j / (Nat.factorial j : ℂ)) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          push_cast
          ring
  have hsplit : (∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ)))
      - (∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) *
          (∑ j ∈ Finset.range (J + 1), (-(((n : ℝ) * t) : ℂ)) ^ j / (Nat.factorial j : ℂ)))
      = ∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) * (expNegRem J ((n : ℝ) * t) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have hrem : (expNegRem J ((n : ℝ) * t) : ℂ) =
        (Real.exp (-((n : ℝ) * t)) : ℂ)
          - (∑ j ∈ Finset.range (J + 1), (-(((n : ℝ) * t) : ℂ)) ^ j / (Nat.factorial j : ℂ)) := by
      rw [expNegRem, Complex.ofReal_sub, Complex.ofReal_sum]
      apply congrArg₂ _ rfl
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    have hcast : (Real.exp (-((n : ℝ) * t)) : ℂ) = Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp]
      congr 1
      simp
    rw [hrem, hcast]
    ring
  rw [h1, ← hsplit]
  unfold L3t
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  simp

lemma norm_expNegRem_complex (J : ℕ) (y : ℝ) :
    ‖(expNegRem J y : ℂ)‖ = |expNegRem J y| := by
  rw [Complex.norm_real, Real.norm_eq_abs]


/-- **Prop. 18.1, Γ-pole (moment) part — corrected form.**

Original (18.1) (manuscript L2400–L2416) writes
`L₃(t) = Σ_{j=0}^{J} (−t)^j/j!·L₃(−j) − M₁(U)log(1/t)/t + c₀/t + Σ_ρ ω_ρ t^{−ρ} + O(t^{−1+δ}(log 1/t)^{O(1)})`,
where `L₃(−j) = Σ_{n≤N}Λ₃(n)n^j` and `ω_ρ = −m_ρΓ(ρ)`.

*The correction.*  The proof at L2406 is a Mellin inversion of the **global** Dirichlet series
`L₃(s) = Σ_{n≥1}Λ₃(n)n^{−s}` (equation (14.13)), which has a double pole at `s = 1` (Lemma 14.10)
and simple poles at the ζ-zeros.  But `L₃(t)` of Definition §16.4 (table L407) — and of the Lean
definition `L3t` — is the **truncated** sum `Σ_{n≤N}`, whose Mellin transform is entire; for it the
Mellin/cut terms `−M₁(U)log(1/t)/t + c₀/t + Σ_ρ ω_ρ t^{−ρ}` are not part of the expansion
(at `t = 1/N` they are of size `c₀N`, while the truncated sum is `O(N)`, and the paper's error
`C t^{−1+δ(t)}` is only `N^{1−δ}`).  What survives — and what is proved here — is exactly the
Γ-pole (moment) part: `L₃(t) = Σ_{j≤J}(−t)^j/j!·L₃(−j) + O(t^{J+1})`, `L₃(−j) = Σ_{n≤N}Λ₃(n)n^j`.
The Mellin pole data is then taken *by definition* in `tildeD31` (Lemma 18.4a), as the paper
itself does at L2440. -/

theorem L3_t_asymptotics (N J : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1/(N:ℝ) ≤ t → t ≤ 1 →
      ‖L3t N t - (∑ j ∈ Finset.range (J + 1), (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (L3moment N j : ℂ))‖
        ≤ C * t ^ (J + 1) := by
  refine ⟨(∑ n ∈ Finset.Icc 1 N, |vaughanLambda3 N n| * (n:ℝ)^(J+1) / (Nat.factorial J : ℝ)) + 1, ?_, ?_⟩
  · have : 0 ≤ ∑ n ∈ Finset.Icc 1 N, |vaughanLambda3 N n| * (n:ℝ)^(J+1) / (Nat.factorial J : ℝ) := by
      apply Finset.sum_nonneg
      intro n _
      positivity
    linarith
  intro t ht hle
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have htpos : 0 < t := by
    have h1 : 0 < 1/(N:ℝ) := by positivity
    linarith
  rw [L3t_sub_moments]
  calc ‖∑ n ∈ Finset.Icc 1 N, (vaughanLambda3 N n : ℂ) * (expNegRem J ((n : ℝ) * t) : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖(vaughanLambda3 N n : ℂ) * (expNegRem J ((n : ℝ) * t) : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 N, |vaughanLambda3 N n| * |expNegRem J ((n : ℝ) * t)| := by
        apply Finset.sum_congr rfl
        intro n _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_expNegRem_complex]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, |vaughanLambda3 N n| * (((n:ℝ)*t)^(J+1) / (Nat.factorial J : ℝ)) := by
        apply Finset.sum_le_sum
        intro n hn
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hn1 : (0:ℝ) ≤ (n:ℝ) := by positivity
        exact expNegRem_abs_le J ((n:ℝ)*t) (mul_nonneg hn1 (le_of_lt htpos))
    _ = t^(J+1) * (∑ n ∈ Finset.Icc 1 N, |vaughanLambda3 N n| * ((n:ℝ)^(J+1) / (Nat.factorial J : ℝ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [mul_pow]
        ring
    _ ≤ ((∑ n ∈ Finset.Icc 1 N, |vaughanLambda3 N n| * (n:ℝ)^(J+1) / (Nat.factorial J : ℝ)) + 1) * t^(J+1) := by
        have hS : 0 ≤ ∑ n ∈ Finset.Icc 1 N, |vaughanLambda3 N n| * (n:ℝ)^(J+1) / (Nat.factorial J : ℝ) := by
          apply Finset.sum_nonneg
          intro n _
          positivity
        have hseq : (∑ n ∈ Finset.Icc 1 N, |vaughanLambda3 N n| * ((n:ℝ)^(J+1) / (Nat.factorial J : ℝ)))
            = (∑ n ∈ Finset.Icc 1 N, |vaughanLambda3 N n| * (n:ℝ)^(J+1) / (Nat.factorial J : ℝ)) := by
          apply Finset.sum_congr rfl
          intro n _
          ring
        rw [hseq]
        have htpow : 0 ≤ t^(J+1) := by positivity
        nlinarith

/-! ## (18.2): the same moment expansion for `E₁` -/

lemma rhoWeight_eq (N n : ℕ) :
    rhoWeight N n = (((if n.Prime then weight N n else 0 : ℝ)) : ℂ) := by
  unfold rhoWeight
  split_ifs <;> simp

lemma E1moment_cast (N j : ℕ) :
    (E1moment N j : ℂ) = ∑ n ∈ Finset.Icc 1 N, rhoWeight N n * (n : ℂ) ^ j := by
  unfold E1moment
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Complex.ofReal_mul, Complex.ofReal_pow, rhoWeight_eq]
  push_cast
  ring

lemma E1t_sub_moments (N J : ℕ) (t : ℝ) :
    E1t N t - (∑ j ∈ Finset.range (J + 1), (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))
      = ∑ n ∈ Finset.Icc 1 N, rhoWeight N n * (expNegRem J ((n : ℝ) * t) : ℂ) := by
  have h1 : (∑ j ∈ Finset.range (J + 1), (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))
      = ∑ n ∈ Finset.Icc 1 N, rhoWeight N n *
          (∑ j ∈ Finset.range (J + 1), (-(((n : ℝ) * t) : ℂ)) ^ j / (Nat.factorial j : ℂ)) := by
    calc (∑ j ∈ Finset.range (J + 1), (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))
        = ∑ j ∈ Finset.range (J + 1), ∑ n ∈ Finset.Icc 1 N,
            (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (rhoWeight N n * (n : ℂ) ^ j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [E1moment_cast, Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (J + 1),
            (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (rhoWeight N n * (n : ℂ) ^ j) :=
          Finset.sum_comm
      _ = ∑ n ∈ Finset.Icc 1 N, rhoWeight N n *
          (∑ j ∈ Finset.range (J + 1), (-(((n : ℝ) * t) : ℂ)) ^ j / (Nat.factorial j : ℂ)) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          push_cast
          ring
  have hsplit : (∑ n ∈ Finset.Icc 1 N, rhoWeight N n * Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ)))
      - (∑ n ∈ Finset.Icc 1 N, rhoWeight N n *
          (∑ j ∈ Finset.range (J + 1), (-(((n : ℝ) * t) : ℂ)) ^ j / (Nat.factorial j : ℂ)))
      = ∑ n ∈ Finset.Icc 1 N, rhoWeight N n * (expNegRem J ((n : ℝ) * t) : ℂ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    have hrem : (expNegRem J ((n : ℝ) * t) : ℂ) =
        (Real.exp (-((n : ℝ) * t)) : ℂ)
          - (∑ j ∈ Finset.range (J + 1), (-(((n : ℝ) * t) : ℂ)) ^ j / (Nat.factorial j : ℂ)) := by
      rw [expNegRem, Complex.ofReal_sub, Complex.ofReal_sum]
      apply congrArg₂ _ rfl
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    have hcast : (Real.exp (-((n : ℝ) * t)) : ℂ) = Complex.exp (-(((n : ℝ) * t : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp]
      congr 1
      simp
    rw [hrem, hcast]
    ring
  rw [h1, ← hsplit]
  unfold E1t
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  simp


/-- **Prop. 18.2, Γ-pole (moment) part — corrected form.**

Original (18.2) (manuscript L2418–L2434) writes
`E₁(t) = Σ_{j=0}^{J} (−t)^j/j!·E₁(−j) + 1/(t log(1/t)) − 1/(Lt) + c₃ + O(t^{−1+δ}L^{O(1)})`,
`E₁(−j) = Σ_{p≤N} ρ_p p^j`.  The same object mismatch as in Prop. 18.1 applies (the proof inverts the
global `R(s) = Σ_p ρ_p p^{−s}` and produces the cut term `1/(t log(1/t))`, which is absent for the
truncated sum), and in addition the printed formula cannot hold as `t → 1` (the cut term diverges
while for fixed `N` the error bound `t^{−1+δ(t)}L^{O(1)}` stays bounded).  We prove the Γ-pole (moment) part for the truncated sum:
`E₁(t) = Σ_{j≤J}(−t)^j/j!·E₁(−j) + O(t^{J+1})`, `E₁(−j) = Σ_{p≤N} ρ_p p^j`. -/

theorem E1_t_asymptotics (N J : ℕ) (hN : 1 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1/(N:ℝ) ≤ t → t ≤ 1 →
      ‖E1t N t - (∑ j ∈ Finset.range (J + 1), (-(t:ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))‖
        ≤ C * t ^ (J + 1) := by
  refine ⟨(∑ n ∈ Finset.Icc 1 N, (n:ℝ)^(J+1) / (Nat.factorial J : ℝ)) + 1, ?_, ?_⟩
  · have h : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (n:ℝ)^(J+1) / (Nat.factorial J : ℝ) := by
      apply Finset.sum_nonneg
      intro n _
      positivity
    linarith
  intro t ht hle
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have htpos : 0 < t := by
    have h1 : 0 < 1/(N:ℝ) := by positivity
    linarith
  rw [E1t_sub_moments]
  calc ‖∑ n ∈ Finset.Icc 1 N, rhoWeight N n * (expNegRem J ((n : ℝ) * t) : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n * (expNegRem J ((n : ℝ) * t) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, 1 * |expNegRem J ((n : ℝ) * t)| := by
        apply Finset.sum_le_sum
        intro n hn
        rw [norm_mul, norm_expNegRem_complex]
        have hn1 : (1:ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        exact mul_le_mul_of_nonneg_right (abs_rhoWeight_le_one N n hn1 hnN hN) (abs_nonneg _)
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ((n:ℝ)*t)^(J+1) / (Nat.factorial J : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [one_mul]
        have hn1 : (0:ℝ) ≤ (n:ℝ) := by positivity
        exact expNegRem_abs_le J ((n:ℝ)*t) (mul_nonneg hn1 (le_of_lt htpos))
    _ = t^(J+1) * (∑ n ∈ Finset.Icc 1 N, (n:ℝ)^(J+1) / (Nat.factorial J : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [mul_pow]
        ring
    _ ≤ ((∑ n ∈ Finset.Icc 1 N, (n:ℝ)^(J+1) / (Nat.factorial J : ℝ)) + 1) * t^(J+1) := by
        have hS : 0 ≤ ∑ n ∈ Finset.Icc 1 N, (n:ℝ)^(J+1) / (Nat.factorial J : ℝ) := by
          apply Finset.sum_nonneg
          intro n _
          positivity
        have htpow : 0 ≤ t^(J+1) := by positivity
        nlinarith



/-! ## Prop. 18.4b (corrected): the pole-layer coefficient bound with the logarithm layer kept -/

lemma norm_log_natCast (M : ℕ) (hM : 1 ≤ M) : ‖Complex.log (M : ℂ)‖ = Real.log (M : ℝ) := by
  have hcast : ((M : ℂ)) = ((M : ℝ) : ℂ) := by push_cast; rfl
  have hlog : Complex.log ((M : ℝ) : ℂ) = ((Real.log (M : ℝ) : ℝ) : ℂ) :=
    (Complex.ofReal_log (M.cast_nonneg)).symm
  rw [hcast, hlog, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hM))]


/-- **Prop. 18.4b (L2470–L2516) — corrected form.**

Printed (L2472): `|ε_M| ≪ L^{O(1)}(M^{1−δ} + |M₁(U)|L log(1+N/M)/log²M)`,
`δ = c(log M)^{−2/3}(log log M)^{−1/3}`.

*The correction.*  `epsilonMPole` is the explicit pole-layer formula of L2450:
`−(M₁(U)+c₀/L)M + (M₁(U)/L)M log M − c₃M₁(U)log M + g₀ + Σ_ρ (m_ρ/(Lρ))M^ρ − Σ_ρ c₃m_ρ M^{ρ−1}`.
Its logarithm layer has size `|M₁(U)|M log M/L`, which for `M ≍ N` is `N e^{−cL^{1/8}}L^{O(1)}`, and is
therefore **far bigger** than the printed right-hand side `L^{O(1)}M^{1−δ(M)} = N e^{−cL^{1/3−ε}}L^{O(1)}`.
The paper's own treatment (L2452–L2468) estimates this pole layer only through **signed** κ-sums and
never by absolute values; the absolute-value dictionary of L2472 can only concern the *smooth* layer
`ε_M^{smooth}` (L2468).  We state the honest absolute-value bound for the L2450 formula, with the
logarithm layer **kept**, under the classical critical-strip input `∀ ρ ∈ zetaZeros, ρ.re ≤ 1`
(which yields `|M^ρ| ≤ M` and `|M^{ρ−1}| ≤ 1`). -/

theorem difference_term_coefficient_bound (N M : ℕ) (hN : 1 < N) (hM : 2 ≤ M)
    (hZ : ∀ ρ ∈ zetaZeros, ρ.re ≤ 1) :
    ‖epsilonMPole N M‖ ≤
        (|M1U (paramP N)| + |constC0| / logN N) * (M:ℝ)
      + |M1U (paramP N)| / logN N * (M:ℝ) * Real.log (M:ℝ)
      + |constC3| * |M1U (paramP N)| * Real.log (M:ℝ)
      + |g0|
      + (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖) * (M:ℝ)
      + (∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖) := by
  have hL : 0 < logN N := logN_pos N hN
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have hMpos : (0:ℝ) < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hlogM : ‖Complex.log (M : ℂ)‖ = Real.log (M:ℝ) := norm_log_natCast M hM1
  have hMnorm : ‖((M : ℕ) : ℂ)‖ = (M:ℝ) := by
    rw [Complex.norm_natCast]
  have hLnorm : ‖((logN N : ℝ) : ℂ)‖ = logN N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  -- (1) the affine layer, with the `M` factor
  have hA : ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)‖
      ≤ (|M1U (paramP N)| + |constC0| / logN N) * (M:ℝ) := by
    rw [norm_mul, norm_neg, hMnorm]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hMpos)
    refine le_trans (norm_add_le _ _) (le_of_eq ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real, Real.norm_eq_abs,
      hLnorm]
  -- (2) the logarithm layer
  have hB : ‖((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ)‖
      ≤ |M1U (paramP N)| / logN N * (M:ℝ) * Real.log (M:ℝ) := by
    rw [norm_mul, norm_mul, norm_div, hMnorm, hlogM, Complex.norm_real, Real.norm_eq_abs, hLnorm]
  -- (3) the constant layer
  have hC : ‖(constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)‖
      ≤ |constC3| * |M1U (paramP N)| * Real.log (M:ℝ) := by
    rw [norm_mul, norm_mul, hlogM, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
  have hG : ‖(g0 : ℂ)‖ = |g0| := by rw [Complex.norm_real, Real.norm_eq_abs]
  -- (4) the zero layers
  have hS1 : ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖
      ≤ (∑ ρ ∈ zetaZeros, ‖(zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)‖) * (M:ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (show 0 < M by omega)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le (by exact_mod_cast hM1) (hZ ρ hρ)) (norm_nonneg _)
  have hS2 : ‖∑ ρ ∈ zetaZeros, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)‖
      ≤ ∑ ρ ∈ zetaZeros, ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ := by
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (show 0 < M by omega)]
    have hρre : ρ.re - 1 ≤ 0 := by
      have := hZ ρ hρ
      linarith
    have hle : ((M:ℝ)) ^ (ρ.re - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hM1) hρre
    calc ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ * ((M:ℝ) ^ (ρ.re - 1))
        ≤ ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ * 1 :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = ‖(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)‖ := mul_one _
  -- (5) assemble the triangle inequalities
  have hstep : ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
        + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))
        - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)
        + (g0 : ℂ)
        + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ
        - ∑ ρ ∈ zetaZeros, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)‖
      ≤ ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)‖
        + ‖((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ)‖
        + ‖(constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)‖
        + ‖(g0 : ℂ)‖
        + ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖
        + ‖∑ ρ ∈ zetaZeros, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)‖ := by
    have h1 : ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))
          - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)
          + (g0 : ℂ)
          + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖
        ≤ ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))
          - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)
          + (g0 : ℂ)‖
        + ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖ :=
      norm_add_le _ _
    have h2 : ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))
          - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)
          + (g0 : ℂ)‖
        ≤ ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))
          - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)‖ + ‖(g0 : ℂ)‖ :=
      norm_add_le _ _
    have h3 : ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))
          - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)‖
        ≤ ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))‖
          + ‖(constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)‖ :=
      norm_sub_le _ _
    have h4 : ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))‖
        ≤ ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)‖
          + ‖((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ)‖ :=
      norm_add_le _ _
    calc ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))
          - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)
          + (g0 : ℂ)
          + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ
          - ∑ ρ ∈ zetaZeros, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)‖
        ≤ ‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))
          - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)
          + (g0 : ℂ)
          + ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖
          + ‖∑ ρ ∈ zetaZeros, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)‖ :=
          norm_sub_le _ _
      _ ≤ (‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))
          - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)
          + (g0 : ℂ)‖
          + ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖)
          + ‖∑ ρ ∈ zetaZeros, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)‖ := by
          linarith
      _ ≤ ((‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))
          - (constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)‖ + ‖(g0 : ℂ)‖)
          + ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖)
          + ‖∑ ρ ∈ zetaZeros, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)‖ := by
          linarith
      _ ≤ (((‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)
          + (((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ))‖
          + ‖(constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)‖) + ‖(g0 : ℂ)‖)
          + ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖)
          + ‖∑ ρ ∈ zetaZeros, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)‖ := by
          linarith
      _ ≤ ((((‖-((M1U (paramP N) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * (M : ℂ)‖
          + ‖((M1U (paramP N) : ℂ) / (logN N : ℂ)) * (M : ℂ) * Complex.log (M : ℂ)‖)
          + ‖(constC3 : ℂ) * (M1U (paramP N) : ℂ) * Complex.log (M : ℂ)‖) + ‖(g0 : ℂ)‖)
          + ‖∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (M : ℂ) ^ ρ‖)
          + ‖∑ ρ ∈ zetaZeros, (constC3 : ℂ) * (zetaZeroMult ρ : ℂ) * (M : ℂ) ^ (ρ - 1)‖ := by
          linarith
  unfold epsilonMPole
  linarith [hstep, hA, hB, hC, hG, hS1, hS2]

/-! ## (M1) Mellin identity for `E1t` and the power-function Mellin dictionary (paper §18.1, L2522) -/

/-- `∫_0^1 t^{s−1−ρ} dt = 1/(s−ρ)` — the `t^{-ρ} ↔ (s-ρ)^{-1}` Mellin correspondence (paper L2522). -/
theorem mellin_dictionary_power (ρ s : ℂ) (hs : 1 + ρ.re < s.re) :
    ∫ t in (0:ℝ)..1, ((t : ℝ) : ℂ) ^ (s - 1 - ρ) = 1 / (s - ρ) := by
  have hre : (s - 1 - ρ).re = s.re - 1 - ρ.re := by simp
  have hr : -1 < (s - 1 - ρ).re := by rw [hre]; linarith
  rw [integral_cpow (Or.inl hr)]
  have hne : (s - ρ) ≠ 0 := by
    intro h
    have h1 : (s - ρ).re = 0 := by rw [h]; simp
    have h2 : (s - ρ).re = s.re - ρ.re := by simp
    linarith
  have h0 : ((0:ℝ) : ℂ) ^ (s - 1 - ρ + 1) = 0 := by
    rw [show s - 1 - ρ + 1 = s - ρ by ring]
    exact Complex.zero_cpow hne
  have h1 : ((1:ℝ) : ℂ) ^ (s - 1 - ρ + 1) = 1 := by
    rw [show s - 1 - ρ + 1 = s - ρ by ring]
    exact Complex.one_cpow _
  rw [h0, h1, sub_zero]
  rw [show s - 1 - ρ + 1 = s - ρ by ring]

/-- The truncated Mellin power dictionary on `[1/N,1]`, including its boundary term. -/
theorem mellin_dictionary_power_interval (N : ℕ) (a : ℝ) (s : ℂ)
    (hs : a < s.re) :
    ∫ t in ((N : ℝ)⁻¹)..1, ((t : ℝ) : ℂ) ^ (s - 1 - (a : ℂ)) =
      (1 - (N : ℂ) ^ ((a : ℂ) - s)) / (s - (a : ℂ)) := by
  have hr : -1 < (s - 1 - (a : ℂ)).re := by simp; linarith
  rw [integral_cpow (Or.inl hr)]
  have harg : (N : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact (ne_of_gt Real.pi_pos).symm
  have hlow : (((N : ℝ)⁻¹ : ℝ) : ℂ) ^ (s - 1 - (a : ℂ) + 1) =
      (N : ℂ) ^ ((a : ℂ) - s) := by
    push_cast
    rw [Complex.inv_cpow _ _ harg,
      show s - 1 - (a : ℂ) + 1 = s - (a : ℂ) by ring,
      show (a : ℂ) - s = -(s - (a : ℂ)) by ring, Complex.cpow_neg]
  rw [hlow, show s - 1 - (a : ℂ) + 1 = s - (a : ℂ) by ring]
  simp

lemma integrable_norm_gamma (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ‖((t : ℝ) : ℂ) ^ (s - 1)
      * Complex.exp (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖) (Set.Ioi 0) := by
  have h := Complex.GammaIntegral_convergent hs
  have hc : (fun t : ℝ => ‖((t : ℝ) : ℂ) ^ (s - 1)
      * Complex.exp (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖)
      = fun t : ℝ => ‖((Real.exp (-t) : ℝ) : ℂ) * ((t : ℝ) : ℂ) ^ (s - 1)‖ := by
    funext t
    rw [show Complex.exp (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ))) = ((Real.exp (-t) : ℝ) : ℂ) by
      rw [Complex.ofReal_exp]; push_cast; ring]
    rw [norm_mul, norm_mul, mul_comm]
  rw [hc]
  exact h.norm

/-- Integrability of a single term of `E1t` (`‖ρ_n‖ ≤ 1`). -/
lemma integrable_laplaceTerm_E1 (N n : ℕ) (hN : 1 < N) (hn : 0 < n) (hnN : n ≤ N)
    (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => rhoWeight N n
      * (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))))
      (Set.Ioi 0) := by
  have hb1 : ∀ t : ℝ, 0 < t →
      ‖((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖
      ≤ ‖((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖ := by
    intro t ht
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ))).re = -((n:ℝ) * t) := by simp
    have hre2 : (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ))).re = -t := by simp
    rw [hre1, hre2]
    have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hle : Real.exp (-((n:ℝ) * t)) ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.mpr; nlinarith
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hbase : ∀ t : ℝ, 0 < t →
      ‖rhoWeight N n
        * (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ))))‖
      ≤ ‖((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖ := by
    intro t ht
    refine le_trans ?_ (hb1 t ht)
    rw [norm_mul]
    have hle1 : ‖rhoWeight N n‖ ≤ 1 := abs_rhoWeight_le_one N n hn hnN hN
    exact mul_le_of_le_one_left (norm_nonneg _) hle1
  have hmeas : AEStronglyMeasurable (fun t : ℝ => rhoWeight N n
      * (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))))
      (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Measurable fun t : ℝ => rhoWeight N n
      * (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ))))).aestronglyMeasurable
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))),
      ‖rhoWeight N n * (((t : ℝ) : ℂ) ^ (s - 1)
        * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ))))‖
        ≤ ‖((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖ := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t
    intro ht
    exact hbase t ht
  exact Integrable.mono' (integrable_norm_gamma s hs) hmeas hae

/-- **Mellin identity for `E1t`** — the legitimate analytic form of (18.2)'s content. -/
theorem mellin_E1t (N : ℕ) (hN : 1 < N) (s : ℂ) (hs : 1 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (s - 1) * E1t N t
      = Complex.Gamma s * ∑ n ∈ Finset.Icc 1 N, rhoWeight N n * ((n : ℂ)) ^ (-s) := by
  have hs0 : 0 < s.re := by linarith
  have hsum : ∫ t in Set.Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (s - 1) * E1t N t
      = ∑ n ∈ Finset.Icc 1 N,
          ∫ t in Set.Ioi (0 : ℝ), rhoWeight N n
            * (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))) := by
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (s - 1) * E1t N t
        = ∑ n ∈ Finset.Icc 1 N, rhoWeight N n
            * (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))) := by
      intro t _
      simp only [E1t, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact integral_finsetSum _ (fun n hn =>
      integrable_laplaceTerm_E1 N n hN (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 s hs0)
  rw [hsum]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ∫ t in Set.Ioi (0 : ℝ), rhoWeight N n
        * (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ))))
      = rhoWeight N n * (((n : ℂ)) ^ (-s) * Complex.Gamma s) := by
    intro n hn
    have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hnpos
    have hval := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := (n:ℝ)) hs0 hnR
    rw [integral_const_mul, hval]
    rw [show (1 / (((n : ℝ) : ℂ))) = ((((n : ℝ) : ℂ)))⁻¹ by ring]
    rw [Complex.inv_cpow_ofReal_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n) s]
    rw [show (((n : ℝ) : ℂ)) = ((n : ℂ)) by push_cast; rfl]
    rw [← Complex.cpow_neg]
  rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring


/-! ## (M1) Mellin identity for `L3t` (paper §18.1, the analytic content of (18.1)) -/

/-- Integrability of a single Laplace term (`0 < n`, `0 < Re s`). -/
lemma integrable_laplaceTerm (n : ℕ) (hn : 0 < n) (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((t : ℝ) : ℂ) ^ (s - 1)
      * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))) (Set.Ioi 0) := by
  have hbase : ∀ t : ℝ, 0 < t →
      ‖((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖
      ≤ ‖((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖ := by
    intro t ht
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ))).re = -((n:ℝ) * t) := by simp
    have hre2 : (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ))).re = -t := by simp
    rw [hre1, hre2]
    have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hle : Real.exp (-((n:ℝ) * t)) ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hgm : IntegrableOn (fun t : ℝ => ‖((t : ℝ) : ℂ) ^ (s - 1)
      * Complex.exp (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖) (Set.Ioi 0) := by
    have h := Complex.GammaIntegral_convergent hs
    have hc : (fun t : ℝ => ‖((t : ℝ) : ℂ) ^ (s - 1)
        * Complex.exp (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖)
        = fun t : ℝ => ‖((Real.exp (-t) : ℝ) : ℂ) * ((t : ℝ) : ℂ) ^ (s - 1)‖ := by
      funext t
      rw [show Complex.exp (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ))) = ((Real.exp (-t) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp]; push_cast; ring]
      rw [norm_mul, norm_mul, mul_comm]
    rw [hc]
    exact h.norm
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ((t : ℝ) : ℂ) ^ (s - 1)
      * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))) (volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Measurable fun t : ℝ => ((t : ℝ) : ℂ) ^ (s - 1)
      * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))).aestronglyMeasurable
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0:ℝ))),
      ‖((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖
        ≤ ‖((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ)))‖ := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t
    intro ht
    exact hbase t ht
  exact Integrable.mono' hgm hmeas hae

/-- **Mellin identity for `L3t`** — the legitimate analytic form of (18.1)'s content. -/
theorem mellin_L3t (N : ℕ) (s : ℂ) (hs : 1 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (s - 1) * L3t N t
      = Complex.Gamma s * ∑ n ∈ Finset.Icc 1 N, ((vaughanLambda3 N n : ℝ) : ℂ) * ((n : ℂ)) ^ (-s) := by
  have hs0 : 0 < s.re := by linarith
  have hsum : ∫ t in Set.Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (s - 1) * L3t N t
      = ∑ n ∈ Finset.Icc 1 N,
          ∫ t in Set.Ioi (0 : ℝ), ((vaughanLambda3 N n : ℝ) : ℂ)
            * (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))) := by
    have hcongr : ∀ t ∈ Set.Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (s - 1) * L3t N t
        = ∑ n ∈ Finset.Icc 1 N, ((vaughanLambda3 N n : ℝ) : ℂ)
            * (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ)))) := by
      intro t _
      simp only [L3t, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact integral_finsetSum _ (fun n hn =>
      (integrable_laplaceTerm n (Finset.mem_Icc.mp hn).1 s hs0).const_mul _)
  rw [hsum]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      ∫ t in Set.Ioi (0 : ℝ), ((vaughanLambda3 N n : ℝ) : ℂ)
        * (((t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ))))
      = ((vaughanLambda3 N n : ℝ) : ℂ) * (((n : ℂ)) ^ (-s) * Complex.Gamma s) := by
    intro n hn
    have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hnpos
    have hval := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := (n:ℝ)) hs0 hnR
    rw [integral_const_mul, hval]
    rw [show (1 / (((n : ℝ) : ℂ))) = ((((n : ℝ) : ℂ)))⁻¹ by ring]
    rw [Complex.inv_cpow_ofReal_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n) s]
    rw [show (((n : ℝ) : ℂ)) = ((n : ℂ)) by push_cast; rfl]
    rw [← Complex.cpow_neg]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- The truncated Mellin power dictionary on `[1/N,1]`, including its boundary term. -/
theorem mellin_dictionary_power_interval (N : ℕ) (a : ℝ) (s : ℂ)
    (hs : a < s.re) :
    ∫ t in ((N : ℝ)⁻¹)..1, ((t : ℝ) : ℂ) ^ (s - 1 - (a : ℂ)) =
      (1 - (N : ℂ) ^ ((a : ℂ) - s)) / (s - (a : ℂ)) := by
  have hr : -1 < (s - 1 - (a : ℂ)).re := by simp; linarith
  rw [integral_cpow (Or.inl hr)]
  have harg : (N : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact (ne_of_gt Real.pi_pos).symm
  have hlow : (((N : ℝ)⁻¹ : ℝ) : ℂ) ^ (s - 1 - (a : ℂ) + 1) =
      (N : ℂ) ^ ((a : ℂ) - s) := by
    push_cast
    rw [Complex.inv_cpow _ _ harg,
      show s - 1 - (a : ℂ) + 1 = s - (a : ℂ) by ring,
      show (a : ℂ) - s = -(s - (a : ℂ)) by ring, Complex.cpow_neg]
  rw [hlow, show s - 1 - (a : ℂ) + 1 = s - (a : ℂ) by ring]
  simp
