import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Chapter 20c: Two-dimensional oscillatory integral (§20.6.4.8 / Lemma 20.6.4.8a)

Paper objects:
* phase `Φ₂d(x,y) = (x+y)log N + x log(2x/(x+y)) + y log(2y/(x+y))`
  (equivalently `x log(2Nx) + y log(2Ny) − (x+y) log(x+y)`);
* Lemma 20.6.4.8a: `max(|∂ₓΦ|,|∂ᵧΦ|) ≥ L − O(1)` on `[1,T]²`;
* §20.6.4.8 size bound for `∬ ω e^{iΦ}` (entropy `k=0` / β-layer tool).

This file **proves** the phase rewrite and Lemma 20.6.4.8a (in the sharp form
`≥ log N`). The double-integral size bound is the named axiom
`oscillatory_integral_2d_bound` (partition-of-unity IBP + discretization are out
of scope; same honesty convention as `perron_representation_axiom`).
-/

open Filter MeasureTheory

noncomputable section

/-! ## Phase `Φ₂d` -/

/-- Paper phase in the convenient algebraic form
`x log(2Nx) + y log(2Ny) − (x+y) log(x+y)`. -/
def Phi2d (N : ℕ) (x y : ℝ) : ℝ :=
  x * Real.log (2 * (N : ℝ) * x) + y * Real.log (2 * (N : ℝ) * y)
    - (x + y) * Real.log (x + y)

/-- Manuscript form `(x+y)log N + x log(2x/(x+y)) + y log(2y/(x+y))`. -/
def Phi2d_manuscript (N : ℕ) (x y : ℝ) : ℝ :=
  (x + y) * Real.log (N : ℝ)
    + x * Real.log (2 * x / (x + y))
    + y * Real.log (2 * y / (x + y))

lemma N_pos_of_one_le {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < N :=
  by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 1) hN)

/-- The two writings of `Φ₂d` agree on the positive quadrant (`N ≥ 1`). -/
lemma Phi2d_eq_manuscript (N : ℕ) (x y : ℝ)
    (hN : 1 ≤ N) (hx : 0 < x) (hy : 0 < y) :
    Phi2d N x y = Phi2d_manuscript N x y := by
  have hNpos := N_pos_of_one_le hN
  have hs : (0 : ℝ) < x + y := add_pos hx hy
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  unfold Phi2d Phi2d_manuscript
  have hdivx : Real.log (2 * x / (x + y)) = Real.log (2 * x) - Real.log (x + y) :=
    Real.log_div (by positivity) hs.ne'
  have hdivy : Real.log (2 * y / (x + y)) = Real.log (2 * y) - Real.log (x + y) :=
    Real.log_div (by positivity) hs.ne'
  have h2x : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul (by norm_num) hx.ne'
  have h2y : Real.log (2 * y) = Real.log 2 + Real.log y :=
    Real.log_mul (by norm_num) hy.ne'
  have h2Nx : Real.log (2 * (N : ℝ) * x) = Real.log 2 + Real.log (N : ℝ) + Real.log x := by
    have h1 : Real.log (2 * (N : ℝ) * x) = Real.log (2 * (N : ℝ)) + Real.log x :=
      Real.log_mul h2N.ne' hx.ne'
    have h2 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hNpos.ne'
    exact h1.trans (by rw [h2])
  have h2Ny : Real.log (2 * (N : ℝ) * y) = Real.log 2 + Real.log (N : ℝ) + Real.log y := by
    have h1 : Real.log (2 * (N : ℝ) * y) = Real.log (2 * (N : ℝ)) + Real.log y :=
      Real.log_mul h2N.ne' hy.ne'
    have h2 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hNpos.ne'
    exact h1.trans (by rw [h2])
  rw [hdivx, hdivy, h2x, h2y, h2Nx, h2Ny]
  ring

/-- Closed form of `∂ₓ Φ₂d`. -/
def partialX_Phi2d (N : ℕ) (x y : ℝ) : ℝ :=
  Real.log (2 * (N : ℝ) * x / (x + y))

/-- Closed form of `∂ᵧ Φ₂d`. -/
def partialY_Phi2d (N : ℕ) (x y : ℝ) : ℝ :=
  Real.log (2 * (N : ℝ) * y / (x + y))

lemma partialX_Phi2d_eq (N : ℕ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hN : 1 ≤ N) :
    partialX_Phi2d N x y = Real.log (2 * (N : ℝ) * x) - Real.log (x + y) := by
  unfold partialX_Phi2d
  refine Real.log_div ?_ (add_pos hx hy).ne'
  have hNpos := N_pos_of_one_le hN
  positivity

lemma partialY_Phi2d_eq (N : ℕ) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hN : 1 ≤ N) :
    partialY_Phi2d N x y = Real.log (2 * (N : ℝ) * y) - Real.log (x + y) := by
  unfold partialY_Phi2d
  refine Real.log_div ?_ (add_pos hx hy).ne'
  have hNpos := N_pos_of_one_le hN
  positivity

/-- `∂ₓ` of `t ↦ t log(c t)` is `log(c x) + 1`. -/
lemma hasDerivAt_mul_log (c x : ℝ) (hc : 0 < c) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t * Real.log (c * t)) (Real.log (c * x) + 1) x := by
  have hct : 0 < c * x := mul_pos hc hx
  have hlin : HasDerivAt (fun t : ℝ => c * t) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have hlog : HasDerivAt (fun t : ℝ => Real.log (c * t)) ((c * x)⁻¹ * c) x :=
    (Real.hasDerivAt_log hct.ne').comp x hlin
  have h : HasDerivAt (fun t : ℝ => t * Real.log (c * t))
      (1 * Real.log (c * x) + x * ((c * x)⁻¹ * c)) x :=
    (hasDerivAt_id x).mul hlog
  have heq : 1 * Real.log (c * x) + x * ((c * x)⁻¹ * c) = Real.log (c * x) + 1 := by
    field_simp [hct.ne']
  exact heq ▸ h

/-- `∂ₓ` of `t ↦ (t+y) log(t+y)` is `log(x+y) + 1`. -/
lemma hasDerivAt_add_mul_log (y x : ℝ) (hxy : 0 < x + y) :
    HasDerivAt (fun t : ℝ => (t + y) * Real.log (t + y)) (Real.log (x + y) + 1) x := by
  have hlin : HasDerivAt (fun t : ℝ => t + y) (1 : ℝ) x := (hasDerivAt_id x).add_const y
  have hlog : HasDerivAt (Real.log ∘ fun t : ℝ => t + y) ((x + y)⁻¹ * 1) x :=
    (Real.hasDerivAt_log hxy.ne').comp x hlin
  have h : HasDerivAt (fun t : ℝ => (t + y) * (Real.log ∘ fun s : ℝ => s + y) t)
      (1 * Real.log (x + y) + (x + y) * ((x + y)⁻¹ * 1)) x :=
    hlin.mul hlog
  have heq : Real.log (x + y) + (x + y) * (x + y)⁻¹ = Real.log (x + y) + 1 := by
    field_simp [hxy.ne']
  -- `(log ∘ (·+y)) t` is definitionally `log (t+y)`.
  simpa [Function.comp] using (heq ▸ by simpa using h)

/-- Paper derivative identity: `∂ₓ Φ₂d = log(2 N x / (x+y))`. -/
theorem hasDerivAt_Phi2d_x (N : ℕ) (x y : ℝ)
    (hN : 1 ≤ N) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => Phi2d N t y) (partialX_Phi2d N x y) x := by
  have hNpos := N_pos_of_one_le hN
  have hc : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hs : (0 : ℝ) < x + y := add_pos hx hy
  have h1 := hasDerivAt_mul_log (2 * (N : ℝ)) x hc hx
  have h2 : HasDerivAt (fun _ : ℝ => y * Real.log (2 * (N : ℝ) * y)) (0 : ℝ) x :=
    hasDerivAt_const x _
  have h3 := hasDerivAt_add_mul_log y x hs
  have h : HasDerivAt
      (fun t : ℝ =>
        t * Real.log (2 * (N : ℝ) * t) + y * Real.log (2 * (N : ℝ) * y)
          - (t + y) * Real.log (t + y))
      (Real.log (2 * (N : ℝ) * x) + 1 + 0 - (Real.log (x + y) + 1)) x :=
    (h1.add h2).sub h3
  have heq : Real.log (2 * (N : ℝ) * x) + 1 + 0 - (Real.log (x + y) + 1)
      = partialX_Phi2d N x y := by
    rw [partialX_Phi2d_eq N x y hx hy hN]; ring
  have hfun : (fun t : ℝ => Phi2d N t y) =
      (fun t : ℝ =>
        t * Real.log (2 * (N : ℝ) * t) + y * Real.log (2 * (N : ℝ) * y)
          - (t + y) * Real.log (t + y)) := by
    funext t; rfl
  rw [hfun]
  exact heq ▸ h

/-- Paper derivative identity: `∂ᵧ Φ₂d = log(2 N y / (x+y))`. -/
theorem hasDerivAt_Phi2d_y (N : ℕ) (x y : ℝ)
    (hN : 1 ≤ N) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => Phi2d N x t) (partialY_Phi2d N x y) y := by
  have hNpos := N_pos_of_one_le hN
  have hc : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hs : (0 : ℝ) < x + y := add_pos hx hy
  have h1 := hasDerivAt_mul_log (2 * (N : ℝ)) y hc hy
  have h2 : HasDerivAt (fun _ : ℝ => x * Real.log (2 * (N : ℝ) * x)) (0 : ℝ) y :=
    hasDerivAt_const y _
  have h3 : HasDerivAt (fun t : ℝ => (x + t) * Real.log (x + t)) (Real.log (x + y) + 1) y := by
    simpa [add_comm x] using hasDerivAt_add_mul_log x y (by simpa [add_comm] using hs)
  have h : HasDerivAt
      (fun t : ℝ =>
        x * Real.log (2 * (N : ℝ) * x) + t * Real.log (2 * (N : ℝ) * t)
          - (x + t) * Real.log (x + t))
      (0 + (Real.log (2 * (N : ℝ) * y) + 1) - (Real.log (x + y) + 1)) y :=
    (h2.add h1).sub h3
  have heq : 0 + (Real.log (2 * (N : ℝ) * y) + 1) - (Real.log (x + y) + 1)
      = partialY_Phi2d N x y := by
    rw [partialY_Phi2d_eq N x y hx hy hN]; ring
  have hfun : (fun t : ℝ => Phi2d N x t) =
      (fun t : ℝ =>
        x * Real.log (2 * (N : ℝ) * x) + t * Real.log (2 * (N : ℝ) * t)
          - (x + t) * Real.log (x + t)) := by
    funext t; rfl
  rw [hfun]
  exact heq ▸ h

/-! ## Lemma 20.6.4.8a (phase-derivative lower bound) -/

lemma max_ge_half_sum (x y : ℝ) : (x + y) / 2 ≤ max x y := by
  cases le_total x y with
  | inl h =>
      rw [max_eq_right h]; linarith
  | inr h =>
      rw [max_eq_left h]; linarith

lemma two_N_max_div_ge_N (N : ℕ) (x y : ℝ) (hN : 1 ≤ N) (hx : 0 < x) (hy : 0 < y) :
    (N : ℝ) ≤ 2 * (N : ℝ) * max x y / (x + y) := by
  have hs : (0 : ℝ) < x + y := add_pos hx hy
  have hhalf := max_ge_half_sum x y
  have hNeq : (N : ℝ) = 2 * (N : ℝ) * ((x + y) / 2) / (x + y) := by
    field_simp [hs.ne']
  have hle : 2 * (N : ℝ) * ((x + y) / 2) / (x + y)
      ≤ 2 * (N : ℝ) * max x y / (x + y) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhalf (by positivity)) hs.le
  linarith [hNeq, hle]

/-- **Lemma 20.6.4.8a** (sharp form): on the positive quadrant,
`max(|∂ₓΦ|,|∂ᵧΦ|) ≥ log N`.

Proof: `2N max(x,y)/(x+y) ≥ N`, so the log on the larger coordinate is `≥ log N ≥ 0`. -/
theorem lemma_20_6_4_8a (N : ℕ) (x y : ℝ)
    (hN : 1 ≤ N) (hx : 0 < x) (hy : 0 < y) :
    Real.log (N : ℝ) ≤ max |partialX_Phi2d N x y| |partialY_Phi2d N x y| := by
  have hNpos := N_pos_of_one_le hN
  have hge := two_N_max_div_ge_N N x y hN hx hy
  have hlogN0 : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  cases le_total x y with
  | inl hxy =>
      have hymax : max x y = y := max_eq_right hxy
      have harg : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ) * y / (x + y)) := by
        have := Real.log_le_log hNpos hge
        simpa [hymax] using this
      have hpy : partialY_Phi2d N x y = Real.log (2 * (N : ℝ) * y / (x + y)) := rfl
      have hnn : 0 ≤ partialY_Phi2d N x y := by
        rw [hpy]; exact le_trans hlogN0 harg
      have : Real.log (N : ℝ) ≤ |partialY_Phi2d N x y| := by
        rwa [abs_of_nonneg hnn, hpy]
      exact this.trans (le_max_right _ _)
  | inr hyx =>
      have hxmax : max x y = x := max_eq_left hyx
      have harg : Real.log (N : ℝ) ≤ Real.log (2 * (N : ℝ) * x / (x + y)) := by
        have := Real.log_le_log hNpos hge
        simpa [hxmax] using this
      have hpx : partialX_Phi2d N x y = Real.log (2 * (N : ℝ) * x / (x + y)) := rfl
      have hnn : 0 ≤ partialX_Phi2d N x y := by
        rw [hpx]; exact le_trans hlogN0 harg
      have : Real.log (N : ℝ) ≤ |partialX_Phi2d N x y| := by
        rwa [abs_of_nonneg hnn, hpx]
      exact this.trans (le_max_left _ _)

/-! ## Continuous oscillatory integral and §20.6.4.8 bound -/

/-- Paper amplitude majorant `|ω| ≤ (log x)² (log y)² / √(x+y)` on `[1,∞)²`. -/
def AmpBound (ω : ℝ → ℝ → ℂ) : Prop :=
  ∀ x y : ℝ, 1 ≤ x → 1 ≤ y →
    ‖ω x y‖ ≤ (Real.log x) ^ 2 * (Real.log y) ^ 2 / Real.sqrt (x + y)

/-- Continuous model `∬_{[1,T]²} ω(x,y) e^{i Φ₂d(x,y)} dx dy`. -/
def oscillatoryIntegral2d (N : ℕ) (T : ℝ) (ω : ℝ → ℝ → ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..T, ∫ y in (1 : ℝ)..T,
    ω x y * Complex.exp (Complex.I * (Phi2d N x y : ℂ))

/-- Continuous principal part of the entropy `k=0` term (`A₀^{ent}`). -/
def A0ent (N : ℕ) (T : ℝ) (ω : ℝ → ℝ → ℂ) : ℂ :=
  oscillatoryIntegral2d N T ω


/- The §20.6.4.8 two-dimensional oscillatory-integral size bound
   (`‖∬ ω e^{iΦ}‖ = o(N)` under the paper amplitude bound) is **not** stated here:
   the partition-of-unity / two-dimensional integration-by-parts / discretization
   that produce it are not formalized in this package. The phase rewrite and
   Lemma 20.6.4.8a above are proved; the size bound is recorded in `FIDELITY.md`
   as a deferred target. -/

end
