import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Truncated Perron contour machinery (paper Appendix B)

This module independently constructs the truncated Perron formula building blocks used in
Theorem 18.5 / Theorem 19.5 of the paper, following Appendix B.1 (standard Perron) and
B.3 (truncated Perron with explicit error).

The first milestone is the core residue fact: the Perron kernel `y^s / s` has a simple pole
at `s = 0` with residue `y^0 = 1`, so its circle integral equals `2πi`.
-/

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval

noncomputable section

/-- The Perron numerator `y^s = exp (s · log y)` for `y > 0`, an entire function of `s`. -/
def perronNum (y : ℝ) (s : ℂ) : ℂ := Complex.exp (s * (Real.log y : ℂ))

@[simp] lemma perronNum_zero (y : ℝ) : perronNum y 0 = 1 := by
  simp [perronNum]

lemma continuous_perronNum (y : ℝ) : Continuous (perronNum y) := by
  unfold perronNum
  fun_prop

lemma differentiable_perronNum (y : ℝ) : Differentiable ℂ (perronNum y) := by
  unfold perronNum
  fun_prop

lemma differentiableAt_perronNum (y : ℝ) (s : ℂ) : DifferentiableAt ℂ (perronNum y) s :=
  (differentiable_perronNum y) s

/-- For `y > 0`, `perronNum y s` agrees with the complex power `(y : ℂ) ^ s`. -/
lemma perronNum_eq_cpow (y : ℝ) (hy : 0 < y) (s : ℂ) :
    perronNum y s = (y : ℂ) ^ s := by
  rw [perronNum, Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne')]
  congr 1
  rw [Complex.ofReal_log hy.le, mul_comm]

/-- **Residue of the Perron kernel at `s = 0` is `1`** (paper Appendix B.1):
for any `y` and `R > 0`, `∮_{C(0,R)} y^s / s ds = 2πi`. The numerator `y^s` is entire with
value `1` at `0`, so the simple-pole Cauchy formula gives residue `1`. -/
theorem perronKernel_residue (y : ℝ) (R : ℝ) (hR : 0 < R) :
    (∮ s in C(0, R), perronNum y s / s) = (2 * π * I : ℂ) := by
  have h := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    (f := perronNum y) (c := 0) (R := R) (s := ∅) hR Set.countable_empty
    (continuous_perronNum y).continuousOn (fun z _ => differentiableAt_perronNum y z)
  rw [perronNum_zero, smul_eq_mul, mul_one] at h
  have hcong : (∮ s in C(0, R), perronNum y s / s) =
      ∮ z in C(0, R), (z - 0)⁻¹ • perronNum y z := by
    apply circleIntegral.integral_congr hR.le
    intro z _
    simp only [div_eq_mul_inv, sub_zero, smul_eq_mul]
    ring
  rw [hcong, h]

/-- The Perron kernel `y^s / s`, holomorphic away from the simple pole at `s = 0`. -/
def perronKernel (y : ℝ) (s : ℂ) : ℂ := perronNum y s / s

lemma differentiableAt_perronKernel (y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (perronKernel y) s :=
  (differentiableAt_perronNum y s).div (by fun_prop) hs

lemma differentiableOn_perronKernel (y : ℝ) {s : Set ℂ} (hs : (0 : ℂ) ∉ s) :
    DifferentiableOn ℂ (perronKernel y) s :=
  fun _x hx =>
    (differentiableAt_perronKernel y (ne_of_mem_of_not_mem hx hs)).differentiableWithinAt

/-- Vertical contour integral of the Perron kernel at real part `c`, height `T`:
`I • ∫_{-T}^{T} y^{c+it}/(c+it) dt`, i.e. `∫_{c-iT}^{c+iT} y^s/s ds`. -/
def perronVert (y : ℝ) (c T : ℝ) : ℂ :=
  I • ∫ t : ℝ in (-T)..T, perronKernel y (c + t * I)

/-- Horizontal contour integral of the Perron kernel at height `h`, from real part `a` to `b`. -/
def perronHoriz (y : ℝ) (h a b : ℝ) : ℂ :=
  ∫ x : ℝ in a..b, perronKernel y (x + h * I)

/-- **Pole-free contour shift** (rectangle Cauchy-Goursat): when the closed rectangle
`[a,b] × [-T,T]` avoids the pole `0` (here `0 < a ≤ b`), the difference of the two vertical
contour integrals equals the difference of the two horizontal ones. This is the contour-shift
identity of Appendix B used to move the Perron line of integration. -/
theorem perronKernel_shift (y : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (T : ℝ) :
    perronVert y b T - perronVert y a T = perronHoriz y T a b - perronHoriz y (-T) a b := by
  have h0 : (0 : ℂ) ∉ ([[a, b]] ×ℂ [[-T, T]]) := by
    intro h
    have h1 : (0 : ℝ) ∈ uIcc a b := by simpa using h.1
    rw [uIcc_of_le hab] at h1
    exact absurd h1.1 (not_le.mpr ha)
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (perronKernel y)
    (a - T * I) (b + T * I) (differentiableOn_perronKernel y (by simpa using h0))
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, mul_zero, mul_one, sub_zero, zero_sub, add_zero, zero_add, smul_eq_mul] at h
  simp only [perronVert, perronHoriz, smul_eq_mul]
  linear_combination h

/-- Pointwise norm of the Perron kernel on a horizontal line `Im s = T` (`T ≠ 0`):
`‖y^{x+iT}/(x+iT)‖ = y^x / ‖x+iT‖ ≤ y^x / |T|`, since `‖x+iT‖ ≥ |T|`. -/
lemma perronKernel_horiz_norm_le (y : ℝ) {T : ℝ} (hT : T ≠ 0) (x : ℝ) :
    ‖perronKernel y (x + T * I)‖ ≤ Real.exp (x * Real.log y) / |T| := by
  have hnorm : ‖perronKernel y (x + T * I)‖ =
      Real.exp (x * Real.log y) / ‖(x : ℂ) + T * I‖ := by
    simp only [perronKernel, perronNum, norm_div, Complex.norm_exp]
    congr 1
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero]
  have him : |T| ≤ ‖(x : ℂ) + T * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + T * I)
    simpa using this
  rw [hnorm]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (abs_pos.mpr hT) him

/-- **Horizontal segment bound** (paper Appendix B.3 truncation error): for `T ≠ 0` and `a ≤ b`,
`‖∫_a^b y^{x+iT}/(x+iT) dx‖ ≤ (∫_a^b y^x dx) / |T|`. This is the engine of the
`O(y^c / (T |log y|))` truncation error after evaluating `∫_a^b y^x dx = (y^b - y^a)/log y`. -/
theorem perronHoriz_norm_le (y : ℝ) {T : ℝ} (hT : T ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    ‖perronHoriz y T a b‖ ≤ (∫ x : ℝ in a..b, Real.exp (x * Real.log y)) / |T| := by
  have hg : IntervalIntegrable (fun x : ℝ => Real.exp (x * Real.log y) / |T|) volume a b :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (x * Real.log y) / |T|)).intervalIntegrable a b
  simp only [perronHoriz]
  calc ‖∫ x : ℝ in a..b, perronKernel y (x + T * I)‖
      ≤ ∫ x : ℝ in a..b, Real.exp (x * Real.log y) / |T| :=
        intervalIntegral.norm_integral_le_of_norm_le hab
          (Eventually.of_forall (fun x _ => perronKernel_horiz_norm_le y hT x)) hg
    _ = (∫ x : ℝ in a..b, Real.exp (x * Real.log y)) / |T| :=
        intervalIntegral.integral_div _ _

/-- Real exponential interval integral: `∫_a^b exp(x·c) dx = (exp(b·c) - exp(a·c))/c` for `c ≠ 0`. -/
theorem integral_exp_mul_real {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x : ℝ in a..b, Real.exp (x * c) = (Real.exp (b * c) - Real.exp (a * c)) / c := by
  have h := intervalIntegral.mul_integral_comp_mul_left (f := Real.exp) (c := c) (a := a) (b := b)
  rw [_root_.integral_exp] at h
  have hcomm : (∫ x : ℝ in a..b, Real.exp (x * c)) = ∫ x : ℝ in a..b, Real.exp (c * x) :=
    intervalIntegral.integral_congr (fun x _ => by rw [mul_comm])
  rw [hcomm]
  have hI : ∫ x : ℝ in a..b, Real.exp (c * x) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
    rw [← h]
    field_simp
  rw [hI, mul_comm c b, mul_comm c a]

/-- **Explicit horizontal bound** (B.3): for `y > 0`, `y ≠ 1`, `T ≠ 0`, `a ≤ b`,
`‖∫_a^b y^{x+iT}/(x+iT) dx‖ ≤ (y^b - y^a)/(log y · |T|)` (written with `exp`). -/
theorem perronHoriz_norm_le_explicit (y : ℝ) (hy0 : 0 < y) (hy1 : y ≠ 1) {T : ℝ} (hT : T ≠ 0)
    {a b : ℝ} (hab : a ≤ b) :
    ‖perronHoriz y T a b‖ ≤
      (Real.exp (b * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |T| := by
  have hlog : Real.log y ≠ 0 := by
    intro h
    apply hy1
    rw [← Real.exp_log hy0, h, Real.exp_zero]
  calc ‖perronHoriz y T a b‖
      ≤ (∫ x : ℝ in a..b, Real.exp (x * Real.log y)) / |T| := perronHoriz_norm_le y hT hab
    _ = (Real.exp (b * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |T| := by
        rw [integral_exp_mul_real hlog a b]

/-- The CCW boundary integral of `f` over the rectangle `[a,b] × [-T,T]`, expressed as four real
interval integrals (bottom − top + right − left), matching mathlib's rectangle Cauchy-Goursat. -/
def rectBoundary (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + (-T) * I)) - (∫ x : ℝ in a..b, f (x + T * I)) +
    I • (∫ t : ℝ in (-T)..T, f (b + t * I)) - I • (∫ t : ℝ in (-T)..T, f (a + t * I))

/-- Rectangle Cauchy-Goursat with a countable exceptional set: if `f` is continuous on the closed
rectangle and complex differentiable off a countable set in the open rectangle, its boundary
integral vanishes. -/
theorem rectBoundary_eq_zero_off_countable (f : ℂ → ℂ) (a b T : ℝ) (s : Set ℂ) (hs : s.Countable)
    (Hc : ContinuousOn f ([[a, b]] ×ℂ [[-T, T]]))
    (Hd : ∀ x ∈ Ioo (min a b) (max a b) ×ℂ Ioo (min (-T) T) (max (-T) T) \ s,
      DifferentiableAt ℂ f x) :
    rectBoundary f a b T = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    f (a - T * I) (b + T * I) s hs (by simpa using Hc) (by simpa using Hd)
  simp only [rectBoundary, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_neg, mul_zero, mul_one,
    sub_zero, zero_sub, add_zero, zero_add, smul_eq_mul] at h ⊢
  linear_combination h

/-- The difference quotient `dslope (y^·) 0 s = (y^s - 1)/s` has a removable singularity at `0`,
so it is continuous on the whole closed rectangle and holomorphic off `{0}`; its boundary
integral vanishes. This isolates the entire holomorphic part of the Perron kernel. -/
theorem rectBoundary_dslope_perronNum_zero (y : ℝ) {a b T : ℝ}
    (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    rectBoundary (dslope (perronNum y) 0) a b T = 0 := by
  have hab : a ≤ b := le_of_lt (ha.trans hb)
  have hT' : -T ≤ T := by linarith
  have hnhds : ([[a, b]] ×ℂ [[-T, T]] : Set ℂ) ∈ 𝓝 (0 : ℂ) := by
    rw [uIcc_of_le hab, uIcc_of_le hT']
    refine mem_nhds_iff.mpr ⟨Ioo a b ×ℂ Ioo (-T) T, ?_, isOpen_Ioo.reProdIm isOpen_Ioo, ?_⟩
    · intro z hz
      exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    · constructor <;> simp [ha, hb, hT]
  apply rectBoundary_eq_zero_off_countable _ a b T {0} (countable_singleton 0)
  · rw [continuousOn_dslope hnhds]
    exact ⟨(continuous_perronNum y).continuousOn, differentiableAt_perronNum y 0⟩
  · intro x hx
    have hx0 : x ≠ 0 := fun h => hx.2 (Set.mem_singleton_iff.mpr h)
    rw [differentiableAt_dslope_of_ne hx0]
    exact differentiableAt_perronNum y x

/-- Pointwise decomposition away from the pole: `y^s/s = (y^s - 1)/s + 1/s`, where the first
term is the (holomorphic) difference quotient `dslope (y^·) 0 s`. -/
lemma perronKernel_eq_dslope_add_inv (y : ℝ) {s : ℂ} (hs : s ≠ 0) :
    perronKernel y s = dslope (perronNum y) 0 s + 1 / s := by
  have hd : dslope (perronNum y) 0 s = (perronNum y s - 1) / s := by
    rw [dslope_of_ne _ hs, slope, perronNum_zero, sub_zero, smul_eq_mul, vsub_eq_sub,
      div_eq_mul_inv, mul_comm]
  rw [hd, perronKernel, ← add_div, sub_add_cancel]

/-- `rectBoundary` depends only on the values of `f` on the four edges. -/
theorem rectBoundary_congr (f g : ℂ → ℂ) (a b T : ℝ)
    (hbot : ∀ x ∈ uIcc a b, f (x + (-T) * I) = g (x + (-T) * I))
    (htop : ∀ x ∈ uIcc a b, f (x + T * I) = g (x + T * I))
    (hright : ∀ t ∈ uIcc (-T) T, f (b + t * I) = g (b + t * I))
    (hleft : ∀ t ∈ uIcc (-T) T, f (a + t * I) = g (a + t * I)) :
    rectBoundary f a b T = rectBoundary g a b T := by
  simp only [rectBoundary]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]

/-- `rectBoundary` is additive (given edge integrability). -/
theorem rectBoundary_add (f g : ℂ → ℂ) (a b T : ℝ)
    (hfb : IntervalIntegrable (fun x : ℝ => f (x + (-T) * I)) volume a b)
    (hft : IntervalIntegrable (fun x : ℝ => f (x + T * I)) volume a b)
    (hfr : IntervalIntegrable (fun t : ℝ => f (b + t * I)) volume (-T) T)
    (hfl : IntervalIntegrable (fun t : ℝ => f (a + t * I)) volume (-T) T)
    (hgb : IntervalIntegrable (fun x : ℝ => g (x + (-T) * I)) volume a b)
    (hgt : IntervalIntegrable (fun x : ℝ => g (x + T * I)) volume a b)
    (hgr : IntervalIntegrable (fun t : ℝ => g (b + t * I)) volume (-T) T)
    (hgl : IntervalIntegrable (fun t : ℝ => g (a + t * I)) volume (-T) T) :
    rectBoundary (f + g) a b T = rectBoundary f a b T + rectBoundary g a b T := by
  simp only [rectBoundary, Pi.add_apply, smul_eq_mul]
  rw [intervalIntegral.integral_add hfb hgb, intervalIntegral.integral_add hft hgt,
    intervalIntegral.integral_add hfr hgr, intervalIntegral.integral_add hfl hgl]
  ring

/-- `rectBoundary` is subtractive (given edge integrability). -/
theorem rectBoundary_sub (f g : ℂ → ℂ) (a b T : ℝ)
    (hfb : IntervalIntegrable (fun x : ℝ => f (x + (-T) * I)) volume a b)
    (hft : IntervalIntegrable (fun x : ℝ => f (x + T * I)) volume a b)
    (hfr : IntervalIntegrable (fun t : ℝ => f (b + t * I)) volume (-T) T)
    (hfl : IntervalIntegrable (fun t : ℝ => f (a + t * I)) volume (-T) T)
    (hgb : IntervalIntegrable (fun x : ℝ => g (x + (-T) * I)) volume a b)
    (hgt : IntervalIntegrable (fun x : ℝ => g (x + T * I)) volume a b)
    (hgr : IntervalIntegrable (fun t : ℝ => g (b + t * I)) volume (-T) T)
    (hgl : IntervalIntegrable (fun t : ℝ => g (a + t * I)) volume (-T) T) :
    rectBoundary (f - g) a b T = rectBoundary f a b T - rectBoundary g a b T := by
  simp only [rectBoundary, Pi.sub_apply, smul_eq_mul]
  rw [intervalIntegral.integral_sub hfb hgb, intervalIntegral.integral_sub hft hgt,
    intervalIntegral.integral_sub hfr hgr, intervalIntegral.integral_sub hfl hgl]
  ring

/-- **Finite-sum linearity of the rectangle boundary integral**: the boundary integral of a finite
sum of functions equals the sum of their boundary integrals, provided each summand is integrable on
all four edges. This is the assembly tool for multi-pole residue summation. -/
theorem rectBoundary_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (a b T : ℝ)
    (hb : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => f i (x + (-T) * I)) volume a b)
    (ht : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => f i (x + T * I)) volume a b)
    (hr : ∀ i ∈ S, IntervalIntegrable (fun t : ℝ => f i (b + t * I)) volume (-T) T)
    (hl : ∀ i ∈ S, IntervalIntegrable (fun t : ℝ => f i (a + t * I)) volume (-T) T) :
    rectBoundary (fun s => ∑ i ∈ S, f i s) a b T = ∑ i ∈ S, rectBoundary (f i) a b T := by
  simp only [rectBoundary, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum (fun i hi => hb i hi),
    intervalIntegral.integral_finsetSum (fun i hi => ht i hi),
    intervalIntegral.integral_finsetSum (fun i hi => hr i hi),
    intervalIntegral.integral_finsetSum (fun i hi => hl i hi),
    Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- **Residue-pickup reduction**: on a rectangle `[a,b] × [-T,T]` straddling the pole (`a < 0 < b`,
`T > 0`), the boundary integral of the Perron kernel equals that of the pure pole `1/s`. The entire
holomorphic part `(y^s - 1)/s` contributes nothing (its boundary integral vanishes). -/
theorem rectBoundary_perronKernel_eq_inv (y : ℝ) {a b T : ℝ}
    (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    rectBoundary (perronKernel y) a b T = rectBoundary (fun s => 1 / s) a b T := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hds : Continuous (dslope (perronNum y) 0) := by
    rw [← continuousOn_univ, continuousOn_dslope (by simp)]
    exact ⟨(continuous_perronNum y).continuousOn, differentiableAt_perronNum y 0⟩
  have hcong : rectBoundary (perronKernel y) a b T =
      rectBoundary (fun s => dslope (perronNum y) 0 s + 1 / s) a b T := by
    apply rectBoundary_congr
    · intro x _; exact perronKernel_eq_dslope_add_inv y (hne_bot x)
    · intro x _; exact perronKernel_eq_dslope_add_inv y (hne_top x)
    · intro t _; exact perronKernel_eq_dslope_add_inv y (hne_right t)
    · intro t _; exact perronKernel_eq_dslope_add_inv y (hne_left t)
  rw [hcong, show (fun s => dslope (perronNum y) 0 s + 1 / s) =
      (dslope (perronNum y) 0 + fun s => 1 / s) from rfl]
  rw [rectBoundary_add (dslope (perronNum y) 0) (fun s => 1 / s) a b T
    ((hds.comp (by fun_prop)).intervalIntegrable a b)
    ((hds.comp (by fun_prop)).intervalIntegrable a b)
    ((hds.comp (by fun_prop)).intervalIntegrable (-T) T)
    ((hds.comp (by fun_prop)).intervalIntegrable (-T) T)
    ((continuous_const.div (by fun_prop) hne_bot).intervalIntegrable a b)
    ((continuous_const.div (by fun_prop) hne_top).intervalIntegrable a b)
    ((continuous_const.div (by fun_prop) hne_right).intervalIntegrable (-T) T)
    ((continuous_const.div (by fun_prop) hne_left).intervalIntegrable (-T) T),
    rectBoundary_dslope_perronNum_zero y ha hb hT, zero_add]

/-- The odd integrand `t/(c²+t²)` integrates to zero over the symmetric interval `[-T,T]`. -/
lemma integral_div_sq_add_sq_odd (c : ℝ) (hc : c ≠ 0) (T : ℝ) :
    ∫ t : ℝ in (-T)..T, t / (c ^ 2 + t ^ 2) = 0 := by
  have hf : ∀ x : ℝ, (-x) / (c ^ 2 + (-x) ^ 2) = -(x / (c ^ 2 + x ^ 2)) := fun x => by ring
  have h1 : ∫ x : ℝ in (-T)..T, x / (c ^ 2 + x ^ 2) =
      ∫ x : ℝ in (-T)..T, (-x) / (c ^ 2 + (-x) ^ 2) := by
    have := intervalIntegral.integral_comp_neg (f := fun t : ℝ => t / (c ^ 2 + t ^ 2))
      (a := -T) (b := T)
    simpa using this.symm
  have h2 : ∫ x : ℝ in (-T)..T, (-x) / (c ^ 2 + (-x) ^ 2) =
      -∫ x : ℝ in (-T)..T, x / (c ^ 2 + x ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    exact hf x
  linarith

/-- Vertical edge integral of the pure pole: for `c ≠ 0`,
`∫_{-T}^{T} 1/(c+it) dt = 2·arctan(T/c)` (a real number). The imaginary part vanishes by oddness. -/
theorem integral_one_div_add_mul_I_symm (c : ℝ) (hc : c ≠ 0) (T : ℝ) :
    ∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I) = (2 * Real.arctan (T / c) : ℂ) := by
  have hDpos : ∀ t : ℝ, (0 : ℝ) < c ^ 2 + t ^ 2 :=
    fun t => by nlinarith [sq_pos_of_ne_zero hc, sq_nonneg t]
  have hDne : ∀ t : ℝ, (c ^ 2 + t ^ 2 : ℝ) ≠ 0 := fun t => (hDpos t).ne'
  have hcD : Continuous (fun t : ℝ => c / (c ^ 2 + t ^ 2)) :=
    continuous_const.div (by fun_prop) hDne
  have htD : Continuous (fun t : ℝ => t / (c ^ 2 + t ^ 2)) :=
    continuous_id.div (by fun_prop) hDne
  have halg : ∀ t : ℝ, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I) =
      ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) - I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    intro t
    have hne : (c : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; exact hc this
    have hden : (c : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
      have : (c : ℂ) ^ 2 + (t : ℂ) ^ 2 = ((c ^ 2 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast hDne t
    have hprod : ((c : ℂ) - (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I) = (c : ℂ) ^ 2 + (t : ℂ) ^ 2 := by
      ring_nf; simp only [pow_two, Complex.I_mul_I]; ring
    have h1 : (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I) =
        ((c : ℂ) - (t : ℂ) * I) / ((c : ℂ) ^ 2 + (t : ℂ) ^ 2) := by
      rw [div_eq_div_iff hne hden, one_mul, ← hprod]
    rw [h1]
    push_cast
    ring
  have hodd := integral_div_sq_add_sq_odd c hc T
  have hreal : ∫ t : ℝ in (-T)..T, c / (c ^ 2 + t ^ 2) = 2 * Real.arctan (T / c) := by
    rw [integral_div_sq_add_sq, show (-T) / c = -(T / c) by ring, Real.arctan_neg]
    ring
  have hsplit : ∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I) =
      (((∫ t : ℝ in (-T)..T, c / (c ^ 2 + t ^ 2)) : ℝ) : ℂ)
        - I * (((∫ t : ℝ in (-T)..T, t / (c ^ 2 + t ^ 2)) : ℝ) : ℂ) := by
    have hcong : ∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * I) =
        ∫ t : ℝ in (-T)..T, (((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ)
          - I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
      apply intervalIntegral.integral_congr; intro t _; exact halg t
    rw [hcong, intervalIntegral.integral_sub
      (f := fun t : ℝ => ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ))
      (g := fun t : ℝ => I * ((t / (c ^ 2 + t ^ 2) : ℝ) : ℂ))
      ((Complex.continuous_ofReal.comp hcD).intervalIntegrable _ _)
      ((continuous_const.mul (Complex.continuous_ofReal.comp htD)).intervalIntegrable _ _),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  rw [hsplit, hreal, hodd]
  push_cast
  ring

/-- Horizontal pair of the pure pole: for `T ≠ 0`,
`∫_a^b 1/(x-iT) dx - ∫_a^b 1/(x+iT) dx = 2·(arctan(b/T) - arctan(a/T))·i`,
since `1/(x-iT) - 1/(x+iT) = 2iT/(x²+T²)`. -/
theorem integral_one_div_sub_add_mul_I_pair (T : ℝ) (hT : T ≠ 0) (a b : ℝ) :
    (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I))
      - (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I))
      = (2 * (Real.arctan (b / T) - Real.arctan (a / T)) : ℝ) * I := by
  have hne1 : ∀ x : ℝ, (x : ℂ) - (T : ℂ) * I ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; exact hT (by linarith)
  have hne2 : ∀ x : ℝ, (x : ℂ) + (T : ℂ) * I ≠ 0 := by
    intro x h; have := congrArg Complex.im h; simp at this; exact hT (by linarith)
  have hDpos : ∀ x : ℝ, (0 : ℝ) < x ^ 2 + T ^ 2 :=
    fun x => by nlinarith [sq_pos_of_ne_zero hT, sq_nonneg x]
  have hf1 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I)) volume a b :=
    (continuous_const.div (by fun_prop) hne1).intervalIntegrable a b
  have hf2 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I)) volume a b :=
    (continuous_const.div (by fun_prop) hne2).intervalIntegrable a b
  have halg : ∀ x : ℝ, (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I) - (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I)
      = ((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ) * I := by
    intro x
    have hD : (x : ℂ) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by
      have : (x : ℂ) ^ 2 + (T : ℂ) ^ 2 = ((x ^ 2 + T ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast (hDpos x).ne'
    have hprod : ((x : ℂ) - (T : ℂ) * I) * ((x : ℂ) + (T : ℂ) * I) = (x : ℂ) ^ 2 + (T : ℂ) ^ 2 := by
      ring_nf; simp only [pow_two, Complex.I_mul_I]; ring
    have h1 : (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I) - (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I)
        = (2 * (T : ℂ) * I) / ((x : ℂ) ^ 2 + (T : ℂ) ^ 2) := by
      rw [div_sub_div _ _ (hne1 x) (hne2 x), ← hprod]; ring
    rw [h1]; push_cast; ring
  have hreal : ∫ x : ℝ in a..b, 2 * T / (x ^ 2 + T ^ 2)
      = 2 * (Real.arctan (b / T) - Real.arctan (a / T)) := by
    have hcong : ∫ x : ℝ in a..b, 2 * T / (x ^ 2 + T ^ 2)
        = ∫ x : ℝ in a..b, 2 * T * (T ^ 2 + x ^ 2)⁻¹ := by
      apply intervalIntegral.integral_congr; intro x _
      show 2 * T / (x ^ 2 + T ^ 2) = 2 * T * (T ^ 2 + x ^ 2)⁻¹
      rw [add_comm (x ^ 2) (T ^ 2)]; ring
    rw [hcong, intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hT]
    field_simp
  calc (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I))
        - (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I))
      = ∫ x : ℝ in a..b, ((1 : ℂ) / ((x : ℂ) - (T : ℂ) * I)
          - (1 : ℂ) / ((x : ℂ) + (T : ℂ) * I)) := (intervalIntegral.integral_sub hf1 hf2).symm
    _ = ∫ x : ℝ in a..b, ((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ) * I := by
        apply intervalIntegral.integral_congr; intro x _; exact halg x
    _ = (∫ x : ℝ in a..b, ((2 * T / (x ^ 2 + T ^ 2) : ℝ) : ℂ)) * I :=
        intervalIntegral.integral_mul_const _ _
    _ = (((∫ x : ℝ in a..b, 2 * T / (x ^ 2 + T ^ 2)) : ℝ) : ℂ) * I := by
        rw [intervalIntegral.integral_ofReal]
    _ = (2 * (Real.arctan (b / T) - Real.arctan (a / T)) : ℝ) * I := by rw [hreal]

/-- **Canonical winding integral = 2πi** (paper Appendix B.1 residue): on a rectangle straddling
the pole (`a < 0 < b`, `T > 0`), the CCW boundary integral of the pure pole `1/s` equals `2πi`.
The horizontal pair gives `2(arctan(b/T)-arctan(a/T))·i`, the vertical pair gives
`2(arctan(T/b)-arctan(T/a))·i`, and `arctan u + arctan u⁻¹ = ±π/2` sums them to `2πi`. -/
theorem rectBoundary_inv_eq_two_pi_I {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    rectBoundary (fun s => 1 / s) a b T = (2 * π * I : ℂ) := by
  have hTne : T ≠ 0 := hT.ne'
  have hpair := integral_one_div_sub_add_mul_I_pair T hTne a b
  have hright := integral_one_div_add_mul_I_symm b hb.ne' T
  have hleft := integral_one_div_add_mul_I_symm a ha.ne T
  have hbT : 0 < b / T := div_pos hb hT
  have haT : a / T < 0 := div_neg_of_neg_of_pos ha hT
  have hinvb : Real.arctan (T / b) = π / 2 - Real.arctan (b / T) := by
    rw [show T / b = (b / T)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos hbT]
  have hinva : Real.arctan (T / a) = -(π / 2) - Real.arctan (a / T) := by
    rw [show T / a = (a / T)⁻¹ by rw [inv_div], Real.arctan_inv_of_neg haT]
  have hbot : (∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) + (-(T : ℂ)) * I))
      = ∫ x : ℝ in a..b, (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I) := by
    apply intervalIntegral.integral_congr; intro x _
    show (1 : ℂ) / ((x : ℂ) + (-(T : ℂ)) * I) = (1 : ℂ) / ((x : ℂ) - (T : ℂ) * I)
    rw [show (x : ℂ) + (-(T : ℂ)) * I = (x : ℂ) - (T : ℂ) * I by ring]
  simp only [rectBoundary, smul_eq_mul]
  rw [hbot, hpair, hright, hleft, hinvb, hinva]
  push_cast
  ring

/-- **Rectangle residue-pickup for the Perron kernel** (paper Appendix B.1): on a rectangle
`[a,b] × [-T,T]` straddling the simple pole `s = 0` (`a < 0 < b`, `T > 0`), the CCW boundary
integral of `y^s / s` equals `2πi`, independent of `y` (residue `y^0 = 1`). Combines the
holomorphic-part reduction with the canonical winding integral. -/
theorem rectBoundary_perronKernel_eq_two_pi_I (y : ℝ) {a b T : ℝ}
    (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    rectBoundary (perronKernel y) a b T = (2 * π * I : ℂ) := by
  rw [rectBoundary_perronKernel_eq_inv y ha hb hT, rectBoundary_inv_eq_two_pi_I ha hb hT]

/-- Pointwise norm of the Perron kernel on a vertical line `Re s = c` (`c ≠ 0`):
`‖y^{c+it}/(c+it)‖ = y^c / ‖c+it‖ ≤ y^c / |c|`, since `‖c+it‖ ≥ |c|`. -/
lemma perronKernel_vert_norm_le (y : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    ‖perronKernel y (c + t * I)‖ ≤ Real.exp (c * Real.log y) / |c| := by
  have hnorm : ‖perronKernel y (c + t * I)‖ =
      Real.exp (c * Real.log y) / ‖(c : ℂ) + t * I‖ := by
    simp only [perronKernel, perronNum, norm_div, Complex.norm_exp]
    congr 1
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero]
  have hre : |c| ≤ ‖(c : ℂ) + t * I‖ := by
    have := Complex.abs_re_le_norm ((c : ℂ) + t * I)
    simpa using this
  rw [hnorm]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (abs_pos.mpr hc) hre

/-- **Vertical segment bound**: for `c ≠ 0`, `T ≥ 0`,
`‖∫_{c-iT}^{c+iT} y^s/s ds‖ ≤ y^c · 2T / |c|`. -/
theorem perronVert_norm_le (y : ℝ) {c : ℝ} (hc : c ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    ‖perronVert y c T‖ ≤ Real.exp (c * Real.log y) * (2 * T) / |c| := by
  have hle : -T ≤ T := by linarith
  have hg : IntervalIntegrable (fun _ : ℝ => Real.exp (c * Real.log y) / |c|) volume (-T) T :=
    continuous_const.intervalIntegrable _ _
  simp only [perronVert, smul_eq_mul]
  calc ‖I * ∫ t : ℝ in (-T)..T, perronKernel y (c + t * I)‖
      = ‖∫ t : ℝ in (-T)..T, perronKernel y (c + t * I)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ ∫ t : ℝ in (-T)..T, Real.exp (c * Real.log y) / |c| :=
        intervalIntegral.norm_integral_le_of_norm_le hle
          (Eventually.of_forall (fun t _ => perronKernel_vert_norm_le y hc t)) hg
    _ = (T - -T) * (Real.exp (c * Real.log y) / |c|) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = Real.exp (c * Real.log y) * (2 * T) / |c| := by ring

/-- **Single-term contour shift across the pole** (paper Appendix B.1/B.3): for `a < 0 < c`,
`T > 0`, the vertical Perron integral at `c` equals the residue `2πi` plus the left vertical
integral at `a` plus the two horizontal segments. This is the exact finite identity underlying
the truncated Perron single-term evaluation. -/
theorem perronVert_shift_across_pole (y : ℝ) {a c : ℝ} (ha : a < 0) (hc : 0 < c)
    (T : ℝ) (hT : 0 < T) :
    perronVert y c T - (2 * π * I : ℂ) =
      perronVert y a T + perronHoriz y T a c - perronHoriz y (-T) a c := by
  have h := rectBoundary_perronKernel_eq_two_pi_I y ha hc hT
  have hrect : rectBoundary (perronKernel y) a c T =
      perronHoriz y (-T) a c - perronHoriz y T a c + perronVert y c T - perronVert y a T := by
    simp only [rectBoundary, perronVert, perronHoriz, Complex.ofReal_neg]
  rw [hrect] at h
  linear_combination h

/-- **Truncated Perron single-term error bound** (paper Appendix B.3): for `y > 0`, `y ≠ 1`,
`a < 0 < c`, `T > 0`, the vertical Perron integral at `c` differs from the residue `2πi` by at most
`y^a · 2T/|a| + 2·(y^c - y^a)/(log y · |T|)`. The first term is the left vertical segment (vanishing
as `a → -∞` when `y > 1`), the second is the pair of horizontal truncation segments. -/
theorem perronVert_truncation_error (y : ℝ) (hy0 : 0 < y) (hy1 : y ≠ 1) {a c : ℝ}
    (ha : a < 0) (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖perronVert y c T - (2 * π * I : ℂ)‖ ≤
      Real.exp (a * Real.log y) * (2 * T) / |a|
        + 2 * ((Real.exp (c * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |T|) := by
  have hab : a ≤ c := le_of_lt (ha.trans hc)
  have hvert := perronVert_norm_le y ha.ne hT.le
  have htop := perronHoriz_norm_le_explicit y hy0 hy1 hT.ne' hab
  have hbot := perronHoriz_norm_le_explicit y hy0 hy1 (neg_ne_zero.mpr hT.ne') hab
  rw [perronVert_shift_across_pole y ha hc T hT]
  calc ‖perronVert y a T + perronHoriz y T a c - perronHoriz y (-T) a c‖
      ≤ ‖perronVert y a T‖ + ‖perronHoriz y T a c‖ + ‖perronHoriz y (-T) a c‖ := by
        have h1 := norm_sub_le (perronVert y a T + perronHoriz y T a c) (perronHoriz y (-T) a c)
        have h2 := norm_add_le (perronVert y a T) (perronHoriz y T a c)
        linarith
    _ ≤ Real.exp (a * Real.log y) * (2 * T) / |a|
        + ((Real.exp (c * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |T|)
        + ((Real.exp (c * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |-T|) := by
        linarith [hvert, htop, hbot]
    _ = Real.exp (a * Real.log y) * (2 * T) / |a|
        + 2 * ((Real.exp (c * Real.log y) - Real.exp (a * Real.log y)) / Real.log y / |T|) := by
        rw [abs_neg]; ring

/-- **Truncated Perron single-term evaluation, `y > 1` case** (paper Appendix B.1/B.3):
for `y > 1`, `c > 0`, `T > 0`, shifting the left endpoint `a → -∞` kills the left vertical segment
(`y^a → 0`), leaving `‖∫_{c-iT}^{c+iT} y^s/s ds - 2πi‖ ≤ 2·y^c/(log y · T)`. Thus
`(1/2πi)∫_{c-iT}^{c+iT} y^s/s ds → 1` with explicit `O(y^c/(T log y))` truncation error. -/
theorem perronVert_truncation_y_gt_one (y : ℝ) (hy : 1 < y) {c : ℝ} (hc : 0 < c)
    {T : ℝ} (hT : 0 < T) :
    ‖perronVert y c T - (2 * π * I : ℂ)‖ ≤ 2 * (Real.exp (c * Real.log y) / Real.log y / T) := by
  set ly := Real.log y with hly_def
  have hly : 0 < ly := Real.log_pos hy
  have hy0 : 0 < y := by linarith
  set L := 2 * (Real.exp (c * ly) / ly / T) with hL
  have hE : Tendsto (fun a : ℝ => Real.exp (a * ly)) atBot (nhds 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_pos hly).mpr tendsto_id)
  have hbound : Tendsto (fun a : ℝ => Real.exp (a * ly) * (2 * T) + L) atBot (nhds L) := by
    have := (hE.mul_const (2 * T)).add (tendsto_const_nhds (x := L))
    simpa using this
  have hkey : ∀ᶠ a : ℝ in atBot,
      ‖perronVert y c T - (2 * π * I : ℂ)‖ ≤ Real.exp (a * ly) * (2 * T) + L := by
    filter_upwards [Iic_mem_atBot (-1)] with a ha
    have ha' : a ≤ -1 := ha
    have ha0 : a < 0 := by linarith
    have ha1 : 1 ≤ |a| := by rw [abs_of_nonpos (by linarith : a ≤ 0)]; linarith
    have hfin := perronVert_truncation_error y hy0 hy.ne' ha0 hc hT
    simp only [← hly_def] at hfin
    have h1 : Real.exp (a * ly) * (2 * T) / |a| ≤ Real.exp (a * ly) * (2 * T) :=
      div_le_self (by positivity) ha1
    have hstep : (Real.exp (c * ly) - Real.exp (a * ly)) / ly / T ≤ Real.exp (c * ly) / ly / T := by
      gcongr
      linarith [Real.exp_nonneg (a * ly)]
    have h2 : 2 * ((Real.exp (c * ly) - Real.exp (a * ly)) / ly / |T|) ≤ L := by
      rw [hL, abs_of_pos hT]
      linarith [hstep]
    linarith [hfin, h1, h2]
  exact ge_of_tendsto hbound hkey

/-- **Truncated Perron single-term evaluation, `y < 1` case** (paper Appendix B.1/B.3):
for `0 < y < 1`, `c > 0`, `T > 0`, shifting the right endpoint `B → +∞` crosses no pole and kills
the right vertical segment (`y^B → 0`), leaving `‖∫_{c-iT}^{c+iT} y^s/s ds‖ ≤ 2·y^c/(|log y|·T)`.
Thus `(1/2πi)∫_{c-iT}^{c+iT} y^s/s ds → 0` with explicit `O(y^c/(T|log y|))` truncation error. -/
theorem perronVert_truncation_y_lt_one (y : ℝ) (hy0 : 0 < y) (hy : y < 1) {c : ℝ} (hc : 0 < c)
    {T : ℝ} (hT : 0 < T) :
    ‖perronVert y c T‖ ≤ 2 * (Real.exp (c * Real.log y) / (-Real.log y) / T) := by
  set ly := Real.log y with hly_def
  have hly : ly < 0 := Real.log_neg hy0 hy
  have hy1 : y ≠ 1 := ne_of_lt hy
  set L := 2 * (Real.exp (c * ly) / (-ly) / T) with hL
  have hE : Tendsto (fun B : ℝ => Real.exp (B * ly)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_neg hly).mpr tendsto_id)
  have hbound : Tendsto (fun B : ℝ => Real.exp (B * ly) * (2 * T) + L) atTop (nhds L) := by
    have := (hE.mul_const (2 * T)).add (tendsto_const_nhds (x := L))
    simpa using this
  have hkey : ∀ᶠ B : ℝ in atTop, ‖perronVert y c T‖ ≤ Real.exp (B * ly) * (2 * T) + L := by
    filter_upwards [Ici_mem_atTop (max 1 c)] with B hB
    have hB1 : 1 ≤ B := le_trans (le_max_left 1 c) hB
    have hBc : c ≤ B := le_trans (le_max_right 1 c) hB
    have hBpos : 0 < B := by linarith
    have hB1' : 1 ≤ |B| := by rw [abs_of_nonneg (by linarith : 0 ≤ B)]; linarith
    have hshift := perronKernel_shift y hc hBc T
    have hvert := perronVert_norm_le y (ne_of_gt hBpos) hT.le
    have htop := perronHoriz_norm_le_explicit y hy0 hy1 hT.ne' hBc
    have hbot := perronHoriz_norm_le_explicit y hy0 hy1 (neg_ne_zero.mpr hT.ne') hBc
    simp only [← hly_def] at hvert htop hbot
    rw [abs_neg] at hbot
    have heq : perronVert y c T =
        perronVert y B T - perronHoriz y T c B + perronHoriz y (-T) c B := by
      linear_combination -hshift
    rw [heq]
    have htri : ‖perronVert y B T - perronHoriz y T c B + perronHoriz y (-T) c B‖
        ≤ ‖perronVert y B T‖ + ‖perronHoriz y T c B‖ + ‖perronHoriz y (-T) c B‖ := by
      have h1 := norm_add_le (perronVert y B T - perronHoriz y T c B) (perronHoriz y (-T) c B)
      have h2 := norm_sub_le (perronVert y B T) (perronHoriz y T c B)
      linarith
    have hv : Real.exp (B * ly) * (2 * T) / |B| ≤ Real.exp (B * ly) * (2 * T) :=
      div_le_self (by positivity) hB1'
    have hstep : (Real.exp (B * ly) - Real.exp (c * ly)) / ly / |T|
        ≤ Real.exp (c * ly) / (-ly) / T := by
      have hrewrite : (Real.exp (B * ly) - Real.exp (c * ly)) / ly
          = (Real.exp (c * ly) - Real.exp (B * ly)) / (-ly) := by ring
      rw [hrewrite, abs_of_pos hT]
      gcongr <;> linarith [Real.exp_nonneg (B * ly)]
    have h2 : 2 * ((Real.exp (B * ly) - Real.exp (c * ly)) / ly / |T|) ≤ L := by
      rw [hL]; linarith [hstep]
    linarith [htri, hvert, htop, hbot, hv, h2]
  exact ge_of_tendsto hbound hkey

/-- **Term-by-term linearity** (paper Appendix B.1 termwise interchange): the vertical Perron
integral of a finite Dirichlet-type sum `Σ_i a_i y_i^s` equals the sum of the single-term vertical
integrals `Σ_i a_i · perronVert y_i c T`. This is the legitimate finite interchange underlying the
truncated Perron formula (absolute convergence is automatic for a finite sum). -/
theorem perronVert_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (y : ι → ℝ) {c : ℝ} (hc : c ≠ 0)
    (T : ℝ) :
    I • ∫ t : ℝ in (-T)..T, (∑ i ∈ s, a i * perronNum (y i) (c + t * I)) / (c + t * I)
      = ∑ i ∈ s, a i * perronVert (y i) c T := by
  have hne : ∀ t : ℝ, (c : ℂ) + t * I ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; exact hc this
  have hker : ∀ i, Continuous (fun t : ℝ => perronKernel (y i) (c + t * I)) := by
    intro i
    simp only [perronKernel]
    exact ((continuous_perronNum (y i)).comp (by fun_prop)).div (by fun_prop) hne
  have hcont : ∀ i, Continuous (fun t : ℝ => a i * perronKernel (y i) (c + t * I)) :=
    fun i => continuous_const.mul (hker i)
  have hpoint : ∀ t : ℝ, (∑ i ∈ s, a i * perronNum (y i) (c + t * I)) / (c + t * I)
      = ∑ i ∈ s, a i * perronKernel (y i) (c + t * I) := by
    intro t
    simp only [perronKernel, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _; ring
  simp only [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont i).intervalIntegrable _ _)]
  simp only [perronVert, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul]
  ring

/-- **Unified single-term bound**: for `y > 0`, `y ≠ 1`, `c > 0`, `T > 0`,
`‖perronVert y c T - 2πi·1_{y>1}‖ ≤ 2·y^c/(|log y|·T)`, combining the `y > 1` (residue `1`) and
`y < 1` (residue `0`) cases. -/
theorem perronVert_truncation_unified (y : ℝ) (hy0 : 0 < y) (hy1 : y ≠ 1) {c : ℝ} (hc : 0 < c)
    {T : ℝ} (hT : 0 < T) :
    ‖perronVert y c T - (2 * π * I : ℂ) * (if 1 < y then (1 : ℂ) else 0)‖
      ≤ 2 * (Real.exp (c * Real.log y) / |Real.log y| / T) := by
  rcases lt_or_gt_of_ne hy1 with h | h
  · have habs : |Real.log y| = -Real.log y := abs_of_neg (Real.log_neg hy0 h)
    have hif : (if 1 < y then (1 : ℂ) else 0) = 0 := if_neg (by linarith)
    rw [hif, mul_zero, sub_zero, habs]
    exact perronVert_truncation_y_lt_one y hy0 h hc hT
  · have habs : |Real.log y| = Real.log y := abs_of_pos (Real.log_pos h)
    have hif : (if 1 < y then (1 : ℂ) else 0) = 1 := if_pos h
    rw [hif, mul_one, habs]
    exact perronVert_truncation_y_gt_one y h hc hT

/-- **General finite truncated Perron formula with explicit error** (paper Appendix B.1/B.3,
Theorem 18.5 engine): for a finite family of coefficients `a_i` and positive bases `y_i ≠ 1`,
`c > 0`, `T > 0`, the term-by-term vertical Perron sum differs from the residue pickup
`2πi · Σ_{y_i>1} a_i` by at most `Σ_i ‖a_i‖ · 2·y_i^c/(|log y_i|·T)`. -/
theorem perronVert_sum_truncation {ι : Type*} (s : Finset ι) (a : ι → ℂ) (y : ι → ℝ)
    (hy0 : ∀ i ∈ s, 0 < y i) (hy1 : ∀ i ∈ s, y i ≠ 1) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖∑ i ∈ s, a i * perronVert (y i) c T
        - (2 * π * I : ℂ) * ∑ i ∈ s.filter (fun i => 1 < y i), a i‖
      ≤ ∑ i ∈ s, ‖a i‖ * (2 * (Real.exp (c * Real.log (y i)) / |Real.log (y i)| / T)) := by
  have hind : ∑ i ∈ s, a i * (if 1 < y i then (1 : ℂ) else 0)
      = ∑ i ∈ s.filter (fun i => 1 < y i), a i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 1 < y i <;> simp [h]
  have hterm : ∑ i ∈ s, a i * ((2 * π * I : ℂ) * (if 1 < y i then (1 : ℂ) else 0))
      = (2 * π * I : ℂ) * ∑ i ∈ s.filter (fun i => 1 < y i), a i := by
    rw [← hind, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  have hdecomp : ∑ i ∈ s, a i * perronVert (y i) c T
      - (2 * π * I : ℂ) * ∑ i ∈ s.filter (fun i => 1 < y i), a i
      = ∑ i ∈ s, a i * (perronVert (y i) c T
          - (2 * π * I : ℂ) * (if 1 < y i then (1 : ℂ) else 0)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hterm]
  rw [hdecomp]
  calc ‖∑ i ∈ s, a i * (perronVert (y i) c T
        - (2 * π * I : ℂ) * (if 1 < y i then (1 : ℂ) else 0))‖
      ≤ ∑ i ∈ s, ‖a i * (perronVert (y i) c T
          - (2 * π * I : ℂ) * (if 1 < y i then (1 : ℂ) else 0))‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖a i‖ * ‖perronVert (y i) c T
          - (2 * π * I : ℂ) * (if 1 < y i then (1 : ℂ) else 0)‖ := by
        apply Finset.sum_congr rfl; intro i _; rw [norm_mul]
    _ ≤ ∑ i ∈ s, ‖a i‖ * (2 * (Real.exp (c * Real.log (y i)) / |Real.log (y i)| / T)) := by
        apply Finset.sum_le_sum; intro i hi
        exact mul_le_mul_of_nonneg_left
          (perronVert_truncation_unified (y i) (hy0 i hi) (hy1 i hi) hc hT) (norm_nonneg _)

/-- **Perron numerator scaling** (the Dirichlet-series ↔ Perron-kernel bridge): for `M, n > 0`,
`M^s · n^{-s} = (M/n)^s`, i.e. `perronNum M s * (n:ℂ)^(-s) = perronNum (M/n) s`. This turns a
Dirichlet polynomial `Σ a_n n^{-s}` times `M^s` into a sum of Perron numerators `(M/n)^s`. -/
lemma perronNum_mul_cpow_neg (M n : ℝ) (hM : 0 < M) (hn : 0 < n) (s : ℂ) :
    perronNum M s * (n : ℂ) ^ (-s) = perronNum (M / n) s := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (n : ℂ) ^ (-s) = Complex.exp (-s * (Real.log n : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hn', Complex.ofReal_log hn.le]
    congr 1; ring
  simp only [perronNum, h1, ← Complex.exp_add]
  congr 1
  have hlog : (Real.log (M / n) : ℂ) = (Real.log M : ℂ) - (Real.log n : ℂ) := by
    rw [Real.log_div hM.ne' hn.ne']; push_cast; ring
  rw [hlog]
  ring

/-- **Inversion-kernel bridge**: for `x > 0`, `x^{s-1} = x^s / x = perronNum x s / x`. This turns
the `Φ(s) = Σ κ(k)(N+k)^{s-1}` inversion kernel into Perron numerators weighted by `κ(k)/(N+k)`. -/
lemma perronNum_cpow_sub_one (x : ℝ) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (s - 1) = perronNum x s / (x : ℂ) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [perronNum_eq_cpow x hx, Complex.cpow_sub s 1 hx', Complex.cpow_one]

/-- **Residue pickup at a real pole** (contour-shift building block): for a real `r` straddled by
the rectangle (`a < r < b`), `rectBoundary (fun s => 1/(s-r)) a b T = 2πi`. This generalises
`rectBoundary_inv_eq_two_pi_I` (pole at `0`) by translating the contour, and is the residue
pickup at the real poles `s = 1, 2` of `tildeD31` used in the Theorem 18.5/19.5 synthesis. -/
lemma rectBoundary_inv_sub_real_eq_two_pi_I (r : ℝ) {a b T : ℝ}
    (ha : a < r) (hb : r < b) (hT : 0 < T) :
    rectBoundary (fun s => 1 / (s - (r : ℂ))) a b T = (2 * π * I : ℂ) := by
  have hbot : (∫ x : ℝ in a..b, 1 / ((x + (-T) * I) - (r : ℂ)))
      = ∫ x : ℝ in (a - r)..(b - r), 1 / (x + (-T) * I) := by
    have h : (fun x : ℝ => 1 / ((x + (-T) * I) - (r : ℂ)))
        = (fun x : ℝ => (fun u : ℝ => 1 / (u + (-T) * I)) (x - r)) := by
      funext x
      show (1 : ℂ) / ((x + (-T) * I) - (r : ℂ)) = 1 / (((x - r) : ℝ) + (-T) * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 / (u + (-T) * I)) r]
  have htop : (∫ x : ℝ in a..b, 1 / ((x + T * I) - (r : ℂ)))
      = ∫ x : ℝ in (a - r)..(b - r), 1 / (x + T * I) := by
    have h : (fun x : ℝ => 1 / ((x + T * I) - (r : ℂ)))
        = (fun x : ℝ => (fun u : ℝ => 1 / (u + T * I)) (x - r)) := by
      funext x
      show (1 : ℂ) / ((x + T * I) - (r : ℂ)) = 1 / (((x - r) : ℝ) + T * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 / (u + T * I)) r]
  have hvb : (∫ t : ℝ in (-T)..T, 1 / ((b + t * I) - (r : ℂ)))
      = ∫ t : ℝ in (-T)..T, 1 / (((b - r) : ℝ) + t * I) := by
    apply intervalIntegral.integral_congr; intro t _
    dsimp only; congr 1; push_cast; ring
  have hva : (∫ t : ℝ in (-T)..T, 1 / ((a + t * I) - (r : ℂ)))
      = ∫ t : ℝ in (-T)..T, 1 / (((a - r) : ℝ) + t * I) := by
    apply intervalIntegral.integral_congr; intro t _
    dsimp only; congr 1; push_cast; ring
  have hshift : rectBoundary (fun s => 1 / (s - (r : ℂ))) a b T
      = rectBoundary (fun s => 1 / s) (a - r) (b - r) T := by
    simp only [rectBoundary]
    rw [hbot, htop, hvb, hva]
  rw [hshift]
  exact rectBoundary_inv_eq_two_pi_I (by linarith) (by linarith) hT

/-- The CCW boundary integral of `f` over the rectangle `[a,b] × [T₁,T₂]` with **arbitrary**
bottom/top heights `T₁ ≤ T₂` (generalising `rectBoundary`, which uses the symmetric `[-T,T]`). -/
def rectBoundaryAsym (f : ℂ → ℂ) (a b T₁ T₂ : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + T₁ * I)) - (∫ x : ℝ in a..b, f (x + T₂ * I)) +
    I • (∫ t : ℝ in T₁..T₂, f (b + t * I)) - I • (∫ t : ℝ in T₁..T₂, f (a + t * I))

/-- The symmetric `rectBoundary` is the special case `T₁ = -T`, `T₂ = T` of `rectBoundaryAsym`. -/
lemma rectBoundaryAsym_neg_symm (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundaryAsym f a b (-T) T = rectBoundary f a b T := by
  simp only [rectBoundaryAsym, rectBoundary, Complex.ofReal_neg]

/-- Rectangle Cauchy-Goursat with arbitrary heights: if `f` is continuous on the closed rectangle
`[a,b] × [T₁,T₂]` and holomorphic off a countable set in its interior, the boundary integral vanishes. -/
theorem rectBoundaryAsym_eq_zero_off_countable (f : ℂ → ℂ) (a b T₁ T₂ : ℝ) (s : Set ℂ)
    (hs : s.Countable) (Hc : ContinuousOn f ([[a, b]] ×ℂ [[T₁, T₂]]))
    (Hd : ∀ x ∈ Ioo (min a b) (max a b) ×ℂ Ioo (min T₁ T₂) (max T₁ T₂) \ s,
      DifferentiableAt ℂ f x) :
    rectBoundaryAsym f a b T₁ T₂ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    f (a + T₁ * I) (b + T₂ * I) s hs (by simpa using Hc) (by simpa using Hd)
  simp only [rectBoundaryAsym, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_neg, mul_zero, mul_one,
    sub_zero, zero_sub, add_zero, zero_add, smul_eq_mul] at h ⊢
  linear_combination h

/-- `1/s` is holomorphic on any rectangle avoiding the origin. -/
lemma differentiableOn_inv_of_zero_not_mem {a b T₁ T₂ : ℝ}
    (h0 : (0 : ℂ) ∉ ([[a, b]] ×ℂ [[T₁, T₂]])) :
    DifferentiableOn ℂ (fun s => 1 / s) ([[a, b]] ×ℂ [[T₁, T₂]]) := by
  apply DifferentiableOn.div (differentiableOn_const _) (differentiableOn_id)
  intro x hx
  exact fun h => h0 (by simpa [h] using hx)

/-- The boundary integral of `1/s` vanishes on any rectangle avoiding the origin (Cauchy-Goursat). -/
lemma rectBoundaryAsym_inv_eq_zero {a b T₁ T₂ : ℝ}
    (h0 : (0 : ℂ) ∉ ([[a, b]] ×ℂ [[T₁, T₂]])) :
    rectBoundaryAsym (fun s => 1 / s) a b T₁ T₂ = 0 := by
  have hcont : ContinuousOn (fun s : ℂ => 1 / s) ([[a, b]] ×ℂ [[T₁, T₂]]) := by
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro x hx
    show x ≠ 0
    intro h
    exact h0 (by rw [h] at hx; exact hx)
  have hdiff : ∀ x ∈ Ioo (min a b) (max a b) ×ℂ Ioo (min T₁ T₂) (max T₁ T₂) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun s => 1 / s) x := by
    intro x hx
    have hx' : x ∈ ([[a, b]] ×ℂ [[T₁, T₂]]) :=
      ⟨Set.Ioo_subset_Icc_self hx.1.1, Set.Ioo_subset_Icc_self hx.1.2⟩
    have hx0 : x ≠ 0 := fun h => h0 (by rw [h] at hx'; exact hx')
    exact (differentiableAt_const (1 : ℂ)).div differentiableAt_id hx0
  exact rectBoundaryAsym_eq_zero_off_countable _ a b T₁ T₂ ∅ Set.countable_empty hcont hdiff

/-- **Asymmetric rectangle winding integral = 2πi**: for `a < 0 < b` and `T₁ < 0 < T₂`, the CCW
boundary integral of `1/s` over `[a,b] × [T₁,T₂]` equals `2πi`. Proved by inserting a symmetric
rectangle `[-T',T']` (`T' = min(-T₁,T₂)`) and applying Cauchy-Goursat to the two pole-free strips;
this generalises `rectBoundary_inv_eq_two_pi_I` to arbitrary heights, the engine for picking up
**complex** poles (the zero-poles `s = 1+ρ` of Theorem 19.3). -/
theorem rectBoundaryAsym_inv_eq_two_pi_I {a b T₁ T₂ : ℝ}
    (ha : a < 0) (hb : 0 < b) (h1 : T₁ < 0) (h2 : 0 < T₂) :
    rectBoundaryAsym (fun s => 1 / s) a b T₁ T₂ = (2 * π * I : ℂ) := by
  set T' := min (-T₁) T₂ with hT'def
  have hT'pos : 0 < T' := by rw [hT'def]; exact lt_min (by linarith) h2
  have hT'le1 : T' ≤ -T₁ := by rw [hT'def]; exact min_le_left _ _
  have hT'le2 : T' ≤ T₂ := by rw [hT'def]; exact min_le_right _ _
  have hca : Continuous (fun t : ℝ => (1 : ℂ) / ((a : ℂ) + t * I)) :=
    continuous_const.div (by fun_prop)
      (fun t h => by have := congrArg Complex.re h; simp at this; exact ha.ne this)
  have hcb : Continuous (fun t : ℝ => (1 : ℂ) / ((b : ℂ) + t * I)) :=
    continuous_const.div (by fun_prop)
      (fun t h => by have := congrArg Complex.re h; simp at this; exact hb.ne' this)
  have hsa : ∫ t : ℝ in T₁..T₂, (1 : ℂ) / ((a : ℂ) + t * I)
      = (∫ t : ℝ in T₁..(-T'), (1 : ℂ) / ((a : ℂ) + t * I))
        + (∫ t : ℝ in (-T')..T', (1 : ℂ) / ((a : ℂ) + t * I))
        + (∫ t : ℝ in T'..T₂, (1 : ℂ) / ((a : ℂ) + t * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hca.intervalIntegrable T₁ T') (hca.intervalIntegrable T' T₂),
        ← intervalIntegral.integral_add_adjacent_intervals
        (hca.intervalIntegrable T₁ (-T')) (hca.intervalIntegrable (-T') T')]
  have hsb : ∫ t : ℝ in T₁..T₂, (1 : ℂ) / ((b : ℂ) + t * I)
      = (∫ t : ℝ in T₁..(-T'), (1 : ℂ) / ((b : ℂ) + t * I))
        + (∫ t : ℝ in (-T')..T', (1 : ℂ) / ((b : ℂ) + t * I))
        + (∫ t : ℝ in T'..T₂, (1 : ℂ) / ((b : ℂ) + t * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcb.intervalIntegrable T₁ T') (hcb.intervalIntegrable T' T₂),
        ← intervalIntegral.integral_add_adjacent_intervals
        (hcb.intervalIntegrable T₁ (-T')) (hcb.intervalIntegrable (-T') T')]
  have hdecomp : rectBoundaryAsym (fun s => 1 / s) a b T₁ T₂
      = rectBoundaryAsym (fun s => 1 / s) a b T₁ (-T')
        + rectBoundaryAsym (fun s => 1 / s) a b (-T') T'
        + rectBoundaryAsym (fun s => 1 / s) a b T' T₂ := by
    simp only [rectBoundaryAsym, smul_eq_mul]
    rw [hsa, hsb]
    ring
  have hbot : rectBoundaryAsym (fun s => 1 / s) a b T₁ (-T') = 0 := by
    apply rectBoundaryAsym_inv_eq_zero
    intro h
    have hh : (0 : ℝ) ∈ uIcc T₁ (-T') := by simpa using h.2
    rw [Set.uIcc_of_le (by linarith : T₁ ≤ -T')] at hh
    linarith [hh.2]
  have htop : rectBoundaryAsym (fun s => 1 / s) a b T' T₂ = 0 := by
    apply rectBoundaryAsym_inv_eq_zero
    intro h
    have hh : (0 : ℝ) ∈ uIcc T' T₂ := by simpa using h.2
    rw [Set.uIcc_of_le (by linarith : T' ≤ T₂)] at hh
    linarith [hh.1]
  have hmid : rectBoundaryAsym (fun s => 1 / s) a b (-T') T'
      = rectBoundary (fun s => 1 / s) a b T' := rectBoundaryAsym_neg_symm _ a b T'
  rw [hdecomp, hbot, htop, hmid, zero_add, add_zero]
  exact rectBoundary_inv_eq_two_pi_I ha hb hT'pos

/-- **Residue pickup at a complex pole** (the zero-pole engine of Theorem 19.3 Step 1): for a
complex `w` straddled by the rectangle (`a < w.re < b`, `-T < w.im < T`),
`rectBoundary (fun s => 1/(s-w)) a b T = 2πi`. Translating the contour by `w` reduces it to the
asymmetric rectangle winding integral around `0`. This generalises the real-pole pickup
`rectBoundary_inv_sub_real_eq_two_pi_I` to the **complex** zero-poles `s = 1+ρ` of `tildeD31`. -/
theorem rectBoundary_inv_sub_complex_eq_two_pi_I (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => 1 / (s - w)) a b T = (2 * π * I : ℂ) := by
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
  have hbot : (∫ x : ℝ in a..b, 1 / ((x + (-T) * I) - w))
      = ∫ x : ℝ in (a - w.re)..(b - w.re), 1 / (x + (-T - w.im) * I) := by
    have h : (fun x : ℝ => 1 / ((x + (-T) * I) - w))
        = (fun x : ℝ => (fun u : ℝ => 1 / (u + (-T - w.im) * I)) (x - w.re)) := by
      funext x; conv_lhs => rw [hw]
      show (1 : ℂ) / ((x + (-T) * I) - ((w.re : ℂ) + (w.im : ℂ) * I))
        = 1 / (((x - w.re) : ℝ) + (-T - w.im) * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 / (u + (-T - w.im) * I)) w.re]
  have htop : (∫ x : ℝ in a..b, 1 / ((x + T * I) - w))
      = ∫ x : ℝ in (a - w.re)..(b - w.re), 1 / (x + (T - w.im) * I) := by
    have h : (fun x : ℝ => 1 / ((x + T * I) - w))
        = (fun x : ℝ => (fun u : ℝ => 1 / (u + (T - w.im) * I)) (x - w.re)) := by
      funext x; conv_lhs => rw [hw]
      show (1 : ℂ) / ((x + T * I) - ((w.re : ℂ) + (w.im : ℂ) * I))
        = 1 / (((x - w.re) : ℝ) + (T - w.im) * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 / (u + (T - w.im) * I)) w.re]
  have hvb : (∫ t : ℝ in (-T)..T, 1 / ((b + t * I) - w))
      = ∫ t : ℝ in (-T - w.im)..(T - w.im), 1 / (((b - w.re) : ℝ) + t * I) := by
    have h : (fun t : ℝ => 1 / ((b + t * I) - w))
        = (fun t : ℝ => (fun u : ℝ => 1 / (((b - w.re) : ℝ) + u * I)) (t - w.im)) := by
      funext t; conv_lhs => rw [hw]
      show (1 : ℂ) / ((b + t * I) - ((w.re : ℂ) + (w.im : ℂ) * I))
        = 1 / (((b - w.re) : ℝ) + ((t - w.im) : ℝ) * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / (((b - w.re) : ℝ) + u * I)) w.im]
  have hva : (∫ t : ℝ in (-T)..T, 1 / ((a + t * I) - w))
      = ∫ t : ℝ in (-T - w.im)..(T - w.im), 1 / (((a - w.re) : ℝ) + t * I) := by
    have h : (fun t : ℝ => 1 / ((a + t * I) - w))
        = (fun t : ℝ => (fun u : ℝ => 1 / (((a - w.re) : ℝ) + u * I)) (t - w.im)) := by
      funext t; conv_lhs => rw [hw]
      show (1 : ℂ) / ((a + t * I) - ((w.re : ℂ) + (w.im : ℂ) * I))
        = 1 / (((a - w.re) : ℝ) + ((t - w.im) : ℝ) * I)
      congr 1; push_cast; ring
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / (((a - w.re) : ℝ) + u * I)) w.im]
  have hshift : rectBoundary (fun s => 1 / (s - w)) a b T
      = rectBoundaryAsym (fun s => 1 / s) (a - w.re) (b - w.re) (-T - w.im) (T - w.im) := by
    simp only [rectBoundary, rectBoundaryAsym, smul_eq_mul]
    rw [hbot, htop, hvb, hva]
    push_cast
    ring
  rw [hshift]
  exact rectBoundaryAsym_inv_eq_two_pi_I (by linarith) (by linarith) (by linarith) (by linarith)

/-- **The pure double pole winds to zero**: for `w` straddled by the rectangle,
`rectBoundary (fun s => 1/(s-w)²) a b T = 0`. The function has the single-valued primitive
`G(s) = -1/(s-w)` on `ℂ\{w}`; the four edge integrals telescope to zero by the fundamental theorem
of calculus. This is the `n=1` case of the Cauchy derivative formula (residue of a double pole of
`1/(s-w)²` is `0`). -/
lemma rectBoundary_inv_sub_sq_eq_zero (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => 1 / (s - w) ^ 2) a b T = 0 := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  set G : ℂ → ℂ := fun s => -(s - w)⁻¹ with hG
  have hFb : ∀ x : ℝ, HasDerivAt (fun x : ℝ => G ((x : ℂ) + (-T) * I))
      (1 / ((x : ℂ) + (-T) * I - w) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℂ => s + (-T) * I - w) 1 (x : ℂ) :=
      ((hasDerivAt_id' (x := (x : ℂ))).add_const ((-T) * I)).sub_const w
    have h2 := (h1.inv (sub_ne_zero.mpr (hne_bot x))).neg
    simpa [hG, neg_div] using h2.comp_ofReal
  have hFt : ∀ x : ℝ, HasDerivAt (fun x : ℝ => G ((x : ℂ) + T * I))
      (1 / ((x : ℂ) + T * I - w) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℂ => s + T * I - w) 1 (x : ℂ) :=
      ((hasDerivAt_id' (x := (x : ℂ))).add_const (T * I)).sub_const w
    have h2 := (h1.inv (sub_ne_zero.mpr (hne_top x))).neg
    simpa [hG, neg_div] using h2.comp_ofReal
  have hFr : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G ((b : ℂ) + t * I))
      (I / ((b : ℂ) + t * I - w) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℂ => (b : ℂ) + s * I - w) (1 * I) (t : ℂ) :=
      (((hasDerivAt_id' (x := (t : ℂ))).mul_const I).const_add (b : ℂ)).sub_const w
    have h2 := (h1.inv (sub_ne_zero.mpr (hne_right t))).neg
    simpa [hG, neg_div] using h2.comp_ofReal
  have hFl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G ((a : ℂ) + t * I))
      (I / ((a : ℂ) + t * I - w) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℂ => (a : ℂ) + s * I - w) (1 * I) (t : ℂ) :=
      (((hasDerivAt_id' (x := (t : ℂ))).mul_const I).const_add (a : ℂ)).sub_const w
    have h2 := (h1.inv (sub_ne_zero.mpr (hne_left t))).neg
    simpa [hG, neg_div] using h2.comp_ofReal
  have hIb : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + (-T) * I - w) ^ 2) volume a b :=
    (continuous_const.div (by fun_prop)
      (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_bot x)))).intervalIntegrable a b
  have hIt : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + T * I - w) ^ 2) volume a b :=
    (continuous_const.div (by fun_prop)
      (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_top x)))).intervalIntegrable a b
  have hIr : IntervalIntegrable (fun t : ℝ => I / ((b : ℂ) + t * I - w) ^ 2) volume (-T) T :=
    (continuous_const.div (by fun_prop)
      (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_right t)))).intervalIntegrable (-T) T
  have hIl : IntervalIntegrable (fun t : ℝ => I / ((a : ℂ) + t * I - w) ^ 2) volume (-T) T :=
    (continuous_const.div (by fun_prop)
      (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_left t)))).intervalIntegrable (-T) T
  have hbot : (∫ x : ℝ in a..b, 1 / ((x : ℂ) + (-T) * I - w) ^ 2)
      = G ((b : ℂ) + (-T) * I) - G ((a : ℂ) + (-T) * I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFb x) hIb
  have htop : (∫ x : ℝ in a..b, 1 / ((x : ℂ) + T * I - w) ^ 2)
      = G ((b : ℂ) + T * I) - G ((a : ℂ) + T * I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFt x) hIt
  have hright : I * (∫ t : ℝ in (-T)..T, 1 / ((b : ℂ) + t * I - w) ^ 2)
      = G ((b : ℂ) + T * I) - G ((b : ℂ) + (-T) * I) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFr t) hIr
    rw [← intervalIntegral.integral_const_mul]
    rw [show (fun t : ℝ => I * (1 / ((b : ℂ) + t * I - w) ^ 2))
        = (fun t : ℝ => I / ((b : ℂ) + t * I - w) ^ 2) from by funext t; ring]
    simpa only [Complex.ofReal_neg] using hftc
  have hleft : I * (∫ t : ℝ in (-T)..T, 1 / ((a : ℂ) + t * I - w) ^ 2)
      = G ((a : ℂ) + T * I) - G ((a : ℂ) + (-T) * I) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFl t) hIl
    rw [← intervalIntegral.integral_const_mul]
    rw [show (fun t : ℝ => I * (1 / ((a : ℂ) + t * I - w) ^ 2))
        = (fun t : ℝ => I / ((a : ℂ) + t * I - w) ^ 2) from by funext t; ring]
    simpa only [Complex.ofReal_neg] using hftc
  simp only [rectBoundary, smul_eq_mul]
  rw [hbot, htop, hright, hleft]
  ring

/-- `rectBoundary` commutes with scalar multiplication. -/
lemma rectBoundary_smul (c : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundary (fun s => c • f s) a b T = c • rectBoundary f a b T := by
  simp only [rectBoundary, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- Pointwise simple-pole decomposition: `f s/(s-w) = dslope f w s + f w/(s-w)` for `s ≠ w`,
where `dslope f w s = (f s - f w)/(s-w)` has a removable singularity at `w`. -/
lemma div_sub_eq_dslope_add (f : ℂ → ℂ) (w : ℂ) {s : ℂ} (hs : s ≠ w) :
    f s / (s - w) = dslope f w s + f w / (s - w) := by
  have hd : dslope f w s = (f s - f w) / (s - w) := by
    rw [dslope_of_ne _ hs, slope, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hd, ← add_div, sub_add_cancel]

/-- The difference quotient `dslope f w` of an entire `f` has a removable singularity at `w`, so it
is continuous on the closed rectangle and holomorphic off `{w}`; its boundary integral vanishes. -/
lemma rectBoundary_dslope_eq_zero (f : ℂ → ℂ) (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T)
    (hf : Differentiable ℂ f) :
    rectBoundary (dslope f w) a b T = 0 := by
  have hab : a ≤ b := le_of_lt (ha.trans hb)
  have hTle : -T ≤ T := by linarith
  have hnhds : ([[a, b]] ×ℂ [[-T, T]] : Set ℂ) ∈ 𝓝 w := by
    rw [uIcc_of_le hab, uIcc_of_le hTle]
    refine mem_nhds_iff.mpr ⟨Ioo a b ×ℂ Ioo (-T) T, ?_, isOpen_Ioo.reProdIm isOpen_Ioo, ?_⟩
    · intro z hz; exact ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩
    · exact ⟨⟨ha, hb⟩, ⟨hT1, hT2⟩⟩
  have hds : Continuous (dslope f w) := by
    rw [← continuousOn_univ, continuousOn_dslope (by simp)]
    exact ⟨hf.continuous.continuousOn, hf w⟩
  apply rectBoundary_eq_zero_off_countable _ a b T {w} (countable_singleton w)
  · exact hds.continuousOn
  · intro x hx
    have hxw : x ≠ w := fun h => hx.2 (Set.mem_singleton_iff.mpr h)
    rw [differentiableAt_dslope_of_ne hxw]
    exact hf x

/-- **Rectangle Cauchy integral formula / residue pickup** (paper Theorem 19.3 Step 1 engine):
for an entire `f` and a complex `w` straddled by the rectangle (`a < w.re < b`, `-T < w.im < T`),
`rectBoundary (fun s => f s/(s-w)) a b T = 2πi · f w`. The holomorphic difference quotient
contributes nothing, leaving `f w` times the canonical winding integral. Applied to the entire
kernel `Φ` this gives `Res_{s=1+ρ}[tildeD31·Φ] = (m_ρ/(Lρ))·Φ(1+ρ)`, the summand of `R1`. -/
theorem rectBoundary_div_sub_eq_two_pi_I_mul (f : ℂ → ℂ) (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T)
    (hf : Differentiable ℂ f) :
    rectBoundary (fun s => f s / (s - w)) a b T = (2 * π * I : ℂ) * f w := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hds : Continuous (dslope f w) := by
    rw [← continuousOn_univ, continuousOn_dslope (by simp)]
    exact ⟨hf.continuous.continuousOn, hf w⟩
  have hcong : rectBoundary (fun s => f s / (s - w)) a b T
      = rectBoundary (fun s => dslope f w s + f w / (s - w)) a b T := by
    apply rectBoundary_congr
    · intro x _; exact div_sub_eq_dslope_add f w (hne_bot x)
    · intro x _; exact div_sub_eq_dslope_add f w (hne_top x)
    · intro t _; exact div_sub_eq_dslope_add f w (hne_right t)
    · intro t _; exact div_sub_eq_dslope_add f w (hne_left t)
  have hfw_bot : Continuous (fun x : ℝ => f w / ((x : ℂ) + (-T) * I - w)) :=
    continuous_const.div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_bot x))
  have hfw_top : Continuous (fun x : ℝ => f w / ((x : ℂ) + T * I - w)) :=
    continuous_const.div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_top x))
  have hfw_right : Continuous (fun t : ℝ => f w / ((b : ℂ) + t * I - w)) :=
    continuous_const.div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_right t))
  have hfw_left : Continuous (fun t : ℝ => f w / ((a : ℂ) + t * I - w)) :=
    continuous_const.div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_left t))
  rw [hcong, show (fun s => dslope f w s + f w / (s - w))
      = (dslope f w + fun s => f w / (s - w)) from rfl]
  rw [rectBoundary_add (dslope f w) (fun s => f w / (s - w)) a b T
    ((hds.comp (by fun_prop)).intervalIntegrable a b)
    ((hds.comp (by fun_prop)).intervalIntegrable a b)
    ((hds.comp (by fun_prop)).intervalIntegrable (-T) T)
    ((hds.comp (by fun_prop)).intervalIntegrable (-T) T)
    (hfw_bot.intervalIntegrable a b) (hfw_top.intervalIntegrable a b)
    (hfw_right.intervalIntegrable (-T) T) (hfw_left.intervalIntegrable (-T) T),
    rectBoundary_dslope_eq_zero f w ha hb hT1 hT2 hf, zero_add]
  have hsmul : (fun s => f w / (s - w)) = (fun s => f w • (1 / (s - w))) := by
    funext s; rw [smul_eq_mul]; ring
  rw [hsmul, rectBoundary_smul, rectBoundary_inv_sub_complex_eq_two_pi_I w ha hb hT1 hT2,
    smul_eq_mul]
  ring

/-- Pointwise double-pole decomposition: `f s/(s-w)² = dslope f w s/(s-w) + f w/(s-w)²` for `s ≠ w`.
The first term has only a simple pole (with entire numerator `dslope f w`); the second is the pure
double pole `f w/(s-w)²` whose boundary integral vanishes. -/
lemma div_sub_sq_eq_dslope_add (f : ℂ → ℂ) (w : ℂ) {s : ℂ} (hs : s ≠ w) :
    f s / (s - w) ^ 2 = dslope f w s / (s - w) + f w / (s - w) ^ 2 := by
  have hd : dslope f w s = (f s - f w) / (s - w) := by
    rw [dslope_of_ne _ hs, slope, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hd, div_div, ← pow_two, ← add_div, sub_add_cancel]

/-- **Rectangle Cauchy derivative formula / second-order residue pickup**: for an entire `f` and a
complex `w` straddled by the rectangle, `rectBoundary (fun s => f s/(s-w)²) a b T = 2πi · deriv f w`.
The double-pole kernel splits into a simple pole with entire numerator `dslope f w` (picked up by the
first-order engine, giving `2πi · dslope f w w = 2πi · deriv f w`) plus the pure double pole
`f w/(s-w)²` whose boundary integral is zero. This evaluates `Res_{s=2}` and `Res_{s=1}` of the
double-pole layers of `tildeD31·Φ`. -/
theorem rectBoundary_div_sub_sq_eq_two_pi_I_mul_deriv (f : ℂ → ℂ) (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T)
    (hf : Differentiable ℂ f) :
    rectBoundary (fun s => f s / (s - w) ^ 2) a b T = (2 * π * I : ℂ) * deriv f w := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hds_diff : Differentiable ℂ (dslope f w) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (s := Set.univ) univ_mem,
      differentiableOn_univ]
    exact hf
  have hds : Continuous (dslope f w) := hds_diff.continuous
  have hg_bot : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + (-T) * I) / ((x : ℂ) + (-T) * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_bot x))
  have hg_top : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + T * I) / ((x : ℂ) + T * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_top x))
  have hg_right : Continuous (fun t : ℝ => dslope f w ((b : ℂ) + t * I) / ((b : ℂ) + t * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_right t))
  have hg_left : Continuous (fun t : ℝ => dslope f w ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_left t))
  have hfw_bot : Continuous (fun x : ℝ => f w / ((x : ℂ) + (-T) * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_bot x)))
  have hfw_top : Continuous (fun x : ℝ => f w / ((x : ℂ) + T * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_top x)))
  have hfw_right : Continuous (fun t : ℝ => f w / ((b : ℂ) + t * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_right t)))
  have hfw_left : Continuous (fun t : ℝ => f w / ((a : ℂ) + t * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_left t)))
  have hcong : rectBoundary (fun s => f s / (s - w) ^ 2) a b T
      = rectBoundary (fun s => dslope f w s / (s - w) + f w / (s - w) ^ 2) a b T := by
    apply rectBoundary_congr
    · intro x _; exact div_sub_sq_eq_dslope_add f w (hne_bot x)
    · intro x _; exact div_sub_sq_eq_dslope_add f w (hne_top x)
    · intro t _; exact div_sub_sq_eq_dslope_add f w (hne_right t)
    · intro t _; exact div_sub_sq_eq_dslope_add f w (hne_left t)
  rw [hcong, show (fun s => dslope f w s / (s - w) + f w / (s - w) ^ 2)
      = ((fun s => dslope f w s / (s - w)) + (fun s => f w / (s - w) ^ 2)) from rfl]
  rw [rectBoundary_add (fun s => dslope f w s / (s - w)) (fun s => f w / (s - w) ^ 2) a b T
    (hg_bot.intervalIntegrable a b) (hg_top.intervalIntegrable a b)
    (hg_right.intervalIntegrable (-T) T) (hg_left.intervalIntegrable (-T) T)
    (hfw_bot.intervalIntegrable a b) (hfw_top.intervalIntegrable a b)
    (hfw_right.intervalIntegrable (-T) T) (hfw_left.intervalIntegrable (-T) T)]
  rw [rectBoundary_div_sub_eq_two_pi_I_mul (dslope f w) w ha hb hT1 hT2 hds_diff, dslope_same]
  have hsmul : (fun s => f w / (s - w) ^ 2) = (fun s => f w • (1 / (s - w) ^ 2)) := by
    funext s; rw [smul_eq_mul]; ring
  rw [hsmul, rectBoundary_smul, rectBoundary_inv_sub_sq_eq_zero w ha hb hT1 hT2, smul_zero, add_zero]

/-- The half-value endpoint weight in Perron's formula: `1` above the endpoint, `1/2` at it,
and `0` below it. -/
def perronEndpointWeight (y : ℝ) : ℂ :=
  if 1 < y then 1 else if y = 1 then 1 / 2 else 0

/-- The explicit endpoint-aware single-term truncation error. -/
def perronEndpointError (c T y : ℝ) : ℝ :=
  if y = 1 then 2 * Real.arctan (c / T)
  else 2 * (Real.exp (c * Real.log y) / |Real.log y| / T)

/-- At the endpoint `y = 1`, the truncated Perron integral is exactly
`2·arctan(T/c)·I`; hence its normalized limit is `1/2`. -/
theorem perronVert_one (c T : ℝ) (hc : c ≠ 0) :
    perronVert 1 c T = (2 * Real.arctan (T / c) : ℝ) * I := by
  simp only [perronVert, perronKernel, perronNum, Real.log_one, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_div]
  simp only [← one_div]
  rw [integral_one_div_add_mul_I_symm c hc T]
  push_cast
  ring

/-- Exact endpoint error: for `c > 0` and `T > 0`, the endpoint Perron integral differs from
`π·I` by `2·arctan(c/T)`, which tends to zero as `T → ∞`. -/
theorem perronVert_one_error {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖perronVert 1 c T - (π : ℂ) * I‖ = 2 * Real.arctan (c / T) := by
  have hcT : 0 < c / T := div_pos hc hT
  have hinv : Real.arctan (T / c) = π / 2 - Real.arctan (c / T) := by
    rw [show T / c = (c / T)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos hcT]
  rw [perronVert_one c T hc.ne']
  have heq : (2 * Real.arctan (T / c) : ℝ) * I - (π : ℂ) * I
      = ((2 * Real.arctan (T / c) - π : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnonneg : 0 ≤ 2 * Real.arctan (c / T) := by
    have := Real.arctan_nonneg.mpr hcT.le
    linarith
  rw [show 2 * Real.arctan (T / c) - π = -(2 * Real.arctan (c / T)) by linarith [hinv],
    abs_neg, abs_of_nonneg hnonneg]

/-- Endpoint-aware single-term Perron estimate, including the half-value contribution at `y = 1`. -/
theorem perronVert_truncation_endpoint (y : ℝ) (hy : 0 < y) {c : ℝ} (hc : 0 < c)
    {T : ℝ} (hT : 0 < T) :
    ‖perronVert y c T - (2 * π * I : ℂ) * perronEndpointWeight y‖
      ≤ perronEndpointError c T y := by
  rcases lt_trichotomy y 1 with hlt | heq | hgt
  · have hy1 : y ≠ 1 := ne_of_lt hlt
    have hw : perronEndpointWeight y = 0 := by
      simp [perronEndpointWeight, not_lt.mpr hlt.le, hy1]
    have he : perronEndpointError c T y =
        2 * (Real.exp (c * Real.log y) / |Real.log y| / T) := by simp [perronEndpointError, hy1]
    rw [hw, mul_zero, sub_zero, he]
    have h := perronVert_truncation_unified y hy hy1 hc hT
    have hif : (if 1 < y then (1 : ℂ) else 0) = 0 := if_neg (not_lt.mpr hlt.le)
    rw [hif, mul_zero, sub_zero] at h
    simpa [abs_of_neg (Real.log_neg hy hlt)] using h
  · subst y
    have hw : perronEndpointWeight 1 = 1 / 2 := by simp [perronEndpointWeight]
    have he : perronEndpointError c T 1 = 2 * Real.arctan (c / T) := by simp [perronEndpointError]
    rw [hw, he]
    have hhalf : (2 * π * I : ℂ) * (1 / 2 : ℂ) = (π : ℂ) * I := by ring
    rw [hhalf]
    exact (perronVert_one_error hc hT).le
  · have hy1 : y ≠ 1 := ne_of_gt hgt
    have hw : perronEndpointWeight y = 1 := by simp [perronEndpointWeight, hgt]
    have he : perronEndpointError c T y =
        2 * (Real.exp (c * Real.log y) / |Real.log y| / T) := by simp [perronEndpointError, hy1]
    rw [hw, mul_one, he]
    have h := perronVert_truncation_unified y hy hy1 hc hT
    have hif : (if 1 < y then (1 : ℂ) else 0) = 1 := if_pos hgt
    rw [hif, mul_one] at h
    simpa [abs_of_pos (Real.log_pos hgt)] using h

/-- Finite endpoint-aware truncated Perron formula (paper Appendix B.3): the residue pickup uses
weight `1`, `1/2`, or `0` according as `y_i > 1`, `y_i = 1`, or `y_i < 1`, and the explicit error
sum includes the exact endpoint error `2·arctan(c/T)`. -/
theorem perronVert_sum_truncation_endpoint {ι : Type*} (s : Finset ι) (a : ι → ℂ) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 < y i) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖∑ i ∈ s, a i * perronVert (y i) c T
        - (2 * π * I : ℂ) * ∑ i ∈ s, a i * perronEndpointWeight (y i)‖
      ≤ ∑ i ∈ s, ‖a i‖ * perronEndpointError c T (y i) := by
  have hterm : ∑ i ∈ s, a i * ((2 * π * I : ℂ) * perronEndpointWeight (y i))
      = (2 * π * I : ℂ) * ∑ i ∈ s, a i * perronEndpointWeight (y i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdecomp : ∑ i ∈ s, a i * perronVert (y i) c T
      - (2 * π * I : ℂ) * ∑ i ∈ s, a i * perronEndpointWeight (y i)
      = ∑ i ∈ s, a i * (perronVert (y i) c T
          - (2 * π * I : ℂ) * perronEndpointWeight (y i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hterm]
  rw [hdecomp]
  calc ‖∑ i ∈ s, a i * (perronVert (y i) c T
        - (2 * π * I : ℂ) * perronEndpointWeight (y i))‖
      ≤ ∑ i ∈ s, ‖a i * (perronVert (y i) c T
          - (2 * π * I : ℂ) * perronEndpointWeight (y i))‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, ‖a i‖ * ‖perronVert (y i) c T
        - (2 * π * I : ℂ) * perronEndpointWeight (y i)‖ := by
        apply Finset.sum_congr rfl; intro i _; rw [norm_mul]
    _ ≤ ∑ i ∈ s, ‖a i‖ * perronEndpointError c T (y i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left
          (perronVert_truncation_endpoint (y i) (hy i hi) hc hT) (norm_nonneg _)

lemma perronEndpointError_tendsto_zero (c y : ℝ) :
    Tendsto (fun T : ℝ => perronEndpointError c T y) atTop (𝓝 0) := by
  by_cases hy : y = 1
  · subst y
    simp only [perronEndpointError]
    have h : Tendsto (fun T : ℝ => c / T) atTop (𝓝 0) := by
      simpa only [id_eq] using (tendsto_const_nhds (x := c)).div_atTop tendsto_id
    have ha := (Real.continuous_arctan.tendsto (0 : ℝ)).comp h
    simpa [Function.comp_def] using ha.const_mul 2
  · simp only [perronEndpointError, if_neg hy]
    simpa only [id_eq, ← mul_div_assoc] using
      (tendsto_const_nhds (x := 2 * (Real.exp (c * Real.log y) / |Real.log y|))).div_atTop
        tendsto_id

lemma perronVert_tendsto_endpoint (y : ℝ) (hy : 0 < y) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => perronVert y c T) atTop
      (𝓝 ((2 * π * I : ℂ) * perronEndpointWeight y)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (perronEndpointError_tendsto_zero c y)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact perronVert_truncation_endpoint y hy hc hT

theorem perronVert_sum_tendsto_endpoint {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) (y : ι → ℝ)
    (hy : ∀ i ∈ s, 0 < y i) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ => ∑ i ∈ s, a i * perronVert (y i) c T) atTop
      (𝓝 ((2 * π * I : ℂ) * ∑ i ∈ s, a i * perronEndpointWeight (y i))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  have hsum : Tendsto (fun T : ℝ => ∑ i ∈ s, ‖a i‖ * perronEndpointError c T (y i))
      atTop (𝓝 0) := by
    simpa using tendsto_finset_sum s (fun i hi =>
      ((perronEndpointError_tendsto_zero c (y i)).const_mul ‖a i‖))
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hsum
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact perronVert_sum_truncation_endpoint s a y hy hc hT

/-- The endpoint-weighted finite main term splits into the strict inequality part plus half of
the equality part, exactly as in Appendix B.3. -/
lemma perron_endpointWeight_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (y : ι → ℝ) :
    (∑ i ∈ s, a i * perronEndpointWeight (y i))
      = (∑ i ∈ s.filter (fun i => 1 < y i), a i)
        + (1 / 2 : ℂ) * ∑ i ∈ s.filter (fun i => y i = 1), a i := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 1 < y i)
    (fun i => a i * perronEndpointWeight (y i))]
  have hgt : (∑ i ∈ s.filter (fun i => 1 < y i), a i * perronEndpointWeight (y i))
      = ∑ i ∈ s.filter (fun i => 1 < y i), a i := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    simp [perronEndpointWeight, h]
  rw [hgt]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (s.filter (fun i => ¬ 1 < y i))
    (fun i => y i = 1) (fun i => a i * perronEndpointWeight (y i))]
  have hfilter : (s.filter (fun i => ¬ 1 < y i)).filter (fun i => y i = 1)
      = s.filter (fun i => y i = 1) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      have hn : ¬ 1 < y i := by simp [h.2]
      exact ⟨⟨h.1, hn⟩, h.2⟩
  rw [hfilter]
  have heq : (∑ i ∈ s.filter (fun i => y i = 1),
      a i * perronEndpointWeight (y i))
      = (1 / 2 : ℂ) * ∑ i ∈ s.filter (fun i => y i = 1), a i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hieq : y i = 1 := (Finset.mem_filter.mp hi).2
    simp [perronEndpointWeight, hieq, mul_comm]
  have hrest : (∑ i ∈ (s.filter (fun i => ¬ 1 < y i)).filter (fun i => ¬ y i = 1),
      a i * perronEndpointWeight (y i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hngt : ¬ 1 < y i := (Finset.mem_filter.mp hi'.1).2
    have hne : y i ≠ 1 := hi'.2
    have hlt : y i < 1 := lt_of_le_of_ne (le_of_not_gt hngt) hne
    simp [perronEndpointWeight, not_lt.mpr hlt.le, hne]
  rw [heq, hrest, add_zero]

set_option maxHeartbeats 800000 in
lemma rectBoundaryAsym_inv_sub_eq_two_pi_I (w : ℂ) {a b T₁ T₂ : ℝ}
    (ha : a < w.re) (hb : w.re < b) (h1 : T₁ < w.im) (h2 : w.im < T₂) :
    rectBoundaryAsym (fun s => 1 / (s - w)) a b T₁ T₂ = (2 * π * I : ℂ) := by
  have hbot : (∫ x : ℝ in a..b, 1 / ((x + T₁ * I) - w))
      = ∫ x : ℝ in (a - w.re)..(b - w.re),
        1 / ((x : ℂ) + ((T₁ - w.im : ℝ) : ℂ) * I) := by
    have h : (fun x : ℝ => 1 / ((x + T₁ * I) - w))
        = (fun x : ℝ => (fun u : ℝ => 1 / ((u : ℂ) + ((T₁ - w.im : ℝ) : ℂ) * I))
          (x - w.re)) := by
      funext x
      congr 1
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im]
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / ((u : ℂ) + ((T₁ - w.im : ℝ) : ℂ) * I)) w.re]
  have htop : (∫ x : ℝ in a..b, 1 / ((x + T₂ * I) - w))
      = ∫ x : ℝ in (a - w.re)..(b - w.re),
        1 / ((x : ℂ) + ((T₂ - w.im : ℝ) : ℂ) * I) := by
    have h : (fun x : ℝ => 1 / ((x + T₂ * I) - w))
        = (fun x : ℝ => (fun u : ℝ => 1 / ((u : ℂ) + ((T₂ - w.im : ℝ) : ℂ) * I))
          (x - w.re)) := by
      funext x
      congr 1
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im]
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / ((u : ℂ) + ((T₂ - w.im : ℝ) : ℂ) * I)) w.re]
  have hvb : (∫ t : ℝ in T₁..T₂, 1 / ((b + t * I) - w))
      = ∫ t : ℝ in (T₁ - w.im)..(T₂ - w.im),
        1 / ((b : ℂ) - (w.re : ℂ) + (t : ℂ) * I) := by
    have h : (fun t : ℝ => 1 / ((b + t * I) - w))
        = (fun t : ℝ => (fun u : ℝ => 1 / ((b : ℂ) - (w.re : ℂ) + (u : ℂ) * I))
          (t - w.im)) := by
      funext t
      congr 1
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im]
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / ((b : ℂ) - (w.re : ℂ) + (u : ℂ) * I)) w.im]
  have hva : (∫ t : ℝ in T₁..T₂, 1 / ((a + t * I) - w))
      = ∫ t : ℝ in (T₁ - w.im)..(T₂ - w.im),
        1 / ((a : ℂ) - (w.re : ℂ) + (t : ℂ) * I) := by
    have h : (fun t : ℝ => 1 / ((a + t * I) - w))
        = (fun t : ℝ => (fun u : ℝ => 1 / ((a : ℂ) - (w.re : ℂ) + (u : ℂ) * I))
          (t - w.im)) := by
      funext t
      congr 1
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im]
    rw [h, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => 1 / ((a : ℂ) - (w.re : ℂ) + (u : ℂ) * I)) w.im]
  have hshift : rectBoundaryAsym (fun s => 1 / (s - w)) a b T₁ T₂
      = rectBoundaryAsym (fun s => 1 / s) (a - w.re) (b - w.re) (T₁ - w.im) (T₂ - w.im) := by
    simp only [rectBoundaryAsym, Complex.ofReal_sub]
    rw [hbot, htop, hvb, hva]
    simp only [Complex.ofReal_sub]
  rw [hshift]
  exact rectBoundaryAsym_inv_eq_two_pi_I (by linarith) (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 800000 in
lemma rectBoundaryAsym_div_sub_eq_two_pi_I_mul (f : ℂ → ℂ) (w : ℂ) {a b T₁ T₂ : ℝ}
    (ha : a < w.re) (hb : w.re < b) (h1 : T₁ < w.im) (h2 : w.im < T₂)
    (hf : Differentiable ℂ f) :
    rectBoundaryAsym (fun s => f s / (s - w)) a b T₁ T₂ = (2 * π * I : ℂ) * f w := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + T₁ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T₂ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hdsdiff : Differentiable ℂ (dslope f w) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (s := Set.univ) univ_mem,
      differentiableOn_univ]
    exact hf
  have hds : Continuous (dslope f w) := hdsdiff.continuous
  have hdszero : rectBoundaryAsym (dslope f w) a b T₁ T₂ = 0 := by
    apply rectBoundaryAsym_eq_zero_off_countable _ a b T₁ T₂ ∅ Set.countable_empty
      hdsdiff.continuous.continuousOn
    intro x _
    exact hdsdiff x
  have hbot : (∫ x : ℝ in a..b, f ((x : ℂ) + T₁ * I) / ((x : ℂ) + T₁ * I - w))
      = ∫ x : ℝ in a..b, dslope f w ((x : ℂ) + T₁ * I)
        + f w / ((x : ℂ) + T₁ * I - w) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact div_sub_eq_dslope_add f w (hne_bot x)
  have htop : (∫ x : ℝ in a..b, f ((x : ℂ) + T₂ * I) / ((x : ℂ) + T₂ * I - w))
      = ∫ x : ℝ in a..b, dslope f w ((x : ℂ) + T₂ * I)
        + f w / ((x : ℂ) + T₂ * I - w) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact div_sub_eq_dslope_add f w (hne_top x)
  have hright : (∫ t : ℝ in T₁..T₂, f ((b : ℂ) + t * I) / ((b : ℂ) + t * I - w))
      = ∫ t : ℝ in T₁..T₂, dslope f w ((b : ℂ) + t * I)
        + f w / ((b : ℂ) + t * I - w) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact div_sub_eq_dslope_add f w (hne_right t)
  have hleft : (∫ t : ℝ in T₁..T₂, f ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w))
      = ∫ t : ℝ in T₁..T₂, dslope f w ((a : ℂ) + t * I)
        + f w / ((a : ℂ) + t * I - w) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact div_sub_eq_dslope_add f w (hne_left t)
  have hds_bot : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + T₁ * I)) :=
    hds.comp (by fun_prop)
  have hds_top : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + T₂ * I)) :=
    hds.comp (by fun_prop)
  have hds_right : Continuous (fun t : ℝ => dslope f w ((b : ℂ) + t * I)) :=
    hds.comp (by fun_prop)
  have hds_left : Continuous (fun t : ℝ => dslope f w ((a : ℂ) + t * I)) :=
    hds.comp (by fun_prop)
  have hfw_bot : Continuous (fun x : ℝ => f w / ((x : ℂ) + T₁ * I - w)) :=
    continuous_const.div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_bot x))
  have hfw_top : Continuous (fun x : ℝ => f w / ((x : ℂ) + T₂ * I - w)) :=
    continuous_const.div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_top x))
  have hfw_right : Continuous (fun t : ℝ => f w / ((b : ℂ) + t * I - w)) :=
    continuous_const.div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_right t))
  have hfw_left : Continuous (fun t : ℝ => f w / ((a : ℂ) + t * I - w)) :=
    continuous_const.div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_left t))
  have hcong : rectBoundaryAsym (fun s => f s / (s - w)) a b T₁ T₂
      = rectBoundaryAsym (fun s => dslope f w s + f w / (s - w)) a b T₁ T₂ := by
    simp only [rectBoundaryAsym]
    rw [hbot, htop, hright, hleft]
  have hadd : rectBoundaryAsym (fun s => dslope f w s + f w / (s - w)) a b T₁ T₂
      = rectBoundaryAsym (dslope f w) a b T₁ T₂
        + rectBoundaryAsym (fun s => f w / (s - w)) a b T₁ T₂ := by
    simp only [rectBoundaryAsym]
    rw [intervalIntegral.integral_add (hds_bot.intervalIntegrable a b)
        (hfw_bot.intervalIntegrable a b),
      intervalIntegral.integral_add (hds_top.intervalIntegrable a b)
        (hfw_top.intervalIntegrable a b),
      intervalIntegral.integral_add (hds_right.intervalIntegrable T₁ T₂)
        (hfw_right.intervalIntegrable T₁ T₂),
      intervalIntegral.integral_add (hds_left.intervalIntegrable T₁ T₂)
        (hfw_left.intervalIntegrable T₁ T₂)]
    simp only [smul_add]
    abel
  rw [hcong, hadd, hdszero, zero_add]
  have hscale : rectBoundaryAsym (fun s => f w / (s - w)) a b T₁ T₂
      = f w * rectBoundaryAsym (fun s => 1 / (s - w)) a b T₁ T₂ := by
    simp only [rectBoundaryAsym, div_eq_mul_inv, intervalIntegral.integral_const_mul]
    ring
  rw [hscale, rectBoundaryAsym_inv_sub_eq_two_pi_I w ha hb h1 h2]
  ring

set_option maxHeartbeats 800000 in
lemma rectBoundaryAsym_inv_sub_sq_eq_zero (w : ℂ) {a b T₁ T₂ : ℝ}
    (ha : a < w.re) (hb : w.re < b) (h1 : T₁ < w.im) (h2 : w.im < T₂) :
    rectBoundaryAsym (fun s => 1 / (s - w) ^ 2) a b T₁ T₂ = 0 := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + T₁ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T₂ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  set G : ℂ → ℂ := fun s => -(s - w)⁻¹ with hG
  have hFb : ∀ x : ℝ, HasDerivAt (fun x : ℝ => G ((x : ℂ) + T₁ * I))
      (1 / ((x : ℂ) + T₁ * I - w) ^ 2) x := by
    intro x
    have h1' : HasDerivAt (fun s : ℂ => s + T₁ * I - w) 1 (x : ℂ) :=
      ((hasDerivAt_id' (x := (x : ℂ))).add_const (T₁ * I)).sub_const w
    have h2' := (h1'.inv (sub_ne_zero.mpr (hne_bot x))).neg
    simpa [hG, neg_div] using h2'.comp_ofReal
  have hFt : ∀ x : ℝ, HasDerivAt (fun x : ℝ => G ((x : ℂ) + T₂ * I))
      (1 / ((x : ℂ) + T₂ * I - w) ^ 2) x := by
    intro x
    have h1' : HasDerivAt (fun s : ℂ => s + T₂ * I - w) 1 (x : ℂ) :=
      ((hasDerivAt_id' (x := (x : ℂ))).add_const (T₂ * I)).sub_const w
    have h2' := (h1'.inv (sub_ne_zero.mpr (hne_top x))).neg
    simpa [hG, neg_div] using h2'.comp_ofReal
  have hFr : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G ((b : ℂ) + t * I))
      (I / ((b : ℂ) + t * I - w) ^ 2) t := by
    intro t
    have h1' : HasDerivAt (fun s : ℂ => (b : ℂ) + s * I - w) (1 * I) (t : ℂ) :=
      (((hasDerivAt_id' (x := (t : ℂ))).mul_const I).const_add (b : ℂ)).sub_const w
    have h2' := (h1'.inv (sub_ne_zero.mpr (hne_right t))).neg
    simpa [hG, neg_div] using h2'.comp_ofReal
  have hFl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G ((a : ℂ) + t * I))
      (I / ((a : ℂ) + t * I - w) ^ 2) t := by
    intro t
    have h1' : HasDerivAt (fun s : ℂ => (a : ℂ) + s * I - w) (1 * I) (t : ℂ) :=
      (((hasDerivAt_id' (x := (t : ℂ))).mul_const I).const_add (a : ℂ)).sub_const w
    have h2' := (h1'.inv (sub_ne_zero.mpr (hne_left t))).neg
    simpa [hG, neg_div] using h2'.comp_ofReal
  have hIb : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + T₁ * I - w) ^ 2) volume a b :=
    (continuous_const.div (by fun_prop)
      (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_bot x)))).intervalIntegrable a b
  have hIt : IntervalIntegrable (fun x : ℝ => 1 / ((x : ℂ) + T₂ * I - w) ^ 2) volume a b :=
    (continuous_const.div (by fun_prop)
      (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_top x)))).intervalIntegrable a b
  have hIr : IntervalIntegrable (fun t : ℝ => I / ((b : ℂ) + t * I - w) ^ 2) volume T₁ T₂ :=
    (continuous_const.div (by fun_prop)
      (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_right t)))).intervalIntegrable T₁ T₂
  have hIl : IntervalIntegrable (fun t : ℝ => I / ((a : ℂ) + t * I - w) ^ 2) volume T₁ T₂ :=
    (continuous_const.div (by fun_prop)
      (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_left t)))).intervalIntegrable T₁ T₂
  have hbot : (∫ x : ℝ in a..b, 1 / ((x : ℂ) + T₁ * I - w) ^ 2)
      = G ((b : ℂ) + T₁ * I) - G ((a : ℂ) + T₁ * I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFb x) hIb
  have htop : (∫ x : ℝ in a..b, 1 / ((x : ℂ) + T₂ * I - w) ^ 2)
      = G ((b : ℂ) + T₂ * I) - G ((a : ℂ) + T₂ * I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFt x) hIt
  have hright : I * (∫ t : ℝ in T₁..T₂, 1 / ((b : ℂ) + t * I - w) ^ 2)
      = G ((b : ℂ) + T₂ * I) - G ((b : ℂ) + T₁ * I) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFr t) hIr
    rw [← intervalIntegral.integral_const_mul]
    rw [show (fun t : ℝ => I * (1 / ((b : ℂ) + t * I - w) ^ 2))
        = (fun t : ℝ => I / ((b : ℂ) + t * I - w) ^ 2) from by funext t; ring]
    exact hftc
  have hleft : I * (∫ t : ℝ in T₁..T₂, 1 / ((a : ℂ) + t * I - w) ^ 2)
      = G ((a : ℂ) + T₂ * I) - G ((a : ℂ) + T₁ * I) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFl t) hIl
    rw [← intervalIntegral.integral_const_mul]
    rw [show (fun t : ℝ => I * (1 / ((a : ℂ) + t * I - w) ^ 2))
        = (fun t : ℝ => I / ((a : ℂ) + t * I - w) ^ 2) from by funext t; ring]
    exact hftc
  simp only [rectBoundaryAsym, smul_eq_mul]
  rw [hbot, htop, hright, hleft]
  ring

set_option maxHeartbeats 800000 in
lemma rectBoundaryAsym_div_sub_sq_eq_two_pi_I_mul_deriv (f : ℂ → ℂ) (w : ℂ)
    {a b T₁ T₂ : ℝ} (ha : a < w.re) (hb : w.re < b) (h1 : T₁ < w.im) (h2 : w.im < T₂)
    (hf : Differentiable ℂ f) :
    rectBoundaryAsym (fun s => f s / (s - w) ^ 2) a b T₁ T₂
      = (2 * π * I : ℂ) * deriv f w := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + T₁ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T₂ * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hdsdiff : Differentiable ℂ (dslope f w) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (s := Set.univ) univ_mem,
      differentiableOn_univ]
    exact hf
  have hds : Continuous (dslope f w) := hdsdiff.continuous
  have hg_bot : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + T₁ * I) / ((x : ℂ) + T₁ * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_bot x))
  have hg_top : Continuous (fun x : ℝ => dslope f w ((x : ℂ) + T₂ * I) / ((x : ℂ) + T₂ * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun x => sub_ne_zero.mpr (hne_top x))
  have hg_right : Continuous (fun t : ℝ => dslope f w ((b : ℂ) + t * I) / ((b : ℂ) + t * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_right t))
  have hg_left : Continuous (fun t : ℝ => dslope f w ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w)) :=
    (hds.comp (by fun_prop)).div (by fun_prop) (fun t => sub_ne_zero.mpr (hne_left t))
  have hfw_bot : Continuous (fun x : ℝ => f w / ((x : ℂ) + T₁ * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_bot x)))
  have hfw_top : Continuous (fun x : ℝ => f w / ((x : ℂ) + T₂ * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun x => pow_ne_zero 2 (sub_ne_zero.mpr (hne_top x)))
  have hfw_right : Continuous (fun t : ℝ => f w / ((b : ℂ) + t * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_right t)))
  have hfw_left : Continuous (fun t : ℝ => f w / ((a : ℂ) + t * I - w) ^ 2) :=
    continuous_const.div (by fun_prop) (fun t => pow_ne_zero 2 (sub_ne_zero.mpr (hne_left t)))
  have hbot : (∫ x : ℝ in a..b, f ((x : ℂ) + T₁ * I) / ((x : ℂ) + T₁ * I - w) ^ 2)
      = ∫ x : ℝ in a..b, dslope f w ((x : ℂ) + T₁ * I) / ((x : ℂ) + T₁ * I - w)
        + f w / ((x : ℂ) + T₁ * I - w) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x _
    exact div_sub_sq_eq_dslope_add f w (hne_bot x)
  have htop : (∫ x : ℝ in a..b, f ((x : ℂ) + T₂ * I) / ((x : ℂ) + T₂ * I - w) ^ 2)
      = ∫ x : ℝ in a..b, dslope f w ((x : ℂ) + T₂ * I) / ((x : ℂ) + T₂ * I - w)
        + f w / ((x : ℂ) + T₂ * I - w) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x _
    exact div_sub_sq_eq_dslope_add f w (hne_top x)
  have hright : (∫ t : ℝ in T₁..T₂, f ((b : ℂ) + t * I) / ((b : ℂ) + t * I - w) ^ 2)
      = ∫ t : ℝ in T₁..T₂, dslope f w ((b : ℂ) + t * I) / ((b : ℂ) + t * I - w)
        + f w / ((b : ℂ) + t * I - w) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    exact div_sub_sq_eq_dslope_add f w (hne_right t)
  have hleft : (∫ t : ℝ in T₁..T₂, f ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w) ^ 2)
      = ∫ t : ℝ in T₁..T₂, dslope f w ((a : ℂ) + t * I) / ((a : ℂ) + t * I - w)
        + f w / ((a : ℂ) + t * I - w) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    exact div_sub_sq_eq_dslope_add f w (hne_left t)
  have hcong : rectBoundaryAsym (fun s => f s / (s - w) ^ 2) a b T₁ T₂
      = rectBoundaryAsym (fun s => dslope f w s / (s - w) + f w / (s - w) ^ 2) a b T₁ T₂ := by
    simp only [rectBoundaryAsym]
    rw [hbot, htop, hright, hleft]
  have hadd : rectBoundaryAsym (fun s => dslope f w s / (s - w) + f w / (s - w) ^ 2) a b T₁ T₂
      = rectBoundaryAsym (fun s => dslope f w s / (s - w)) a b T₁ T₂
        + rectBoundaryAsym (fun s => f w / (s - w) ^ 2) a b T₁ T₂ := by
    simp only [rectBoundaryAsym]
    rw [intervalIntegral.integral_add (hg_bot.intervalIntegrable a b)
        (hfw_bot.intervalIntegrable a b),
      intervalIntegral.integral_add (hg_top.intervalIntegrable a b)
        (hfw_top.intervalIntegrable a b),
      intervalIntegral.integral_add (hg_right.intervalIntegrable T₁ T₂)
        (hfw_right.intervalIntegrable T₁ T₂),
      intervalIntegral.integral_add (hg_left.intervalIntegrable T₁ T₂)
        (hfw_left.intervalIntegrable T₁ T₂)]
    simp only [smul_add]
    abel
  rw [hcong, hadd, rectBoundaryAsym_div_sub_eq_two_pi_I_mul (dslope f w) w
    ha hb h1 h2 hdsdiff, dslope_same]
  have hscale : rectBoundaryAsym (fun s => f w / (s - w) ^ 2) a b T₁ T₂
      = f w * rectBoundaryAsym (fun s => 1 / (s - w) ^ 2) a b T₁ T₂ := by
    simp only [rectBoundaryAsym, div_eq_mul_inv, intervalIntegral.integral_const_mul]
    ring
  rw [hscale, rectBoundaryAsym_inv_sub_sq_eq_zero w ha hb h1 h2, mul_zero, add_zero]

theorem rectBoundaryAsym_congr (f g : ℂ → ℂ) (a b T₁ T₂ : ℝ)
    (hbot : ∀ x ∈ uIcc a b, f (x + T₁ * I) = g (x + T₁ * I))
    (htop : ∀ x ∈ uIcc a b, f (x + T₂ * I) = g (x + T₂ * I))
    (hright : ∀ t ∈ uIcc T₁ T₂, f (b + t * I) = g (b + t * I))
    (hleft : ∀ t ∈ uIcc T₁ T₂, f (a + t * I) = g (a + t * I)) :
    rectBoundaryAsym f a b T₁ T₂ = rectBoundaryAsym g a b T₁ T₂ := by
  simp only [rectBoundaryAsym]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]

theorem rectBoundaryAsym_add (f g : ℂ → ℂ) (a b T₁ T₂ : ℝ)
    (hfb : IntervalIntegrable (fun x : ℝ => f (x + T₁ * I)) volume a b)
    (hft : IntervalIntegrable (fun x : ℝ => f (x + T₂ * I)) volume a b)
    (hfr : IntervalIntegrable (fun t : ℝ => f (b + t * I)) volume T₁ T₂)
    (hfl : IntervalIntegrable (fun t : ℝ => f (a + t * I)) volume T₁ T₂)
    (hgb : IntervalIntegrable (fun x : ℝ => g (x + T₁ * I)) volume a b)
    (hgt : IntervalIntegrable (fun x : ℝ => g (x + T₂ * I)) volume a b)
    (hgr : IntervalIntegrable (fun t : ℝ => g (b + t * I)) volume T₁ T₂)
    (hgl : IntervalIntegrable (fun t : ℝ => g (a + t * I)) volume T₁ T₂) :
    rectBoundaryAsym (f + g) a b T₁ T₂
      = rectBoundaryAsym f a b T₁ T₂ + rectBoundaryAsym g a b T₁ T₂ := by
  simp only [rectBoundaryAsym, Pi.add_apply, smul_eq_mul]
  rw [intervalIntegral.integral_add hfb hgb, intervalIntegral.integral_add hft hgt,
    intervalIntegral.integral_add hfr hgr, intervalIntegral.integral_add hfl hgl]
  ring

theorem rectBoundaryAsym_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (a b T₁ T₂ : ℝ)
    (hb : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => f i (x + T₁ * I)) volume a b)
    (ht : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => f i (x + T₂ * I)) volume a b)
    (hr : ∀ i ∈ S, IntervalIntegrable (fun t : ℝ => f i (b + t * I)) volume T₁ T₂)
    (hl : ∀ i ∈ S, IntervalIntegrable (fun t : ℝ => f i (a + t * I)) volume T₁ T₂) :
    rectBoundaryAsym (fun s => ∑ i ∈ S, f i s) a b T₁ T₂
      = ∑ i ∈ S, rectBoundaryAsym (f i) a b T₁ T₂ := by
  simp only [rectBoundaryAsym, smul_eq_mul]
  rw [intervalIntegral.integral_finsetSum (fun i hi => hb i hi),
    intervalIntegral.integral_finsetSum (fun i hi => ht i hi),
    intervalIntegral.integral_finsetSum (fun i hi => hr i hi),
    intervalIntegral.integral_finsetSum (fun i hi => hl i hi),
    Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

end