import Goldbach.Chapter17_Ramanujan
import Goldbach.ZetaZeros
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # The entropy phase and centered zero sum of §§20.6.2–20.6.4

All sums below use the manuscript's height and analytic zero multiplicities.
The exact finite Laplace identity has two unrestricted positive-ordinate
indices, as displayed in §20.6.4.2. The interval computation compares the two
centering operations in §§20.6.2.6 and 20.6.4.1.
-/

open Filter MeasureTheory Set
open scoped BigOperators Topology
noncomputable section

namespace Goldbach.MovingZeros

/-- The height coupled to N in §20.0, with ε = L^(-3/4) log L. -/
noncomputable def height (N : ℕ) : ℝ :=
  (N : ℝ) ^ (1 + (logN N) ^ (-(3/4) : ℝ) * Real.log (logN N))

def stirlingH (t : ℝ) := t * Real.log t - t

/-- The function called g_ent in §20.6.2.2. -/
def entropyWeight (d : ℝ) :=
  ((1+d) * Real.log (1+d) + (1-d) * Real.log (1-d))/2

/-- The exact entropy identity at the positive ordinates in Stirling's formula. -/
theorem entropy_weight_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x+y) * entropyWeight ((x-y)/(x+y)) =
      stirlingH x + stirlingH y - stirlingH (x+y) + (x+y)*Real.log 2 := by
  have hxy : x+y ≠ 0 := ne_of_gt (by positivity)
  have h₁ : 1+(x-y)/(x+y) = 2*x/(x+y) := by field_simp; ring
  have h₂ : 1-(x-y)/(x+y) = 2*y/(x+y) := by field_simp; ring
  unfold entropyWeight stirlingH
  rw [h₁,h₂,Real.log_div (by positivity) hxy,Real.log_div (by positivity) hxy,
    Real.log_mul (by norm_num) hx.ne',Real.log_mul (by norm_num) hy.ne']
  field_simp
  ring

/-- The exact phase substitution X ↦ X/2 in line 3061, before Stirling
amplitudes or remainder terms are estimated. -/
theorem half_argument_phase {X x y : ℝ} (hX : 0 < X) (hx : 0 < x) (hy : 0 < y) :
    (x+y) * (Real.log (X/2) + entropyWeight ((x-y)/(x+y))) =
      (x+y)*Real.log X + stirlingH x + stirlingH y - stirlingH (x+y) := by
  rw [mul_add,entropy_weight_identity hx hy,Real.log_div hX.ne' (by norm_num)]
  ring

def positiveZeros (N : ℕ) := (zetaZerosUpTo (height N)).filter (fun z => 0 < z.im)

def expectedDensity (t : ℝ) := Real.log (t/(2*Real.pi))/(2*Real.pi)

private def mult (ρ : ℂ) : ℝ := analyticOrderNatAt riemannZeta ρ

/-- Mass assigned to (a,b] by subtracting E only at the ordinates (line 3105). -/
def centeredAtoms (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ ρ ∈ (positiveZeros N).filter (fun ρ => ρ.im ∈ Ioc a b), (mult ρ - expectedDensity ρ.im)

/-- Mass assigned to the very same interval by dN - E(t) dt (line 3069). -/
def countingFluctuation (N : ℕ) (a b : ℝ) : ℝ :=
  (∑ ρ ∈ (positiveZeros N).filter (fun ρ => ρ.im ∈ Ioc a b), mult ρ) -
    ∫ t in a..b, expectedDensity t

private theorem far_window :
    ∀ᶠ N : ℕ in atTop, max (2*Real.pi) (paramP N) < height N := by
  have hlog : Tendsto (fun N : ℕ => logN N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop 1, paramP_sq_le_eventually, eventually_ge_atTop 10]
    with N hL hs hN
  have hn : (10:ℝ) ≤ N := by exact_mod_cast hN
  have hT : (N:ℝ) ≤ height N := by
    unfold height
    calc (N:ℝ) = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith)
           (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hL)))
  apply lt_of_lt_of_le (max_lt _ _) hT
  · linarith [Real.pi_lt_four]
  · have hP := paramP_ge_one N
    change 2 * paramP N * paramP N ≤ (N:ℝ) at hs
    nlinarith [sq_nonneg (paramP N-1)]

/-- For every sufficiently large N an interval in the actual far band
distinguishes the two masses. This uses neither a computed zeta zero nor a
density estimate. -/
theorem far_centerings_distinct :
    ∀ᶠ N : ℕ in atTop, ∃ a b : ℝ,
      max (2*Real.pi) (paramP N) < a ∧ a < b ∧ b < height N ∧
      centeredAtoms N a b = 0 ∧ countingFluctuation N a b < 0 := by
  classical
  filter_upwards [far_window] with N hN
  let S := (positiveZeros N).image Complex.im
  let J := Ioo (max (2*Real.pi) (paramP N)) (height N) \ (S : Set ℝ)
  have ho : IsOpen J := isOpen_Ioo.sdiff S.finite_toSet.isClosed
  have hn : J.Nonempty := ((Ioo_infinite hN).sdiff S.finite_toSet).nonempty
  obtain ⟨l,r,hlr,hinc⟩ := ho.exists_Ioo_subset hn
  let a := (2*l+r)/3
  let b := (l+2*r)/3
  have ha : l < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hb : b < r := by dsimp [b]; linarith
  have haJ := hinc (show a ∈ Ioo l r from ⟨ha,hab.trans hb⟩)
  have hbJ := hinc (show b ∈ Ioo l r from ⟨ha.trans hab,hb⟩)
  have hempty : (positiveZeros N).filter (fun ρ => ρ.im ∈ Ioc a b) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ρ hρ
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hρ
    exact (hinc ⟨ha.trans hz'.1,lt_of_le_of_lt hz'.2 hb⟩).2 (Finset.mem_image_of_mem _ hz)
  have hπ : 0 < 2*Real.pi := by positivity
  have hbase : 2*Real.pi < a := (le_max_left ..).trans_lt haJ.1.1
  have hp (x : ℝ) (hx : x ∈ Icc a b) : 0 < expectedDensity x :=
    div_pos (Real.log_pos ((one_lt_div hπ).mpr (hbase.trans_le hx.1))) hπ
  have hc : ContinuousOn expectedDensity (Icc a b) := by
    unfold expectedDensity
    apply ContinuousOn.div_const
    apply ContinuousOn.log (continuous_id.div_const _).continuousOn
    exact fun x hx => ne_of_gt (div_pos (hπ.trans (hbase.trans_le hx.1)) hπ)
  have hi := intervalIntegral.integral_pos hab hc (fun x hx => (hp x ⟨hx.1.le,hx.2⟩).le)
    ⟨a, ⟨le_rfl,hab.le⟩, hp a ⟨le_rfl,hab.le⟩⟩
  refine ⟨a,b,haJ.1.1,hab,hbJ.1.2,?_,?_⟩
  · rw [centeredAtoms,hempty,Finset.sum_empty]
  · rw [countingFluctuation,hempty,Finset.sum_empty,zero_sub]
    exact neg_neg_of_pos hi

def laplaceWeight (s u : ℝ) := u^(-(1/2:ℝ)) * Real.exp (-(s*u))

private theorem laplaceWeight_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (laplaceWeight s) (Ioi 0) := by
  change IntegrableOn (fun u : ℝ => u^(-(1/2:ℝ)) * Real.exp (-(s*u))) (Ioi 0)
  simpa only [Real.rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1/2:ℝ)) (b := s)
      (by norm_num) zero_lt_one hs)

/-- The scalar Laplace transform in line 3111. -/
theorem laplace_inverse_sqrt {s : ℝ} (hs : 0 < s) :
    (∫ u : ℝ in Ioi 0, laplaceWeight s u) = Real.sqrt Real.pi / Real.sqrt s := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1/2:ℝ)) (by norm_num) hs
  rw [show (1/2:ℝ)-1 = -(1/2) by norm_num,← Real.sqrt_eq_rpow,Real.sqrt_div zero_le_one,
    Real.sqrt_one,Real.Gamma_one_half_eq] at h
  simpa only [laplaceWeight,div_eq_mul_inv,one_mul,mul_comm] using h

private def oscillation (x γ : ℝ) : ℂ := Complex.exp (Complex.I * (γ * Real.log x : ℝ))

def atomCoefficient (X : ℝ) (ρ : ℂ) : ℂ :=
  ((mult ρ - expectedDensity ρ.im : ℝ) : ℂ) * oscillation (X/2) ρ.im

/-- F_k(u) of line 3111 with X=N+k. -/
def centeredKernel (N : ℕ) (k : ℤ) (u : ℝ) : ℂ :=
  ∑ ρ ∈ positiveZeros N, atomCoefficient ((N:ℝ)+k) ρ * (Real.exp (-(ρ.im*u)) : ℂ)

/-- The finite positive-ordinate square of line 3113. The pair indices are
unrestricted, as in that display, and include the diagonal. -/
theorem centered_kernel_square (N : ℕ) (k : ℤ) :
    (∑ ρ ∈ positiveZeros N, ∑ σ ∈ positiveZeros N,
      atomCoefficient ((N:ℝ)+k) ρ * atomCoefficient ((N:ℝ)+k) σ /
        (Real.sqrt (ρ.im+σ.im) : ℂ)) =
    (Real.sqrt Real.pi : ℂ)⁻¹ *
      ∫ u : ℝ in Ioi 0, (u^(-(1/2:ℝ)) : ℝ) * (centeredKernel N k u)^2 := by
  let S := positiveZeros N
  let c := atomCoefficient ((N:ℝ)+k)
  let g := fun (ρ σ : ℂ) (u : ℝ) => (c ρ*c σ) * (laplaceWeight (ρ.im+σ.im) u : ℂ)
  have hpos {ρ : ℂ} (h : ρ ∈ S) : 0 < ρ.im := (Finset.mem_filter.mp h).2
  have hi {ρ σ : ℂ} (hρ : ρ ∈ S) (hσ : σ ∈ S) : IntegrableOn (g ρ σ) (Ioi 0) :=
    (laplaceWeight_integrable (add_pos (hpos hρ) (hpos hσ))).ofReal.const_mul _
  have hprod (u : ℝ) : (u^(-(1/2:ℝ)) : ℝ) * (centeredKernel N k u)^2 =
      ∑ ρ ∈ S, ∑ σ ∈ S, g ρ σ u := by
    unfold centeredKernel
    rw [pow_two]
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    apply Finset.sum_congr rfl
    intro σ _
    dsimp [g,c,laplaceWeight]
    rw [show -((ρ.im+σ.im)*u) = -(ρ.im*u) + -(σ.im*u) by ring,Real.exp_add]
    push_cast
    ring
  simp_rw [hprod]
  rw [integral_finsetSum S (fun ρ hρ => integrable_finsetSum _ (fun σ hσ => hi hρ hσ)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [integral_finsetSum S (fun σ hσ => hi hρ hσ),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  dsimp only [g]
  rw [integral_const_mul, integral_complex_ofReal (f := laplaceWeight (ρ.im+σ.im)),
    laplace_inverse_sqrt (add_pos (hpos hρ) (hpos hσ)),
    Complex.ofReal_div]
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  dsimp only [c]
  field_simp

/-- The L² inequality immediately after the exact square. The normalization
here is for the double sum as displayed in line 3113. -/
theorem centered_square_norm_bound (N : ℕ) (k : ℤ) :
    ‖∑ ρ ∈ positiveZeros N, ∑ σ ∈ positiveZeros N,
      atomCoefficient ((N:ℝ)+k) ρ * atomCoefficient ((N:ℝ)+k) σ /
        (Real.sqrt (ρ.im+σ.im) : ℂ)‖ ≤
    (Real.sqrt Real.pi)⁻¹ * ∫ u : ℝ in Ioi 0, u^(-(1/2:ℝ)) * ‖centeredKernel N k u‖^2 := by
  rw [centered_kernel_square,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  apply (norm_integral_le_integral_norm _).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (le_of_lt hu) _)]

/-- The uncentered Gonek sum exactly as defined on line 3123. -/
def gonekKernel (N : ℕ) (k : ℤ) (u : ℝ) : ℂ :=
  let X : ℝ := (N:ℝ)+k
  ∑ ρ ∈ positiveZeros N, (mult ρ : ℂ) * (X^(ρ.re-1/2) : ℝ) *
    oscillation X ρ.im * (Real.exp (-(ρ.im*u)) : ℂ)

/-- Subtracting the smooth weights at the ordinates leaves this additional
phase and real-part discrepancy between the two displayed kernels. -/
theorem gonek_centering_difference (N : ℕ) (k : ℤ) (u : ℝ) :
    let X : ℝ := (N:ℝ)+k
    centeredKernel N k u - (gonekKernel N k u -
      ∑ ρ ∈ positiveZeros N, (expectedDensity ρ.im : ℂ) * oscillation (X/2) ρ.im *
        (Real.exp (-(ρ.im*u)) : ℂ)) =
      ∑ ρ ∈ positiveZeros N, (mult ρ : ℂ) *
        (oscillation (X/2) ρ.im - (X^(ρ.re-1/2) : ℝ)*oscillation X ρ.im) *
          (Real.exp (-(ρ.im*u)) : ℂ) := by
  dsimp only [centeredKernel,gonekKernel,atomCoefficient]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ρ _
  push_cast
  ring

/-- The discrepancy in the recovery formula for F_k on line 3123. -/
def kernelDifference (N : ℕ) (k : ℤ) (u : ℝ) : ℂ :=
  centeredKernel N k u - (gonekKernel N k u -
    ∑ ρ ∈ positiveZeros N, (expectedDensity ρ.im : ℂ) * oscillation (((N:ℝ)+k)/2) ρ.im *
      (Real.exp (-(ρ.im*u)) : ℂ))

/-- The smallest positive ordinate retained at the actual height; the empty
sum convention makes the limiting identity valid for small N as well. -/
def firstOrdinate (N : ℕ) : ℝ :=
  let G := (positiveZeros N).image Complex.im
  if h : G.Nonempty then G.min' h else 0

/-- Multiplication by the inverse damping at the first ordinate isolates
exactly its coefficients, including every zero at that ordinate. -/
theorem first_ordinate_difference_limit (N : ℕ) (k : ℤ) :
    let X : ℝ := (N:ℝ)+k
    Tendsto (fun u : ℝ => (Real.exp (firstOrdinate N*u) : ℂ) * kernelDifference N k u)
      atTop (𝓝 (∑ ρ ∈ (positiveZeros N).filter (fun ρ => ρ.im = firstOrdinate N),
        (mult ρ : ℂ) * (oscillation (X/2) ρ.im - (X^(ρ.re-1/2) : ℝ)*oscillation X ρ.im))) := by
  classical
  let X : ℝ := (N:ℝ)+k
  let A (ρ : ℂ) : ℂ := (mult ρ : ℂ) *
    (oscillation (X/2) ρ.im - (X^(ρ.re-1/2) : ℝ)*oscillation X ρ.im)
  let s := positiveZeros N
  let d := firstOrdinate N
  have hmin {ρ : ℂ} (hρ : ρ ∈ s) : d ≤ ρ.im := by
    have hm : ρ.im ∈ (positiveZeros N).image Complex.im := Finset.mem_image_of_mem _ hρ
    have hg : ((positiveZeros N).image Complex.im).Nonempty := ⟨ρ.im,hm⟩
    change (if h : ((positiveZeros N).image Complex.im).Nonempty then
      ((positiveZeros N).image Complex.im).min' h else 0) ≤ ρ.im
    rw [dif_pos hg]
    exact Finset.min'_le _ _ hm
  have he (u : ℝ) : (Real.exp (d*u) : ℂ) * kernelDifference N k u =
      ∑ ρ ∈ s, A ρ * (Real.exp (-((ρ.im-d)*u)) : ℂ) := by
    rw [kernelDifference,gonek_centering_difference,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [show -((ρ.im-d)*u) = d*u + -(ρ.im*u) by ring,Real.exp_add,Complex.ofReal_mul]
    dsimp only [A,X]
    ring
  change Tendsto (fun u : ℝ => (Real.exp (d*u) : ℂ) * kernelDifference N k u)
    atTop (𝓝 (∑ ρ ∈ s.filter (fun ρ => ρ.im = d), A ρ))
  simp_rw [he]
  rw [Finset.sum_filter]
  apply tendsto_finsetSum
  intro ρ hρ
  by_cases hd : ρ.im = d
  · simp [hd,d]
  · have hp : 0 < ρ.im-d := sub_pos.mpr (lt_of_le_of_ne (hmin hρ) (Ne.symm hd))
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hp)
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa [hd,d,Function.comp_def] using hc.const_mul (A ρ)

end Goldbach.MovingZeros
