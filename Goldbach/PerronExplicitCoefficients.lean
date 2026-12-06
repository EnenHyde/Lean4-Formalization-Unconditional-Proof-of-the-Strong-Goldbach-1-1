import Goldbach.PerronCenteredContour
import Goldbach.PerronD31

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

set_option maxHeartbeats 800000

lemma continuous_centered_vertSeg_kernel (N : ℕ) (c w : ℂ) (k : ℕ)
    {a : ℝ} (ha : a ≠ w.re) (T : ℝ) :
    IntervalIntegrable (fun t : ℝ => c * centeredResiduePhiExt N ((a : ℂ) + t * I) /
      (((a : ℂ) + t * I) - w) ^ k) volume (-T) T := by
  have hsw : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t hx
    apply ha
    have hre := congrArg Complex.re hx
    simpa using hre
  have hedge : Continuous (fun t : ℝ => (a : ℂ) + t * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  apply Continuous.intervalIntegrable
  apply Continuous.div
  · exact continuous_const.mul ((differentiable_centeredResiduePhiExt N).continuous.comp hedge)
  · exact (hedge.sub continuous_const).pow k
  · intro t
    exact pow_ne_zero k (sub_ne_zero.mpr (hsw t))

lemma centeredVertSeg_explicitPart_tendsto (N : ℕ) (hN : 2 ≤ N) :
    Tendsto (fun T : ℝ =>
      vertSeg (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * centeredExplicitResidue N)) := by
  let c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))
  let c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)
  let c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)
  have h1 := centeredPerronPhi_simple_pole_full_vertical N c1 2 3 (by norm_num) hN
    (by norm_num) (by norm_num)
  have h2 := centeredPerronPhi_double_pole_full_vertical N c2 2 3 (by norm_num) hN
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := centeredPerronPhi_simple_pole_full_vertical N (g0 : ℂ) 1 3 (by norm_num) hN
    (by norm_num) (by norm_num)
  have h4 := centeredPerronPhi_double_pole_full_vertical N c4 1 3 (by norm_num) hN
    (by norm_num) (by norm_num) (by norm_num)
  have hsum := (((h1.add h2).add h3).add h4)
  have hsum' : Tendsto (fun T : ℝ =>
      vertSeg (fun s => c1 * centeredResiduePhiExt N s / (s - 2)) 3 T +
        vertSeg (fun s => c2 * centeredResiduePhiExt N s / (s - 2) ^ 2) 3 T +
        vertSeg (fun s => (g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)) 3 T +
        vertSeg (fun s => c4 * centeredResiduePhiExt N s / (s - 1) ^ 2) 3 T)
      atTop (𝓝 ((2 * Real.pi * Complex.I : ℂ) * centeredExplicitResidue N)) := by
    dsimp only [c1, c2, c4] at hsum ⊢
    simp only [centeredExplicitResidue] at hsum ⊢
    convert hsum using 1 <;> ring
  refine Tendsto.congr' ?_ hsum'
  filter_upwards [] with T
  have hI1 := continuous_centered_vertSeg_kernel N c1 2 1 (a := 3) (by norm_num) T
  have hI2 := continuous_centered_vertSeg_kernel N c2 2 2 (a := 3) (by norm_num) T
  have hI3 := continuous_centered_vertSeg_kernel N (g0 : ℂ) 1 1 (a := 3) (by norm_num) T
  have hI4 := continuous_centered_vertSeg_kernel N c4 1 2 (a := 3) (by norm_num) T
  simp only [pow_one] at hI1 hI3
  have hcong : (fun s => tildeD31_explicitPart N s * centeredResiduePhiExt N s) =
      ((fun s => c1 * centeredResiduePhiExt N s / (s - 2)) +
        (fun s => c2 * centeredResiduePhiExt N s / (s - 2) ^ 2)) +
        ((fun s => (g0 : ℂ) * centeredResiduePhiExt N s / (s - 1)) +
          (fun s => c4 * centeredResiduePhiExt N s / (s - 1) ^ 2)) := by
    funext s
    simp only [tildeD31_explicitPart, Pi.add_apply, add_mul, sub_mul,
      div_mul_eq_mul_div₀, div_eq_mul_inv, mul_inv, inv_pow]
    ring
  rw [hcong]
  symm
  change vertSeg (fun s =>
      (c1 * centeredResiduePhiExt N s / (s - 2) +
        c2 * centeredResiduePhiExt N s / (s - 2) ^ 2) +
      ((g0 : ℂ) * centeredResiduePhiExt N s / (s - 1) +
        c4 * centeredResiduePhiExt N s / (s - 1) ^ 2)) 3 T = _
  rw [vertSeg_add _ _ 3 T (hI1.add hI2) (hI3.add hI4),
    vertSeg_add _ _ 3 T hI1 hI2, vertSeg_add _ _ 3 T hI3 hI4]
  dsimp only [c1, c2, c4]
  ring

end
