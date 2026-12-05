import Goldbach.Chapter18b_TypeIPoles
import Goldbach.Chapter18c_TypeIPerron

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

/-- Pointwise bound for the mean-pole model off its two poles. -/
lemma norm_tildeD11_le (N : ℕ) (s : ℂ) :
    ‖tildeD11 N s‖ ≤ (1 / logN N) / ‖s - 2‖ + |constC3| / ‖s - 1‖ := by
  unfold tildeD11
  have h1 : ‖-((1 : ℂ) / (logN N : ℂ)) / (s - 2)‖ = (1 / logN N) / ‖s - 2‖ := by
    rw [norm_div, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (logN_pos_of_ge_two N (by omega))]
  have h2 : ‖(constC3 : ℂ) / (s - 1)‖ = |constC3| / ‖s - 1‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h2]
  exact norm_add_le _ _

/-- On a horizontal line `Im s = ±T` (`T > 0`) the mean-pole model is `O(1/T)`. -/
lemma norm_tildeD11_horizontal_le (N : ℕ) (x : ℝ) {T : ℝ} (hT : 0 < T) (hL1 : 1 ≤ logN N) :
    ‖tildeD11 N (x + T * I)‖ ≤ (1 + |constC3|) / T := by
  have h2 : T ≤ ‖(x : ℂ) + T * I - 2‖ := by
    rw [show (x : ℂ) + T * I - 2 = ((x - 2 : ℝ) : ℂ) + T * I by push_cast; ring]
    exact Complex.normSq_le_normSq_iff.mp (by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      nlinarith)
  have h1 : T ≤ ‖(x : ℂ) + T * I - 1‖ := by
    rw [show (x : ℂ) + T * I - 1 = ((x - 1 : ℝ) : ℂ) + T * I by push_cast; ring]
    exact Complex.normSq_le_normSq_iff.mp (by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      nlinarith)
  have h := norm_tildeD11_le N (x + T * I)
  have hLpos : 0 < logN N := by linarith
  have h1' : (1 / logN N) / ‖(x : ℂ) + T * I - 2‖ ≤ 1 / T := by
    rw [div_div]
    apply div_le_div_of_nonneg_left (by norm_num) hT
    · rw [one_le_div hT]
      nlinarith [h2]
    · linarith
  have h2' : |constC3| / ‖(x : ℂ) + T * I - 1‖ ≤ |constC3| / T :=
    div_le_div_of_nonneg_left (abs_nonneg _) hT h1
  calc ‖tildeD11 N (x + T * I)‖
      ≤ (1 / logN N) / ‖(x : ℂ) + T * I - 2‖ + |constC3| / ‖(x : ℂ) + T * I - 1‖ := h
    _ ≤ 1 / T + |constC3| / T := by linarith
    _ = (1 + |constC3|) / T := by ring

/-- On a horizontal line `Im s = ±T` (`T > 0`) the entire half-integer kernel is `O(1/T)`. -/
lemma norm_phiHalfKernelE_horizontal_le (N : ℕ) (x : ℝ) {T : ℝ} (hT : 0 < T) (hN : 1 ≤ N) :
    ‖phiHalfKernelE N (x + T * I)‖ ≤
      (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (3 * (N : ℝ)) ^ (3 : ℝ)) / T := by
  refine (norm_phiHalfKernelE_le N (by
    intro h
    have : ((x : ℂ) + T * I).im = 0 := by rw [h]; simp
    simp at this
    linarith)).trans ?_
  have hsum_le : (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (phiHalfBase N p) ^ ((x + T * I).re))
      ≤ ∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (3 * (N : ℝ)) ^ (3 : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hbase : phiHalfBase N p ≤ 3 * (N : ℝ) := phiHalfBase_le_three_mul N p hp hN
    have hbase1 : (1 : ℝ) ≤ phiHalfBase N p := one_le_phiHalfBase N p hp
    have h3N : (1 : ℝ) ≤ 3 * (N : ℝ) := by
      have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    calc (phiHalfBase N p) ^ ((x + T * I).re)
        = (phiHalfBase N p) ^ x := by simp
      _ ≤ (3 * (N : ℝ)) ^ x := Real.rpow_le_rpow (by linarith) hbase (by simp)
      _ ≤ (3 * (N : ℝ)) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h3N (by
            rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im]
            simp)
  have hnorm : ‖(x : ℂ) + T * I‖ = Real.sqrt (x ^ 2 + T ^ 2) := by
    rw [show (x : ℂ) + T * I = ((x : ℝ) : ℂ) + ((T : ℝ) : ℂ) * I by norm_num]
    simp [Complex.norm_def, Complex.normSq_apply]
  have hTle : T ≤ ‖(x : ℂ) + T * I‖ := by
    rw [hnorm]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg x]
  calc (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (phiHalfBase N p) ^ ((x + T * I).re))
        / ‖(x : ℂ) + T * I‖
      ≤ (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (3 * (N : ℝ)) ^ (3 : ℝ)) / ‖(x : ℂ) + T * I‖ :=
        div_le_div_of_nonneg_right hsum_le (norm_nonneg _)
    _ ≤ (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (3 * (N : ℝ)) ^ (3 : ℝ)) / T :=
        div_le_div_of_nonneg_left (Finset.sum_nonneg (fun p _ =>
          mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))) hT hTle
