import Goldbach.Chapter12b_MajorArcF
import Goldbach.Chapter12c_KernelL1
import Goldbach.Chapter14_Vaughan
import Goldbach.Chapter11e_EFSW
import Goldbach.Chapter9h_TchiClean
import Goldbach.Chapter12h_ExpCompare
import Goldbach.Chapter16b_MajorArcDecomp

/-!
# Chapter 12i: Estimate for the cross term (12.6)

Original §12.1:
`C_cross = Σ_{q≤P} Σ_{(a,q)=1} e(−Na/q) ∫_{−Δ_q}^{Δ_q} (2μ/φ)·v·E_F·e(−Nβ) dβ`,
estimated as `|C_cross| ≪ Ne^{−c√L}log P + N exp(L^{1/4} − c g_−(N))·P^{3/2}(log log P)^{O(1)} = o(N)`.

This file establishes:
* elementary estimates for the arc width (`paramDelta ≤ 1/Q`, `2πΔ_q ≤ 1`);
* norm bound for `∫ v·E_F·e`;
* definition of `crossTerm`.
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

set_option maxHeartbeats 1600000

noncomputable section

namespace Goldbach.CrossTerm

open Goldbach.ExpCompare
open Goldbach.CharBound Goldbach.CharAbel Goldbach.GaussConj Goldbach.ErrorBounds Goldbach.EFBound Goldbach.KernelL1 Goldbach.MajorArcF

/-- `4^{1/4} = √2`. -/
lemma rpow_quarter_four : (4:ℝ) ^ ((1:ℝ)/4) = Real.sqrt 2 := by
  have h4 : (4:ℝ) = 2 ^ (2:ℕ) := by norm_num
  rw [h4, ← Real.rpow_natCast (2:ℝ) 2, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num
  rw [← Real.sqrt_eq_rpow]

/-- `P = e^{L^{1/4}} > 3.5` (`N ≥ 100`). -/
lemma arcCutoff_gt_three_half (N : ℕ) (hN : 100 ≤ N) : (3.5:ℝ) < arcCutoff N := by
  unfold arcCutoff
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : Real.log 100 ≤ Real.log (N:ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hN
  have hlog100 : (4:ℝ) ≤ Real.log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp 4 = Real.exp 1 ^ (4:ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 1 ^ (4:ℕ) ≤ (3:ℝ)^4 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (le_of_lt Real.exp_one_lt_three) 4
    rw [h1]
    have h4 : ((3:ℝ)^4) = 81 := by norm_num
    linarith [h3, h4 ▸ h3]
  have h4 : (4:ℝ) ≤ Real.log (N:ℝ) := le_trans hlog100 hlog
  have h5 : (4:ℝ) ^ ((1:ℝ)/4) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) :=
    Real.rpow_le_rpow (by norm_num) h4 (by norm_num)
  have h6 : Real.sqrt 2 ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := by
    rw [← rpow_quarter_four]; exact h5
  have h7 : (1.4:ℝ) ≤ Real.sqrt 2 := by
    rw [show (1.4:ℝ) = Real.sqrt (1.4^2) from by
      rw [Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    norm_num
  have h8 : (1.4:ℝ) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := le_trans h7 h6
  -- log 3.5 < 1.4
  have hlog35 : Real.log (3.5:ℝ) < 1.4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h10 : Real.exp (1.4:ℝ) = Real.exp 1 * Real.exp 0.4 := by
      rw [← Real.exp_add]; norm_num
    have h11 : (1.4:ℝ) ≤ Real.exp 0.4 := by
      have := Real.add_one_le_exp (0.4:ℝ); linarith
    have h12 : (2.7:ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have h13 : (3.78:ℝ) ≤ Real.exp 1 * Real.exp 0.4 := by
      nlinarith [h11, h12, Real.exp_pos 1, Real.exp_pos (0.4:ℝ)]
    norm_num
    linarith [h10 ▸ h13]
  have h9 : Real.log (3.5:ℝ) < (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := lt_of_lt_of_le hlog35 h8
  rw [← Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 3.5)]
  exact h9

/-- `Δ_q ≤ 1/Q = 1/arcScale N` (`q ≥ 1`). -/
lemma paramDelta_le_inv_arcScale (N q : ℕ) (hN : 0 < N) (hq : 1 ≤ q) :
    paramDelta N q ≤ (arcScale N)⁻¹ := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hscale : 0 < arcScale N := by
    unfold arcScale
    have h1 : 0 < arcCutoff N := by unfold arcCutoff; exact Real.exp_pos _
    positivity
  rw [show (arcScale N)⁻¹ = 1 / arcScale N from by rw [one_div]]
  unfold paramDelta
  have hPQ : paramQ N = arcScale N := rfl
  rw [hPQ]
  exact div_le_div_of_nonneg_left (by norm_num) hscale (by nlinarith [hscale, hq1])

/-- `Q = arcScale N ≥ 7` (`N ≥ 100`,`2P² ≤ N`). -/
lemma arcScale_ge_seven (N : ℕ) (hN : 100 ≤ N)
    (hstrict : 2 * paramP N * paramP N ≤ (N:ℝ)) : (7:ℝ) ≤ arcScale N := by
  have hP : (3.5:ℝ) < paramP N := by
    unfold paramP; exact arcCutoff_gt_three_half N hN
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hQeq : arcScale N = (N:ℝ) / paramP N := by
    simp [arcScale, paramP]
  have h1 : 2 * paramP N * paramP N ≤ (N:ℝ) := hstrict
  have h2 : 2 * paramP N ≤ (N:ℝ) / paramP N := by
    rw [le_div_iff₀ hPpos]
    have h3 : (2 * paramP N) * paramP N = 2 * paramP N * paramP N := by ring
    rw [h3]
    exact h1
  have h4 : (7:ℝ) ≤ 2 * paramP N := by linarith
  rw [hQeq]
  linarith

/-- `2π·Δ_q ≤ 1` (`N ≥ 100`,`2P² ≤ N`,`q ≥ 1`). -/
lemma two_pi_paramDelta_le_one (N q : ℕ) (hN : 100 ≤ N)
    (hstrict : 2 * paramP N * paramP N ≤ (N:ℝ)) (hq : 1 ≤ q) :
    2 * Real.pi * paramDelta N q ≤ 1 := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hscale : 0 < arcScale N := by
    unfold arcScale
    have h1 : 0 < arcCutoff N := by unfold arcCutoff; exact Real.exp_pos _
    positivity
  have hQ7 : (7:ℝ) ≤ arcScale N := arcScale_ge_seven N hN hstrict
  have hΔ : paramDelta N q ≤ (arcScale N)⁻¹ := paramDelta_le_inv_arcScale N q (by omega) hq
  have hΔpos : 0 < paramDelta N q := paramDelta_pos N q (by omega) (by omega)
  have h1 : paramDelta N q ≤ 1/7 := by
    refine le_trans hΔ ?_
    rw [show (arcScale N)⁻¹ = 1 / arcScale N from by rw [one_div]]
    rw [div_le_div_iff₀ hscale (by norm_num)]
    linarith
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  nlinarith [h1, hpi, Real.pi_pos]


/-- Norm bound for `∫ v·E_F·e`: `‖∫_{−Δ}^{Δ} v·E_F·e‖ ≤ (2 + (2/π)log(ΔN))·sup‖E_F‖`. -/
lemma norm_integral_v_mul_EF_le (N : ℕ) (hN : 0 < N) (q a : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (Δ : ℝ) (hΔ : 0 < Δ) (hΔN : 1 ≤ Δ * (N:ℝ))
    (hsup : ∀ β : ℝ, β ∈ Set.Icc (-Δ) Δ → ‖EF N q a β‖ ≤ M) :
    ‖∫ β in (-Δ)..Δ, v N β * EF N q a β * e (-(N:ℝ)*β)‖
      ≤ (2 + (2/Real.pi) * Real.log (Δ*(N:ℝ))) * M := by
  have hΔle : (-Δ) ≤ Δ := by linarith
  have h1 : ‖∫ β in (-Δ)..Δ, v N β * EF N q a β * e (-(N:ℝ)*β)‖
      ≤ ∫ β in (-Δ)..Δ, ‖v N β * EF N q a β * e (-(N:ℝ)*β)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hΔle
  have hcont_e : Continuous (fun β : ℝ => e (-(N:ℝ)*β)) := by
    unfold e
    fun_prop
  have hcont1 : Continuous (fun β : ℝ => ‖v N β * EF N q a β * e (-(N:ℝ)*β)‖) := by
    apply Continuous.norm
    exact ((continuous_v N).mul (continuous_EF N q a)).mul hcont_e
  have hInt1 : IntervalIntegrable (fun β : ℝ => ‖v N β * EF N q a β * e (-(N:ℝ)*β)‖) volume (-Δ) Δ :=
    hcont1.intervalIntegrable _ _
  have hInt2 : IntervalIntegrable (fun β : ℝ => ‖v N β‖ * M) volume (-Δ) Δ :=
    (((continuous_v N).norm).mul continuous_const).intervalIntegrable _ _
  have hmono : (∫ β in (-Δ)..Δ, ‖v N β * EF N q a β * e (-(N:ℝ)*β)‖)
      ≤ ∫ β in (-Δ)..Δ, ‖v N β‖ * M := by
    apply intervalIntegral.integral_mono_on hΔle hInt1 hInt2
    intro β hβ
    have hβle : |β| ≤ Δ := by
      rw [abs_le]
      exact ⟨hβ.1, hβ.2⟩
    have hsup' : ‖EF N q a β‖ ≤ M := hsup β hβ
    calc ‖v N β * EF N q a β * e (-(N:ℝ)*β)‖
        = ‖v N β‖ * ‖EF N q a β‖ * ‖e (-(N:ℝ)*β)‖ := by rw [norm_mul, norm_mul]
      _ = ‖v N β‖ * ‖EF N q a β‖ := by rw [e_norm]; ring
      _ ≤ ‖v N β‖ * M := mul_le_mul_of_nonneg_left hsup' (norm_nonneg _)
  have hI : (∫ β in (-Δ)..Δ, ‖v N β‖ * M) = (∫ β in (-Δ)..Δ, ‖v N β‖) * M := by
    rw [intervalIntegral.integral_mul_const]
  calc ‖∫ β in (-Δ)..Δ, v N β * EF N q a β * e (-(N:ℝ)*β)‖
      ≤ ∫ β in (-Δ)..Δ, ‖v N β * EF N q a β * e (-(N:ℝ)*β)‖ := h1
    _ ≤ ∫ β in (-Δ)..Δ, ‖v N β‖ * M := hmono
    _ = (∫ β in (-Δ)..Δ, ‖v N β‖) * M := hI
    _ ≤ (2 + (2/Real.pi) * Real.log (Δ*(N:ℝ))) * M := by
        apply mul_le_mul_of_nonneg_right (integral_norm_v_le N hN Δ hΔ hΔN) hM


/-! ## Definition of the cross term and the three-term decomposition of (12.2) -/

/-- Main term (the `v²` part, first term of the original (12.2)). -/
noncomputable def mainTerm (N : ℕ) : ℂ :=
  (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
        (((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))^2 *
          (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * v N β * e (-(N:ℝ)*β))))
    + (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
        (((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))))

/-- Cross term `C_cross` (second term of the original (12.2) / (12.6)). -/
noncomputable def crossTerm (N : ℕ) : ℂ :=
  (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
        (2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ)) *
          (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β))))
    + (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
        2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF N 1 0 β * e (-(N:ℝ)*β)))

/-- The `E_F²` term (third term of the original (12.2)). -/
noncomputable def EFsqTerm (N : ℕ) : ℂ :=
  (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
        (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), EF N p.1 p.2 β * EF N p.1 p.2 β * e (-(N:ℝ)*β)))
    + (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
        (EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β)))

/-- **Three-term decomposition of (12.2)**: `C_𝔐 = mainTerm + crossTerm + EFsqTerm`. -/
theorem Cmin_majorArcs_decomp_three (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    Cmin (minorArcs N) N = mainTerm N + crossTerm N + EFsqTerm N := by
  rw [Cmin_majorArcs_decomp N hstrict]
  unfold mainTerm crossTerm EFsqTerm
  -- distribution of each term
  have hsplit : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
          ( ((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))^2
              * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * v N β * e (-(N:ℝ)*β))
          + 2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))
              * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β))
          + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), EF N p.1 p.2 β * EF N p.1 p.2 β * e (-(N:ℝ)*β)) )
        = e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
              (((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))^2
                * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * v N β * e (-(N:ℝ)*β)))
          + e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
              (2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))
                * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β)))
          + e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), EF N p.1 p.2 β * EF N p.1 p.2 β * e (-(N:ℝ)*β)) := by
    intro p hp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- split the triple integral of the `a = 0` term
  have hcont_e0 : Continuous (fun β : ℝ => e (-(N:ℝ)*β)) := by
    unfold e
    fun_prop
  have hIA : IntervalIntegrable
      (fun β : ℝ => (((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))))
      volume (-(paramDelta N 1)) (paramDelta N 1) :=
    ((continuous_const.mul (((continuous_v N).mul (continuous_v N)).mul hcont_e0))).intervalIntegrable _ _
  have hIB : IntervalIntegrable
      (fun β : ℝ => (2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF N 1 0 β * e (-(N:ℝ)*β))))
      volume (-(paramDelta N 1)) (paramDelta N 1) :=
    ((continuous_const.mul (((continuous_v N).mul (continuous_EF N 1 0)).mul hcont_e0))).intervalIntegrable _ _
  have hIC : IntervalIntegrable
      (fun β : ℝ => (EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β)))
      volume (-(paramDelta N 1)) (paramDelta N 1) :=
    ((((continuous_EF N 1 0).mul (continuous_EF N 1 0)).mul hcont_e0)).intervalIntegrable _ _
  rw [show (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
        ((((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))
         + 2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF N 1 0 β * e (-(N:ℝ)*β))
         + (EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β)))))
      = (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          (((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))))
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          (2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF N 1 0 β * e (-(N:ℝ)*β))))
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          (EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β))) from by
    rw [intervalIntegral.integral_add (hIA.add hIB) hIC,
      intervalIntegral.integral_add hIA hIB]]
  abel


/-! ## Per-arc upper bounds for `E_F` -/

/-- `g_−(N) = ((log N)/2)^{1/3} / (log log N)^{1/3}` (VK decay exponent). -/
noncomputable abbrev gMinus (N : ℕ) : ℝ :=
  (((Real.log (N:ℝ)) / 2) ^ ((1:ℝ)/3)) / ((Real.log (Real.log (N:ℝ))) ^ ((1:ℝ)/3))

/-- `N·Δ_q ≤ P`. -/
lemma N_mul_paramDelta_le_paramP (N q : ℕ) (hN : 0 < N) (hq : 1 ≤ q) :
    (N:ℝ) * paramDelta N q ≤ paramP N := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hPpos : 0 < paramP N := paramP_pos N
  have hΔ : paramDelta N q = paramP N / ((q:ℝ) * (N:ℝ)) := by
    unfold paramDelta paramQ arcScale paramP
    field_simp
  rw [hΔ]
  rw [show (N:ℝ) * (paramP N / ((q:ℝ) * (N:ℝ))) = paramP N / (q:ℝ) from by
    field_simp]
  rw [div_le_iff₀ hq0]
  nlinarith [hPpos]

/-- Per-arc `E_F` upper bound for the VK branch (`M_q`). -/
noncomputable def MqVK (N q : ℕ) (c₁ c₂ K₂ : ℝ) : ℝ :=
  (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / (eulerPhi q : ℝ)
    + Real.sqrt (q:ℝ) * (K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
          * (1 + 4*Real.pi*paramP N))
        + 2*K₂*((q:ℝ)+1)*Real.log (N:ℝ))
    + (2*paramP N + 2) * Real.log (N:ℝ)

/-- Per-arc `E_F` upper bound for the SW branch (`M_q`). -/
noncomputable def MqSW (N q : ℕ) (c₁ c₂ C : ℝ) : ℝ :=
  (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / (eulerPhi q : ℝ)
    + Real.sqrt (q:ℝ) * (C * (((N:ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
          * (1 + 4*Real.pi*paramP N))
        + 2*C*((q:ℝ)+1)*Real.log (N:ℝ))
    + (2*paramP N + 2) * Real.log (N:ℝ)

/-- Replace `(1+4πN|β|)` by `(1+4πP)` under `|β| ≤ Δ_q`. -/
lemma one_add_four_pi_mul_abs_le (N q : ℕ) (hN : 0 < N) (hq : 1 ≤ q) (β : ℝ)
    (hβ : |β| ≤ paramDelta N q) :
    1 + 4 * Real.pi * (N:ℝ) * |β| ≤ 1 + 4 * Real.pi * paramP N := by
  have hβabs : (N:ℝ) * |β| ≤ paramP N := by
    have h1 : (N:ℝ) * |β| ≤ (N:ℝ) * paramDelta N q :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    exact le_trans h1 (N_mul_paramDelta_le_paramP N q hN hq)
  have := Real.pi_pos
  nlinarith

/-- **Per-arc sup bound for the VK branch**: `|E_F N q a β| ≤ MqVK` (`|β| ≤ Δ_q`, `q ≠ q₁`). -/
lemma EF_sup_arc_VK (N q a : ℕ) {c₁ c₂ K₂ : ℝ} {q₁ N_abs : ℕ}
    (hVK : ∀ (q : ℕ), 1 ≤ q → q ≠ q₁ → ∀ N : ℕ, N_abs ≤ N → (q:ℝ) ≤ arcCutoff N →
      ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
        ‖EF N q a β‖ ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / (eulerPhi q : ℝ)
            + Real.sqrt (q:ℝ) * (K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ))
    (hK₂ : 0 ≤ K₂)
    (hN : N_abs ≤ N) (hq : 1 ≤ q) (hqne : q ≠ q₁) (hqP : (q:ℝ) ≤ arcCutoff N)
    (ha : Nat.Coprime a q) (hN100 : 100 ≤ N)
    (hstrict : 2 * paramP N * paramP N ≤ (N:ℝ)) :
    ∀ β : ℝ, |β| ≤ paramDelta N q → ‖EF N q a β‖ ≤ MqVK N q c₁ c₂ K₂ := by
  intro β hβ
  have hNpos : 0 < N := by omega
  have hβ' : |β| ≤ (arcScale N)⁻¹ :=
    le_trans hβ (paramDelta_le_inv_arcScale N q hNpos hq)
  have hβ2 : 2 * Real.pi * |β| ≤ 1 := by
    have h1 : 2 * Real.pi * |β| ≤ 2 * Real.pi * paramDelta N q :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    exact le_trans h1 (two_pi_paramDelta_le_one N q hN100 hstrict hq)
  have hb := hVK q hq hqne N hN hqP a ha β hβ' hβ2
  have hfac : 1 + 4 * Real.pi * (N:ℝ) * |β| ≤ 1 + 4 * Real.pi * paramP N :=
    one_add_four_pi_mul_abs_le N q hNpos hq β hβ
  have hSpos : (0:ℝ) ≤ (N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1 := by positivity
  have hterm : K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
        * (1 + 4 * Real.pi * (N:ℝ) * |β|))
      ≤ K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
        * (1 + 4 * Real.pi * paramP N)) := by
    apply mul_le_mul_of_nonneg_left _ hK₂
    exact mul_le_mul_of_nonneg_left hfac hSpos
  have hnonneg : (0:ℝ) ≤ Real.sqrt (q:ℝ) := Real.sqrt_nonneg _
  rw [MqVK]
  have h2 : Real.sqrt (q:ℝ) * (K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
          * (1 + 4 * Real.pi * (N:ℝ) * |β|))
        + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
      ≤ Real.sqrt (q:ℝ) * (K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
          * (1 + 4 * Real.pi * paramP N))
        + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hnonneg
    linarith [hterm]
  simp only [paramP] at h2 ⊢
  linarith [hb, h2]


/-- **Per-arc sup bound for the SW branch**: `|E_F N q a β| ≤ MqSW` (`|β| ≤ Δ_q`, modulus `q₁`). -/
lemma EF_sup_arc_SW (N q a : ℕ) {c₁ c₂ C : ℝ} {N_abs q₁ : ℕ}
    (hSW : ∀ (N : ℕ), N_abs ≤ N → (q₁:ℝ) ≤ arcCutoff N → (q₁:ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ) →
      ∀ a : ℕ, Nat.Coprime a q₁ → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
        ‖EF N q₁ a β‖ ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / (eulerPhi q₁ : ℝ)
            + Real.sqrt (q₁:ℝ) * (C * (((N:ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * C * ((q₁:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ))
    (hC : 0 ≤ C)
    (hq1 : 1 ≤ q₁)
    (hq : q = q₁)
    (hN : N_abs ≤ N) (hN100 : 100 ≤ N)
    (hqP : (q₁:ℝ) ≤ arcCutoff N) (hqle : (q₁:ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ))
    (ha : Nat.Coprime a q₁)
    (hstrict : 2 * paramP N * paramP N ≤ (N:ℝ)) :
    ∀ β : ℝ, |β| ≤ paramDelta N q → ‖EF N q a β‖ ≤ MqSW N q c₁ c₂ C := by
  intro β hβ
  rw [hq] at hβ ⊢
  have hNpos : 0 < N := by omega
  have hβ' : |β| ≤ (arcScale N)⁻¹ :=
    le_trans hβ (paramDelta_le_inv_arcScale N q₁ hNpos hq1)
  have hβ2 : 2 * Real.pi * |β| ≤ 1 := by
    have h1 : 2 * Real.pi * |β| ≤ 2 * Real.pi * paramDelta N q₁ :=
      mul_le_mul_of_nonneg_left hβ (by positivity)
    exact le_trans h1 (two_pi_paramDelta_le_one N q₁ hN100 hstrict hq1)
  have hb := hSW N hN hqP hqle a ha β hβ' hβ2
  have hfac : 1 + 4 * Real.pi * (N:ℝ) * |β| ≤ 1 + 4 * Real.pi * paramP N :=
    one_add_four_pi_mul_abs_le N q₁ hNpos hq1 β hβ
  have hSpos : (0:ℝ) ≤ (N:ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (N:ℝ))) + 1 := by positivity
  have hterm : C * (((N:ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
        * (1 + 4 * Real.pi * (N:ℝ) * |β|))
      ≤ C * (((N:ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
        * (1 + 4 * Real.pi * paramP N)) := by
    apply mul_le_mul_of_nonneg_left _ hC
    exact mul_le_mul_of_nonneg_left hfac hSpos
  have hnonneg : (0:ℝ) ≤ Real.sqrt (q₁:ℝ) := Real.sqrt_nonneg _
  rw [MqSW]
  have h2 : Real.sqrt (q₁:ℝ) * (C * (((N:ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
          * (1 + 4 * Real.pi * (N:ℝ) * |β|))
        + 2 * C * ((q₁:ℝ) + 1) * Real.log (N:ℝ))
      ≤ Real.sqrt (q₁:ℝ) * (C * (((N:ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
          * (1 + 4 * Real.pi * paramP N))
        + 2 * C * ((q₁:ℝ) + 1) * Real.log (N:ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hnonneg
    linarith [hterm]
  simp only [paramP] at h2 ⊢
  linarith [hb, h2]


/-! ## Per-arc integral estimates -/

/-- `1 ≤ N·Δ_q` (`q ≤ P`). -/
lemma one_le_paramDelta_mul_N (N q : ℕ) (hN : 0 < N) (hq : 1 ≤ q)
    (hqP : (q:ℝ) ≤ paramP N) : 1 ≤ paramDelta N q * (N:ℝ) := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hPpos : 0 < paramP N := paramP_pos N
  have hΔ : paramDelta N q = paramP N / ((q:ℝ) * (N:ℝ)) := by
    unfold paramDelta paramQ arcScale paramP
    field_simp
  rw [hΔ]
  rw [show paramP N / ((q:ℝ) * (N:ℝ)) * (N:ℝ) = paramP N / (q:ℝ) from by field_simp]
  rw [le_div_iff₀ hq0]
  linarith

/-- `log(N·Δ_q) ≤ L^{1/4}` (`q ≤ P`,`N ≥ 1`). -/
lemma log_paramDelta_mul_N_le (N q : ℕ) (hN : 0 < N) (hq : 1 ≤ q)
    (hqP : (q:ℝ) ≤ paramP N) :
    Real.log (paramDelta N q * (N:ℝ)) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := by
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hPpos : 0 < paramP N := paramP_pos N
  have hNΔ : paramDelta N q * (N:ℝ) ≤ paramP N := by
    rw [mul_comm]
    exact N_mul_paramDelta_le_paramP N q hN hq
  have hpos : 0 < paramDelta N q * (N:ℝ) :=
    mul_pos (paramDelta_pos N q hN hq) hNpos
  rw [show (Real.log (N:ℝ)) ^ ((1:ℝ)/4) = Real.log (paramP N) from by
    unfold paramP arcCutoff
    rw [Real.log_exp]]
  exact Real.log_le_log hpos hNΔ

/-- **Per-arc cross-term integral bound**: `|2μ/φ·∫ v·E_F·e| ≤ (2/φ)·(2+(2/π)L^{1/4})·M`. -/
lemma cross_term_arc_le (N q a : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hsup : ∀ β : ℝ, |β| ≤ paramDelta N q → ‖EF N q a β‖ ≤ M)
    (hN : 0 < N) (hq : 1 ≤ q) (hqP : (q:ℝ) ≤ paramP N) :
    ‖2*((moebius q : ℂ)/(eulerPhi q : ℂ)) *
        (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * EF N q a β * e (-(N:ℝ)*β))‖
      ≤ (2/(eulerPhi q : ℝ)) * ((2 + (2/Real.pi) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) * M) := by
  have hqpos : 0 < q := by omega
  have hφpos : (0:ℝ) < (eulerPhi q : ℝ) := by
    have h := eulerPhi_pos q hqpos
    exact_mod_cast h
  have hΔpos : 0 < paramDelta N q := paramDelta_pos N q hN hqpos
  have hΔN : 1 ≤ paramDelta N q * (N:ℝ) := one_le_paramDelta_mul_N N q hN hq hqP
  have hsupI : ∀ β : ℝ, β ∈ Set.Icc (-(paramDelta N q)) (paramDelta N q) → ‖EF N q a β‖ ≤ M := by
    intro β hβ
    apply hsup
    rw [abs_le]
    exact ⟨hβ.1, hβ.2⟩
  have hI := norm_integral_v_mul_EF_le N hN q a M hM (paramDelta N q) hΔpos hΔN hsupI
  have hlog : Real.log (paramDelta N q * (N:ℝ)) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) :=
    log_paramDelta_mul_N_le N q hN hq hqP
  have hI2 : (2 + (2/Real.pi) * Real.log (paramDelta N q * (N:ℝ))) * M
      ≤ (2 + (2/Real.pi) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    have h2 : (2/Real.pi) * Real.log (paramDelta N q * (N:ℝ))
        ≤ (2/Real.pi) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := by
      apply mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith
  have hμ : ‖(moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact moebius_abs_le_one q
  have hφ1 : ‖((eulerPhi q : ℂ))‖ = (eulerPhi q : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφpos]
  calc ‖2*((moebius q : ℂ)/(eulerPhi q : ℂ)) *
        (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * EF N q a β * e (-(N:ℝ)*β))‖
      = ‖2*((moebius q : ℂ)/(eulerPhi q : ℂ))‖ *
          ‖∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * EF N q a β * e (-(N:ℝ)*β)‖ :=
        norm_mul _ _
    _ ≤ ‖2*((moebius q : ℂ)/(eulerPhi q : ℂ))‖ *
          ((2 + (2/Real.pi) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) * M) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        linarith [hI, hI2]
    _ ≤ (2/(eulerPhi q : ℝ)) * ((2 + (2/Real.pi) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) * M) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [show ‖2*((moebius q : ℂ)/(eulerPhi q : ℂ))‖ = 2 * ‖(moebius q : ℂ)/(eulerPhi q : ℂ)‖ from by
          rw [show (2:ℂ) * ((moebius q : ℂ)/(eulerPhi q : ℂ)) = ((2:ℝ) : ℂ) * ((moebius q : ℂ)/(eulerPhi q : ℂ)) from by norm_num]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]]
        rw [norm_div, hφ1]
        have h2 : ‖(moebius q : ℂ)‖ / (eulerPhi q : ℝ) ≤ 1 / (eulerPhi q : ℝ) := by
          apply div_le_div_of_nonneg_right hμ hφpos.le
        calc 2 * (‖(moebius q : ℂ)‖ / (eulerPhi q : ℝ))
            ≤ 2 * (1 / (eulerPhi q : ℝ)) := by
              apply mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ = 2/(eulerPhi q : ℝ) := by ring


/-- Uniform (`q`-independent) upper bound for `E_F`. -/
noncomputable def Mg (N : ℕ) (e₁ e₂ e₃ K : ℝ) : ℝ :=
  (N:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
    + Real.sqrt (paramP N) * (K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
            + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N))
        + 2*K*(paramP N + 1)*Real.log (N:ℝ))
    + (2*paramP N + 2) * Real.log (N:ℝ)

/-- `1 < log N` (`N ≥ 100`). -/
lemma one_lt_log_of_ge_100 (N : ℕ) (hN : 100 ≤ N) : (1:ℝ) < Real.log (N:ℝ) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [Real.lt_log_iff_exp_lt hNpos]
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h2 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
  linarith

/-- `g_−(N) ≥ 0` (`N ≥ 100`). -/
lemma gMinus_nonneg (N : ℕ) (hN : 100 ≤ N) : 0 ≤ gMinus N := by
  rw [show gMinus N = (((Real.log (N:ℝ))/2) ^ ((1:ℝ)/3)) / ((Real.log (Real.log (N:ℝ))) ^ ((1:ℝ)/3)) from rfl]
  have hLpos : 0 < Real.log (N:ℝ) := by
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [Real.lt_log_iff_exp_lt hNpos]
    rw [Real.exp_zero]
    exact_mod_cast (by omega : 1 < N)
  have hloglog : 0 < Real.log (Real.log (N:ℝ)) := Real.log_pos (one_lt_log_of_ge_100 N hN)
  have h1 : 0 < ((Real.log (N:ℝ))/2) ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos (by linarith) _
  have h2 : 0 < (Real.log (Real.log (N:ℝ))) ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos hloglog _
  positivity

/-- `MqVK ≤ Mg` (uniform constants, `q ≤ P`, `N ≥ 100`). -/
lemma MqVK_le_Mg (N q : ℕ) {c₁ c₂ e₁ e₂ e₃ K K₂ : ℝ}
    (hK0 : 0 ≤ K) (hK : K₂ ≤ K) (hK₂0 : 0 ≤ K₂) (he₁ : e₁ ≤ c₁) (he₂ : e₂ ≤ c₂)
    (hN100 : 100 ≤ N) (hq : 1 ≤ q) (hqP : (q:ℝ) ≤ paramP N) :
    MqVK N q c₁ c₂ K₂ ≤ Mg N e₁ e₂ e₃ K := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLnn : 0 ≤ Real.log (N:ℝ) := le_trans (by norm_num) (one_lt_log_of_ge_100 N hN100).le
  have hφ1 : (1:ℝ) ≤ eulerPhi q := eulerPhi_ge_one q (by omega)
  have hφpos : (0:ℝ) < eulerPhi q := eulerPhi_pos q (by omega)
  have hsL : 0 ≤ Real.sqrt (Real.log (N:ℝ)) := Real.sqrt_nonneg _
  -- T1
  have hexp₁ : Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ)))
      ≤ Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [he₁, hsL]
  have hT1 : (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
      ≤ (N:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) := by
    have h1 : (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
        ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) := by
      rw [div_le_iff₀ hφpos]
      have h0 : (0:ℝ) ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) := by positivity
      nlinarith [hφ1, h0]
    have h2 : (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ)))
        ≤ (N:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) :=
      mul_le_mul_of_nonneg_left hexp₁ hNpos.le
    linarith [h1, h2]
  -- T2
  have hg : 0 ≤ gMinus N := gMinus_nonneg N hN100
  have hexp₂ : Real.exp (-c₂ * gMinus N) ≤ Real.exp (-e₂ * gMinus N) := by
    apply Real.exp_le_exp.mpr
    nlinarith [he₂, hg]
  have hS : (N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1
      ≤ (N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) + 1 := by
    have h1 : (N:ℝ) * Real.exp (-c₂ * gMinus N) ≤ (N:ℝ) * Real.exp (-e₂ * gMinus N) :=
      mul_le_mul_of_nonneg_left hexp₂ hNpos.le
    have h2 : (0:ℝ) ≤ (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) := by positivity
    linarith
  have hsqr : Real.sqrt (q:ℝ) ≤ Real.sqrt (paramP N) := Real.sqrt_le_sqrt hqP
  have hq1 : (q:ℝ) + 1 ≤ paramP N + 1 := by linarith
  have hfacP : (0:ℝ) ≤ 1 + 4*Real.pi*paramP N := by
    have h1 : 0 < paramP N := paramP_pos N
    have h2 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hSg0 : (0:ℝ) ≤ (N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) + 1 := by positivity
  have hinner : K₂ * ((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N)
        + 2*K₂*((q:ℝ)+1)*Real.log (N:ℝ)
      ≤ K * (((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N))
        + 2*K*(paramP N + 1)*Real.log (N:ℝ) := by
    have h1 : K₂ * ((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N)
        ≤ K₂ * (((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N)) := by
      rw [show K₂ * ((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N)
          = K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N)) from by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS hfacP) hK₂0
    have h2 : K₂ * (((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N))
        ≤ K * (((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N)) := by
      exact mul_le_mul_of_nonneg_right hK (by positivity)
    have h3 : 2*K₂*((q:ℝ)+1)*Real.log (N:ℝ) ≤ 2*K*(paramP N + 1)*Real.log (N:ℝ) := by
      have hq1' : (0:ℝ) ≤ (q:ℝ) + 1 := by positivity
      have hP1' : (0:ℝ) ≤ paramP N + 1 := by
        have h1 : 0 < paramP N := paramP_pos N
        linarith
      have haux : 2*K₂*((q:ℝ)+1) ≤ 2*K*(paramP N + 1) := by
        nlinarith [hK0, hK, hK₂0, hq1, hq1', hP1']
      exact mul_le_mul_of_nonneg_right haux hLnn
    linarith [h1, h2, h3]
  unfold MqVK Mg
  have hT2 : Real.sqrt (q:ℝ) * (K₂ * ((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
          * (1 + 4*Real.pi*paramP N)
        + 2*K₂*((q:ℝ)+1)*Real.log (N:ℝ))
      ≤ Real.sqrt (paramP N) * (K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
            + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N))
        + 2*K*(paramP N + 1)*Real.log (N:ℝ)) := by
    calc Real.sqrt (q:ℝ) * (K₂ * ((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
            * (1 + 4*Real.pi*paramP N) + 2*K₂*((q:ℝ)+1)*Real.log (N:ℝ))
        ≤ Real.sqrt (paramP N) * (K₂ * ((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
            * (1 + 4*Real.pi*paramP N) + 2*K₂*((q:ℝ)+1)*Real.log (N:ℝ)) := by
          apply mul_le_mul_of_nonneg_right hsqr
          positivity
      _ ≤ Real.sqrt (paramP N) * (K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
              + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
              + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N))
          + 2*K*(paramP N + 1)*Real.log (N:ℝ)) := by
          exact mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _)
  linarith [hT1, hT2]


/-- `MqSW ≤ Mg` (uniform constants, `q₁ ≤ P`, `N ≥ 100`). -/
lemma MqSW_le_Mg (N q : ℕ) {d₁ d₂ e₁ e₂ e₃ K C : ℝ}
    (hK0 : 0 ≤ K) (hC : C ≤ K) (hC0 : 0 ≤ C) (he₁ : e₁ ≤ d₁) (he₃ : e₃ ≤ d₂)
    (hN100 : 100 ≤ N) (hq : 1 ≤ q) (hqP : (q:ℝ) ≤ paramP N) :
    MqSW N q d₁ d₂ C ≤ Mg N e₁ e₂ e₃ K := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLnn : 0 ≤ Real.log (N:ℝ) := le_trans (by norm_num) (one_lt_log_of_ge_100 N hN100).le
  have hφ1 : (1:ℝ) ≤ eulerPhi q := eulerPhi_ge_one q (by omega)
  have hφpos : (0:ℝ) < eulerPhi q := eulerPhi_pos q (by omega)
  have hsL : 0 ≤ Real.sqrt (Real.log (N:ℝ)) := Real.sqrt_nonneg _
  -- T1
  have hexp₁ : Real.exp (-d₁ * Real.sqrt (Real.log (N:ℝ)))
      ≤ Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [he₁, hsL]
  have hT1 : (N:ℝ) * Real.exp (-d₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
      ≤ (N:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) := by
    have h1 : (N:ℝ) * Real.exp (-d₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
        ≤ (N:ℝ) * Real.exp (-d₁ * Real.sqrt (Real.log (N:ℝ))) := by
      rw [div_le_iff₀ hφpos]
      have h0 : (0:ℝ) ≤ (N:ℝ) * Real.exp (-d₁ * Real.sqrt (Real.log (N:ℝ))) := by positivity
      nlinarith [hφ1, h0]
    have h2 : (N:ℝ) * Real.exp (-d₁ * Real.sqrt (Real.log (N:ℝ)))
        ≤ (N:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) :=
      mul_le_mul_of_nonneg_left hexp₁ hNpos.le
    linarith [h1, h2]
  -- T2
  have hexp₃ : Real.exp (-d₂ * Real.sqrt (Real.log (N:ℝ)))
      ≤ Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [he₃, hsL]
  have hS : (N:ℝ) * Real.exp (-d₂ * Real.sqrt (Real.log (N:ℝ))) + 1
      ≤ (N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) + 1 := by
    have h1 : (N:ℝ) * Real.exp (-d₂ * Real.sqrt (Real.log (N:ℝ)))
        ≤ (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) :=
      mul_le_mul_of_nonneg_left hexp₃ hNpos.le
    have h2 : (0:ℝ) ≤ (N:ℝ) * Real.exp (-e₂ * gMinus N) := by positivity
    have h3 : (0:ℝ) ≤ Real.sqrt (N:ℝ) := Real.sqrt_nonneg _
    linarith
  have hsqr : Real.sqrt (q:ℝ) ≤ Real.sqrt (paramP N) := Real.sqrt_le_sqrt hqP
  have hq1 : (q:ℝ) + 1 ≤ paramP N + 1 := by linarith
  have hfacP : (0:ℝ) ≤ 1 + 4*Real.pi*paramP N := by
    have h1 : 0 < paramP N := paramP_pos N
    have h2 : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hinner : C * (((N:ℝ) * Real.exp (-d₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
          * (1 + 4*Real.pi*paramP N))
        + 2*C*((q:ℝ)+1)*Real.log (N:ℝ)
      ≤ K * (((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N))
        + 2*K*(paramP N + 1)*Real.log (N:ℝ) := by
    have h1 : C * (((N:ℝ) * Real.exp (-d₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
          * (1 + 4*Real.pi*paramP N))
        ≤ C * (((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS hfacP) hC0
    have h2 : C * (((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N))
        ≤ K * (((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N)) := by
      exact mul_le_mul_of_nonneg_right hC (by positivity)
    have h3 : 2*C*((q:ℝ)+1)*Real.log (N:ℝ) ≤ 2*K*(paramP N + 1)*Real.log (N:ℝ) := by
      have hq1' : (0:ℝ) ≤ (q:ℝ) + 1 := by positivity
      have hP1' : (0:ℝ) ≤ paramP N + 1 := by
        have h1 : 0 < paramP N := paramP_pos N
        linarith
      have haux : 2*C*((q:ℝ)+1) ≤ 2*K*(paramP N + 1) := by
        nlinarith [hK0, hC, hC0, hq1, hq1', hP1']
      exact mul_le_mul_of_nonneg_right haux hLnn
    linarith [h1, h2, h3]
  unfold MqSW Mg
  have hT2 : Real.sqrt (q:ℝ) * (C * (((N:ℝ) * Real.exp (-d₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
          * (1 + 4*Real.pi*paramP N))
        + 2*C*((q:ℝ)+1)*Real.log (N:ℝ))
      ≤ Real.sqrt (paramP N) * (K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
            + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N))
        + 2*K*(paramP N + 1)*Real.log (N:ℝ)) := by
    calc Real.sqrt (q:ℝ) * (C * (((N:ℝ) * Real.exp (-d₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
            * (1 + 4*Real.pi*paramP N)) + 2*C*((q:ℝ)+1)*Real.log (N:ℝ))
        ≤ Real.sqrt (paramP N) * (C * (((N:ℝ) * Real.exp (-d₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
            * (1 + 4*Real.pi*paramP N)) + 2*C*((q:ℝ)+1)*Real.log (N:ℝ)) := by
          apply mul_le_mul_of_nonneg_right hsqr
          positivity
      _ ≤ Real.sqrt (paramP N) * (K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
              + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
              + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N))
          + 2*K*(paramP N + 1)*Real.log (N:ℝ)) := by
          exact mul_le_mul_of_nonneg_left hinner (Real.sqrt_nonneg _)
  linarith [hT1, hT2]


/-! ## Global `Mg` bound per arc -/

/-- VK branch: `|β| ≤ Δ_q`, `q ≠ q₁` ⟹ `‖E_F‖ ≤ Mg`. -/
lemma EF_arc_le_Mg_VK (N q a : ℕ) {c₁ c₂ K₂ e₁ e₂ e₃ K : ℝ} {q₁ N_abs : ℕ}
    (hVK : ∀ (q : ℕ), 1 ≤ q → q ≠ q₁ → ∀ N : ℕ, N_abs ≤ N → (q:ℝ) ≤ arcCutoff N →
      ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
        ‖EF N q a β‖ ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
            + Real.sqrt (q:ℝ) * (K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ))
    (hK0 : 0 ≤ K) (hK : K₂ ≤ K) (hK₂ : 0 ≤ K₂) (he₁ : e₁ ≤ c₁) (he₂ : e₂ ≤ c₂)
    (hN100 : 100 ≤ N) (hq : 1 ≤ q) (hqne : q ≠ q₁) (hqP : (q:ℝ) ≤ arcCutoff N)
    (ha : Nat.Coprime a q) (hstrict : 2 * paramP N * paramP N ≤ (N:ℝ)) (hN : N_abs ≤ N) :
    ∀ β : ℝ, |β| ≤ paramDelta N q → ‖EF N q a β‖ ≤ Mg N e₁ e₂ e₃ K := by
  intro β hβ
  have hsup := EF_sup_arc_VK N q a hVK hK₂ hN hq hqne hqP ha hN100 hstrict β hβ
  have hmono := MqVK_le_Mg (N := N) (q := q) (c₁ := c₁) (c₂ := c₂) (e₁ := e₁) (e₂ := e₂)
    (e₃ := e₃) (K := K) (K₂ := K₂) hK0 hK hK₂ he₁ he₂ hN100 hq (by exact hqP)
  exact le_trans hsup hmono

/-- SW branch: `|β| ≤ Δ_q`, `q = q₁` ⟹ `‖E_F‖ ≤ Mg`. -/
lemma EF_arc_le_Mg_SW (N q a : ℕ) {d₁ d₂ C e₁ e₂ e₃ K : ℝ} {N_abs q₁ : ℕ}
    (hSW : ∀ (N : ℕ), N_abs ≤ N → (q₁:ℝ) ≤ arcCutoff N → (q₁:ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ) →
      ∀ a : ℕ, Nat.Coprime a q₁ → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
        ‖EF N q₁ a β‖ ≤ (N:ℝ) * Real.exp (-d₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q₁
            + Real.sqrt (q₁:ℝ) * (C * (((N:ℝ) * Real.exp (-d₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * C * ((q₁:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ))
    (hK0 : 0 ≤ K) (hC : C ≤ K) (hC0 : 0 ≤ C) (he₁ : e₁ ≤ d₁) (he₃ : e₃ ≤ d₂)
    (hN100 : 100 ≤ N) (hq1 : 1 ≤ q₁) (hq : q = q₁)
    (hqP : (q₁:ℝ) ≤ arcCutoff N) (hqle : (q₁:ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ))
    (ha : Nat.Coprime a q₁) (hstrict : 2 * paramP N * paramP N ≤ (N:ℝ)) (hN : N_abs ≤ N) :
    ∀ β : ℝ, |β| ≤ paramDelta N q → ‖EF N q a β‖ ≤ Mg N e₁ e₂ e₃ K := by
  intro β hβ
  rw [hq] at hβ ⊢
  have hsup := EF_sup_arc_SW N q₁ a hSW hC0 hq1 rfl hN hN100 hqP hqle ha hstrict β hβ
  have hmono := MqSW_le_Mg (N := N) (q := q₁) (d₁ := d₁) (d₂ := d₂) (e₁ := e₁) (e₂ := e₂)
    (e₃ := e₃) (K := K) (C := C) hK0 hC hC0 he₁ he₃ hN100 hq1 (by exact hqP)
  exact le_trans hsup hmono


/-! ## Per-arc integral bounds and the number of arcs -/

/-- `K₀ = 2 + (2/π)L^{1/4}` (upper bound for `∫‖v‖`). -/
noncomputable def K0 (N : ℕ) : ℝ := 2 + (2/Real.pi) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)

/-- `K₀ ≥ 0`. -/
lemma K0_nonneg (N : ℕ) : 0 ≤ K0 N := by
  unfold K0
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have h1 : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := by
    by_cases hN : N = 0
    · subst hN; simp
    · exact Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) _
  positivity

/-- **Per-arc integral bound (global `Mg`)**: `‖2μ/φ·∫ v·E_F·e‖ ≤ 2K₀·Mg`. -/
lemma cross_arc_le_Mg (N q a : ℕ) (hMg : 0 ≤ Mg N e₁ e₂ e₃ K)
    (hsup : ∀ β : ℝ, |β| ≤ paramDelta N q → ‖EF N q a β‖ ≤ Mg N e₁ e₂ e₃ K)
    (hN : 0 < N) (hq : 1 ≤ q) (hqP : (q:ℝ) ≤ paramP N) :
    ‖2*((moebius q : ℂ)/(eulerPhi q : ℂ)) *
        (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * EF N q a β * e (-(N:ℝ)*β))‖
      ≤ 2 * K0 N * Mg N e₁ e₂ e₃ K := by
  have hφ1 : (1:ℝ) ≤ eulerPhi q := eulerPhi_ge_one q (by omega)
  have hφpos : (0:ℝ) < eulerPhi q := eulerPhi_pos q (by omega)
  have hK0 : 0 ≤ K0 N := K0_nonneg N
  have h1 := cross_term_arc_le N q a (Mg N e₁ e₂ e₃ K) hMg hsup hN hq hqP
  have h2 : (2/eulerPhi q) * (K0 N * Mg N e₁ e₂ e₃ K) ≤ 2 * K0 N * Mg N e₁ e₂ e₃ K := by
    have h3 : (2:ℝ)/eulerPhi q ≤ 2 := by
      rw [div_le_iff₀ hφpos]
      linarith
    have h4 : (0:ℝ) ≤ K0 N * Mg N e₁ e₂ e₃ K := by positivity
    calc (2/eulerPhi q) * (K0 N * Mg N e₁ e₂ e₃ K)
        ≤ 2 * (K0 N * Mg N e₁ e₂ e₃ K) := mul_le_mul_of_nonneg_right h3 h4
      _ = 2 * K0 N * Mg N e₁ e₂ e₃ K := by ring
  exact le_trans h1 h2

/-- Cardinality bound for `majorArcIndex N`: `≤ (⌊P⌋+1)²`. -/
lemma card_majorArcIndex_le (N : ℕ) :
    (majorArcIndex N).card ≤ (Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) := by
  unfold majorArcIndex
  refine le_trans (Finset.card_biUnion_le) ?_
  have h1 : ∀ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (((Finset.range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))).card
        ≤ Nat.floor (paramP N) + 1 := by
    intro q hq
    have hle : (((Finset.range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))).card ≤ q := by
      calc (((Finset.range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))).card
          ≤ ((Finset.range q).filter (fun a => Nat.Coprime a q)).card := Finset.card_image_le
        _ ≤ (Finset.range q).card := Finset.card_filter_le _ _
        _ = q := Finset.card_range q
    rw [Finset.mem_filter, Finset.mem_range] at hq
    omega
  calc (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (((Finset.range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))).card)
      ≤ ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (Nat.floor (paramP N) + 1) := by
        apply Finset.sum_le_sum
        intro q hq
        exact h1 q hq
    _ ≤ ∑ q ∈ Finset.range (Nat.floor (paramP N) + 1), (Nat.floor (paramP N) + 1) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · intro x hx hx'
          positivity
    _ = (Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) := by
        rw [Finset.sum_const, Finset.card_range]
        simp [smul_eq_mul, mul_comm]


/-- **Cross-term sum bound**: if each per-arc integral bound is `B`, then `‖crossTerm‖ ≤ (#arcs+1)·B`. -/
lemma crossTerm_norm_le (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hper : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      ‖2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ)) *
        (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β))‖ ≤ B)
    (hper0 : ‖2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) *
        (∫ β in (-(paramDelta N 1))..(paramDelta N 1), v N β * EF N 1 0 β * e (-(N:ℝ)*β))‖ ≤ B) :
    ‖crossTerm N‖ ≤ ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card * B + B := by
  unfold crossTerm
  have h1 : ‖∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
        e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
          (2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ)) *
            (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β)))‖
      ≤ ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card * B := by
    have hsumle : (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          ‖e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
            (2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ)) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β)))‖)
        ≤ ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), B := by
      apply Finset.sum_le_sum
      intro p hp
      rw [norm_mul]
      have he : ‖e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ)))‖ = 1 := e_norm _
      rw [he, one_mul]
      exact hper p hp
    calc ‖∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
        e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
          (2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ)) *
            (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β)))‖
        ≤ ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          ‖e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
            (2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ)) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), B := hsumle
      _ = ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ‖(∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
            (2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ)) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β))))
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF N 1 0 β * e (-(N:ℝ)*β)))‖
      ≤ ‖∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
            (2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ)) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β)))‖
        + ‖∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF N 1 0 β * e (-(N:ℝ)*β))‖ :=
        norm_add_le _ _
    _ ≤ ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card * B + B := by
        have h2 : ‖∫ β in (-(paramDelta N 1))..(paramDelta N 1),
            2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF N 1 0 β * e (-(N:ℝ)*β))‖
            = ‖2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) *
              (∫ β in (-(paramDelta N 1))..(paramDelta N 1), v N β * EF N 1 0 β * e (-(N:ℝ)*β))‖ := by
          rw [← intervalIntegral.integral_const_mul]
        rw [h2]
        linarith [h1, hper0]


/-! ## Threshold and positivity auxiliary lemmas -/

/-- A fixed constant is eventually dominated by `(log N)²`. -/
lemma eventually_const_le_log_sq (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (k:ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ) := by
  have h1 : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => (Real.log (N:ℝ)) ^ (2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2)).comp h1
  exact h2.eventually (eventually_ge_atTop (k:ℝ))

/-- A fixed constant is eventually dominated by `P = e^{L^{1/4}}`. -/
lemma eventually_const_le_arcCutoff (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (k:ℝ) ≤ arcCutoff N := by
  have h1 : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp h1
  have h3 : Tendsto (fun N : ℕ => arcCutoff N) atTop atTop := by
    unfold arcCutoff
    exact Real.tendsto_exp_atTop.comp h2
  exact h3.eventually (eventually_ge_atTop (k:ℝ))

/-- `Mg N e₁ e₂ e₃ K ≥ 0` (`N ≥ 100`,`K > 0`). -/
lemma Mg_nonneg (N : ℕ) (hN100 : 100 ≤ N) {e₁ e₂ e₃ K : ℝ} (hK : 0 < K) :
    0 ≤ Mg N e₁ e₂ e₃ K := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : 0 < paramP N := paramP_pos N
  have hLnn : 0 ≤ Real.log (N:ℝ) := le_trans (by norm_num) (one_lt_log_of_ge_100 N hN100).le
  unfold Mg
  have h1 : (0:ℝ) ≤ (N:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) := by positivity
  have h2 : (0:ℝ) ≤ (N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
      + Real.sqrt (N:ℝ) + 1 := by positivity
  have h3 : (0:ℝ) ≤ 1 + 4*Real.pi*paramP N := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have h4 : (0:ℝ) ≤ 2*K*(paramP N + 1)*Real.log (N:ℝ) := by positivity
  have h5 : (0:ℝ) ≤ (2*paramP N + 2) * Real.log (N:ℝ) := by positivity
  have h6 : (0:ℝ) ≤ Real.sqrt (paramP N) := Real.sqrt_nonneg _
  have h7 : (0:ℝ) ≤ K * (((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
      + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N)) := by positivity
  have h8 : (0:ℝ) ≤ Real.sqrt (paramP N) * (K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
      + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
      + Real.sqrt (N:ℝ) + 1) * (1 + 4*Real.pi*paramP N))
      + 2*K*(paramP N + 1)*Real.log (N:ℝ)) := by positivity
  linarith [h1, h8, h5]


/-! ## Instantiating the per-arc integral bound -/

/-- Instantiation of the per-arc integral bound: given the two `E_F` decay bounds, the cross-term integral over each arc is `≤ 2K₀·Mg`. -/
lemma cross_limit_per_arc (N : ℕ) (hN100 : 100 ≤ N)
    (hstrict : 2 * paramP N * paramP N ≤ (N:ℝ))
    {c₁ c₂ K₂ : ℝ} {q₁ N₀ : ℕ}
    (hVK : ∀ (q : ℕ), 1 ≤ q → q ≠ q₁ → ∀ N : ℕ, N₀ ≤ N → (q:ℝ) ≤ arcCutoff N →
      ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
        ‖EF N q a β‖ ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
            + Real.sqrt (q:ℝ) * (K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ))
    {d₁ d₂ C : ℝ} {M₀ : ℕ}
    (hSW : ∀ (N : ℕ), M₀ ≤ N → ((max q₁ 1 : ℕ):ℝ) ≤ arcCutoff N →
      ((max q₁ 1 : ℕ):ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ) →
      ∀ a : ℕ, Nat.Coprime a (max q₁ 1) → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
        ‖EF N (max q₁ 1) a β‖ ≤ (N:ℝ) * Real.exp (-d₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi (max q₁ 1)
            + Real.sqrt (((max q₁ 1 : ℕ)):ℝ) * (C * (((N:ℝ) * Real.exp (-d₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * C * ((((max q₁ 1 : ℕ)):ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ))
    {e₁ e₂ e₃ K : ℝ} (hKpos : 0 < K) (hK0 : 0 ≤ K) (hKgeK₂ : K₂ ≤ K)
    (hKgeC : C ≤ K) (hK₂0 : 0 ≤ K₂) (hC0 : 0 ≤ C)
    (he₁VK : e₁ ≤ c₁) (he₂ : e₂ ≤ c₂) (he₁SW : e₁ ≤ d₁) (he₃ : e₃ ≤ d₂)
    (hN₀ : N₀ ≤ N) (hM₀ : M₀ ≤ N)
    (hqP' : ((max q₁ 1 : ℕ):ℝ) ≤ arcCutoff N)
    (hqle' : ((max q₁ 1 : ℕ):ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ)) :
    ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      ‖2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ)) *
        (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β))‖
        ≤ 2 * K0 N * Mg N e₁ e₂ e₃ K := by
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpIdx, hp2⟩ := hp
  obtain ⟨hq1, hqFloor, ha_lt, ha_cop⟩ := mem_majorArcIndex.mp hpIdx
  -- basic fact
  have hNpos : 0 < N := by omega
  have hPpos : 0 < paramP N := paramP_pos N
  have hqP : (p.1:ℝ) ≤ arcCutoff N := by
    have h1 : (p.1:ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast hqFloor
    have h2 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le hPpos.le
    have h3 : paramP N = arcCutoff N := rfl
    linarith
  have hMg : 0 ≤ Mg N e₁ e₂ e₃ K := Mg_nonneg N hN100 hKpos
  -- branch: use SW when p.1 = q₁, otherwise VK
  by_cases hq₁ : p.1 = q₁
  · -- SW branch
    have hq₁1 : 1 ≤ q₁ := by omega
    have hqmax : max q₁ 1 = p.1 := by omega
    have hsup : ∀ β : ℝ, |β| ≤ paramDelta N p.1 → ‖EF N p.1 p.2 β‖ ≤ Mg N e₁ e₂ e₃ K := by
      intro β hβ
      have hcop : Nat.Coprime p.2 (max q₁ 1) := by rw [hqmax]; exact ha_cop
      have hsup' := EF_arc_le_Mg_SW (e₂ := e₂) N p.1 p.2 (q₁ := max q₁ 1) (N_abs := M₀) hSW hK0 hKgeC hC0
        he₁SW he₃ hN100 (le_max_right q₁ 1) (by rw [hqmax]) (by rw [hqmax]; exact hqP)
        hqle' hcop hstrict hM₀ β hβ
      exact hsup'
    exact cross_arc_le_Mg N p.1 p.2 hMg hsup hNpos hq1 hqP
  · -- VK branch
    have hsup : ∀ β : ℝ, |β| ≤ paramDelta N p.1 → ‖EF N p.1 p.2 β‖ ≤ Mg N e₁ e₂ e₃ K := by
      intro β hβ
      exact EF_arc_le_Mg_VK N p.1 p.2 (q₁ := q₁) (N_abs := N₀) hVK hK0 hKgeK₂ hK₂0 he₁VK he₂
        hN100 hq1 hq₁ hqP ha_cop hstrict hN₀ β hβ
    exact cross_arc_le_Mg N p.1 p.2 hMg hsup hNpos hq1 hqP


/-- Cross-term integral bound for the zero arc `(q,a) = (1,0)`. -/
lemma cross_limit_zero_arc (N : ℕ) (hN100 : 100 ≤ N)
    (hstrict : 2 * paramP N * paramP N ≤ (N:ℝ))
    {c₁ c₂ K₂ : ℝ} {q₁ N₀ : ℕ}
    (hVK : ∀ (q : ℕ), 1 ≤ q → q ≠ q₁ → ∀ N : ℕ, N₀ ≤ N → (q:ℝ) ≤ arcCutoff N →
      ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
        ‖EF N q a β‖ ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
            + Real.sqrt (q:ℝ) * (K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ))
    {d₁ d₂ C : ℝ} {M₀ : ℕ}
    (hSW : ∀ (N : ℕ), M₀ ≤ N → ((max q₁ 1 : ℕ):ℝ) ≤ arcCutoff N →
      ((max q₁ 1 : ℕ):ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ) →
      ∀ a : ℕ, Nat.Coprime a (max q₁ 1) → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
        ‖EF N (max q₁ 1) a β‖ ≤ (N:ℝ) * Real.exp (-d₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi (max q₁ 1)
            + Real.sqrt (((max q₁ 1 : ℕ)):ℝ) * (C * (((N:ℝ) * Real.exp (-d₂ * Real.sqrt (Real.log (N:ℝ))) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * C * ((((max q₁ 1 : ℕ)):ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ))
    {e₁ e₂ e₃ K : ℝ} (hKpos : 0 < K) (hK0 : 0 ≤ K) (hKgeK₂ : K₂ ≤ K)
    (hKgeC : C ≤ K) (hK₂0 : 0 ≤ K₂) (hC0 : 0 ≤ C)
    (he₁VK : e₁ ≤ c₁) (he₂ : e₂ ≤ c₂) (he₁SW : e₁ ≤ d₁) (he₃ : e₃ ≤ d₂)
    (hN₀ : N₀ ≤ N) (hM₀ : M₀ ≤ N)
    (hqP' : ((max q₁ 1 : ℕ):ℝ) ≤ arcCutoff N)
    (hqle' : ((max q₁ 1 : ℕ):ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ)) :
    ‖2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) *
        (∫ β in (-(paramDelta N 1))..(paramDelta N 1), v N β * EF N 1 0 β * e (-(N:ℝ)*β))‖
      ≤ 2 * K0 N * Mg N e₁ e₂ e₃ K := by
  have hNpos : 0 < N := by omega
  have hMg : 0 ≤ Mg N e₁ e₂ e₃ K := Mg_nonneg N hN100 hKpos
  have hcop1 : Nat.Coprime 0 1 := by decide
  have hqP1 : (1:ℝ) ≤ arcCutoff N := by
    have hPge : (1:ℝ) ≤ paramP N := paramP_ge_one N
    simpa [paramP] using hPge
  by_cases hq₁ : 1 = q₁
  · have hqmax : max q₁ 1 = 1 := by omega
    have hsup : ∀ β : ℝ, |β| ≤ paramDelta N 1 → ‖EF N 1 0 β‖ ≤ Mg N e₁ e₂ e₃ K := by
      intro β hβ
      have hcop : Nat.Coprime 0 (max q₁ 1) := by rw [hqmax]; exact hcop1
      exact EF_arc_le_Mg_SW (e₂ := e₂) N 1 0 (q₁ := max q₁ 1) (N_abs := M₀) hSW hK0 hKgeC hC0
        he₁SW he₃ hN100 (le_max_right q₁ 1) (by rw [hqmax])
        (by simpa [hqmax] using hqP1) (by simpa [hqmax] using hqle')
        hcop hstrict hM₀ β hβ
    exact cross_arc_le_Mg N 1 0 hMg hsup hNpos (by norm_num) (by simpa [paramP] using hqP1)
  · have hsup : ∀ β : ℝ, |β| ≤ paramDelta N 1 → ‖EF N 1 0 β‖ ≤ Mg N e₁ e₂ e₃ K := by
      intro β hβ
      exact EF_arc_le_Mg_VK N 1 0 (q₁ := q₁) (N_abs := N₀) hVK hK0 hKgeK₂ hK₂0 he₁VK he₂
        hN100 (by norm_num) hq₁ (by simpa using hqP1) hcop1 hstrict hN₀ β hβ
    exact cross_arc_le_Mg N 1 0 hMg hsup hNpos (by norm_num) (by simpa [paramP] using hqP1)


/-! ## Total bound for the cross term -/

/-- **Total bound for the cross term** (intermediate form of the original (12.6)):
`‖C_cross‖ ≤ ((⌊P⌋+1)²+1)·(2K₀·Mg)`. -/
theorem cross_term_bound :
    ∃ e₁ e₂ e₃ K : ℝ, (0 < e₁ ∧ 0 < e₂ ∧ 0 < e₃ ∧ 0 < K) ∧ ∃ N_abs : ℕ,
      ∀ N : ℕ, N_abs ≤ N → 2 * paramP N * paramP N ≤ (N:ℝ) →
        ‖crossTerm N‖
          ≤ (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
              * (2 * K0 N * Mg N e₁ e₂ e₃ K) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, K₂, hK₂, q₁, N₀, hVK⟩ := EF_bound_decay
  obtain ⟨d₁, hd₁, d₂, hd₂, C, hC, M₀, hSW₀⟩ := EF_bound_SW (max q₁ 1) (le_max_right q₁ 1)
  have hVK' : ∀ (q : ℕ), 1 ≤ q → q ≠ q₁ → ∀ N : ℕ, N₀ ≤ N → (q:ℝ) ≤ arcCutoff N →
      ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
        ‖EF N q a β‖ ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
            + Real.sqrt (q:ℝ) * (K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ) := by
    intro q hq hqne N hN hqP a ha β hβ hβ2
    have h := hVK q hq hqne N hN hqP a ha β hβ hβ2
    have hraw : ‖EF N q a β‖ ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
            + Real.sqrt (q:ℝ) * (K₂ * ((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|)
                + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ) := h
    calc ‖EF N q a β‖
        ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
            + Real.sqrt (q:ℝ) * (K₂ * ((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|)
                + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ) := hraw
      _ = (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
            + Real.sqrt (q:ℝ) * (K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ) := by ring
  set e₁ : ℝ := min c₁ d₁ with he₁def
  set e₂ : ℝ := min c₂ d₂ with he₂def
  set e₃ : ℝ := d₂ with he₃def
  set K : ℝ := 2 * max (max K₂ C) 1 + 2 with hKdef
  have he₁pos : 0 < e₁ := lt_min hc₁ hd₁
  have he₂pos : 0 < e₂ := lt_min hc₂ hd₂
  have he₃pos : 0 < e₃ := hd₂
  have hKpos : 0 < K := by rw [hKdef]; positivity
  have hK0 : 0 ≤ K := hKpos.le
  have hmaxK₂ : K₂ ≤ max (max K₂ C) 1 := le_trans (le_max_left K₂ C) (le_max_left _ _)
  have hmaxC : C ≤ max (max K₂ C) 1 := le_trans (le_max_right K₂ C) (le_max_left _ _)
  have hKgeK₂ : K₂ ≤ K := by rw [hKdef]; linarith
  have hKgeC : C ≤ K := by rw [hKdef]; linarith
  have hK₂0 : 0 ≤ K₂ := hK₂.le
  have hC0 : 0 ≤ C := hC.le
  have he₁VK : e₁ ≤ c₁ := by rw [he₁def]; exact min_le_left _ _
  have he₂ : e₂ ≤ c₂ := by rw [he₂def]; exact min_le_left _ _
  have he₁SW : e₁ ≤ d₁ := by rw [he₁def]; exact min_le_right _ _
  have he₃ : e₃ ≤ d₂ := by rw [he₃def]
  obtain ⟨Na, hNa⟩ := Filter.eventually_atTop.mp (eventually_const_le_log_sq (max q₁ 1))
  obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.mp (eventually_const_le_arcCutoff (max q₁ 1))
  refine ⟨e₁, e₂, e₃, K, ⟨he₁pos, he₂pos, he₃pos, hKpos⟩, max (max (max N₀ M₀) 100) (max Na Nb) + 1, ?_⟩
  intro N hN hstrict
  have hN₀ : N₀ ≤ N := by
    have h1 : N₀ ≤ max (max (max N₀ M₀) 100) (max Na Nb) := by omega
    omega
  have hM₀ : M₀ ≤ N := by
    have h1 : M₀ ≤ max (max (max N₀ M₀) 100) (max Na Nb) := by omega
    omega
  have hN100 : 100 ≤ N := by
    have h1 : 100 ≤ max (max (max N₀ M₀) 100) (max Na Nb) := by omega
    omega
  have hNa' : (((max q₁ 1 : ℕ)) : ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ) := hNa N (by omega)
  have hNb' : (((max q₁ 1 : ℕ)) : ℝ) ≤ arcCutoff N := hNb N (by omega)
  have hBnonneg : 0 ≤ 2 * K0 N * Mg N e₁ e₂ e₃ K := by
    have h1 : 0 ≤ K0 N := K0_nonneg N
    have h2 : 0 ≤ Mg N e₁ e₂ e₃ K := Mg_nonneg N hN100 hKpos
    positivity
  have hper := cross_limit_per_arc N hN100 hstrict hVK' hSW₀ hKpos hK0 hKgeK₂ hKgeC
    hK₂0 hC0 he₁VK he₂ he₁SW he₃ hN₀ hM₀ hNb' hNa'
  have hper0 := cross_limit_zero_arc N hN100 hstrict hVK' hSW₀ hKpos hK0 hKgeK₂ hKgeC
    hK₂0 hC0 he₁VK he₂ he₁SW he₃ hN₀ hM₀ hNb' hNa'
  have hsum := crossTerm_norm_le N (2 * K0 N * Mg N e₁ e₂ e₃ K) hBnonneg hper hper0
  -- reduce to `(card+1)·B ≤ ((⌊P⌋+1)²+1)·B`
  have hcard : (((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ)
      ≤ (((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ) : ℝ) := by
    have h1 : (majorArcIndex N).filter (fun p => 1 ≤ p.2) ⊆ majorArcIndex N := Finset.filter_subset _ _
    have h2 : ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card ≤ (majorArcIndex N).card :=
      Finset.card_le_card h1
    have h3 : (majorArcIndex N).card ≤ (Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) :=
      card_majorArcIndex_le N
    exact_mod_cast le_trans h2 h3
  have hstep : ‖crossTerm N‖ ≤ (((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card + 1)
      * (2 * K0 N * Mg N e₁ e₂ e₃ K) := by
    have heq : (((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ)
          * (2 * K0 N * Mg N e₁ e₂ e₃ K) + (2 * K0 N * Mg N e₁ e₂ e₃ K)
        = ((((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ) + 1)
          * (2 * K0 N * Mg N e₁ e₂ e₃ K) := by ring
    linarith [hsum]
  refine le_trans hstep ?_
  apply mul_le_mul_of_nonneg_right _ hBnonneg
  linarith [hcard]


open scoped Topology
/-- `exp(−c·x) → 0` (`x → +∞`,`c > 0`). -/
lemma tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-c * x)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => -c * x) atTop atBot := by
    rw [tendsto_atBot]
    intro a
    have h2 : ∀ᶠ x : ℝ in atTop, a / (-c) ≤ x := eventually_ge_atTop (a / (-c))
    filter_upwards [h2] with x hx
    have h3 : -c * (a / (-c)) = a := by
      field_simp
    nlinarith [hc, hx]
  exact Real.tendsto_exp_atBot.comp h1

/-- `exp(−c·√(log N)) → 0`. -/
lemma tendsto_exp_neg_sqrt_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => Real.exp (-c * Real.sqrt (Real.log (N:ℝ)))) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => Real.sqrt (Real.log (N:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  exact (tendsto_exp_neg_mul_atTop hc).comp h2

/-- `L^{1/4} → +∞` (`L = log N`). -/
lemma tendsto_log_quarter_atTop :
    Tendsto (fun N : ℕ => (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp h1

/-- `log L / √L → 0` (`L = log N`). -/
lemma tendsto_log_div_sqrt_zero :
    Tendsto (fun N : ℕ => Real.log (Real.log (N:ℝ)) / Real.sqrt (Real.log (N:ℝ)))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (nhds 0) := by
    have hlo := isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ) < 1/2)
    have h3 := hlo.tendsto_div_nhds_zero
    simpa [Real.sqrt_eq_rpow] using h3
  exact h2.comp h1

/-- **Exponent comparison**: `e^{kL^{1/4}+A log L} ≤ e^{c√L}` holds eventually. -/
lemma eventually_exp_quarter_poly_le (k A c : ℝ) (hk : 0 ≤ k) (hA : 0 ≤ A) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
        ≤ Real.exp (c * Real.sqrt (Real.log (N:ℝ))) := by
  -- two parts: k·L^{1/4} ≤ (c/2)√L and A·log L ≤ (c/2)√L
  have hquarter : ∀ᶠ N : ℕ in atTop, (2*k/c) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) :=
    tendsto_log_quarter_atTop.eventually (eventually_ge_atTop (2*k/c))
  have hlogdiv : ∀ᶠ N : ℕ in atTop,
      Real.log (Real.log (N:ℝ)) / Real.sqrt (Real.log (N:ℝ)) ≤ c/(2*max A 1) :=
    tendsto_log_div_sqrt_zero.eventually (eventually_le_nhds (by positivity))
  have hbig : ∀ᶠ N : ℕ in atTop, (0:ℝ) < Real.log (N:ℝ) := by
    apply Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact eventually_gt_atTop 0
  have hbig1 : ∀ᶠ N : ℕ in atTop, (1:ℝ) ≤ Real.log (N:ℝ) := by
    apply Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact eventually_ge_atTop 1
  filter_upwards [hquarter, hlogdiv, hbig, hbig1] with N hq hl hLpos hL1
  apply Real.exp_le_exp.mpr
  have hqpos : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := Real.rpow_nonneg hLpos.le _
  have hsqrt_eq : ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) * ((Real.log (N:ℝ)) ^ ((1:ℝ)/4))
      = Real.sqrt (Real.log (N:ℝ)) := by
    rw [← Real.rpow_add hLpos]
    rw [show (1:ℝ)/4 + 1/4 = (1:ℝ)/2 from by norm_num, ← Real.sqrt_eq_rpow]
  have h1 : k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
      ≤ (c/2) * Real.sqrt (Real.log (N:ℝ)) := by
    have hq2 : k ≤ (c/2) * ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
      have hcc : (0:ℝ) < c/2 := by linarith
      have heq : (c/2) * (2*k/c) = k := by
        field_simp
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hq hcc.le
    calc k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
        ≤ ((c/2) * ((Real.log (N:ℝ)) ^ ((1:ℝ)/4))) * ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) :=
          mul_le_mul_of_nonneg_right hq2 hqpos
      _ = (c/2) * Real.sqrt (Real.log (N:ℝ)) := by rw [mul_assoc, hsqrt_eq]
  have h2 : A * Real.log (Real.log (N:ℝ)) ≤ (c/2) * Real.sqrt (Real.log (N:ℝ)) := by
    have hspos : (0:ℝ) < Real.sqrt (Real.log (N:ℝ)) := Real.sqrt_pos.mpr hLpos
    have hAmax : A ≤ max A 1 := le_max_left _ _
    have hmaxpos : (0:ℝ) < max A 1 := by positivity
    have hstep : Real.log (Real.log (N:ℝ))
        ≤ (c/(2*max A 1)) * Real.sqrt (Real.log (N:ℝ)) := by
      have hl' := hl
      rw [div_le_iff₀ hspos] at hl'
      exact hl'
    calc A * Real.log (Real.log (N:ℝ))
        ≤ max A 1 * Real.log (Real.log (N:ℝ)) := by
          apply mul_le_mul_of_nonneg_right hAmax (Real.log_nonneg hL1)
      _ ≤ max A 1 * ((c/(2*max A 1)) * Real.sqrt (Real.log (N:ℝ))) := by
          apply mul_le_mul_of_nonneg_left hstep hmaxpos.le
      _ = (c/2) * Real.sqrt (Real.log (N:ℝ)) := by
          field_simp
  linarith [h1, h2]


/-- `log L / L^{1/4} → 0` (`L = log N`). -/
lemma tendsto_logLog_div_quarter_zero :
    Tendsto (fun N : ℕ => Real.log (Real.log (N:ℝ)) / (Real.log (N:ℝ)) ^ ((1:ℝ)/4))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1:ℝ)/4)) atTop (nhds 0) := by
    have hlo := isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ) < 1/4)
    have h3 := hlo.tendsto_div_nhds_zero
    simpa [Real.rpow_one] using h3
  have h2 : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact h1.comp h2

/-- Eventually `log L ≤ (L/2)^{1/4}` (`L = log N`). -/
lemma eventually_log_le_quarter :
    ∀ᶠ N : ℕ in atTop, Real.log (Real.log (N:ℝ)) ≤ (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4) := by
  have h1 : ∀ᶠ N : ℕ in atTop,
      Real.log (Real.log (N:ℝ)) / (Real.log (N:ℝ)) ^ ((1:ℝ)/4) ≤ (2:ℝ) ^ (-(1:ℝ)/4) :=
    tendsto_logLog_div_quarter_zero.eventually (eventually_le_nhds (Real.rpow_pos_of_pos (by norm_num) _))
  have h2 : ∀ᶠ N : ℕ in atTop, (1:ℝ) < Real.log (N:ℝ) := by
    have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact hL.eventually (eventually_gt_atTop 1)
  filter_upwards [h1, h2] with N hN hL1
  have hLpos : (0:ℝ) < Real.log (N:ℝ) := by linarith
  have hqpos : (0:ℝ) < (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos hLpos _
  have h3 : Real.log (Real.log (N:ℝ))
      ≤ (2:ℝ) ^ (-(1:ℝ)/4) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := by
    have h4 := mul_le_mul_of_nonneg_right hN hqpos.le
    rw [div_mul_cancel₀] at h4
    · simpa [mul_comm] using h4
    · exact ne_of_gt hqpos
  have h5 : (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4) = (2:ℝ) ^ (-(1:ℝ)/4) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := by
    rw [show Real.log (N:ℝ) / 2 = (2:ℝ)⁻¹ * Real.log (N:ℝ) from by ring]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹) hLpos.le]
    rw [show ((2:ℝ)⁻¹) ^ ((1:ℝ)/4) = (2:ℝ) ^ (-(1:ℝ)/4) from by
      rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2)]
      rw [show (2:ℝ) ^ ((-1:ℝ)/4) = 2 ^ (-(1/4:ℝ)) from by ring_nf]
      exact (Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (x := 2) (y := (1:ℝ)/4)).symm]
  rw [h5]
  exact h3

/-- Eventually `g_−(N) ≥ (L/2)^{1/4}`. -/
lemma eventually_gMinus_ge_quarter :
    ∀ᶠ N : ℕ in atTop,
      (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4) ≤ gMinus N := by
  have h1 : ∀ᶠ N : ℕ in atTop, Real.log (Real.log (N:ℝ)) ≤ (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4) :=
    eventually_log_le_quarter
  have h2 : ∀ᶠ N : ℕ in atTop, (1:ℝ) < Real.log (N:ℝ) := by
    have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact hL.eventually (eventually_gt_atTop 1)
  filter_upwards [h1, h2] with N hlog hL1
  have hLpos : (0:ℝ) < Real.log (N:ℝ) := by linarith
  have hlogpos : (0:ℝ) < Real.log (Real.log (N:ℝ)) := Real.log_pos hL1
  have hhalf : (0:ℝ) < Real.log (N:ℝ) / 2 := by linarith
  have hdenpos : (0:ℝ) < (Real.log (Real.log (N:ℝ))) ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos hlogpos _
  have hqpos : (0:ℝ) < (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos hhalf _
  -- main inequality: (L/2)^{1/4}·(logL)^{1/3} ≤ (L/2)^{1/3}
  have hlog13 : (Real.log (Real.log (N:ℝ))) ^ ((1:ℝ)/3)
      ≤ ((Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4)) ^ ((1:ℝ)/3) := by
    apply Real.rpow_le_rpow
    · exact (Real.log_pos (by linarith : (1:ℝ) < Real.log (N:ℝ))).le
    · exact hlog
    · norm_num
  have hmul : (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4) * (Real.log (Real.log (N:ℝ))) ^ ((1:ℝ)/3)
      ≤ (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/3) := by
    calc (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4) * (Real.log (Real.log (N:ℝ))) ^ ((1:ℝ)/3)
        ≤ (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4) * (((Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4)) ^ ((1:ℝ)/3)) := by
          apply mul_le_mul_of_nonneg_left hlog13 hqpos.le
      _ = (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/3) := by
          rw [← Real.rpow_mul hhalf.le, ← Real.rpow_add hhalf]
          norm_num
  rw [show gMinus N = (((Real.log (N:ℝ))/2) ^ ((1:ℝ)/3)) / ((Real.log (Real.log (N:ℝ))) ^ ((1:ℝ)/3)) from rfl]
  rw [le_div_iff₀ hdenpos]
  exact hmul


/-- `(L/2)^{1/4} → +∞`. -/
lemma tendsto_half_log_quarter_atTop :
    Tendsto (fun N : ℕ => (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4)) atTop atTop := by
  have h1 : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => Real.log (N:ℝ) / 2) atTop atTop := by
    have h3 : Tendsto (fun N : ℕ => Real.log (N:ℝ) * (1/2:ℝ)) atTop atTop :=
      h1.atTop_mul_const (by norm_num : (0:ℝ) < 1/2)
    simpa [div_eq_mul_inv] using h3
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp h2

/-- `e^{−δ·g_−(N)} → 0` (`δ > 0`). -/
lemma tendsto_exp_neg_gMinus {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => Real.exp (-δ * gMinus N)) atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ => Real.exp (-δ * (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4))) atTop (nhds 0) :=
    (tendsto_exp_neg_mul_atTop hδ).comp tendsto_half_log_quarter_atTop
  have h2 : ∀ᶠ N : ℕ in atTop,
      (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4) ≤ gMinus N := eventually_gMinus_ge_quarter
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with N
    have hpos : (0:ℝ) < Real.exp (-δ * gMinus N) := Real.exp_pos _
    linarith
  · intro b hb
    have h1 : ∀ᶠ N : ℕ in atTop,
        Real.exp (-δ * (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4)) < b :=
      hlim.eventually (Iio_mem_nhds hb)
    filter_upwards [h1, h2] with N hN hN2
    have hg : Real.exp (-δ * gMinus N) ≤ Real.exp (-δ * (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4)) := by
      apply Real.exp_le_exp.mpr
      have h1 : δ * (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4) ≤ δ * gMinus N :=
        mul_le_mul_of_nonneg_left hN2 hδ.le
      calc -δ * gMinus N
          = -(δ * gMinus N) := by ring
        _ ≤ -(δ * (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4)) := by linarith [h1]
        _ = -δ * (Real.log (N:ℝ) / 2) ^ ((1:ℝ)/4) := by ring
    linarith [hN, hg]


/-- `log N ≥ 0` (`N : ℕ`). -/
lemma log_natCast_nonneg (N : ℕ) : (0:ℝ) ≤ Real.log (N:ℝ) := by
  cases N with
  | zero => simp
  | succ n => exact Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))

/-- `P^k·L^A·e^{−δ√L} → 0`. -/
lemma tendsto_P_pow_mul_poly_exp_neg_sqrt (k A δ : ℝ) (hδ : 0 < δ) (hk : 0 ≤ k) (hA : 0 ≤ A) :
    Tendsto (fun N : ℕ => (paramP N) ^ k * (Real.log (N:ℝ)) ^ A
        * Real.exp (-δ * Real.sqrt (Real.log (N:ℝ)))) atTop (nhds 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => Real.exp (-(δ/2) * Real.sqrt (Real.log (N:ℝ)))) atTop (nhds 0) :=
    tendsto_exp_neg_sqrt_log (by linarith)
  have hquarter : ∀ᶠ N : ℕ in atTop,
      Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
        ≤ Real.exp ((δ/2) * Real.sqrt (Real.log (N:ℝ))) :=
    eventually_exp_quarter_poly_le k A (δ/2) hk hA (by linarith)
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with N
    have hP : (0:ℝ) < paramP N := paramP_pos N
    have h1 : (0:ℝ) < (paramP N) ^ k := Real.rpow_pos_of_pos hP _
    have h2 : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ A := Real.rpow_nonneg (log_natCast_nonneg N) _
    have h3 : (0:ℝ) < Real.exp (-δ * Real.sqrt (Real.log (N:ℝ))) := Real.exp_pos _
    have h0 : (0:ℝ) ≤ (paramP N) ^ k * (Real.log (N:ℝ)) ^ A
        * Real.exp (-δ * Real.sqrt (Real.log (N:ℝ))) :=
      mul_nonneg (mul_nonneg h1.le h2) h3.le
    linarith
  · intro b hb
    have h1 : ∀ᶠ N : ℕ in atTop,
        Real.exp (-(δ/2) * Real.sqrt (Real.log (N:ℝ))) < b :=
      hlim.eventually (Iio_mem_nhds hb)
    filter_upwards [hquarter, h1, eventually_gt_atTop (1:ℕ)] with N hq hbN hN1
    have hLpos : (0:ℝ) < Real.log (N:ℝ) :=
      Real.log_pos (by exact_mod_cast hN1)
    have hP : paramP N = Real.exp ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := rfl
    have hPk : (paramP N) ^ k = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
      rw [hP, ← Real.exp_mul, mul_comm]
    have hLA : (Real.log (N:ℝ)) ^ A = Real.exp (A * Real.log (Real.log (N:ℝ))) := by
      rw [Real.rpow_def_of_pos hLpos]
      ring_nf
    have hprod : (paramP N) ^ k * (Real.log (N:ℝ)) ^ A
        = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ))) := by
      rw [hPk, hLA, ← Real.exp_add]
    have hq' : k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ))
        ≤ (δ/2) * Real.sqrt (Real.log (N:ℝ)) := Real.exp_le_exp.mp hq
    calc (paramP N) ^ k * (Real.log (N:ℝ)) ^ A * Real.exp (-δ * Real.sqrt (Real.log (N:ℝ)))
        = Real.exp ((k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
            + (-δ * Real.sqrt (Real.log (N:ℝ)))) := by
          rw [hprod, ← Real.exp_add]
      _ ≤ Real.exp ((δ/2) * Real.sqrt (Real.log (N:ℝ)) + (-δ * Real.sqrt (Real.log (N:ℝ)))) :=
          Real.exp_le_exp.mpr (by linarith [hq'])
      _ = Real.exp (-(δ/2) * Real.sqrt (Real.log (N:ℝ))) := by
          congr 1
          ring
      _ < b := hbN


/-- Eventually `k·L^{1/4} + A·log L ≤ c·L` (`k,A ≥ 0`, `c > 0`). -/
lemma eventually_quarter_poly_le_linear (k A c : ℝ) (hk : 0 ≤ k) (hA : 0 ≤ A) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ))
      ≤ c * Real.log (N:ℝ) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- k L^{1/4} ≤ (c/2) L
  have h1 : ∀ᶠ N : ℕ in atTop, k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) ≤ (c/2) * Real.log (N:ℝ) := by
    have hquarter : ∀ᶠ N : ℕ in atTop, (2*k/c) ≤ (Real.log (N:ℝ)) ^ ((3:ℝ)/4) := by
      have hq : Tendsto (fun N : ℕ => (Real.log (N:ℝ)) ^ ((3:ℝ)/4)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).comp hL
      exact hq.eventually (eventually_ge_atTop (2*k/c))
    have hLpos : ∀ᶠ N : ℕ in atTop, (0:ℝ) < Real.log (N:ℝ) :=
      hL.eventually (eventually_gt_atTop 0)
    filter_upwards [hquarter, hLpos] with N hN hLp
    have hq4 : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := Real.rpow_nonneg hLp.le _
    have hq34 : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ ((3:ℝ)/4) := Real.rpow_nonneg hLp.le _
    have hca : (0:ℝ) < c/2 := by linarith
    have h2 : k ≤ (c/2) * ((Real.log (N:ℝ)) ^ ((3:ℝ)/4)) := by
      have heq : (c/2) * (2*k/c) = k := by field_simp
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hN hca.le
    have h3 : k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
        ≤ ((c/2) * ((Real.log (N:ℝ)) ^ ((3:ℝ)/4))) * ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) :=
      mul_le_mul_of_nonneg_right h2 hq4
    have h4 : ((Real.log (N:ℝ)) ^ ((3:ℝ)/4)) * ((Real.log (N:ℝ)) ^ ((1:ℝ)/4))
        = Real.log (N:ℝ) := by
      rw [← Real.rpow_add hLp]
      norm_num
    calc k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
        ≤ ((c/2) * ((Real.log (N:ℝ)) ^ ((3:ℝ)/4))) * ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := h3
      _ = (c/2) * Real.log (N:ℝ) := by rw [mul_assoc, h4]
  -- A log L ≤ (c/2) L
  have h2 : ∀ᶠ N : ℕ in atTop, A * Real.log (Real.log (N:ℝ)) ≤ (c/2) * Real.log (N:ℝ) := by
    have hratio : ∀ᶠ N : ℕ in atTop,
        Real.log (Real.log (N:ℝ)) / Real.log (N:ℝ) ≤ (c/2) / max A 1 := by
      have hlim : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        have hlo := isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ) < 1)
        have h3 := hlo.tendsto_div_nhds_zero
        simpa [Real.rpow_one] using h3
      have hle : (0:ℝ) < (c/2)/max A 1 :=
        div_pos (by linarith) (by positivity : (0:ℝ) < max A 1)
      exact (hlim.comp hL).eventually (eventually_le_nhds hle)
    have hLpos : ∀ᶠ N : ℕ in atTop, (0:ℝ) < Real.log (N:ℝ) :=
      hL.eventually (eventually_gt_atTop 0)
    have hL1 : ∀ᶠ N : ℕ in atTop, (1:ℝ) ≤ Real.log (N:ℝ) :=
      hL.eventually (eventually_ge_atTop 1)
    filter_upwards [hratio, hLpos, hL1] with N hrat hLp hL1'
    have hmaxpos : (0:ℝ) < max A 1 := by positivity
    have hstep : Real.log (Real.log (N:ℝ)) ≤ ((c/2)/max A 1) * Real.log (N:ℝ) := by
      have h' := hrat
      rw [div_le_iff₀ hLp] at h'
      exact h'
    have hAmax : A ≤ max A 1 := le_max_left _ _
    calc A * Real.log (Real.log (N:ℝ))
        ≤ max A 1 * Real.log (Real.log (N:ℝ)) := by
          apply mul_le_mul_of_nonneg_right hAmax (Real.log_nonneg hL1')
      _ ≤ max A 1 * (((c/2)/max A 1) * Real.log (N:ℝ)) := by
          apply mul_le_mul_of_nonneg_left hstep hmaxpos.le
      _ = (c/2) * Real.log (N:ℝ) := by field_simp
  filter_upwards [h1, h2] with N hN1 hN2
  linarith


/-- `P^k·L^A/N → 0`. -/
lemma tendsto_P_pow_mul_poly_div_N (k A : ℝ) (hk : 0 ≤ k) (hA : 0 ≤ A) :
    Tendsto (fun N : ℕ => (paramP N) ^ k * (Real.log (N:ℝ)) ^ A / (N:ℝ)) atTop (nhds 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => Real.exp (-(1/2) * Real.log (N:ℝ))) atTop (nhds 0) :=
    (tendsto_exp_neg_mul_atTop (by norm_num : (0:ℝ) < 1/2)).comp hL
  have hbound : ∀ᶠ N : ℕ in atTop,
      (paramP N) ^ k * (Real.log (N:ℝ)) ^ A / (N:ℝ)
        ≤ Real.exp (-(1/2) * Real.log (N:ℝ)) := by
    filter_upwards [eventually_quarter_poly_le_linear k A (1/2) hk hA (by norm_num),
      eventually_gt_atTop (1:ℕ)] with N hN hN1
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : (0:ℝ) < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN1)
    have hP : paramP N = Real.exp ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := rfl
    have hPk : (paramP N) ^ k = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
      rw [hP, ← Real.exp_mul, mul_comm]
    have hLA : (Real.log (N:ℝ)) ^ A = Real.exp (A * Real.log (Real.log (N:ℝ))) := by
      rw [Real.rpow_def_of_pos hLpos]
      ring_nf
    have hprod : (paramP N) ^ k * (Real.log (N:ℝ)) ^ A
        = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ))) := by
      rw [hPk, hLA, ← Real.exp_add]
    have hNexp' : (N:ℝ) = Real.exp (Real.log (N:ℝ)) := (Real.exp_log hNpos).symm
    have hR : Real.exp (-(1/2) * Real.log (N:ℝ)) * (N:ℝ) = Real.exp ((1/2) * Real.log (N:ℝ)) := by
      rw [mul_comm]
      nth_rewrite 1 [hNexp']
      rw [← Real.exp_add]
      congr 1
      ring
    rw [div_le_iff₀ hNpos]
    rw [hR, hprod]
    apply Real.exp_le_exp.mpr
    linarith [hN]
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN0
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN0
    have hP : (0:ℝ) < paramP N := paramP_pos N
    have h1 : (0:ℝ) < (paramP N) ^ k := Real.rpow_pos_of_pos hP _
    have h2 : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ A := Real.rpow_nonneg (log_natCast_nonneg N) _
    have h3 : (0:ℝ) ≤ (paramP N) ^ k * (Real.log (N:ℝ)) ^ A / (N:ℝ) :=
      div_nonneg (mul_nonneg h1.le h2) hNpos.le
    linarith
  · intro b hb
    have h1 : ∀ᶠ N : ℕ in atTop, Real.exp (-(1/2) * Real.log (N:ℝ)) < b :=
      hlim.eventually (Iio_mem_nhds hb)
    filter_upwards [hbound, h1] with N hb1 hb2
    linarith

/-- `√N = exp(L/2)` (`N > 0`). -/
lemma sqrt_eq_exp_half_log (N : ℕ) (hNpos : (0:ℝ) < (N:ℝ)) :
    Real.sqrt (N:ℝ) = Real.exp ((1/2) * Real.log (N:ℝ)) := by
  have hNexp : (N:ℝ) = Real.exp (Real.log (N:ℝ)) := (Real.exp_log hNpos).symm
  nth_rewrite 1 [hNexp]
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1
  ring

/-- `P^k·L^A/√N → 0`. -/
lemma tendsto_P_pow_mul_poly_div_sqrtN (k A : ℝ) (hk : 0 ≤ k) (hA : 0 ≤ A) :
    Tendsto (fun N : ℕ => (paramP N) ^ k * (Real.log (N:ℝ)) ^ A / Real.sqrt (N:ℝ))
      atTop (nhds 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => Real.exp (-(1/4) * Real.log (N:ℝ))) atTop (nhds 0) :=
    (tendsto_exp_neg_mul_atTop (by norm_num : (0:ℝ) < 1/4)).comp hL
  have hbound : ∀ᶠ N : ℕ in atTop,
      (paramP N) ^ k * (Real.log (N:ℝ)) ^ A / Real.sqrt (N:ℝ)
        ≤ Real.exp (-(1/4) * Real.log (N:ℝ)) := by
    filter_upwards [eventually_quarter_poly_le_linear k A (1/4) hk hA (by norm_num),
      eventually_gt_atTop (1:ℕ)] with N hN hN1
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hLpos : (0:ℝ) < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN1)
    have hP : paramP N = Real.exp ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := rfl
    have hPk : (paramP N) ^ k = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
      rw [hP, ← Real.exp_mul, mul_comm]
    have hLA : (Real.log (N:ℝ)) ^ A = Real.exp (A * Real.log (Real.log (N:ℝ))) := by
      rw [Real.rpow_def_of_pos hLpos]
      ring_nf
    have hprod : (paramP N) ^ k * (Real.log (N:ℝ)) ^ A
        = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ))) := by
      rw [hPk, hLA, ← Real.exp_add]
    have hsqrt := sqrt_eq_exp_half_log N hNpos
    have hR : Real.exp (-(1/4) * Real.log (N:ℝ)) * Real.sqrt (N:ℝ)
        = Real.exp ((1/4) * Real.log (N:ℝ)) := by
      rw [hsqrt, ← Real.exp_add]
      congr 1
      ring
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hNpos), hR, hprod]
    apply Real.exp_le_exp.mpr
    linarith [hN]
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN0
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN0
    have hP : (0:ℝ) < paramP N := paramP_pos N
    have h1 : (0:ℝ) < (paramP N) ^ k := Real.rpow_pos_of_pos hP _
    have h2 : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ A := Real.rpow_nonneg (log_natCast_nonneg N) _
    have h3 : (0:ℝ) < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hNpos
    have h4 : (0:ℝ) ≤ (paramP N) ^ k * (Real.log (N:ℝ)) ^ A / Real.sqrt (N:ℝ) :=
      div_nonneg (mul_nonneg h1.le h2) h3.le
    linarith
  · intro b hb
    have h1 : ∀ᶠ N : ℕ in atTop, Real.exp (-(1/4) * Real.log (N:ℝ)) < b :=
      hlim.eventually (Iio_mem_nhds hb)
    filter_upwards [hbound, h1] with N hb1 hb2
    linarith


/-- `P^k·L^A·e^{−δ·g_−} → 0` (`k ≤ 5`,`δ > 0`). -/
lemma tendsto_P_pow_mul_poly_exp_neg_gMinus (k A δ : ℝ) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hk5 : k ≤ 5) :
    Tendsto (fun N : ℕ => (paramP N) ^ k * (Real.log (N:ℝ)) ^ A
        * Real.exp (-δ * gMinus N)) atTop (nhds 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => Real.exp (-(δ/2) * gMinus N)) atTop (nhds 0) :=
    tendsto_exp_neg_gMinus (by linarith)
  -- exponent conversion: c'·L^{1/3}·(logL)^{-1/3} = (δ/2)·gMinus N
  have hconv : ∀ N : ℕ, 100 ≤ N →
      ((δ/2) * (2:ℝ)^(-(1/3:ℝ)) * (Real.log (N:ℝ)) ^ ((1:ℝ)/3)
        * (Real.log (Real.log (N:ℝ))) ^ (-(1:ℝ)/3)) = (δ/2) * gMinus N := by
    intro N hN100
    have hLpos : (0:ℝ) < Real.log (N:ℝ) := by
      have h1 : (1:ℝ) < Real.log (N:ℝ) := one_lt_log_of_ge_100 N hN100
      linarith
    have hlogpos : (0:ℝ) < Real.log (Real.log (N:ℝ)) := Real.log_pos (one_lt_log_of_ge_100 N hN100)
    rw [show gMinus N = (((Real.log (N:ℝ))/2) ^ ((1:ℝ)/3)) / ((Real.log (Real.log (N:ℝ))) ^ ((1:ℝ)/3)) from rfl]
    have h1 : ((Real.log (N:ℝ))/2) ^ ((1:ℝ)/3)
        = (Real.log (N:ℝ)) ^ ((1:ℝ)/3) * (2:ℝ)^(-(1/3:ℝ)) := by
      rw [show Real.log (N:ℝ)/2 = Real.log (N:ℝ) * (2:ℝ)⁻¹ from by ring]
      rw [Real.mul_rpow hLpos.le (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)]
      rw [show ((2:ℝ)⁻¹) ^ ((1:ℝ)/3) = (2:ℝ)^(-(1/3:ℝ)) from by
        rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2)]
        exact (Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (x := (2:ℝ)) (y := (1:ℝ)/3)).symm]
    rw [h1]
    rw [show (Real.log (Real.log (N:ℝ))) ^ ((-1:ℝ)/3)
        = (Real.log (Real.log (N:ℝ)) ^ ((1:ℝ)/3))⁻¹ from by
      rw [show ((-1:ℝ)/3) = -((1:ℝ)/3) from by norm_num]
      exact Real.rpow_neg hlogpos.le (y := (1:ℝ)/3)]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring_nf
  have hCh : ∀ᶠ N : ℕ in atTop,
      Real.exp (5 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
        ≤ Real.exp ((δ/2) * (2:ℝ)^(-(1/3:ℝ)) * (Real.log (N:ℝ)) ^ ((1:ℝ)/3)
            * (Real.log (Real.log (N:ℝ))) ^ (-(1:ℝ)/3)) := by
    have hc' : (0:ℝ) < (δ/2) * (2:ℝ)^(-(1/3:ℝ)) := by positivity
    exact tendsto_natCast_atTop_atTop.eventually (exp_five_quarter_decay _ hc' A hA)
  have hbound : ∀ᶠ N : ℕ in atTop,
      (paramP N) ^ k * (Real.log (N:ℝ)) ^ A * Real.exp (-δ * gMinus N)
        ≤ Real.exp (-(δ/2) * gMinus N) := by
    filter_upwards [hCh, eventually_ge_atTop 100] with N hch hN100
    have hLpos : (0:ℝ) < Real.log (N:ℝ) := by linarith [one_lt_log_of_ge_100 N hN100]
    have hlogpos : (0:ℝ) < Real.log (Real.log (N:ℝ)) := Real.log_pos (one_lt_log_of_ge_100 N hN100)
    have hP : paramP N = Real.exp ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := rfl
    have hPk : (paramP N) ^ k = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
      rw [hP, ← Real.exp_mul, mul_comm]
    have hLA : (Real.log (N:ℝ)) ^ A = Real.exp (A * Real.log (Real.log (N:ℝ))) := by
      rw [Real.rpow_def_of_pos hLpos]
      ring_nf
    have hprod : (paramP N) ^ k * (Real.log (N:ℝ)) ^ A
        = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ))) := by
      rw [hPk, hLA, ← Real.exp_add]
    have hq : (Real.log (N:ℝ)) ^ ((1:ℝ)/4) ≥ 0 := Real.rpow_nonneg hLpos.le _
    have hkexp : Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
        ≤ Real.exp (5 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hk5, hq]
    have hch2 := hconv N hN100
    have hmid : Real.exp (5 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
        ≤ Real.exp ((δ/2) * gMinus N) := by
      calc Real.exp (5 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
          ≤ Real.exp ((δ/2) * (2:ℝ)^(-(1/3:ℝ)) * (Real.log (N:ℝ)) ^ ((1:ℝ)/3)
              * (Real.log (Real.log (N:ℝ))) ^ (-(1:ℝ)/3)) := hch
        _ = Real.exp ((δ/2) * gMinus N) := by rw [hch2]
    calc (paramP N) ^ k * (Real.log (N:ℝ)) ^ A * Real.exp (-δ * gMinus N)
        = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
            * Real.exp (-δ * gMinus N) := by rw [hprod]
      _ = Real.exp ((k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
            + (-δ * gMinus N)) := by rw [← Real.exp_add]
      _ ≤ Real.exp ((δ/2) * gMinus N + (-δ * gMinus N)) := by
          apply Real.exp_le_exp.mpr
          have h2 : k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ))
              ≤ (δ/2) * gMinus N :=
            le_trans (Real.exp_le_exp.mp hkexp) (Real.exp_le_exp.mp hmid)
          linarith [h2]
      _ = Real.exp (-(δ/2) * gMinus N) := by
          congr 1
          ring
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with N
    have hP : (0:ℝ) < paramP N := paramP_pos N
    have h1 : (0:ℝ) < (paramP N) ^ k := Real.rpow_pos_of_pos hP _
    have h2 : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ A := Real.rpow_nonneg (log_natCast_nonneg N) _
    have h3 : (0:ℝ) < Real.exp (-δ * gMinus N) := Real.exp_pos _
    have h0 : (0:ℝ) ≤ (paramP N) ^ k * (Real.log (N:ℝ)) ^ A * Real.exp (-δ * gMinus N) :=
      mul_nonneg (mul_nonneg h1.le h2) h3.le
    linarith
  · intro b hb
    have h1 : ∀ᶠ N : ℕ in atTop, Real.exp (-(δ/2) * gMinus N) < b :=
      hlim.eventually (Iio_mem_nhds hb)
    filter_upwards [hbound, h1] with N hb1 hb2
    linarith


/-- `2P² ≤ N` holds eventually. -/
lemma eventually_two_paramP_sq_le_N :
    ∀ᶠ N : ℕ in atTop, 2 * paramP N * paramP N ≤ (N:ℝ) := by
  have hP : ∀ᶠ N : ℕ in atTop,
      2 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + 0 * Real.log (Real.log (N:ℝ))
        ≤ (1/2) * Real.log (N:ℝ) :=
    eventually_quarter_poly_le_linear 2 0 (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hL2 : ∀ᶠ N : ℕ in atTop, (2:ℝ) ≤ Real.log (N:ℝ) := by
    have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact hL.eventually (eventually_ge_atTop 2)
  have hlog2 : Real.log 2 ≤ (1:ℝ) := by
    have h := Real.log_two_lt_d9
    linarith
  filter_upwards [hP, hL2] with N hP1 hL2'
  have hNne : N ≠ 0 := by
    intro h
    subst h
    simp only [Nat.cast_zero, Real.log_zero] at hL2'
    norm_num at hL2'
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hNne
  have hLpos : (0:ℝ) < Real.log (N:ℝ) := by linarith
  have hPdef : paramP N = Real.exp ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := rfl
  have hP2 : paramP N * paramP N = Real.exp (2 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
    rw [hPdef, ← Real.exp_add]
    congr 1
    ring
  have hNexp : (N:ℝ) = Real.exp (Real.log (N:ℝ)) := (Real.exp_log hNpos).symm
  have hexp : Real.exp (2 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4))
      ≤ Real.exp ((1/2) * Real.log (N:ℝ)) := by
    apply Real.exp_le_exp.mpr
    linarith [hP1]
  have hexp2 : (2:ℝ) ≤ Real.exp ((1/2) * Real.log (N:ℝ)) := by
    rw [← Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
    linarith [hlog2, hL2']
  rw [show 2 * paramP N * paramP N = 2 * (paramP N * paramP N) from by ring, hP2]
  conv_rhs => rw [hNexp]
  calc 2 * Real.exp (2 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4))
      ≤ 2 * Real.exp ((1/2) * Real.log (N:ℝ)) := by linarith [hexp]
    _ ≤ Real.exp ((1/2) * Real.log (N:ℝ)) * Real.exp ((1/2) * Real.log (N:ℝ)) := by
        nlinarith [hexp2, Real.exp_pos ((1/2) * Real.log (N:ℝ))]
    _ = Real.exp (Real.log (N:ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring


/-- `P^{7/2} = P²·P^{3/2}`. -/
lemma paramP_rpow_seven_half (N : ℕ) :
    (paramP N) ^ ((7:ℝ)/2) = (paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2) := by
  have hP : (0:ℝ) < paramP N := paramP_pos N
  rw [← Real.rpow_add hP]
  norm_num

/-- **Dominating function → 0**: `P^{7/2}·L^{5/4}·(e^{−e₁√L} + e^{−e₂g₋} + e^{−e₃√L} + 1/√N + 1/N) → 0`. -/
theorem tendsto_master {e₁ e₂ e₃ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) :
    Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + 1 / Real.sqrt (N:ℝ) + 1 / (N:ℝ))) atTop (nhds 0) := by
  have m1 : Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))) atTop (nhds 0) :=
    tendsto_P_pow_mul_poly_exp_neg_sqrt (7/2) (5/4) e₁ he₁ (by norm_num) (by norm_num)
  have m2 : Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * Real.exp (-e₂ * gMinus N)) atTop (nhds 0) :=
    tendsto_P_pow_mul_poly_exp_neg_gMinus (7/2) (5/4) e₂ he₂ (by norm_num) (by norm_num)
  have m3 : Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))) atTop (nhds 0) :=
    tendsto_P_pow_mul_poly_exp_neg_sqrt (7/2) (5/4) e₃ he₃ (by norm_num) (by norm_num)
  have m4 : Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      / Real.sqrt (N:ℝ)) atTop (nhds 0) :=
    tendsto_P_pow_mul_poly_div_sqrtN (7/2) (5/4) (by norm_num) (by norm_num)
  have m5 : Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      / (N:ℝ)) atTop (nhds 0) :=
    tendsto_P_pow_mul_poly_div_N (7/2) (5/4) (by norm_num) (by norm_num)
  have h := ((((m1.add m2).add m3).add m4).add m5)
  have hfun : (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + 1 / Real.sqrt (N:ℝ) + 1 / (N:ℝ)))
      = (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
          * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) * Real.exp (-e₂ * gMinus N)
        + (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) / Real.sqrt (N:ℝ)
        + (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) / (N:ℝ)) := by
    funext N
    ring_nf
  rw [hfun]
  simpa using h


/-- `P^{3/2} = P·√P`. -/
lemma paramP_rpow_three_half (N : ℕ) :
    (paramP N) ^ ((3:ℝ)/2) = paramP N * Real.sqrt (paramP N) := by
  have hP : (0:ℝ) < paramP N := paramP_pos N
  rw [show ((3:ℝ)/2) = 1 + (1:ℝ)/2 from by norm_num, Real.rpow_add hP, Real.rpow_one,
    ← Real.sqrt_eq_rpow]


/-- Division-free upper bound for `Mg`. -/
lemma Mg_le_scale (N : ℕ) {e₁ e₂ e₃ K : ℝ} :
    Mg N e₁ e₂ e₃ K
      ≤ (N:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
            * ((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) + 1)
        + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ)
        + 4 * paramP N * Real.log (N:ℝ) := by
  have hP1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hLnn : (0:ℝ) ≤ Real.log (N:ℝ) := log_natCast_nonneg N
  have hpi3 : (3:ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hfacP : (0:ℝ) ≤ 1 + 4 * Real.pi * paramP N := by positivity
  have hfacP2 : 1 + 4 * Real.pi * paramP N ≤ 5 * Real.pi * paramP N := by
    have h1 : (1:ℝ) ≤ Real.pi * paramP N := by
      nlinarith [hpi3, hP1, Real.pi_pos]
    nlinarith [h1, Real.pi_pos]
  have hsqrtP : Real.sqrt (paramP N) * paramP N = (paramP N) ^ ((3:ℝ)/2) := by
    rw [paramP_rpow_three_half]; ring
  have hE1pos : (0:ℝ) < Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) := Real.exp_pos _
  have hEgpos : (0:ℝ) < Real.exp (-e₂ * gMinus N) := Real.exp_pos _
  have hE3pos : (0:ℝ) < Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) := Real.exp_pos _
  have hBIGN : (0:ℝ) ≤ (N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
      + Real.sqrt (N:ℝ) + 1 := by positivity
  -- term-by-term bound
  have hterm1 : Real.sqrt (paramP N) * (K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
        + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
        * (1 + 4 * Real.pi * paramP N)))
      ≤ 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
          * ((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
              + Real.sqrt (N:ℝ) + 1) := by
    have hK : K ≤ |K| := le_abs_self K
    -- first step: replace K by |K| and fac by 5πP
    have hA : K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
          + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
          * (1 + 4 * Real.pi * paramP N))
        ≤ |K| * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
          + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
          * (5 * Real.pi * paramP N)) := by
      have h1 : K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
            + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
            * (1 + 4 * Real.pi * paramP N))
          ≤ |K| * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
            + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
            * (1 + 4 * Real.pi * paramP N)) := by
        apply mul_le_mul_of_nonneg_right hK
        exact mul_nonneg hBIGN (by nlinarith [hPpos, Real.pi_pos])
      have h2 : |K| * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
            + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
            * (1 + 4 * Real.pi * paramP N))
          ≤ |K| * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
            + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
            * (5 * Real.pi * paramP N)) := by
        apply mul_le_mul_of_nonneg_left _
        exact abs_nonneg K
        exact mul_le_mul_of_nonneg_left hfacP2 hBIGN
      linarith [h1, h2]
    calc Real.sqrt (paramP N) * (K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
            + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
            * (1 + 4 * Real.pi * paramP N)))
        ≤ Real.sqrt (paramP N) * (|K| * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
            + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
            * (5 * Real.pi * paramP N))) := by
          exact mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _)
      _ = 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
            * ((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) + 1) := by
          rw [paramP_rpow_three_half]
          ring
  have hterm2 : Real.sqrt (paramP N) * (2 * K * (paramP N + 1) * Real.log (N:ℝ))
      ≤ 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) := by
    have hK : K ≤ |K| := le_abs_self K
    have hP1' : paramP N + 1 ≤ 2 * paramP N := by linarith
    have h1 : 2 * K * (paramP N + 1) ≤ 4 * |K| * paramP N := by
      have h2 : 2 * K * (paramP N + 1) ≤ 2 * |K| * (paramP N + 1) := by
        nlinarith [hK, abs_nonneg K, hP1']
      have h3 : 2 * |K| * (paramP N + 1) ≤ 4 * |K| * paramP N := by
        have h4 : 2 * |K| * (paramP N + 1) ≤ 2 * |K| * (2 * paramP N) := by
          apply mul_le_mul_of_nonneg_left hP1'
          positivity
        nlinarith [h4]
      linarith [h2, h3]
    have h2 : Real.sqrt (paramP N) * (2 * K * (paramP N + 1) * Real.log (N:ℝ))
        ≤ Real.sqrt (paramP N) * (4 * |K| * paramP N * Real.log (N:ℝ)) := by
      have hPP : (0:ℝ) ≤ Real.sqrt (paramP N) := Real.sqrt_nonneg _
      have hPP' : (0:ℝ) ≤ Real.sqrt (paramP N) * Real.log (N:ℝ) := by positivity
      calc Real.sqrt (paramP N) * (2 * K * (paramP N + 1) * Real.log (N:ℝ))
          = Real.sqrt (paramP N) * Real.log (N:ℝ) * (2 * K * (paramP N + 1)) := by ring
        _ ≤ Real.sqrt (paramP N) * Real.log (N:ℝ) * (4 * |K| * paramP N) :=
            mul_le_mul_of_nonneg_left h1 hPP'
        _ = Real.sqrt (paramP N) * (4 * |K| * paramP N * Real.log (N:ℝ)) := by ring
    calc Real.sqrt (paramP N) * (2 * K * (paramP N + 1) * Real.log (N:ℝ))
        ≤ Real.sqrt (paramP N) * (4 * |K| * paramP N * Real.log (N:ℝ)) := h2
      _ = 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) := by
          rw [← hsqrtP]; ring
  have hterm3 : (2 * paramP N + 2) * Real.log (N:ℝ) ≤ 4 * paramP N * Real.log (N:ℝ) := by
    nlinarith [hP1, hLnn]
  have hMg_eq : Mg N e₁ e₂ e₃ K
      = (N:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (paramP N) * (K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
              + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
              * (1 + 4 * Real.pi * paramP N)) + 2 * K * (paramP N + 1) * Real.log (N:ℝ))
        + (2 * paramP N + 2) * Real.log (N:ℝ) := by
    unfold Mg
    ring
  have hR : Real.sqrt (paramP N) * (K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
        + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
        * (1 + 4 * Real.pi * paramP N)) + 2 * K * (paramP N + 1) * Real.log (N:ℝ))
      = Real.sqrt (paramP N) * (K * (((N:ℝ) * Real.exp (-e₂ * gMinus N)
          + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) + Real.sqrt (N:ℝ) + 1)
          * (1 + 4 * Real.pi * paramP N)))
        + Real.sqrt (paramP N) * (2 * K * (paramP N + 1) * Real.log (N:ℝ)) := by ring
  rw [hMg_eq, hR]
  linarith [hterm1, hterm2, hterm3]


/-- `√N/N = 1/√N` (for all `N`; both sides are 0 when `N = 0`). -/
lemma sqrt_div_self_all (N : ℕ) :
    Real.sqrt (N:ℝ) / (N:ℝ) = 1 / Real.sqrt (N:ℝ) := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  · have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hpos
    have hpos' : (0:ℝ) < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr hNpos
    have hsq : Real.sqrt (N:ℝ) * Real.sqrt (N:ℝ) = (N:ℝ) := by
      rw [← pow_two]; exact Real.sq_sqrt hNpos.le
    field_simp
    nlinarith [hsq, hpos']

/-- Explicit upper bound for `Mg/N` (including `√N/N`). -/
lemma Mg_div_N_le (N : ℕ) {e₁ e₂ e₃ K : ℝ} (hN : 0 < N) :
    Mg N e₁ e₂ e₃ K / (N:ℝ)
      ≤ Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
            * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
        + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
        + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hscale := Mg_le_scale (N := N) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (K := K)
  rw [div_le_iff₀ hNpos]
  calc Mg N e₁ e₂ e₃ K
      ≤ (N:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
            * ((N:ℝ) * Real.exp (-e₂ * gMinus N) + (N:ℝ) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) + 1)
        + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ)
        + 4 * paramP N * Real.log (N:ℝ) := hscale
    _ = (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
          + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
              * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                  + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
          + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
          + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ)) * (N:ℝ) := by
        have hNne : (N:ℝ) ≠ 0 := ne_of_gt hNpos
        field_simp


/-- `((⌊P⌋+1)²+1) ≤ 8P²`. -/
lemma floorP_sq_add_one_le (N : ℕ) :
    (((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ) : ℝ) + 1
      ≤ 8 * (paramP N) ^ 2 := by
  have hP1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) ≤ paramP N := le_trans (by norm_num) hP1
  have hfloor : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le hPpos
  have hfloor0 : (0:ℝ) ≤ (Nat.floor (paramP N) : ℝ) := Nat.cast_nonneg _
  push_cast
  have h3 : ((Nat.floor (paramP N) : ℝ) + 1) ≤ 2 * paramP N := by linarith
  have h4 : (0:ℝ) ≤ (Nat.floor (paramP N) : ℝ) + 1 := by linarith
  have h5 : ((Nat.floor (paramP N) : ℝ) + 1) * ((Nat.floor (paramP N) : ℝ) + 1)
      ≤ (2 * paramP N) * (2 * paramP N) := by
    apply mul_le_mul h3 h3 h4 (by positivity)
  have h6 : (2 * paramP N) * (2 * paramP N) = 4 * (paramP N) ^ 2 := by ring
  nlinarith [h5, h6, hP1]

/-- `K₀ ≤ 3·L^{1/4}` (`L ≥ 1`). -/
lemma K0_le_three (N : ℕ) (hL : (1:ℝ) ≤ Real.log (N:ℝ)) :
    K0 N ≤ 3 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := by
  unfold K0
  have h1 : (1:ℝ) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := Real.one_le_rpow hL (by norm_num)
  have hpi : Real.pi ≥ 3 := le_of_lt Real.pi_gt_three
  have h2 : (2:ℝ)/Real.pi ≤ 1 := by
    rw [div_le_one (by linarith : (0:ℝ) < Real.pi)]
    linarith
  nlinarith [h1, h2]

/-- The dominating function (in `√N/N` form) → 0. -/
lemma tendsto_master2 {e₁ e₂ e₃ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) :
    Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))) atTop (nhds 0) := by
  have hfun : (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ)))
      = (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + 1 / Real.sqrt (N:ℝ) + 1 / (N:ℝ))) := by
    funext N
    rw [sqrt_div_self_all]
  rw [hfun]
  exact tendsto_master he₁ he₂ he₃




/-- `P^{7/2} = P²·P^{3/2}` (`P²` is a natural-number power). -/
lemma paramP_rpow_seven_half' (N : ℕ) :
    (paramP N) ^ ((7:ℝ)/2) = (paramP N) ^ (2:ℕ) * (paramP N) ^ ((3:ℝ)/2) := by
  rw [show ((7:ℝ)/2) = 2 + (3:ℝ)/2 from by norm_num, Real.rpow_add (paramP_pos N)]
  rw [show (2:ℝ) = ((2:ℕ):ℝ) from by norm_num, Real.rpow_natCast]


/-- `L^{1/4}·L = L^{5/4}`. -/
lemma L14_mul_L (N : ℕ) (hLpos : (0:ℝ) < Real.log (N:ℝ)) :
    (Real.log (N:ℝ)) ^ ((1:ℝ)/4) * Real.log (N:ℝ) = (Real.log (N:ℝ)) ^ ((5:ℝ)/4) := by
  have h1 : (Real.log (N:ℝ)) ^ ((1:ℝ)/4) * (Real.log (N:ℝ)) ^ (1:ℝ)
      = (Real.log (N:ℝ)) ^ ((1:ℝ)/4 + 1) := (Real.rpow_add hLpos _ _).symm
  rw [Real.rpow_one] at h1
  rw [h1]
  congr 1
  norm_num

/-- Dominating function `M3 := P^{7/2}L^{5/4}(E₁+E_g+E₃+√N/N+2/N) → 0`. -/
lemma tendsto_master3 {e₁ e₂ e₃ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) :
    Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) / (N:ℝ) + 2 / (N:ℝ))) atTop (nhds 0) := by
  have hM2 : Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))) atTop (nhds 0) :=
    tendsto_master2 he₁ he₂ he₃
  have hE : Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      / (N:ℝ)) atTop (nhds 0) :=
    tendsto_P_pow_mul_poly_div_N (7/2) (5/4) (by norm_num) (by norm_num)
  have hfun : (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) / (N:ℝ) + 2 / (N:ℝ)))
      = (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
        + (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) / (N:ℝ)) := by
    funext N; ring
  rw [hfun]
  simpa using hM2.add hE




/-- `M4 := P^{7/2}L^{5/4}(E₁+E_g+E₃+√N/N+3/N) → 0`. -/
lemma tendsto_master4 {e₁ e₂ e₃ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) :
    Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) / (N:ℝ) + 3 / (N:ℝ))) atTop (nhds 0) := by
  have hM2 : Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))) atTop (nhds 0) :=
    tendsto_master2 he₁ he₂ he₃
  have hE : Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      / (N:ℝ)) atTop (nhds 0) :=
    tendsto_P_pow_mul_poly_div_N (7/2) (5/4) (by norm_num) (by norm_num)
  have hsum : Tendsto (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
      + (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) / (N:ℝ)
      + (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) / (N:ℝ)) atTop (nhds 0) := by
    have h := (hM2.add hE).add hE
    simpa using h
  have hfun : (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
      + (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) / (N:ℝ)
      + (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) / (N:ℝ))
      = (fun N : ℕ => (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
      * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + Real.exp (-e₂ * gMinus N)
        + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + Real.sqrt (N:ℝ) / (N:ℝ) + 3 / (N:ℝ))) := by
    funext N; ring
  rw [← hfun]
  exact hsum


/-- Final estimate for the upper-bound function `F` (`M4` version). -/
lemma F_le_C_master (N : ℕ) {e₁ e₂ e₃ K : ℝ} (hN100 : 100 ≤ N) (hK : 0 < K)
    (hL1 : (1:ℝ) ≤ Real.log (N:ℝ)) :
    ((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ) : ℝ) + 1)
        * (2 * K0 N * Mg N e₁ e₂ e₃ K) / (N:ℝ)
      ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
        * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
          * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
            + Real.exp (-e₂ * gMinus N)
            + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) / (N:ℝ) + 3 / (N:ℝ))) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hP1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hLpos : (0:ℝ) < Real.log (N:ℝ) := by linarith
  have hpi : (3:ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
  have hKabs : (0:ℝ) ≤ |K| := abs_nonneg K
  have hP2eq : ((paramP N) ^ (2:ℕ) : ℝ) = (paramP N) ^ (2:ℝ) := (Real.rpow_natCast _ 2).symm
  have hL14nn : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := Real.rpow_nonneg hLpos.le _
  have hL54nn : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ ((5:ℝ)/4) := Real.rpow_nonneg hLpos.le _
  have hP72nn : (0:ℝ) ≤ (paramP N) ^ ((7:ℝ)/2) := Real.rpow_nonneg hPpos.le _
  have hE1p : (0:ℝ) < Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) := Real.exp_pos _
  have hXnn : (0:ℝ) ≤ Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
      + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ) := by positivity
  have hP27 : (paramP N) ^ (2:ℝ) ≤ (paramP N) ^ ((7:ℝ)/2) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hP37 : (paramP N) ^ (3:ℝ) ≤ (paramP N) ^ ((7:ℝ)/2) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hL145 : (Real.log (N:ℝ)) ^ ((1:ℝ)/4) ≤ (Real.log (N:ℝ)) ^ ((5:ℝ)/4) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hLmul := L14_mul_L N hLpos
  have hP27rev : (paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2) = (paramP N) ^ ((7:ℝ)/2) :=
    (paramP_rpow_seven_half N).symm
  -- basic bound
  have hA : ((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ) : ℝ) + 1)
      ≤ 8 * (paramP N) ^ 2 := floorP_sq_add_one_le N
  have hB : 2 * K0 N ≤ 6 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := by
    have h := K0_le_three N hL1
    linarith
  have hMgN := Mg_div_N_le (N := N) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (K := K) (by omega)
  have hMgn : (0:ℝ) ≤ Mg N e₁ e₂ e₃ K / (N:ℝ) :=
    div_nonneg (Mg_nonneg N hN100 hK) hNpos.le
  have hAB : ((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ) : ℝ) + 1)
      * (2 * K0 N) ≤ 48 * (paramP N) ^ 2 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := by
    have hAn : (0:ℝ) ≤ ((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ) : ℝ) + 1) := by positivity
    have hBn : (0:ℝ) ≤ 2 * K0 N := by
      have := K0_nonneg N; linarith
    calc ((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ) : ℝ) + 1) * (2 * K0 N)
        ≤ (8 * (paramP N) ^ 2) * (6 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) :=
          mul_le_mul hA hB hBn (by positivity)
      _ = 48 * (paramP N) ^ 2 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := by ring
  have hF_eq : ((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ) : ℝ) + 1)
        * (2 * K0 N * Mg N e₁ e₂ e₃ K) / (N:ℝ)
      = ((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ) : ℝ) + 1) * (2 * K0 N)
        * (Mg N e₁ e₂ e₃ K / (N:ℝ)) := by ring
  rw [hF_eq]
  refine le_trans (mul_le_mul hAB hMgN hMgn (by positivity)) ?_
  rw [hP2eq]
  -- expansion
  have hexp : 48 * (paramP N) ^ (2:ℝ) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
        * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
          + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
              * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                  + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
          + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
          + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ))
      = 48 * (paramP N) ^ (2:ℝ) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
          * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + 240 * Real.pi * |K| * ((paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2))
            * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
            * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
        + 192 * |K| * ((paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2))
            * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) * Real.log (N:ℝ) / (N:ℝ)
        + 192 * (paramP N) ^ (2:ℝ) * paramP N * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
            * Real.log (N:ℝ) / (N:ℝ) := by ring
  rw [hexp]
  have hC48 : (48:ℝ) ≤ 400 * (5 * Real.pi * |K| + |K| + 1) + 1 := by nlinarith [hpi, hKabs]
  have hCm1 : 240 * Real.pi * |K| ≤ 400 * (5 * Real.pi * |K| + |K| + 1) + 1 := by nlinarith [hpi, hKabs]
  have hCm2 : 192 * |K| ≤ 400 * (5 * Real.pi * |K| + |K| + 1) + 1 := by nlinarith [hKabs]
  have hCm3 : (192:ℝ) ≤ 400 * (5 * Real.pi * |K| + |K| + 1) + 1 := by nlinarith [hKabs]
  -- p1: 48P²L14E1 ≤ C·P72L54E1
  have hc1 : 48 * (paramP N) ^ (2:ℝ) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
        * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
      ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
        * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
            * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))) := by
    have h1 : 48 * (paramP N) ^ (2:ℝ) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
        ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)) := by
      have h2 : (paramP N) ^ (2:ℝ) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
          ≤ (paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) :=
        mul_le_mul hP27 hL145 hL14nn hP72nn
      calc 48 * (paramP N) ^ (2:ℝ) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
          = 48 * ((paramP N) ^ (2:ℝ) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by ring
        _ ≤ 48 * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
            * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)) := by
            apply mul_le_mul_of_nonneg_right hC48
            positivity
    calc 48 * (paramP N) ^ (2:ℝ) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
          * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4))
          * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) :=
          mul_le_mul_of_nonneg_right h1 hE1p.le
      _ = (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
        * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
            * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))) := by ring
  -- p2: 240π|K|P72L14X ≤ C·P72L54X
  have hc2 : 240 * Real.pi * |K| * ((paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2))
        * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
        * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
      ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
        * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
            * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))) := by
    have h1 : 240 * Real.pi * |K| * ((paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2))
          * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
        ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)) := by
      calc 240 * Real.pi * |K| * ((paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2))
            * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
          = (240 * Real.pi * |K|) * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
            rw [hP27rev]; ring
        _ ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
            * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
            apply mul_le_mul_of_nonneg_right hCm1
            positivity
        _ ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
            * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left hL145 hP72nn
    calc 240 * Real.pi * |K| * ((paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2))
          * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
          * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
              + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
        ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4))
          * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
              + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hXnn
      _ = (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
        * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
            * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))) := by ring
  -- p3: 192|K|P72L14L/N ≤ C·P72L54/N
  have hc3 : 192 * |K| * ((paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2))
        * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) * Real.log (N:ℝ) / (N:ℝ)
      ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
        * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) * (1 / (N:ℝ))) := by
    rw [show 192 * |K| * ((paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2))
          * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) * Real.log (N:ℝ) / (N:ℝ)
        = 192 * |K| * ((paramP N) ^ ((7:ℝ)/2))
          * ((Real.log (N:ℝ)) ^ ((1:ℝ)/4) * Real.log (N:ℝ)) / (N:ℝ) from by
      rw [hP27rev]; ring]
    rw [hLmul]
    calc 192 * |K| * ((paramP N) ^ ((7:ℝ)/2)) * ((Real.log (N:ℝ)) ^ ((5:ℝ)/4)) / (N:ℝ)
        = (192 * |K|) * (((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)) / (N:ℝ)) := by ring
      _ ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * (((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)) / (N:ℝ)) := by
          apply mul_le_mul_of_nonneg_right hCm2
          positivity
      _ = (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) * (1 / (N:ℝ))) := by ring
  -- p4: 192P³L14L/N ≤ C·P72L54/N
  have hc4 : 192 * (paramP N) ^ (2:ℝ) * paramP N * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
        * Real.log (N:ℝ) / (N:ℝ)
      ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
        * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) * (1 / (N:ℝ))) := by
    rw [show 192 * (paramP N) ^ (2:ℝ) * paramP N * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
          * Real.log (N:ℝ) / (N:ℝ)
        = 192 * ((paramP N) ^ (2:ℝ) * paramP N)
          * ((Real.log (N:ℝ)) ^ ((1:ℝ)/4) * Real.log (N:ℝ)) / (N:ℝ) from by ring]
    rw [hLmul]
    have hP3le : (paramP N) ^ (2:ℝ) * paramP N ≤ (paramP N) ^ ((7:ℝ)/2) := by
      have h3 : (paramP N) ^ (3:ℝ) = (paramP N) ^ (2:ℝ) * paramP N := by
        rw [show (3:ℝ) = 2 + 1 from by norm_num, Real.rpow_add hPpos, Real.rpow_one]
      rw [← h3]; exact hP37
    calc 192 * ((paramP N) ^ (2:ℝ) * paramP N) * ((Real.log (N:ℝ)) ^ ((5:ℝ)/4)) / (N:ℝ)
        = ((paramP N) ^ (2:ℝ) * paramP N)
          * (192 * ((Real.log (N:ℝ)) ^ ((5:ℝ)/4)) / (N:ℝ)) := by ring
      _ ≤ ((paramP N) ^ ((7:ℝ)/2))
          * (192 * ((Real.log (N:ℝ)) ^ ((5:ℝ)/4)) / (N:ℝ)) := by
          apply mul_le_mul_of_nonneg_right hP3le
          positivity
      _ = 192 * (((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)) / (N:ℝ)) := by ring
      _ ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * (((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)) / (N:ℝ)) := by
          apply mul_le_mul_of_nonneg_right hCm3
          positivity
      _ = (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) * (1 / (N:ℝ))) := by ring
  -- merge
  have hsum2 : 48 * (paramP N) ^ (2:ℝ) * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
          * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + 240 * Real.pi * |K| * ((paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2))
            * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
            * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
        + 192 * |K| * ((paramP N) ^ (2:ℝ) * (paramP N) ^ ((3:ℝ)/2))
            * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) * Real.log (N:ℝ) / (N:ℝ)
        + 192 * (paramP N) ^ (2:ℝ) * paramP N * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)
            * Real.log (N:ℝ) / (N:ℝ)
      ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
              * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))))
        + (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
              * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                  + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ)))
        + (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) * (1 / (N:ℝ)))
        + (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) * (1 / (N:ℝ))) := by
    linarith [hc1, hc2, hc3, hc4]
  have hfac2 : (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
              * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))))
        + (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
              * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                  + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ)))
        + (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) * (1 / (N:ℝ)))
        + (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
          * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4) * (1 / (N:ℝ)))
      = (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
        * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
          * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
            + Real.exp (-e₂ * gMinus N)
            + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) / (N:ℝ) + 3 / (N:ℝ))) := by ring
  linarith [hsum2, hfac2]


/-- **`cross_term_isLittleO`**: `‖C_cross‖ = o(N)` (original (12.6)). -/
theorem cross_term_isLittleO :
    Tendsto (fun N : ℕ => ‖crossTerm N‖ / (N:ℝ)) atTop (nhds 0) := by
  obtain ⟨e₁, e₂, e₃, K, ⟨he₁, he₂, he₃, hK⟩, N_abs, hbound⟩ := cross_term_bound
  have hM4 := tendsto_master4 he₁ he₂ he₃
  have hle : ∀ᶠ N : ℕ in atTop,
      ‖crossTerm N‖ / (N:ℝ) ≤ (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
        * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
          * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
            + Real.exp (-e₂ * gMinus N)
            + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) / (N:ℝ) + 3 / (N:ℝ))) := by
    have hL1ev : ∀ᶠ N : ℕ in atTop, (1:ℝ) ≤ Real.log (N:ℝ) := by
      have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      exact hL.eventually (eventually_ge_atTop 1)
    filter_upwards [eventually_ge_atTop (max N_abs 100), eventually_two_paramP_sq_le_N,
      eventually_gt_atTop (0:ℕ), hL1ev] with N hNabs hstrict hN0 hL1
    have hN100 : 100 ≤ N := le_trans (le_max_right _ _) hNabs
    have hNabs' : N_abs ≤ N := le_trans (le_max_left _ _) hNabs
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN0
    have h1 : ‖crossTerm N‖ / (N:ℝ)
        ≤ (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
          * (2 * K0 N * Mg N e₁ e₂ e₃ K) / (N:ℝ) :=
      div_le_div_of_nonneg_right (hbound N hNabs' hstrict) hNpos.le
    have h2 := F_le_C_master (N := N) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (K := K) hN100 hK hL1
    linarith [h1, h2]
  have hCpos : 0 < (400 * (5 * Real.pi * |K| + |K| + 1) + 1) := by positivity
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with N
    have h0 : (0:ℝ) ≤ ‖crossTerm N‖ / (N:ℝ) := div_nonneg (norm_nonneg _) (by positivity)
    linarith
  · intro b hb
    have h1 : ∀ᶠ N : ℕ in atTop, (400 * (5 * Real.pi * |K| + |K| + 1) + 1)
        * ((paramP N) ^ ((7:ℝ)/2) * (Real.log (N:ℝ)) ^ ((5:ℝ)/4)
          * (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
            + Real.exp (-e₂ * gMinus N)
            + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
            + Real.sqrt (N:ℝ) / (N:ℝ) + 3 / (N:ℝ))) < b :=
      (hM4.const_mul (400 * (5 * Real.pi * |K| + |K| + 1) + 1)).eventually
        (Iio_mem_nhds (by simpa using hb))
    filter_upwards [hle, h1] with N hle' h1'
    linarith


/-- **`P^k·L^A·e^{−δg₋} → 0` (`k ≤ 10` version)**. -/
lemma tendsto_P_pow_mul_poly_exp_neg_gMinus_ten (k A δ : ℝ) (hδ : 0 < δ) (hA : 0 ≤ A)
    (hk10 : k ≤ 10) :
    Tendsto (fun N : ℕ => (paramP N) ^ k * (Real.log (N:ℝ)) ^ A
        * Real.exp (-δ * gMinus N)) atTop (nhds 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => Real.exp (-(δ/2) * gMinus N)) atTop (nhds 0) :=
    tendsto_exp_neg_gMinus (by linarith)
  -- exponent conversion
  have hconv : ∀ N : ℕ, 100 ≤ N →
      ((δ/2) * (2:ℝ)^(-(1/3:ℝ)) * (Real.log (N:ℝ)) ^ ((1:ℝ)/3)
        * (Real.log (Real.log (N:ℝ))) ^ (-(1:ℝ)/3)) = (δ/2) * gMinus N := by
    intro N hN100
    have hLpos : (0:ℝ) < Real.log (N:ℝ) := by
      have h1 : (1:ℝ) < Real.log (N:ℝ) := one_lt_log_of_ge_100 N hN100
      linarith
    have hlogpos : (0:ℝ) < Real.log (Real.log (N:ℝ)) := Real.log_pos (one_lt_log_of_ge_100 N hN100)
    rw [show gMinus N = (((Real.log (N:ℝ))/2) ^ ((1:ℝ)/3)) / ((Real.log (Real.log (N:ℝ))) ^ ((1:ℝ)/3)) from rfl]
    have h1 : ((Real.log (N:ℝ))/2) ^ ((1:ℝ)/3)
        = (Real.log (N:ℝ)) ^ ((1:ℝ)/3) * (2:ℝ)^(-(1/3:ℝ)) := by
      rw [show Real.log (N:ℝ)/2 = Real.log (N:ℝ) * (2:ℝ)⁻¹ from by ring]
      rw [Real.mul_rpow hLpos.le (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)]
      rw [show ((2:ℝ)⁻¹) ^ ((1:ℝ)/3) = (2:ℝ)^(-(1/3:ℝ)) from by
        rw [Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2)]
        exact (Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2) (x := (2:ℝ)) (y := (1:ℝ)/3)).symm]
    rw [h1]
    rw [show (Real.log (Real.log (N:ℝ))) ^ ((-1:ℝ)/3)
        = (Real.log (Real.log (N:ℝ)) ^ ((1:ℝ)/3))⁻¹ from by
      rw [show ((-1:ℝ)/3) = -((1:ℝ)/3) from by norm_num]
      exact Real.rpow_neg hlogpos.le (y := (1:ℝ)/3)]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring_nf
  -- the two Ch12h components (constant δ/4·2^{-1/3})
  have hc1 : (0:ℝ) < (δ/4) * (2:ℝ)^(-(1/3:ℝ)) := by positivity
  have hChA : ∀ᶠ N : ℕ in atTop,
      Real.exp (5 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
        ≤ Real.exp ((δ/4) * (2:ℝ)^(-(1/3:ℝ)) * (Real.log (N:ℝ)) ^ ((1:ℝ)/3)
            * (Real.log (Real.log (N:ℝ))) ^ (-(1:ℝ)/3)) :=
    tendsto_natCast_atTop_atTop.eventually (exp_five_quarter_decay _ hc1 A hA)
  have hChB : ∀ᶠ N : ℕ in atTop,
      Real.exp (5 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4))
        ≤ Real.exp ((δ/4) * (2:ℝ)^(-(1/3:ℝ)) * (Real.log (N:ℝ)) ^ ((1:ℝ)/3)
            * (Real.log (Real.log (N:ℝ))) ^ (-(1:ℝ)/3)) := by
    have h := tendsto_natCast_atTop_atTop.eventually
      (exp_five_quarter_decay ((δ/4) * (2:ℝ)^(-(1/3:ℝ))) hc1 0 (le_refl 0))
    filter_upwards [h] with N hN
    simpa using hN
  -- main bound
  have hbound : ∀ᶠ N : ℕ in atTop,
      (paramP N) ^ k * (Real.log (N:ℝ)) ^ A * Real.exp (-δ * gMinus N)
        ≤ Real.exp (-(δ/2) * gMinus N) := by
    filter_upwards [hChA, hChB, eventually_ge_atTop 100] with N hchA hchB hN100
    have hLpos : (0:ℝ) < Real.log (N:ℝ) := by linarith [one_lt_log_of_ge_100 N hN100]
    have hlogpos : (0:ℝ) < Real.log (Real.log (N:ℝ)) := Real.log_pos (one_lt_log_of_ge_100 N hN100)
    have hP : paramP N = Real.exp ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := rfl
    have hPk : (paramP N) ^ k = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
      rw [hP, ← Real.exp_mul, mul_comm]
    have hLA : (Real.log (N:ℝ)) ^ A = Real.exp (A * Real.log (Real.log (N:ℝ))) := by
      rw [Real.rpow_def_of_pos hLpos]
      ring_nf
    have hprod : (paramP N) ^ k * (Real.log (N:ℝ)) ^ A
        = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ))) := by
      rw [hPk, hLA, ← Real.exp_add]
    have hq : (Real.log (N:ℝ)) ^ ((1:ℝ)/4) ≥ 0 := Real.rpow_nonneg hLpos.le _
    have hkexp : Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
        ≤ Real.exp (10 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hk10, hq]
    have hfact : Real.exp (10 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
        = Real.exp (5 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
          * Real.exp (5 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hconv2 := hconv N hN100
    have hmid : Real.exp (10 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
        ≤ Real.exp ((δ/2) * gMinus N) := by
      rw [hfact]
      calc Real.exp (5 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
            * Real.exp (5 * (Real.log (N:ℝ)) ^ ((1:ℝ)/4))
          ≤ Real.exp ((δ/4) * (2:ℝ)^(-(1/3:ℝ)) * (Real.log (N:ℝ)) ^ ((1:ℝ)/3)
              * (Real.log (Real.log (N:ℝ))) ^ (-(1:ℝ)/3))
            * Real.exp ((δ/4) * (2:ℝ)^(-(1/3:ℝ)) * (Real.log (N:ℝ)) ^ ((1:ℝ)/3)
              * (Real.log (Real.log (N:ℝ))) ^ (-(1:ℝ)/3)) :=
            mul_le_mul hchA hchB (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
        _ = Real.exp ((δ/2) * (2:ℝ)^(-(1/3:ℝ)) * (Real.log (N:ℝ)) ^ ((1:ℝ)/3)
              * (Real.log (Real.log (N:ℝ))) ^ (-(1:ℝ)/3)) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ = Real.exp ((δ/2) * gMinus N) := by rw [hconv2]
    calc (paramP N) ^ k * (Real.log (N:ℝ)) ^ A * Real.exp (-δ * gMinus N)
        = Real.exp (k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
            * Real.exp (-δ * gMinus N) := by rw [hprod]
      _ = Real.exp ((k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ)))
            + (-δ * gMinus N)) := by rw [← Real.exp_add]
      _ ≤ Real.exp ((δ/2) * gMinus N + (-δ * gMinus N)) := by
          apply Real.exp_le_exp.mpr
          have h2 : k * (Real.log (N:ℝ)) ^ ((1:ℝ)/4) + A * Real.log (Real.log (N:ℝ))
              ≤ (δ/2) * gMinus N :=
            le_trans (Real.exp_le_exp.mp hkexp) (Real.exp_le_exp.mp hmid)
          linarith [h2]
      _ = Real.exp (-(δ/2) * gMinus N) := by
          congr 1
          ring
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with N
    have hP : (0:ℝ) < paramP N := paramP_pos N
    have h1 : (0:ℝ) < (paramP N) ^ k := Real.rpow_pos_of_pos hP _
    have h2 : (0:ℝ) ≤ (Real.log (N:ℝ)) ^ A := Real.rpow_nonneg (log_natCast_nonneg N) _
    have h3 : (0:ℝ) < Real.exp (-δ * gMinus N) := Real.exp_pos _
    have h0 : (0:ℝ) ≤ (paramP N) ^ k * (Real.log (N:ℝ)) ^ A * Real.exp (-δ * gMinus N) :=
      mul_nonneg (mul_nonneg h1.le h2) h3.le
    linarith
  · intro b hb
    have h1 : ∀ᶠ N : ℕ in atTop, Real.exp (-(δ/2) * gMinus N) < b :=
      hlim.eventually (Iio_mem_nhds hb)
    filter_upwards [hbound, h1] with N hb1 hb2
    linarith


/-- Per-arc `E_F²` integral bound. -/
lemma EFsq_arc_le (N q a : ℕ) (Δ : ℝ) (hΔpos : 0 < Δ) (M : ℝ) (hM : 0 ≤ M)
    (hsup : ∀ β : ℝ, β ∈ Set.Icc (-Δ) Δ → ‖EF N q a β‖ ≤ M) :
    ‖∫ β in (-Δ)..Δ, EF N q a β * EF N q a β * e (-(N:ℝ)*β)‖ ≤ 2 * Δ * M ^ 2 := by
  have hΔle : (-Δ) ≤ Δ := by linarith
  have h1 : ‖∫ β in (-Δ)..Δ, EF N q a β * EF N q a β * e (-(N:ℝ)*β)‖
      ≤ ∫ β in (-Δ)..Δ, ‖EF N q a β * EF N q a β * e (-(N:ℝ)*β)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hΔle
  have hcont_e : Continuous (fun β : ℝ => e (-(N:ℝ)*β)) := by
    unfold e
    fun_prop
  have hcont1 : Continuous (fun β : ℝ => ‖EF N q a β * EF N q a β * e (-(N:ℝ)*β)‖) := by
    apply Continuous.norm
    exact ((continuous_EF N q a).mul (continuous_EF N q a)).mul hcont_e
  have hInt1 : IntervalIntegrable (fun β : ℝ => ‖EF N q a β * EF N q a β * e (-(N:ℝ)*β)‖) volume (-Δ) Δ :=
    hcont1.intervalIntegrable _ _
  have hInt2 : IntervalIntegrable (fun β : ℝ => M ^ 2) volume (-Δ) Δ := intervalIntegrable_const
  have hmono : (∫ β in (-Δ)..Δ, ‖EF N q a β * EF N q a β * e (-(N:ℝ)*β)‖)
      ≤ ∫ β in (-Δ)..Δ, M ^ 2 := by
    apply intervalIntegral.integral_mono_on hΔle hInt1 hInt2
    intro β hβ
    have hβle : |β| ≤ Δ := by
      rw [abs_le]
      exact ⟨hβ.1, hβ.2⟩
    have hsup' : ‖EF N q a β‖ ≤ M := hsup β hβ
    calc ‖EF N q a β * EF N q a β * e (-(N:ℝ)*β)‖
        = ‖EF N q a β‖ * ‖EF N q a β‖ * ‖e (-(N:ℝ)*β)‖ := by rw [norm_mul, norm_mul]
      _ = ‖EF N q a β‖ * ‖EF N q a β‖ := by rw [e_norm]; ring
      _ ≤ M * M := mul_le_mul hsup' hsup' (norm_nonneg _) hM
      _ = M ^ 2 := by ring
  have hconst : (∫ β in (-Δ)..Δ, M ^ 2) = M ^ 2 * (Δ - (-Δ)) := by
    rw [intervalIntegral.integral_const]
    ring
  calc ‖∫ β in (-Δ)..Δ, EF N q a β * EF N q a β * e (-(N:ℝ)*β)‖
      ≤ ∫ β in (-Δ)..Δ, ‖EF N q a β * EF N q a β * e (-(N:ℝ)*β)‖ := h1
    _ ≤ ∫ β in (-Δ)..Δ, M ^ 2 := hmono
    _ = M ^ 2 * (Δ - (-Δ)) := hconst
    _ = 2 * Δ * M ^ 2 := by ring


/-- `(arcScale N)⁻¹ = P/N`. -/
lemma inv_arcScale_eq (N : ℕ) : (arcScale N)⁻¹ = paramP N / (N:ℝ) := by
  unfold arcScale paramP
  rw [inv_div]

/-- Per-arc `E_F²` integral bound (`P/N` form). -/
lemma EFsq_arc_le_div (N q a : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hsup : ∀ β : ℝ, |β| ≤ paramDelta N q → ‖EF N q a β‖ ≤ M)
    (hN : 0 < N) (hq : 1 ≤ q) :
    ‖∫ β in (-(paramDelta N q))..(paramDelta N q),
        EF N q a β * EF N q a β * e (-(N:ℝ)*β)‖
      ≤ 2 * (paramP N / (N:ℝ)) * M ^ 2 := by
  have hqpos : 0 < q := by omega
  have hΔpos : 0 < paramDelta N q := paramDelta_pos N q hN hqpos
  have hΔle : paramDelta N q ≤ (arcScale N)⁻¹ := paramDelta_le_inv_arcScale N q hN hq
  have h1 := EFsq_arc_le N q a (paramDelta N q) hΔpos M hM (by
    intro β hβ
    apply hsup
    rw [abs_le]
    exact ⟨hβ.1, hβ.2⟩)
  rw [inv_arcScale_eq] at hΔle
  calc ‖∫ β in (-(paramDelta N q))..(paramDelta N q),
          EF N q a β * EF N q a β * e (-(N:ℝ)*β)‖
      ≤ 2 * paramDelta N q * M ^ 2 := h1
    _ ≤ 2 * (paramP N / (N:ℝ)) * M ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith

/-- Norm bound for the `E_F²` term. -/
lemma EFsqTerm_norm_le (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hper : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      ‖∫ β in (-(paramDelta N p.1))..(paramDelta N p.1),
          EF N p.1 p.2 β * EF N p.1 p.2 β * e (-(N:ℝ)*β)‖ ≤ C)
    (hper0 : ‖∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β)‖ ≤ C) :
    ‖EFsqTerm N‖ ≤ ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card * C + C := by
  unfold EFsqTerm
  have h1 : ‖∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
        e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
          (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1),
            EF N p.1 p.2 β * EF N p.1 p.2 β * e (-(N:ℝ)*β))‖
      ≤ ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card * C := by
    calc ‖∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
            (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1),
              EF N p.1 p.2 β * EF N p.1 p.2 β * e (-(N:ℝ)*β))‖
        ≤ ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
            ‖e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1),
                EF N p.1 p.2 β * EF N p.1 p.2 β * e (-(N:ℝ)*β))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), C := by
          apply Finset.sum_le_sum
          intro p hp
          rw [norm_mul, e_norm, one_mul]
          exact hper p hp
      _ = ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card * C := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc ‖(∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
            (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1),
              EF N p.1 p.2 β * EF N p.1 p.2 β * e (-(N:ℝ)*β)))
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
            EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β))‖
      ≤ ‖∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
            (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1),
              EF N p.1 p.2 β * EF N p.1 p.2 β * e (-(N:ℝ)*β))‖
        + ‖∫ β in (-(paramDelta N 1))..(paramDelta N 1),
            EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β)‖ := norm_add_le _ _
    _ ≤ ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card * C + C := by
        linarith [h1, hper0]


/-- **Total bound for the `E_F²` term**: `‖E_F²‖ ≤ ((⌊P⌋+1)²+1)·(2P/N)·Mg²`. -/
theorem EFsq_term_bound :
    ∃ e₁ e₂ e₃ K : ℝ, (0 < e₁ ∧ 0 < e₂ ∧ 0 < e₃ ∧ 0 < K) ∧ ∃ N_abs : ℕ,
      ∀ N : ℕ, N_abs ≤ N → 2 * paramP N * paramP N ≤ (N:ℝ) →
        ‖EFsqTerm N‖
          ≤ (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
              * (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, K₂, hK₂, q₁, N₀, hVK⟩ := EF_bound_decay
  obtain ⟨d₁, hd₁, d₂, hd₂, C, hC, M₀, hSW₀⟩ := EF_bound_SW (max q₁ 1) (le_max_right q₁ 1)
  have hVK' : ∀ (q : ℕ), 1 ≤ q → q ≠ q₁ → ∀ N : ℕ, N₀ ≤ N → (q:ℝ) ≤ arcCutoff N →
      ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
        ‖EF N q a β‖ ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
            + Real.sqrt (q:ℝ) * (K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ) := by
    intro q hq hqne N hN hqP a ha β hβ hβ2
    have h := hVK q hq hqne N hN hqP a ha β hβ hβ2
    calc ‖EF N q a β‖
        ≤ (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
            + Real.sqrt (q:ℝ) * (K₂ * ((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|)
                + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ) := h
      _ = (N:ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N:ℝ))) / eulerPhi q
            + Real.sqrt (q:ℝ) * (K₂ * (((N:ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N:ℝ) + 1)
                  * (1 + 4 * Real.pi * (N:ℝ) * |β|))
                + 2 * K₂ * ((q:ℝ) + 1) * Real.log (N:ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N:ℝ) := by ring
  set e₁ : ℝ := min c₁ d₁ with he₁def
  set e₂ : ℝ := min c₂ d₂ with he₂def
  set e₃ : ℝ := d₂ with he₃def
  set K : ℝ := 2 * max (max K₂ C) 1 + 2 with hKdef
  have he₁pos : 0 < e₁ := lt_min hc₁ hd₁
  have he₂pos : 0 < e₂ := lt_min hc₂ hd₂
  have he₃pos : 0 < e₃ := hd₂
  have hKpos : 0 < K := by
    rw [hKdef]
    have h1 : (0:ℝ) ≤ max (max K₂ C) 1 := le_trans (by norm_num) (le_max_right _ _)
    linarith
  have hK0 : 0 ≤ K := hKpos.le
  have hKgeK₂ : K₂ ≤ K := by rw [hKdef]; have : K₂ ≤ max (max K₂ C) 1 := le_trans (le_max_left K₂ C) (le_max_left _ _); linarith
  have hKgeC : C ≤ K := by rw [hKdef]; have : C ≤ max (max K₂ C) 1 := le_trans (le_max_right K₂ C) (le_max_left _ _); linarith
  have hK₂0 : 0 ≤ K₂ := hK₂.le
  have hC0 : 0 ≤ C := hC.le
  have he₁VK : e₁ ≤ c₁ := by rw [he₁def]; exact min_le_left _ _
  have he₂ : e₂ ≤ c₂ := by rw [he₂def]; exact min_le_left _ _
  have he₁SW : e₁ ≤ d₁ := by rw [he₁def]; exact min_le_right _ _
  have he₃ : e₃ ≤ d₂ := by rw [he₃def]
  obtain ⟨Na, hNa⟩ := Filter.eventually_atTop.mp (eventually_const_le_log_sq (max q₁ 1))
  obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.mp (eventually_const_le_arcCutoff (max q₁ 1))
  refine ⟨e₁, e₂, e₃, K, ⟨he₁pos, he₂pos, he₃pos, hKpos⟩, max (max (max N₀ M₀) 100) (max Na Nb) + 1, ?_⟩
  intro N hN hstrict
  have hN₀ : N₀ ≤ N := by
    have h1 : N₀ ≤ max (max (max N₀ M₀) 100) (max Na Nb) := by omega
    omega
  have hM₀ : M₀ ≤ N := by
    have h1 : M₀ ≤ max (max (max N₀ M₀) 100) (max Na Nb) := by omega
    omega
  have hN100 : 100 ≤ N := by
    have h1 : 100 ≤ max (max (max N₀ M₀) 100) (max Na Nb) := by omega
    omega
  have hNa' : (((max q₁ 1 : ℕ)) : ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ) := hNa N (by omega)
  have hNb' : (((max q₁ 1 : ℕ)) : ℝ) ≤ arcCutoff N := hNb N (by omega)
  have hNpos : 0 < N := by omega
  have hMg : 0 ≤ Mg N e₁ e₂ e₃ K := Mg_nonneg N hN100 hKpos
  have hCarc : 0 ≤ 2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2 := by
    have h1 : (0:ℝ) ≤ paramP N / (N:ℝ) := by
      have hP : (0:ℝ) < paramP N := paramP_pos N
      have hN' : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
      positivity
    have h2 : (0:ℝ) ≤ (Mg N e₁ e₂ e₃ K) ^ 2 := sq_nonneg _
    nlinarith [h1, h2]
  -- per-arc bound
  have hper : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      ‖∫ β in (-(paramDelta N p.1))..(paramDelta N p.1),
          EF N p.1 p.2 β * EF N p.1 p.2 β * e (-(N:ℝ)*β)‖
        ≤ 2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpIdx, hp2⟩ := hp
    obtain ⟨hq1, hqFloor, ha_lt, ha_cop⟩ := mem_majorArcIndex.mp hpIdx
    have hPpos : 0 < paramP N := paramP_pos N
    have hqP : (p.1:ℝ) ≤ arcCutoff N := by
      have h1 : (p.1:ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast hqFloor
      have h2 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le hPpos.le
      have h3 : paramP N = arcCutoff N := rfl
      linarith
    have hsup : ∀ β : ℝ, |β| ≤ paramDelta N p.1 → ‖EF N p.1 p.2 β‖ ≤ Mg N e₁ e₂ e₃ K := by
      intro β hβ
      by_cases hq₁ : p.1 = q₁
      · have hqmax : max q₁ 1 = p.1 := by omega
        have hcop : Nat.Coprime p.2 (max q₁ 1) := by rw [hqmax]; exact ha_cop
        exact EF_arc_le_Mg_SW (e₂ := e₂) N p.1 p.2 (q₁ := max q₁ 1) (N_abs := M₀) hSW₀ hK0 hKgeC hC0
          he₁SW he₃ hN100 (le_max_right q₁ 1) (by rw [hqmax])
          (by rw [hqmax]; exact hqP) hNa' hcop hstrict hM₀ β hβ
      · exact EF_arc_le_Mg_VK (N := N) (q := p.1) (a := p.2) (q₁ := q₁) (N_abs := N₀) hVK' hK0 hKgeK₂ hK₂0 he₁VK he₂
          hN100 hq1 hq₁ hqP ha_cop hstrict hN₀ β hβ
    exact EFsq_arc_le_div N p.1 p.2 (Mg N e₁ e₂ e₃ K) hMg hsup hNpos hq1
  -- zero arc
  have hcop1 : Nat.Coprime 0 1 := by decide
  have hqP1 : (1:ℝ) ≤ arcCutoff N := by
    have hPge : (1:ℝ) ≤ paramP N := paramP_ge_one N
    simpa [paramP] using hPge
  have hper0 : ‖∫ β in (-(paramDelta N 1))..(paramDelta N 1),
        EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β)‖
      ≤ 2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2 := by
    have hsup : ∀ β : ℝ, |β| ≤ paramDelta N 1 → ‖EF N 1 0 β‖ ≤ Mg N e₁ e₂ e₃ K := by
      intro β hβ
      by_cases hq₁ : 1 = q₁
      · have hqmax : max q₁ 1 = 1 := by omega
        have hcop : Nat.Coprime 0 (max q₁ 1) := by rw [hqmax]; exact hcop1
        exact EF_arc_le_Mg_SW (e₂ := e₂) N 1 0 (q₁ := max q₁ 1) (N_abs := M₀) hSW₀ hK0 hKgeC hC0
          he₁SW he₃ hN100 (le_max_right q₁ 1) (by rw [hqmax])
          (by simpa [hqmax] using hqP1) (by simpa [hqmax] using hNa') hcop hstrict hM₀ β hβ
      · exact EF_arc_le_Mg_VK (N := N) (q := 1) (a := 0) (q₁ := q₁) (N_abs := N₀) hVK' hK0 hKgeK₂ hK₂0 he₁VK he₂
          hN100 (by norm_num) hq₁ (by simpa using hqP1) hcop1 hstrict hN₀ β hβ
    exact EFsq_arc_le_div N 1 0 (Mg N e₁ e₂ e₃ K) hMg hsup hNpos (by norm_num)
  have hsum := EFsqTerm_norm_le N (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2) hCarc hper hper0
  -- cardinality bound
  have hcard : (((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ)
      ≤ (((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ) : ℝ) := by
    have h1 : (majorArcIndex N).filter (fun p => 1 ≤ p.2) ⊆ majorArcIndex N := Finset.filter_subset _ _
    have h2 : ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card ≤ (majorArcIndex N).card :=
      Finset.card_le_card h1
    have h3 : (majorArcIndex N).card ≤ (Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) :=
      card_majorArcIndex_le N
    exact_mod_cast le_trans h2 h3
  have hstep : ‖EFsqTerm N‖ ≤ (((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card + 1)
      * (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2) := by
    have heq : (((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ)
          * (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2) + (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2)
        = ((((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ) + 1)
          * (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2) := by ring
    linarith [hsum]
  refine le_trans hstep ?_
  apply mul_le_mul_of_nonneg_right _ hCarc
  linarith [hcard]


/-- Squared bound for the sum of four terms. -/
lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

/-- `(√N/N)² = 1/N`. -/
lemma sq_sqrt_div_self (N : ℕ) (hN : 0 < N) :
    (Real.sqrt (N:ℝ) / (N:ℝ)) ^ 2 = 1 / (N:ℝ) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hsq : Real.sqrt (N:ℝ) * Real.sqrt (N:ℝ) = (N:ℝ) := by
    rw [← pow_two]; exact Real.sq_sqrt hNpos.le
  field_simp
  rw [pow_two]
  exact hsq

/-- `Mg²/N² = (Mg/N)²`. -/
lemma Mg_sq_div_N_sq (N : ℕ) {e₁ e₂ e₃ K : ℝ} (hN : 0 < N) :
    (Mg N e₁ e₂ e₃ K) ^ 2 / (N:ℝ) ^ 2 = (Mg N e₁ e₂ e₃ K / (N:ℝ)) ^ 2 := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  field_simp

/-- Limit of the dominating function for the `E_F²` term. -/
lemma tendsto_EFsq_master {e₁ e₂ e₃ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) :
    Tendsto (fun N : ℕ => (paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
      + (paramP N) ^ (6:ℝ) * (Real.exp (-e₂ * gMinus N)) ^ 2
      + (paramP N) ^ (6:ℝ) * (Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))) ^ 2
      + (paramP N) ^ (6:ℝ) / (N:ℝ)
      + (paramP N) ^ (6:ℝ) / (N:ℝ) ^ 2
      + (paramP N) ^ (6:ℝ) * (Real.log (N:ℝ)) ^ (2:ℝ) / (N:ℝ) ^ 2
      + (paramP N) ^ (5:ℝ) * (Real.log (N:ℝ)) ^ (2:ℝ) / (N:ℝ) ^ 2) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ => (paramP N) ^ (3:ℝ)
      * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))) atTop (nhds 0) := by
    have h := tendsto_P_pow_mul_poly_exp_neg_sqrt (3:ℝ) (0:ℝ) e₁ he₁ (by norm_num) (by norm_num)
    have hfun : (fun N : ℕ => (paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))))
        = (fun N : ℕ => (paramP N) ^ (3:ℝ) * (Real.log (N:ℝ)) ^ (0:ℝ)
            * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))) := by
      funext N
      rw [Real.rpow_zero, mul_one]
    rw [hfun]
    exact h
  have h2 : Tendsto (fun N : ℕ => (paramP N) ^ (6:ℝ)
      * (Real.exp (-e₂ * gMinus N)) ^ 2) atTop (nhds 0) := by
    have h := tendsto_P_pow_mul_poly_exp_neg_gMinus_ten (6:ℝ) (0:ℝ) (2*e₂) (by positivity) (by norm_num) (by norm_num)
    have hfun : (fun N : ℕ => (paramP N) ^ (6:ℝ) * (Real.log (N:ℝ)) ^ (0:ℝ)
        * Real.exp (-(2*e₂) * gMinus N))
        = (fun N : ℕ => (paramP N) ^ (6:ℝ) * (Real.exp (-e₂ * gMinus N)) ^ 2) := by
      funext N
      rw [Real.rpow_zero, mul_one, sq, ← Real.exp_add]
      congr 2
      ring
    rw [← hfun]
    exact h
  have h3 : Tendsto (fun N : ℕ => (paramP N) ^ (6:ℝ)
      * (Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))) ^ 2) atTop (nhds 0) := by
    have h := tendsto_P_pow_mul_poly_exp_neg_sqrt (6:ℝ) (0:ℝ) (2*e₃) (by positivity) (by norm_num) (by norm_num)
    have hfun : (fun N : ℕ => (paramP N) ^ (6:ℝ) * (Real.log (N:ℝ)) ^ (0:ℝ)
        * Real.exp (-(2*e₃) * Real.sqrt (Real.log (N:ℝ))))
        = (fun N : ℕ => (paramP N) ^ (6:ℝ)
            * (Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))) ^ 2) := by
      funext N
      rw [Real.rpow_zero, mul_one, sq, ← Real.exp_add]
      congr 2
      ring
    rw [← hfun]
    exact h
  have h4 : Tendsto (fun N : ℕ => (paramP N) ^ (6:ℝ) / (N:ℝ)) atTop (nhds 0) := by
    have h := tendsto_P_pow_mul_poly_div_N (6:ℝ) (0:ℝ) (by norm_num) (by norm_num)
    have hfun : (fun N : ℕ => (paramP N) ^ (6:ℝ) * (Real.log (N:ℝ)) ^ (0:ℝ) / (N:ℝ))
        = (fun N : ℕ => (paramP N) ^ (6:ℝ) / (N:ℝ)) := by
      funext N
      rw [Real.rpow_zero, mul_one]
    rw [← hfun]
    exact h
  have hInv : Tendsto (fun N : ℕ => 1 / (N:ℝ)) atTop (nhds 0) := by
    have hnat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => ((N:ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hnat
    simpa [one_div] using h2
  have h5 : Tendsto (fun N : ℕ => (paramP N) ^ (6:ℝ) / (N:ℝ) ^ 2) atTop (nhds 0) := by
    have h := h4.mul hInv
    have hfun : (fun N : ℕ => (paramP N) ^ (6:ℝ) / (N:ℝ) * (1 / (N:ℝ)))
        = (fun N : ℕ => (paramP N) ^ (6:ℝ) / (N:ℝ) ^ 2) := by
      funext N; ring
    rw [hfun] at h
    simpa using h
  have h6 : Tendsto (fun N : ℕ => (paramP N) ^ (6:ℝ) * (Real.log (N:ℝ)) ^ (2:ℝ) / (N:ℝ) ^ 2)
      atTop (nhds 0) := by
    have hdiv := tendsto_P_pow_mul_poly_div_N (6:ℝ) (2:ℝ) (by norm_num) (by norm_num)
    have h := hdiv.mul hInv
    have hfun : (fun N : ℕ => (paramP N) ^ (6:ℝ) * (Real.log (N:ℝ)) ^ (2:ℝ) / (N:ℝ) * (1 / (N:ℝ)))
        = (fun N : ℕ => (paramP N) ^ (6:ℝ) * (Real.log (N:ℝ)) ^ (2:ℝ) / (N:ℝ) ^ 2) := by
      funext N; ring
    rw [hfun] at h
    simpa using h
  have h7 : Tendsto (fun N : ℕ => (paramP N) ^ (5:ℝ) * (Real.log (N:ℝ)) ^ (2:ℝ) / (N:ℝ) ^ 2)
      atTop (nhds 0) := by
    have hdiv := tendsto_P_pow_mul_poly_div_N (5:ℝ) (2:ℝ) (by norm_num) (by norm_num)
    have h := hdiv.mul hInv
    have hfun : (fun N : ℕ => (paramP N) ^ (5:ℝ) * (Real.log (N:ℝ)) ^ (2:ℝ) / (N:ℝ) * (1 / (N:ℝ)))
        = (fun N : ℕ => (paramP N) ^ (5:ℝ) * (Real.log (N:ℝ)) ^ (2:ℝ) / (N:ℝ) ^ 2) := by
      funext N; ring
    rw [hfun] at h
    simpa using h
  have h := ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7)
  simpa using h


/-- `(P^{3/2})² = P³`. -/
lemma P32_sq (N : ℕ) :
    ((paramP N) ^ ((3:ℝ)/2)) ^ 2 = (paramP N) ^ (3:ℝ) := by
  have hP : (0:ℝ) < paramP N := paramP_pos N
  rw [sq, ← Real.rpow_add hP]
  norm_num

/-- `e^{−e₁√L} ≤ 1`, and its square is at most its first power. -/
lemma E1_sq_le (N : ℕ) {e₁ : ℝ} (he₁ : 0 < e₁) :
    (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))) ^ 2
      ≤ Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) := by
  have h1 : Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h0 : (0:ℝ) ≤ Real.sqrt (Real.log (N:ℝ)) := Real.sqrt_nonneg _
    nlinarith [h0, he₁.le]
  have h0 : (0:ℝ) ≤ Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) := (Real.exp_pos _).le
  nlinarith [h1, h0]

/-- `(Mg/N)² ≤ T²`. -/
lemma Mg_div_N_sq_le_Tsq (N : ℕ) {e₁ e₂ e₃ K : ℝ} (hN0 : 0 < N) (hN100 : 100 ≤ N) (hK : 0 < K) :
    (Mg N e₁ e₂ e₃ K / (N:ℝ)) ^ 2
      ≤ (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
          + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
              * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                  + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
          + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
          + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ)) ^ 2 := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN0
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hLpos : (0:ℝ) < Real.log (N:ℝ) := by
    have h1 : (1:ℝ) < Real.log (N:ℝ) := one_lt_log_of_ge_100 N hN100
    linarith
  have hMg : 0 ≤ Mg N e₁ e₂ e₃ K := Mg_nonneg N hN100 hK
  have hMgdiv := Mg_div_N_le (N := N) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (K := K) hN0
  have hMgNN : (0:ℝ) ≤ Mg N e₁ e₂ e₃ K / (N:ℝ) := div_nonneg hMg hNpos.le
  have hTnn : (0:ℝ) ≤ Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
            * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
        + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
        + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ) := by positivity
  nlinarith [hMgdiv, hMgNN, hTnn]

/-- `‖E_F²‖/N ≤ 16P³T²` (division + algebraic enlargement). -/
lemma EFsq_div_N_le_Tsq (N : ℕ) {e₁ e₂ e₃ K : ℝ} (hN0 : 0 < N) (hN100 : 100 ≤ N) (hK : 0 < K)
    (hbound : ‖EFsqTerm N‖
      ≤ (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
          * (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2)) :
    ‖EFsqTerm N‖ / (N:ℝ) ≤ 16 * (paramP N) ^ (3:ℝ) *
      (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
            * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
        + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
        + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ)) ^ 2 := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN0
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hMg : 0 ≤ Mg N e₁ e₂ e₃ K := Mg_nonneg N hN100 hK
  have hMgsq := Mg_div_N_sq_le_Tsq (N := N) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (K := K) hN0 hN100 hK
  have hA : (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
      ≤ 8 * (paramP N) ^ 2 := floorP_sq_add_one_le N
  have hMgNN : (0:ℝ) ≤ Mg N e₁ e₂ e₃ K / (N:ℝ) := div_nonneg hMg hNpos.le
  -- division
  have hstep1 : ‖EFsqTerm N‖ / (N:ℝ)
      ≤ (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
        * (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2) / (N:ℝ) :=
    div_le_div_of_nonneg_right hbound hNpos.le
  have heq1 : (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
        * (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2) / (N:ℝ)
      = (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
        * (2 * paramP N * ((Mg N e₁ e₂ e₃ K) / (N:ℝ)) ^ 2) := by
    have hNne : ((N:ℝ)) ≠ 0 := ne_of_gt hNpos
    field_simp
  rw [heq1] at hstep1
  calc ‖EFsqTerm N‖ / (N:ℝ)
      ≤ (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
        * (2 * paramP N * ((Mg N e₁ e₂ e₃ K) / (N:ℝ)) ^ 2) := hstep1
    _ ≤ (8 * (paramP N) ^ 2) * (2 * paramP N *
          (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
            + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
                * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                    + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
            + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
            + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ)) ^ 2) := by
        apply mul_le_mul hA _ _ _
        · apply mul_le_mul_of_nonneg_left hMgsq
          positivity
        · positivity
        · positivity
    _ = 16 * (paramP N) ^ (3:ℝ) *
          (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
            + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
                * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                    + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
            + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
            + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ)) ^ 2 := by
        have hP3' : (paramP N) ^ (3:ℝ) = (paramP N) ^ (2:ℕ) * paramP N := by
          rw [show (3:ℝ) = 2 + 1 from by norm_num, Real.rpow_add hPpos, Real.rpow_one,
            show (2:ℝ) = ((2:ℕ):ℝ) from by norm_num, Real.rpow_natCast]
        rw [hP3']
        ring




/-- `P^3 * P = P^4`. -/
lemma P3_mul_P (N : ℕ) : (paramP N) ^ (3:ℝ) * paramP N = (paramP N) ^ (4:ℝ) := by
  have hP : (0:ℝ) < paramP N := paramP_pos N
  have h1 : (paramP N) ^ ((3:ℝ) + 1) = (paramP N) ^ (3:ℝ) * (paramP N) ^ (1:ℝ) :=
    Real.rpow_add hP _ _
  rw [Real.rpow_one] at h1
  rw [← h1]
  norm_num

/-- `P^3 * P^{3/2} = P^{9/2}`. -/
lemma P3_mul_P32 (N : ℕ) :
    (paramP N) ^ (3:ℝ) * (paramP N) ^ ((3:ℝ)/2) = (paramP N) ^ ((9:ℝ)/2) := by
  have hP : (0:ℝ) < paramP N := paramP_pos N
  rw [← Real.rpow_add hP]
  norm_num

/-- `‖E_F²‖/N ≤ 16P³·T` (when `Mg/N ≤ 1`). -/
lemma EFsq_div_N_le_T (N : ℕ) {e₁ e₂ e₃ K : ℝ} (hN0 : 0 < N) (hN100 : 100 ≤ N) (hK : 0 < K)
    (hMg1 : Mg N e₁ e₂ e₃ K / (N:ℝ) ≤ 1)
    (hbound : ‖EFsqTerm N‖
      ≤ (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
          * (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2)) :
    ‖EFsqTerm N‖ / (N:ℝ) ≤ 16 * (paramP N) ^ (3:ℝ) *
      (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
            * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
        + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
        + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ)) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN0
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hMg : 0 ≤ Mg N e₁ e₂ e₃ K := Mg_nonneg N hN100 hK
  have hMgNN : (0:ℝ) ≤ Mg N e₁ e₂ e₃ K / (N:ℝ) := div_nonneg hMg hNpos.le
  have hMgdiv := Mg_div_N_le (N := N) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (K := K) hN0
  have hsqle : (Mg N e₁ e₂ e₃ K / (N:ℝ)) ^ 2 ≤ Mg N e₁ e₂ e₃ K / (N:ℝ) := by
    nlinarith [hMgNN, hMg1]
  have hA : (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
      ≤ 8 * (paramP N) ^ 2 := floorP_sq_add_one_le N
  -- division
  have hstep1 : ‖EFsqTerm N‖ / (N:ℝ)
      ≤ (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
        * (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2) / (N:ℝ) :=
    div_le_div_of_nonneg_right hbound hNpos.le
  have heq1 : (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
        * (2 * (paramP N / (N:ℝ)) * (Mg N e₁ e₂ e₃ K) ^ 2) / (N:ℝ)
      = (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
        * (2 * paramP N * ((Mg N e₁ e₂ e₃ K) / (N:ℝ)) ^ 2) := by
    have hNne : ((N:ℝ)) ≠ 0 := ne_of_gt hNpos
    field_simp
  rw [heq1] at hstep1
  -- A ≤ 8P²
  have hstep2 : (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
        * (2 * paramP N * ((Mg N e₁ e₂ e₃ K) / (N:ℝ)) ^ 2)
      ≤ (8 * (paramP N) ^ 2) * (2 * paramP N * ((Mg N e₁ e₂ e₃ K) / (N:ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  -- (Mg/N)² ≤ (Mg/N)
  have hstep3 : (8 * (paramP N) ^ 2) * (2 * paramP N * ((Mg N e₁ e₂ e₃ K) / (N:ℝ)) ^ 2)
      ≤ (8 * (paramP N) ^ 2) * (2 * paramP N * (Mg N e₁ e₂ e₃ K / (N:ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqle (by positivity)) (by positivity)
  -- reduce to 16P³
  have hstep4 : (8 * (paramP N) ^ 2) * (2 * paramP N * (Mg N e₁ e₂ e₃ K / (N:ℝ)))
      = 16 * (paramP N) ^ (3:ℝ) * (Mg N e₁ e₂ e₃ K / (N:ℝ)) := by
    have h3 : (paramP N) ^ (3:ℝ) = (paramP N) ^ (2:ℕ) * paramP N := by
      rw [show (3:ℝ) = 2 + 1 from by norm_num, Real.rpow_add hPpos, Real.rpow_one,
        show (2:ℝ) = ((2:ℕ):ℝ) from by norm_num, Real.rpow_natCast]
    rw [h3]; ring
  -- Mg/N ≤ T
  have hstep5 : 16 * (paramP N) ^ (3:ℝ) * (Mg N e₁ e₂ e₃ K / (N:ℝ))
      ≤ 16 * (paramP N) ^ (3:ℝ) *
        (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
          + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
              * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                  + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
          + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
          + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ)) :=
    mul_le_mul_of_nonneg_left hMgdiv (by positivity)
  calc ‖EFsqTerm N‖ / (N:ℝ)
      ≤ (((((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ)) : ℝ) + 1)
        * (2 * paramP N * ((Mg N e₁ e₂ e₃ K) / (N:ℝ)) ^ 2) := hstep1
    _ ≤ (8 * (paramP N) ^ 2) * (2 * paramP N * ((Mg N e₁ e₂ e₃ K) / (N:ℝ)) ^ 2) := hstep2
    _ ≤ (8 * (paramP N) ^ 2) * (2 * paramP N * (Mg N e₁ e₂ e₃ K / (N:ℝ))) := hstep3
    _ = 16 * (paramP N) ^ (3:ℝ) * (Mg N e₁ e₂ e₃ K / (N:ℝ)) := hstep4
    _ ≤ 16 * (paramP N) ^ (3:ℝ) *
        (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
          + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
              * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                  + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
          + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
          + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ)) := hstep5


/-- `16P³T ≤ C₂·M5` (pure distributivity + coefficient comparison). -/
lemma T_mul_P3_le_master (N : ℕ) {e₁ e₂ e₃ K : ℝ} :
    16 * (paramP N) ^ (3:ℝ) *
      (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
            * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
        + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
        + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ))
    ≤ (200 * (Real.pi * |K| + |K| + 1) + 1) *
      ((paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
      + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)
      + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
      + (paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)
      + (paramP N) ^ ((9:ℝ)/2) / (N:ℝ)
      + (paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
      + (paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ)) := by
  set C₂ : ℝ := 200 * (Real.pi * |K| + |K| + 1) + 1 with hC₂def
  have hπ : (0:ℝ) < Real.pi := Real.pi_pos
  have hKabs : (0:ℝ) ≤ |K| := abs_nonneg K
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hP3nn : (0:ℝ) ≤ (paramP N) ^ (3:ℝ) := Real.rpow_nonneg hPpos.le _
  have hP92nn : (0:ℝ) ≤ (paramP N) ^ ((9:ℝ)/2) := Real.rpow_nonneg hPpos.le _
  have hP4nn : (0:ℝ) ≤ (paramP N) ^ (4:ℝ) := Real.rpow_nonneg hPpos.le _
  have hE1nn : (0:ℝ) ≤ Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))) := (Real.exp_pos _).le
  have hEgnn : (0:ℝ) ≤ Real.exp (-e₂ * gMinus N) := (Real.exp_pos _).le
  have hE3nn : (0:ℝ) ≤ Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))) := (Real.exp_pos _).le
  have hLnn : (0:ℝ) ≤ Real.log (N:ℝ) := log_natCast_nonneg N
  have hNnn : (0:ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.zero_le N
  have hsqrtnn : (0:ℝ) ≤ Real.sqrt (N:ℝ) := Real.sqrt_nonneg _
  have hNinvnn : (0:ℝ) ≤ 1 / (N:ℝ) := div_nonneg (by norm_num) hNnn
  have hsqrtinvnn : (0:ℝ) ≤ 1 / Real.sqrt (N:ℝ) := div_nonneg (by norm_num) hsqrtnn
  have hC₂1 : (16:ℝ) ≤ C₂ := by rw [hC₂def]; nlinarith [hπ, hKabs]
  have hC₂2 : 80 * Real.pi * |K| ≤ C₂ := by rw [hC₂def]; nlinarith [hπ, hKabs]
  have hC₂3 : 64 * |K| ≤ C₂ := by rw [hC₂def]; nlinarith [hπ, hKabs]
  have hC₂4 : (64:ℝ) ≤ C₂ := by rw [hC₂def]; nlinarith [hπ, hKabs]
  have hsqrtdiv := sqrt_div_self_all N
  have hP92 : (paramP N) ^ (3:ℝ) * (paramP N) ^ ((3:ℝ)/2) = (paramP N) ^ ((9:ℝ)/2) :=
    P3_mul_P32 N
  have hP4 : (paramP N) ^ (3:ℝ) * paramP N = (paramP N) ^ (4:ℝ) := P3_mul_P N
  -- expansion
  have hexp : 16 * (paramP N) ^ (3:ℝ) *
      (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
            * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
        + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
        + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ))
      = 16 * ((paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))))
        + 80 * Real.pi * |K| * ((paramP N) ^ (3:ℝ) * (paramP N) ^ ((3:ℝ)/2)) *
            (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
              + 1 / Real.sqrt (N:ℝ) + 1 / (N:ℝ))
        + 64 * |K| * ((paramP N) ^ (3:ℝ) * (paramP N) ^ ((3:ℝ)/2)) * Real.log (N:ℝ) / (N:ℝ)
        + 64 * ((paramP N) ^ (3:ℝ) * paramP N) * Real.log (N:ℝ) / (N:ℝ) := by
    rw [sqrt_div_self_all]
    ring
  rw [hexp]
  have hXsplit : 80 * Real.pi * |K| * ((paramP N) ^ (3:ℝ) * (paramP N) ^ ((3:ℝ)/2)) *
        (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
          + 1 / Real.sqrt (N:ℝ) + 1 / (N:ℝ))
      = 80 * Real.pi * |K| * ((paramP N) ^ (3:ℝ) * (paramP N) ^ ((3:ℝ)/2)) * Real.exp (-e₂ * gMinus N)
        + 80 * Real.pi * |K| * ((paramP N) ^ (3:ℝ) * (paramP N) ^ ((3:ℝ)/2)) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + 80 * Real.pi * |K| * ((paramP N) ^ (3:ℝ) * (paramP N) ^ ((3:ℝ)/2)) * (1 / Real.sqrt (N:ℝ))
        + 80 * Real.pi * |K| * ((paramP N) ^ (3:ℝ) * (paramP N) ^ ((3:ℝ)/2)) * (1 / (N:ℝ)) := by ring
  rw [hXsplit, hP92, hP4]
  -- goal: the sum of seven terms ≤ C₂·(sum of seven terms)
  have hrhs : (200 * (Real.pi * |K| + |K| + 1) + 1) *
      ((paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
      + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)
      + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
      + (paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)
      + (paramP N) ^ ((9:ℝ)/2) / (N:ℝ)
      + (paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
      + (paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ))
      = C₂ * ((paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))))
        + C₂ * ((paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N))
        + C₂ * ((paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))))
        + C₂ * ((paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ))
        + C₂ * ((paramP N) ^ ((9:ℝ)/2) / (N:ℝ))
        + C₂ * ((paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ))
        + C₂ * ((paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ)) := by
    rw [hC₂def]; ring
  rw [hrhs]
  have t1 : 16 * ((paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))))
      ≤ C₂ * ((paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))) :=
    mul_le_mul_of_nonneg_right hC₂1 (mul_nonneg hP3nn hE1nn)
  have t2 : 80 * Real.pi * |K| * ((paramP N) ^ ((9:ℝ)/2)) * Real.exp (-e₂ * gMinus N)
      ≤ C₂ * ((paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)) := by
    calc 80 * Real.pi * |K| * ((paramP N) ^ ((9:ℝ)/2)) * Real.exp (-e₂ * gMinus N)
        = (80 * Real.pi * |K|) * ((paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)) := by ring
      _ ≤ C₂ * ((paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)) :=
          mul_le_mul_of_nonneg_right hC₂2 (by positivity)
  have t3 : 80 * Real.pi * |K| * ((paramP N) ^ ((9:ℝ)/2)) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
      ≤ C₂ * ((paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))) := by
    calc 80 * Real.pi * |K| * ((paramP N) ^ ((9:ℝ)/2)) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        = (80 * Real.pi * |K|) * ((paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))) := by ring
      _ ≤ C₂ * ((paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))) :=
          mul_le_mul_of_nonneg_right hC₂2 (by positivity)
  have t4 : 80 * Real.pi * |K| * ((paramP N) ^ ((9:ℝ)/2)) * (1 / Real.sqrt (N:ℝ))
      ≤ C₂ * ((paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)) := by
    calc 80 * Real.pi * |K| * ((paramP N) ^ ((9:ℝ)/2)) * (1 / Real.sqrt (N:ℝ))
        = (80 * Real.pi * |K|) * ((paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)) := by ring
      _ ≤ C₂ * ((paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)) :=
          mul_le_mul_of_nonneg_right hC₂2 (by positivity)
  have t5 : 80 * Real.pi * |K| * ((paramP N) ^ ((9:ℝ)/2)) * (1 / (N:ℝ))
      ≤ C₂ * ((paramP N) ^ ((9:ℝ)/2) / (N:ℝ)) := by
    calc 80 * Real.pi * |K| * ((paramP N) ^ ((9:ℝ)/2)) * (1 / (N:ℝ))
        = (80 * Real.pi * |K|) * ((paramP N) ^ ((9:ℝ)/2) / (N:ℝ)) := by ring
      _ ≤ C₂ * ((paramP N) ^ ((9:ℝ)/2) / (N:ℝ)) :=
          mul_le_mul_of_nonneg_right hC₂2 (by positivity)
  have t6 : 64 * |K| * ((paramP N) ^ ((9:ℝ)/2)) * Real.log (N:ℝ) / (N:ℝ)
      ≤ C₂ * ((paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)) := by
    calc 64 * |K| * ((paramP N) ^ ((9:ℝ)/2)) * Real.log (N:ℝ) / (N:ℝ)
        = (64 * |K|) * ((paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)) := by ring
      _ ≤ C₂ * ((paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)) :=
          mul_le_mul_of_nonneg_right hC₂3 (by positivity)
  have t7 : 64 * ((paramP N) ^ (4:ℝ)) * Real.log (N:ℝ) / (N:ℝ)
      ≤ C₂ * ((paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ)) := by
    calc 64 * ((paramP N) ^ (4:ℝ)) * Real.log (N:ℝ) / (N:ℝ)
        = (64:ℝ) * ((paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ)) := by ring
      _ ≤ C₂ * ((paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ)) :=
          mul_le_mul_of_nonneg_right hC₂4 (by positivity)
  linarith [t1, t2, t3, t4, t5, t6, t7]


/-- `M5 → 0`. -/
lemma tendsto_M5 {e₁ e₂ e₃ : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) :
    Tendsto (fun N : ℕ => (paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
      + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)
      + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
      + (paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)
      + (paramP N) ^ ((9:ℝ)/2) / (N:ℝ)
      + (paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
      + (paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ => (paramP N) ^ (3:ℝ)
      * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))) atTop (nhds 0) := by
    have h := tendsto_P_pow_mul_poly_exp_neg_sqrt (3:ℝ) (0:ℝ) e₁ he₁ (by norm_num) (by norm_num)
    have hfun : (fun N : ℕ => (paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ))))
        = (fun N : ℕ => (paramP N) ^ (3:ℝ) * (Real.log (N:ℝ)) ^ (0:ℝ)
            * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))) := by
      funext N; rw [Real.rpow_zero, mul_one]
    rw [hfun]; exact h
  have h2 : Tendsto (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2)
      * Real.exp (-e₂ * gMinus N)) atTop (nhds 0) := by
    have h := tendsto_P_pow_mul_poly_exp_neg_gMinus_ten ((9:ℝ)/2) (0:ℝ) e₂ he₂ (by norm_num) (by norm_num)
    have hfun : (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) * (Real.log (N:ℝ)) ^ (0:ℝ)
        * Real.exp (-e₂ * gMinus N))
        = (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)) := by
      funext N; rw [Real.rpow_zero, mul_one]
    rw [hfun] at h; exact h
  have h3 : Tendsto (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2)
      * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))) atTop (nhds 0) := by
    have h := tendsto_P_pow_mul_poly_exp_neg_sqrt ((9:ℝ)/2) (0:ℝ) e₃ he₃ (by norm_num) (by norm_num)
    have hfun : (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) * (Real.log (N:ℝ)) ^ (0:ℝ)
        * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ))))
        = (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))) := by
      funext N; rw [Real.rpow_zero, mul_one]
    rw [hfun] at h; exact h
  have h4 : Tendsto (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)) atTop (nhds 0) := by
    have h := tendsto_P_pow_mul_poly_div_sqrtN ((9:ℝ)/2) (0:ℝ) (by norm_num) (by norm_num)
    have hfun : (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) * (Real.log (N:ℝ)) ^ (0:ℝ) / Real.sqrt (N:ℝ))
        = (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)) := by
      funext N; rw [Real.rpow_zero, mul_one]
    rw [hfun] at h; exact h
  have h5 : Tendsto (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) / (N:ℝ)) atTop (nhds 0) := by
    have h := tendsto_P_pow_mul_poly_div_N ((9:ℝ)/2) (0:ℝ) (by norm_num) (by norm_num)
    have hfun : (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) * (Real.log (N:ℝ)) ^ (0:ℝ) / (N:ℝ))
        = (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) / (N:ℝ)) := by
      funext N; rw [Real.rpow_zero, mul_one]
    rw [hfun] at h; exact h
  have h6 : Tendsto (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ))
      atTop (nhds 0) := by
    have h := tendsto_P_pow_mul_poly_div_N ((9:ℝ)/2) (1:ℝ) (by norm_num) (by norm_num)
    have hfun : (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) * (Real.log (N:ℝ)) ^ (1:ℝ) / (N:ℝ))
        = (fun N : ℕ => (paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)) := by
      funext N; rw [Real.rpow_one]
    rw [hfun] at h; exact h
  have h7 : Tendsto (fun N : ℕ => (paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ))
      atTop (nhds 0) := by
    have h := tendsto_P_pow_mul_poly_div_N (4:ℝ) (1:ℝ) (by norm_num) (by norm_num)
    have hfun : (fun N : ℕ => (paramP N) ^ (4:ℝ) * (Real.log (N:ℝ)) ^ (1:ℝ) / (N:ℝ))
        = (fun N : ℕ => (paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ)) := by
      funext N; rw [Real.rpow_one]
    rw [hfun] at h; exact h
  have h := ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7)
  simpa using h

/-- **`o(N)` bound for the `E_F²` term**: `‖E_F²‖/N → 0`. -/
theorem EFsqTerm_isLittleO :
    Tendsto (fun N : ℕ => ‖EFsqTerm N‖ / (N:ℝ)) atTop (nhds 0) := by
  obtain ⟨e₁, e₂, e₃, K, ⟨he₁, he₂, he₃, hK⟩, N_abs, hbound⟩ := EFsq_term_bound
  have hM5 := tendsto_M5 he₁ he₂ he₃
  set C₂ : ℝ := 200 * (Real.pi * |K| + |K| + 1) + 1 with hC₂def
  have hC₂pos : 0 < C₂ := by rw [hC₂def]; positivity
  have hCM5 : Tendsto (fun N : ℕ => C₂ *
      ((paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
      + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)
      + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
      + (paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)
      + (paramP N) ^ ((9:ℝ)/2) / (N:ℝ)
      + (paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
      + (paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ))) atTop (nhds 0) := by
    have h := hM5.const_mul C₂
    simpa using h
  -- final upper bound
  have hle : ∀ᶠ N : ℕ in atTop, ‖EFsqTerm N‖ / (N:ℝ) ≤ C₂ *
      ((paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
      + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)
      + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
      + (paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)
      + (paramP N) ^ ((9:ℝ)/2) / (N:ℝ)
      + (paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
      + (paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ)) := by
    have hb := hM5.const_mul C₂
    have hsmall : ∀ᶠ N : ℕ in atTop, C₂ *
        ((paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)
        + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + (paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)
        + (paramP N) ^ ((9:ℝ)/2) / (N:ℝ)
        + (paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
        + (paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ)) < 1 :=
      hb.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [eventually_ge_atTop (max N_abs 100), eventually_two_paramP_sq_le_N,
      hsmall, eventually_gt_atTop (0:ℕ)] with N hNabs hstrict hsmall' hN0
    have hN100 : 100 ≤ N := le_trans (le_max_right _ _) hNabs
    have hNabs' : N_abs ≤ N := le_trans (le_max_left _ _) hNabs
    have hP1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
    have hPpos : (0:ℝ) < paramP N := paramP_pos N
    have hP3ge1 : (1:ℝ) ≤ (paramP N) ^ (3:ℝ) := Real.one_le_rpow hP1 (by norm_num)
    have hMgdiv := Mg_div_N_le (N := N) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (K := K) hN0
    have hTle := T_mul_P3_le_master (N := N) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (K := K)
    -- Mg/N ≤ 1
    have hMg1 : Mg N e₁ e₂ e₃ K / (N:ℝ) ≤ 1 := by nlinarith [hMgdiv, hTle, hsmall', hP3ge1]
    -- main bound
    have hmain := EFsq_div_N_le_T N hN0 hN100 hK hMg1 (hbound N hNabs' hstrict)
    calc ‖EFsqTerm N‖ / (N:ℝ)
        ≤ 16 * (paramP N) ^ (3:ℝ) *
          (Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
            + 5 * Real.pi * |K| * (paramP N) ^ ((3:ℝ)/2)
                * (Real.exp (-e₂ * gMinus N) + Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
                    + Real.sqrt (N:ℝ) / (N:ℝ) + 1 / (N:ℝ))
            + 4 * |K| * (paramP N) ^ ((3:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
            + 4 * paramP N * Real.log (N:ℝ) / (N:ℝ)) := hmain
      _ ≤ C₂ *
          ((paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
          + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)
          + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
          + (paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)
          + (paramP N) ^ ((9:ℝ)/2) / (N:ℝ)
          + (paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
          + (paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ)) := hTle
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with N
    have h0 : (0:ℝ) ≤ ‖EFsqTerm N‖ / (N:ℝ) := div_nonneg (norm_nonneg _) (by positivity)
    linarith
  · intro b hb
    have h1 : ∀ᶠ N : ℕ in atTop, C₂ *
        ((paramP N) ^ (3:ℝ) * Real.exp (-e₁ * Real.sqrt (Real.log (N:ℝ)))
        + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₂ * gMinus N)
        + (paramP N) ^ ((9:ℝ)/2) * Real.exp (-e₃ * Real.sqrt (Real.log (N:ℝ)))
        + (paramP N) ^ ((9:ℝ)/2) / Real.sqrt (N:ℝ)
        + (paramP N) ^ ((9:ℝ)/2) / (N:ℝ)
        + (paramP N) ^ ((9:ℝ)/2) * Real.log (N:ℝ) / (N:ℝ)
        + (paramP N) ^ (4:ℝ) * Real.log (N:ℝ) / (N:ℝ)) < b :=
      hCM5.eventually (Iio_mem_nhds hb)
    filter_upwards [hle, h1] with N hle' h1'
    linarith

end Goldbach.CrossTerm
