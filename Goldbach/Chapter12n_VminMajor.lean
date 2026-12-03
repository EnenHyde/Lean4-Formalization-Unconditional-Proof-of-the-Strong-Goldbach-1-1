import Goldbach.Chapter12b_MajorArcF
import Goldbach.Chapter12g_MainTermSharp
import Goldbach.Chapter11_MajorArcExpansion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Chapter 12n: Major-arc decomposition of `F·E_S` (Theorem 12.2)

Original §12.2: on each major arc, Theorem 11.1 and Theorem 11.3 give

`F = (μ/φ)·v + E_F`, `E_S = (μ/φ)·Φ₁/L² + R_S`,

hence

`F·E_S = (μ/φ)²·v·Φ₁/L² + (μ/φ)·v·R_S + (μ/φ)·E_F·Φ₁/L² + E_F·R_S`.

Summing the disjoint arcs (the same decomposition used for `C_𝔐` in Chapter 12b/12i) yields

`V_𝔐 = VMainSum + VcrossRS + VcrossEF + VEFRS`,

and the Ramanujan summation of the first term is `𝔖_{≤P}(N)·N/L²` plus the kernel defect
`Σ_q c_q(−N)(μ/φ)² (K_q − N)/L²`, where `K_q = ∫_{−Δ_q}^{Δ_q} v·Φ₁·e(−Nβ)`.

The single remaining analytic input is `Vmin_kernel_remainder_o`: that kernel defect and the
three remainder integrals are `o(N/L²)`. It is not deduced from the first-order `I`/`C`
asymptotics (those cancel and are only `o(N/L)`), and this file does not use `Imin_major_arc`.
-/

open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.VminMajor

open Goldbach.MajorArcF Goldbach.MainTerm Goldbach.MainTermSharp

/-- `μ(q)/φ(q)` as a complex scalar. -/
noncomputable def muOverPhi (q : ℕ) : ℂ := (moebius q : ℂ) / (eulerPhi q : ℂ)

lemma continuous_log_max : Continuous (fun t : ℝ => Real.log (max t 1)) := by
  refine Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const) ?_
  intro t
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right t 1))

/-- `Φ₁` rewritten with a globally continuous logarithm, for `N ≥ 2`. -/
lemma Phi_one_eq_log_split (N : ℕ) (hN : 2 ≤ N) (β : ℝ) :
    Phi N 1 β
      = ((Real.log (N : ℝ) : ℂ) * ∫ t in (2 : ℝ)..(N : ℝ), e (β * t))
        - ∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (max t 1) : ℝ) : ℂ) * e (β * t) := by
  unfold Phi
  have hNle : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hcongr : (∫ t in (2 : ℝ)..(N : ℝ), (Real.log ((N : ℝ) / t)) ^ (1 : ℕ) * e (β * t))
      = ∫ t in (2 : ℝ)..(N : ℝ),
          (((Real.log (N : ℝ) - Real.log (max t 1) : ℝ) : ℂ) * e (β * t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNle] at ht
    have ht2 : (2 : ℝ) ≤ t := ht.1
    have ht0 : t ≠ 0 := by linarith
    have hmax : max t (1 : ℝ) = t := max_eq_left (by linarith)
    simp only [pow_one]
    have hlog : Real.log ((N : ℝ) / t) = Real.log (N : ℝ) - Real.log (max t 1) := by
      rw [hmax, Real.log_div hN0 ht0]
    rw [hlog]
  rw [hcongr]
  have hsub : (∫ t in (2 : ℝ)..(N : ℝ),
        (((Real.log (N : ℝ) - Real.log (max t 1) : ℝ) : ℂ) * e (β * t)))
      = (∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (N : ℝ) : ℂ) * e (β * t)))
        - ∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (max t 1) : ℝ) : ℂ) * e (β * t) := by
    have hcontE : Continuous (fun t : ℝ => e (β * t)) := by unfold e; fun_prop
    have hf : Continuous (fun t : ℝ => ((Real.log (N : ℝ) : ℂ) * e (β * t))) :=
      continuous_const.mul hcontE
    have hg : Continuous (fun t : ℝ => ((Real.log (max t 1) : ℝ) : ℂ) * e (β * t)) :=
      ((Complex.continuous_ofReal.comp continuous_log_max).mul hcontE)
    rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    push_cast
    ring
  rw [hsub]
  have hconst : (∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (N : ℝ) : ℂ) * e (β * t)))
      = ((Real.log (N : ℝ) : ℂ) * ∫ t in (2 : ℝ)..(N : ℝ), e (β * t)) := by
    rw [intervalIntegral.integral_const_mul]
  rw [hconst]

/-- Continuity of `Φ₁(β)` for `N ≥ 2`. -/
lemma continuous_Phi_one (N : ℕ) (hN : 2 ≤ N) : Continuous (fun β : ℝ => Phi N 1 β) := by
  have hcontE : Continuous (Function.uncurry (fun (β : ℝ) (t : ℝ) => e (β * t))) := by
    rw [show Function.uncurry (fun (β : ℝ) (t : ℝ) => e (β * t))
        = (fun p : ℝ × ℝ => e (p.1 * p.2)) from rfl]
    unfold e
    fun_prop
  have h1 : Continuous (fun β : ℝ => ∫ t in (2 : ℝ)..(N : ℝ), e (β * t)) := by
    simpa using intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) hcontE (2 : ℝ) (N : ℝ)
  have huncurry : Continuous (Function.uncurry
      (fun (β : ℝ) (t : ℝ) => ((Real.log (max t 1) : ℝ) : ℂ) * e (β * t))) := by
    have hlog : Continuous (fun t : ℝ => ((Real.log (max t 1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_log_max
    unfold Function.uncurry e
    exact (hlog.comp continuous_snd).mul (by fun_prop)
  have h2 : Continuous (fun β : ℝ => ∫ t in (2 : ℝ)..(N : ℝ),
      ((Real.log (max t 1) : ℝ) : ℂ) * e (β * t)) := by
    simpa using intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) huncurry (2 : ℝ) (N : ℝ)
  have hrepr : (fun β : ℝ => Phi N 1 β)
      = fun β => ((Real.log (N : ℝ) : ℂ) * ∫ t in (2 : ℝ)..(N : ℝ), e (β * t))
        - ∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (max t 1) : ℝ) : ℂ) * e (β * t) := by
    funext β
    exact Phi_one_eq_log_split N hN β
  rw [hrepr]
  exact (continuous_const.mul h1).sub h2

/-- `β ↦ Φ₁(β) / L²` is continuous for `N ≥ 2` (`L = log N > 0`). -/
lemma continuous_Phi_div_log (N : ℕ) (hN : 2 ≤ N) :
    Continuous (fun β : ℝ => Phi N 1 β / (logN N) ^ 2) := by
  have hpos : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) hN)
  have hlog : logN N ≠ 0 := ne_of_gt (Real.log_pos hpos)
  have hfun : (fun β : ℝ => Phi N 1 β / (logN N) ^ 2)
      = fun β => Phi N 1 β / ((logN N) ^ 2 : ℂ) := by
    funext β
    rfl
  rw [hfun]
  exact Continuous.div (continuous_Phi_one N hN) continuous_const
    (fun _ => pow_ne_zero 2 (by exact_mod_cast hlog))

/-- Continuity of the major-arc remainder `R_S` in the frequency variable. -/
lemma continuous_RS (N q a : ℕ) (hN : 2 ≤ N) : Continuous (fun β : ℝ => RS N q a β) := by
  unfold RS
  exact ((continuous_ES N).comp (continuous_const.add continuous_id)).sub
    (continuous_const.mul (continuous_Phi_div_log N hN))

lemma N_ge_two_of_arc (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) : 2 ≤ N := by
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have h2 : (2 : ℝ) ≤ 2 * paramP N * paramP N := by nlinarith [paramP_pos N, hP1]
  exact_mod_cast (le_trans h2 hN)

/-- Pointwise expansion `F·E_S = (μ/φ)² v Φ₁/L² + (μ/φ) v R_S + (μ/φ) E_F Φ₁/L² + E_F R_S`. -/
lemma FES_pointwise (N q a : ℕ) (β : ℝ) :
    F N ((a : ℝ) / (q : ℝ) + β) * ES N ((a : ℝ) / (q : ℝ) + β)
      = muOverPhi q ^ 2 * (v N β * (Phi N 1 β / (logN N) ^ 2))
        + muOverPhi q * (v N β * RS N q a β)
        + muOverPhi q * (EF N q a β * (Phi N 1 β / (logN N) ^ 2))
        + EF N q a β * RS N q a β := by
  have hF := F_major_arc_expansion N q a β
  have hE := ES_major_arc_expansion N q a β
  unfold muOverPhi
  rw [hF, hE]
  ring

lemma e_shift_nat (α : ℝ) (n : ℕ) : e ((α + 1) * (n : ℝ)) = e (α * (n : ℝ)) := by
  have hshift : (α + 1) * (n : ℝ) = α * (n : ℝ) + (n : ℝ) := by ring
  rw [hshift, ← e_add]
  have h1 : e ((n : ℝ)) = 1 := by
    have hcast : ((n : ℝ)) = ((n : ℤ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact e_int (n : ℤ)
  rw [h1, mul_one]

lemma ES_periodic (N : ℕ) (α : ℝ) : ES N (α + 1) = ES N α := by
  unfold ES E1 E2
  congr 1
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [e_shift_nat]
  · refine congrArg (fun z : ℂ => (1 / (logN N : ℂ)) * z) ?_
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [e_shift_nat]

lemma FES_e_periodic (N : ℕ) (α : ℝ) :
    F N (α + 1) * ES N (α + 1) * e (-(N : ℝ) * (α + 1))
      = F N α * ES N α * e (-(N : ℝ) * α) := by
  rw [F_periodic, ES_periodic]
  have : e (-(N : ℝ) * (α + 1)) = e (-(N : ℝ) * α) * e (-(N : ℝ)) := by
    rw [show -(N : ℝ) * (α + 1) = (-(N : ℝ) * α) + (-(N : ℝ)) from by ring, e_add]
  rw [this]
  have hN : e (-(N : ℝ)) = 1 := by
    have hone : e (-(1 : ℝ)) = 1 := by
      have h := e_int (-(1 : ℤ))
      simpa using h
    rw [show -(N : ℝ) = (N : ℝ) * (-(1 : ℝ)) from by ring, ← e_pow, hone, one_pow]
  rw [hN, mul_one]

/-- The four summands of `F·E_S·e(−Nβ)`, as functions of `β`. -/
noncomputable def termMain (N q : ℕ) (β : ℝ) : ℂ :=
  muOverPhi q ^ 2 * (v N β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β))

noncomputable def termVRS (N q a : ℕ) (β : ℝ) : ℂ :=
  muOverPhi q * (v N β * RS N q a β * e (-(N : ℝ) * β))

noncomputable def termEFPhi (N q a : ℕ) (β : ℝ) : ℂ :=
  muOverPhi q * (EF N q a β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β))

noncomputable def termEFRS (N q a : ℕ) (β : ℝ) : ℂ :=
  EF N q a β * RS N q a β * e (-(N : ℝ) * β)

lemma FES_e_expand (N q a : ℕ) (β : ℝ) :
    F N ((a : ℝ) / (q : ℝ) + β) * ES N ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * β)
      = termMain N q β + termVRS N q a β + termEFPhi N q a β + termEFRS N q a β := by
  unfold termMain termVRS termEFPhi termEFRS
  rw [FES_pointwise N q a β]
  ring

lemma continuous_termMain (N q : ℕ) (hN : 2 ≤ N) : Continuous (termMain N q) := by
  unfold termMain
  have hE : Continuous (fun β : ℝ => e (-(N : ℝ) * β)) := by unfold e; fun_prop
  exact continuous_const.mul (((continuous_v N).mul
    (continuous_Phi_div_log N hN)).mul hE)

lemma continuous_termVRS (N q a : ℕ) (hN : 2 ≤ N) : Continuous (termVRS N q a) := by
  unfold termVRS
  have hE : Continuous (fun β : ℝ => e (-(N : ℝ) * β)) := by unfold e; fun_prop
  exact continuous_const.mul (((continuous_v N).mul (continuous_RS N q a hN)).mul hE)

lemma continuous_termEFPhi (N q a : ℕ) (hN : 2 ≤ N) : Continuous (termEFPhi N q a) := by
  unfold termEFPhi
  have hE : Continuous (fun β : ℝ => e (-(N : ℝ) * β)) := by unfold e; fun_prop
  exact continuous_const.mul (((continuous_EF N q a).mul
    (continuous_Phi_div_log N hN)).mul hE)

lemma continuous_termEFRS (N q a : ℕ) (hN : 2 ≤ N) : Continuous (termEFRS N q a) := by
  unfold termEFRS
  have hE : Continuous (fun β : ℝ => e (-(N : ℝ) * β)) := by unfold e; fun_prop
  exact ((continuous_EF N q a).mul (continuous_RS N q a hN)).mul hE

lemma integral_FES_expand (N q a : ℕ) (hN : 2 ≤ N) :
    (∫ β in (-(paramDelta N q))..(paramDelta N q),
        F N ((a : ℝ) / (q : ℝ) + β) * ES N ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * β))
      = (∫ β in (-(paramDelta N q))..(paramDelta N q), termMain N q β)
        + (∫ β in (-(paramDelta N q))..(paramDelta N q), termVRS N q a β)
        + (∫ β in (-(paramDelta N q))..(paramDelta N q), termEFPhi N q a β)
        + (∫ β in (-(paramDelta N q))..(paramDelta N q), termEFRS N q a β) := by
  have hcongr : (∫ β in (-(paramDelta N q))..(paramDelta N q),
        F N ((a : ℝ) / (q : ℝ) + β) * ES N ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * β))
      = ∫ β in (-(paramDelta N q))..(paramDelta N q),
          termMain N q β + termVRS N q a β + termEFPhi N q a β + termEFRS N q a β := by
    apply intervalIntegral.integral_congr
    intro β _
    exact FES_e_expand N q a β
  rw [hcongr]
  have h1 : IntervalIntegrable (termMain N q) volume (-(paramDelta N q)) (paramDelta N q) :=
    (continuous_termMain N q hN).intervalIntegrable _ _
  have h2 : IntervalIntegrable (termVRS N q a) volume (-(paramDelta N q)) (paramDelta N q) :=
    (continuous_termVRS N q a hN).intervalIntegrable _ _
  have h3 : IntervalIntegrable (termEFPhi N q a) volume (-(paramDelta N q)) (paramDelta N q) :=
    (continuous_termEFPhi N q a hN).intervalIntegrable _ _
  have h4 : IntervalIntegrable (termEFRS N q a) volume (-(paramDelta N q)) (paramDelta N q) :=
    (continuous_termEFRS N q a hN).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((h1.add h2).add h3) h4,
    intervalIntegral.integral_add (h1.add h2) h3,
    intervalIntegral.integral_add h1 h2]

/-- Translation/phase separation on a single arc (`a ≥ 1`). -/
lemma FES_single_arc (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hq : 1 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) :
    (∫ α in majorArc N q a, F N α * ES N α * e (-(N : ℝ) * α))
      = e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F N ((a : ℝ) / (q : ℝ) + β) * ES N ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * β) := by
  let f : ℝ → ℂ := fun β => F N β * ES N β * e (-(N : ℝ) * β)
  have h1 : (∫ β in ((a : ℝ) / (q : ℝ) - paramDelta N q)..((a : ℝ) / (q : ℝ) + paramDelta N q), f β)
      = ∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a : ℝ) / (q : ℝ)) := by
    have h : (∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a : ℝ) / (q : ℝ)))
        = ∫ x in (-(paramDelta N q)) + (a : ℝ) / (q : ℝ)..(paramDelta N q) + (a : ℝ) / (q : ℝ), f x :=
      intervalIntegral.integral_comp_add_right f ((a : ℝ) / (q : ℝ))
    rw [show (-(paramDelta N q)) + (a : ℝ) / (q : ℝ) = (a : ℝ) / (q : ℝ) - paramDelta N q from by ring] at h
    rw [show (paramDelta N q) + (a : ℝ) / (q : ℝ) = (a : ℝ) / (q : ℝ) + paramDelta N q from by ring] at h
    exact h.symm
  have h2 : (∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a : ℝ) / (q : ℝ)))
      = ∫ x in (-(paramDelta N q))..(paramDelta N q),
          e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) *
            (F N (x + (a : ℝ) / (q : ℝ)) * ES N (x + (a : ℝ) / (q : ℝ)) * e (-(N : ℝ) * x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [f]
    rw [show -(N : ℝ) * (x + (a : ℝ) / (q : ℝ)) = (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) + (-(N : ℝ) * x) from by ring]
    rw [show e ((-(N : ℝ) * ((a : ℝ) / (q : ℝ))) + (-(N : ℝ) * x))
        = e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) * e (-(N : ℝ) * x) from (e_add _ _).symm]
    ring
  have h3 : (∫ x in (-(paramDelta N q))..(paramDelta N q),
        e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) *
          (F N (x + (a : ℝ) / (q : ℝ)) * ES N (x + (a : ℝ) / (q : ℝ)) * e (-(N : ℝ) * x)))
      = e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F N ((a : ℝ) / (q : ℝ) + β) * ES N ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * β) := by
    rw [mul_comm (e _), ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  calc (∫ α in majorArc N q a, F N α * ES N α * e (-(N : ℝ) * α))
      = ∫ β in ((a : ℝ) / (q : ℝ) - paramDelta N q)..((a : ℝ) / (q : ℝ) + paramDelta N q), f β := by
          rw [majorArc_integral_eq_interval N q a hN hq ha1 haq]
    _ = ∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a : ℝ) / (q : ℝ)) := h1
    _ = ∫ x in (-(paramDelta N q))..(paramDelta N q),
          e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) *
            (F N (x + (a : ℝ) / (q : ℝ)) * ES N (x + (a : ℝ) / (q : ℝ)) * e (-(N : ℝ) * x)) := h2
    _ = e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F N ((a : ℝ) / (q : ℝ) + β) * ES N ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * β) := h3

/-- Single-arc decomposition (`a ≥ 1`). -/
lemma FES_single_arc_decomp (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hq : 1 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) :
    (∫ α in majorArc N q a, F N α * ES N α * e (-(N : ℝ) * α))
      = e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) *
          ((∫ β in (-(paramDelta N q))..(paramDelta N q), termMain N q β)
            + (∫ β in (-(paramDelta N q))..(paramDelta N q), termVRS N q a β)
            + (∫ β in (-(paramDelta N q))..(paramDelta N q), termEFPhi N q a β)
            + (∫ β in (-(paramDelta N q))..(paramDelta N q), termEFRS N q a β)) := by
  rw [FES_single_arc N q a hN hq ha1 haq]
  congr 1
  exact integral_FES_expand N q a (N_ge_two_of_arc N hN)

/-- The `a = 0` arc, translated onto `[−Δ₁, Δ₁]`. -/
lemma FES_majorArc_one_zero_decomp (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    (∫ α in majorArc N 1 0, F N α * ES N α * e (-(N : ℝ) * α))
      = (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termMain N 1 β)
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termVRS N 1 0 β)
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFPhi N 1 0 β)
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFRS N 1 0 β) := by
  have hN : 2 * paramP N * paramP N ≤ (N : ℝ) := le_of_lt hstrict
  have hNg : 2 ≤ N := N_ge_two_of_arc N hN
  have hcont : Continuous (fun α : ℝ => F N α * ES N α * e (-(N : ℝ) * α)) :=
    ((continuous_F N).mul (continuous_ES N)).mul (by unfold e; fun_prop)
  rw [integral_majorArc_one_zero_general N hN hstrict
    (fun α => F N α * ES N α * e (-(N : ℝ) * α)) hcont (fun α => FES_e_periodic N α)]
  have h1 : IntervalIntegrable (termMain N 1) volume (-(paramDelta N 1)) (paramDelta N 1) :=
    (continuous_termMain N 1 hNg).intervalIntegrable _ _
  have h2 : IntervalIntegrable (termVRS N 1 0) volume (-(paramDelta N 1)) (paramDelta N 1) :=
    (continuous_termVRS N 1 0 hNg).intervalIntegrable _ _
  have h3 : IntervalIntegrable (termEFPhi N 1 0) volume (-(paramDelta N 1)) (paramDelta N 1) :=
    (continuous_termEFPhi N 1 0 hNg).intervalIntegrable _ _
  have h4 : IntervalIntegrable (termEFRS N 1 0) volume (-(paramDelta N 1)) (paramDelta N 1) :=
    (continuous_termEFRS N 1 0 hNg).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add h1 h2,
    ← intervalIntegral.integral_add (h1.add h2) h3,
    ← intervalIntegral.integral_add ((h1.add h2).add h3) h4]
  rw [interval_integral_eq_setIntegral_Icc' (-(paramDelta N 1)) (paramDelta N 1)
    (by linarith [paramDelta_one_pos N hN])
    (fun β => termMain N 1 β + termVRS N 1 0 β + termEFPhi N 1 0 β + termEFRS N 1 0 β)]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  intro β _
  simpa [Nat.cast_zero, zero_div, zero_add] using FES_e_expand N 1 0 β

lemma Vmin_eq_integral_majorArcs (N : ℕ) :
    Vmin (minorArcs N) N = ∫ α in majorArcs N, F N α * ES N α * e (-(N : ℝ) * α) := by
  unfold Vmin minorArcIntegral
  rw [Icc_diff_minorArcs_eq_majorArcs N]

/-- Disjoint-arc decomposition of `V_𝔐`. -/
lemma Vmin_majorArcs_decomp (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    Vmin (minorArcs N) N
      = ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
            ((∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termMain N p.1 β)
              + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termVRS N p.1 p.2 β)
              + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFPhi N p.1 p.2 β)
              + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFRS N p.1 p.2 β))
        + ((∫ β in (-(paramDelta N 1))..(paramDelta N 1), termMain N 1 β)
            + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termVRS N 1 0 β)
            + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFPhi N 1 0 β)
            + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFRS N 1 0 β)) := by
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hfloor : 1 ≤ Nat.floor (paramP N) := Nat.le_floor (by exact_mod_cast hP1)
  have hcont : Continuous (fun α : ℝ => F N α * ES N α * e (-(N : ℝ) * α)) :=
    ((continuous_F N).mul (continuous_ES N)).mul (by unfold e; fun_prop)
  rw [Vmin_eq_integral_majorArcs N]
  rw [majorArc_integral_decomp_gen N hstrict (fun α => F N α * ES N α * e (-(N : ℝ) * α)) hcont]
  rw [← Finset.sum_filter_add_sum_filter_not (majorArcIndex N) (fun p => 1 ≤ p.2)]
  rw [show (∑ p ∈ (majorArcIndex N).filter (fun p => ¬ 1 ≤ p.2),
            ∫ α in majorArc N p.1 p.2, F N α * ES N α * e (-(N : ℝ) * α))
        = ((∫ β in (-(paramDelta N 1))..(paramDelta N 1), termMain N 1 β)
            + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termVRS N 1 0 β)
            + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFPhi N 1 0 β)
            + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFRS N 1 0 β)) from by
    rw [majorArcIndex_filter_zero N hfloor, Finset.sum_singleton]
    exact FES_majorArc_one_zero_decomp N hstrict]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpIdx, hp2⟩ := hp
  obtain ⟨h1, _, h3, _⟩ := mem_majorArcIndex.mp hpIdx
  exact FES_single_arc_decomp N p.1 p.2 (le_of_lt hstrict) h1 hp2 h3

/-! ## Four-term split -/

/-- Main term: the `(μ/φ)² v Φ₁/L²` integrals. -/
noncomputable def Vmain (N : ℕ) : ℂ :=
  (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
        (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termMain N p.1 β))
    + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termMain N 1 β)

/-- Cross term `(μ/φ)·v·R_S`. -/
noncomputable def VcrossRS (N : ℕ) : ℂ :=
  (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
        (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termVRS N p.1 p.2 β))
    + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termVRS N 1 0 β)

/-- Cross term `(μ/φ)·E_F·Φ₁/L²`. -/
noncomputable def VcrossEF (N : ℕ) : ℂ :=
  (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
        (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFPhi N p.1 p.2 β))
    + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFPhi N 1 0 β)

/-- Square term `E_F·R_S`. -/
noncomputable def VEFRS (N : ℕ) : ℂ :=
  (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
        (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFRS N p.1 p.2 β))
    + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFRS N 1 0 β)

/-- `V_𝔐 = Vmain + VcrossRS + VcrossEF + VEFRS`. -/
theorem Vmin_majorArcs_decomp_four (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    Vmin (minorArcs N) N = Vmain N + VcrossRS N + VcrossEF N + VEFRS N := by
  rw [Vmin_majorArcs_decomp N hstrict]
  unfold Vmain VcrossRS VcrossEF VEFRS
  have hsplit : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
          ((∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termMain N p.1 β)
            + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termVRS N p.1 p.2 β)
            + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFPhi N p.1 p.2 β)
            + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFRS N p.1 p.2 β))
        = e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termMain N p.1 β)
          + e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termVRS N p.1 p.2 β)
          + e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFPhi N p.1 p.2 β)
          + e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFRS N p.1 p.2 β) := by
    intro p _
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  abel

/-! ## Ramanujan summation of the main term -/

/-- Kernel `K_q = ∫_{−Δ_q}^{Δ_q} v·Φ₁·e(−Nβ)`. -/
noncomputable def Kq (N q : ℕ) : ℂ :=
  ∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * Phi N 1 β * e (-(N : ℝ) * β)

/-- The `a ≥ 1` main-term arcs collapse to a Ramanujan sum. -/
lemma sum_arc_Vmain (N : ℕ) :
    (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
        e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
          (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termMain N p.1 β))
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q),
          (ramanujanSum q N : ℂ) * (∫ β in (-(paramDelta N q))..(paramDelta N q), termMain N q β) := by
  rw [Finset.sum_filter]
  have key := sum_majorArcIndex_eq N (fun q a => if 1 ≤ a then
        e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) *
          (∫ β in (-(paramDelta N q))..(paramDelta N q), termMain N q β) else 0)
  beta_reduce at key
  rw [key]
  rw [← Finset.sum_subset
        (s₁ := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q))
        (s₂ := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q))]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨_, hq2⟩ := hq
    have hif : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), 1 ≤ a := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨_, ha2⟩ := ha
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        exact absurd ((Nat.coprime_zero_left q).mp ha2) (by omega)
      · exact h
    calc (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if 1 ≤ a then e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) *
              (∫ β in (-(paramDelta N q))..(paramDelta N q), termMain N q β) else 0))
        = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ))) *
              (∫ β in (-(paramDelta N q))..(paramDelta N q), termMain N q β) := by
          apply Finset.sum_congr rfl
          intro a ha
          simp only [if_pos (hif a ha)]
      _ = (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ)))) *
            (∫ β in (-(paramDelta N q))..(paramDelta N q), termMain N q β) := by
          rw [Finset.sum_mul]
      _ = (ramanujanSum q N : ℂ) *
            (∫ β in (-(paramDelta N q))..(paramDelta N q), termMain N q β) := by
          rw [sum_e_coprime_eq_ramanujanSum N q (by omega)]
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, by omega⟩
  · intro q hq hqnot
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [Finset.mem_filter, Finset.mem_range] at hqnot
    obtain ⟨_, hq2⟩ := hq
    have hqeq : q = 1 := by omega
    subst hqeq
    rw [show (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} from by decide]
    simp

/-- `termMain` carries the constant `(μ/φ)²`, so the Ramanujan weight appears explicitly. -/
lemma integral_termMain_eq (N q : ℕ) (_hN : 2 ≤ N) :
    (∫ β in (-(paramDelta N q))..(paramDelta N q), termMain N q β)
      = muOverPhi q ^ 2 *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            v N β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β) := by
  unfold termMain
  rw [intervalIntegral.integral_const_mul]

/-- Main term as a single sum over `q ≤ P`. -/
noncomputable def VMainSum (N : ℕ) : ℂ :=
  ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
    (ramanujanSum q N : ℂ) * (muOverPhi q ^ 2 *
      ∫ β in (-(paramDelta N q))..(paramDelta N q),
        v N β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β))

lemma Vmain_eq_VMainSum (N : ℕ) (hN : 2 ≤ N) : Vmain N = VMainSum N := by
  have h1 : muOverPhi 1 ^ 2 = 1 := by
    unfold muOverPhi
    rw [moebius_one_div_phi_one_sq]
  have hz : (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termMain N 1 β)
      = ∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          v N β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β) := by
    rw [integral_termMain_eq N 1 hN, h1, one_mul]
  unfold Vmain
  rw [sum_arc_Vmain, hz, add_comm]
  -- the q-sum of ramanujan * integral_termMain, plus the q=1 integral
  have hset : (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)
      = insert 1 ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨h1', h2⟩
      rcases lt_or_eq_of_le (show 1 ≤ q from h2) with h | h
      · right; exact ⟨h1', h⟩
      · left; exact h.symm
    · rintro (rfl | ⟨h1', h2⟩)
      · refine ⟨?_, by norm_num⟩
        have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
        have h2 : (1 : ℕ) ≤ Nat.floor (paramP N) := Nat.le_floor (by exact_mod_cast hP1)
        omega
      · exact ⟨h1', by omega⟩
  have hnotmem : (1 : ℕ) ∉ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q) := by
    intro h
    rw [Finset.mem_filter] at h
    omega
  unfold VMainSum
  rw [hset, Finset.sum_insert hnotmem]
  have hq1 : (ramanujanSum 1 N : ℂ) * (muOverPhi 1 ^ 2 *
        ∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          v N β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β))
      = ∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          v N β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β) := by
    rw [ramanujanSum_one_eq_one, h1]
    push_cast
    ring
  rw [hq1]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [integral_termMain_eq N q hN]

/-- Kernel defect against the constant `N`: `Σ c_q (μ/φ)² (∫ v Φ₁ e/L² − N/L²)`. -/
noncomputable def kernelDefect (N : ℕ) : ℂ :=
  ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
    (ramanujanSum q N : ℂ) * (muOverPhi q ^ 2 *
      ((∫ β in (-(paramDelta N q))..(paramDelta N q),
          v N β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β))
        - (((N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ)))

/-- The three remainder integrals. -/
noncomputable def Vremainder (N : ℕ) : ℂ := VcrossRS N + VcrossEF N + VEFRS N

lemma VMainSum_sub_trunc (N : ℕ) :
    VMainSum N - (((singularSeriesTruncated N (Nat.floor (paramP N)) * (N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ))
      = kernelDefect N := by
  have hcoeff := CoeffSum_eq_singularSeriesTruncated N
  set S := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)
  have hdiff : VMainSum N - kernelDefect N
      = ∑ q ∈ S, (ramanujanSum q N : ℂ) * (muOverPhi q ^ 2 * (((N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ)) := by
    unfold VMainSum kernelDefect
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hcoef : (∑ q ∈ S, (ramanujanSum q N : ℂ) * (muOverPhi q ^ 2 * (((N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ)))
      = (((N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ) * CoeffSum N := by
    unfold CoeffSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    unfold muOverPhi
    ring
  rw [hcoef, hcoeff] at hdiff
  have hcast : (((N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ) * ((singularSeriesTruncated N (Nat.floor (paramP N)) : ℝ) : ℂ)
      = (((singularSeriesTruncated N (Nat.floor (paramP N)) * (N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hcast] at hdiff
  rw [← hdiff]
  ring

/-- Under the major-arc separation hypothesis,
`V_𝔐 − 𝔖_{≤P}(N)·N/L² = kernelDefect + remainder integrals`. -/
theorem Vmin_sub_trunc_eq (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    Vmin (minorArcs N) N
        - (((singularSeriesTruncated N (Nat.floor (paramP N)) * (N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ))
      = kernelDefect N + Vremainder N := by
  have hN : 2 ≤ N := N_ge_two_of_arc N (le_of_lt hstrict)
  rw [Vmin_majorArcs_decomp_four N hstrict, Vmain_eq_VMainSum N hN]
  have h := VMainSum_sub_trunc N
  unfold Vremainder
  rw [← h]
  ring

/-! ## Kernel `∫ v·Φ₁·e(−Nβ)` -/

/-- Derivative of `t ↦ t·log(N/t) + t` is `log(N/t)`. -/
lemma deriv_log_ratio (N t : ℝ) (ht : 0 < t) (hN : N ≠ 0) :
    HasDerivAt (fun s : ℝ => s * Real.log (N / s) + s) (Real.log (N / t)) t := by
  have hlog : HasDerivAt (fun s : ℝ => Real.log (N / s)) (-(t⁻¹)) t :=
    _root_.deriv_log_div N t (ne_of_gt ht) (div_ne_zero hN (ne_of_gt ht))
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id' t
  have hraw := (hid.mul hlog).add hid
  have hfun : (fun s : ℝ => s * Real.log (N / s) + s) =ᶠ[nhds t]
      ((fun s : ℝ => s) * fun s : ℝ => Real.log (N / s)) + fun s : ℝ => s := by
    filter_upwards with s
    simp [Pi.add_apply, Pi.mul_apply]
  refine (hraw.congr_of_eventuallyEq hfun).congr_deriv ?_
  ring_nf
  rw [mul_inv_cancel₀ (ne_of_gt ht)]
  ring

/-- Antiderivative evaluation: `∫₂ᴺ log(N/t) dt = N − 2 log N + 2 log 2 − 2`. -/
lemma integral_log_ratio (N : ℕ) (hN : 2 ≤ N) :
    (∫ t in (2 : ℝ)..(N : ℝ), Real.log ((N : ℝ) / t))
      = (N : ℝ) - 2 * Real.log (N : ℝ) + 2 * Real.log 2 - 2 := by
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let F : ℝ → ℝ := fun s => s * Real.log ((N : ℝ) / s) + s
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) (N : ℝ), HasDerivAt F (Real.log ((N : ℝ) / t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hNreal] at ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1
    exact deriv_log_ratio (N : ℝ) t ht0 (ne_of_gt hNpos)
  have hint : IntervalIntegrable (fun t : ℝ => Real.log ((N : ℝ) / t)) volume (2 : ℝ) (N : ℝ) := by
    have hcont : ContinuousOn (fun t : ℝ => Real.log ((N : ℝ) / t)) (Set.uIcc (2 : ℝ) (N : ℝ)) := by
      rw [Set.uIcc_of_le hNreal]
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1
      have hdiv : ContinuousAt (fun s : ℝ => (N : ℝ) / s) t :=
        ContinuousAt.div continuousAt_const continuousAt_id (ne_of_gt ht0)
      exact ((Real.continuousAt_log (div_ne_zero (ne_of_gt hNpos) (ne_of_gt ht0))).comp
        hdiv).continuousWithinAt
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hFN : F (N : ℝ) = (N : ℝ) := by
    simp [F, div_self (ne_of_gt hNpos), Real.log_one]
  have hF2 : F 2 = 2 * Real.log ((N : ℝ) / 2) + 2 := by
    simp [F]
  rw [hFN, hF2, Real.log_div (ne_of_gt hNpos) (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- Integration by parts for `Φ₁`: boundary term at `t = 2` plus `∫ e(βt)/t`. -/
lemma Phi_one_parts (N : ℕ) (hN : 3 ≤ N) (β : ℝ) (hβ : β ≠ 0) :
    Phi N 1 β
      = - ((Real.log ((N : ℝ) / 2) : ℂ) * e (2 * β)) / (2 * Real.pi * Complex.I * (β : ℂ))
        + (1 / (2 * Real.pi * Complex.I * (β : ℂ)))
          * ∫ t in (2 : ℝ)..(N : ℝ), e (β * t) / (t : ℂ) := by
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set c : ℂ := 2 * Real.pi * Complex.I * (β : ℂ)
  have hc : c ≠ 0 := by
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      (by exact_mod_cast hβ)
  let u : ℝ → ℂ := fun t => ((Real.log ((N : ℝ) / t) : ℝ) : ℂ)
  let vfun : ℝ → ℂ := fun t => Complex.exp (c * t) / c
  let u' : ℝ → ℂ := fun t => -((t⁻¹ : ℝ) : ℂ)
  let v' : ℝ → ℂ := fun t => Complex.exp (c * t)
  have hu : ContinuousOn u (Set.uIcc (2 : ℝ) (N : ℝ)) := by
    rw [Set.uIcc_of_le hNreal]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1
    have hdiv : ContinuousAt (fun s : ℝ => (N : ℝ) / s) t :=
      ContinuousAt.div continuousAt_const continuousAt_id (ne_of_gt ht0)
    have hlog : ContinuousAt (fun s : ℝ => Real.log ((N : ℝ) / s)) t :=
      (Real.continuousAt_log (div_ne_zero (ne_of_gt hNpos) (ne_of_gt ht0))).comp hdiv
    exact (Complex.continuous_ofReal.continuousAt.comp hlog).continuousWithinAt
  have hv : ContinuousOn vfun (Set.uIcc (2 : ℝ) (N : ℝ)) := by
    have hcexp : Continuous (fun t : ℝ => Complex.exp (c * t)) := by fun_prop
    exact (hcexp.div_const c).continuousOn
  have hu' : ∀ x ∈ Set.Ioo (min (2 : ℝ) (N : ℝ)) (max (2 : ℝ) (N : ℝ)),
      HasDerivAt u (u' x) x := by
    intro x hx
    have hx0 : 0 < x := by
      rw [min_eq_left hNreal, max_eq_right hNreal] at hx
      exact lt_trans (by norm_num : (0 : ℝ) < 2) hx.1
    have hlogR : HasDerivAt (fun s : ℝ => Real.log ((N : ℝ) / s)) (-(x⁻¹)) x :=
      _root_.deriv_log_div (N : ℝ) x (ne_of_gt hx0) (div_ne_zero (ne_of_gt hNpos) (ne_of_gt hx0))
    have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) (1 : ℂ) (Real.log ((N : ℝ) / x)) :=
      Complex.ofRealCLM.hasDerivAt
    have hcomp := (hof.scomp x hlogR).congr_of_eventuallyEq
      (show u =ᶠ[nhds x] ((fun y : ℝ => (y : ℂ)) ∘ fun s => Real.log ((N : ℝ) / s)) from by
        filter_upwards with s
        rfl)
    apply hcomp.congr_deriv
    simp [u']
  have hv' : ∀ x ∈ Set.Ioo (min (2 : ℝ) (N : ℝ)) (max (2 : ℝ) (N : ℝ)),
      HasDerivAt vfun (v' x) x := by
    intro x _
    have hofReal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c x := by
      change HasDerivAt ((fun y : ℂ => c * y) ∘ fun s : ℝ => (s : ℂ)) c x
      simpa [mul_one] using (hasDerivAt_const_mul c (x := (x : ℂ))).comp x hofReal
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
        (Complex.exp (c * (x : ℂ)) * c) x :=
      (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x hlin
    have hdiv : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
        ((Complex.exp (c * (x : ℂ)) * c) / c) x := hexp.div_const c
    have hsimp : (Complex.exp (c * (x : ℂ)) * c) / c = Complex.exp (c * (x : ℂ)) := by
      field_simp [hc]
    simpa [vfun, v', hsimp] using hdiv
  have hu'int : IntervalIntegrable u' volume (2 : ℝ) (N : ℝ) := by
    have hcont : ContinuousOn u' (Set.uIcc (2 : ℝ) (N : ℝ)) := by
      rw [Set.uIcc_of_le hNreal]
      intro t ht
      have ht0 : t ≠ 0 := by
        have h2 : (2 : ℝ) ≤ t := ht.1
        linarith
      have hinv : ContinuousAt (fun s : ℝ => ((s⁻¹ : ℝ) : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp (continuousAt_inv₀ ht0)
      exact hinv.neg.continuousWithinAt
    exact hcont.intervalIntegrable
  have hv'int : IntervalIntegrable v' volume (2 : ℝ) (N : ℝ) := by
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
    simpa [v'] using hcont.intervalIntegrable (2 : ℝ) (N : ℝ)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (2 : ℝ)) (b := (N : ℝ)) hu hv hu' hv' hu'int hv'int
  have hPhi : Phi N 1 β = ∫ t in (2 : ℝ)..(N : ℝ), u t * v' t := by
    unfold Phi
    simp only [pow_one]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [u, v', e]
    congr 1
    simp only [c]
    push_cast
    ring
  rw [hPhi, hparts]
  have huN : u (N : ℝ) = 0 := by
    simp [u, div_self (ne_of_gt hNpos), Real.log_one]
  have hu2 : u 2 = ((Real.log ((N : ℝ) / 2) : ℝ) : ℂ) := rfl
  have hv2 : vfun 2 = e (2 * β) / c := by
    simp only [vfun, e]
    congr 1
    simp only [c]
    push_cast
    ring
  rw [huN, hu2, hv2]
  have hu'v : (∫ t in (2 : ℝ)..(N : ℝ), u' t * vfun t)
      = -((1 / c) * ∫ t in (2 : ℝ)..(N : ℝ), e (β * t) / (t : ℂ)) := by
    have hcongr : (∫ t in (2 : ℝ)..(N : ℝ), u' t * vfun t)
        = ∫ t in (2 : ℝ)..(N : ℝ), -(e (β * t) / (c * (t : ℂ))) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hNreal] at ht
      have ht0 : (t : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1))
      simp only [u', vfun]
      have hmul : -((t⁻¹ : ℝ) : ℂ) * (Complex.exp (c * (t : ℂ)) / c)
          = -(Complex.exp (c * (t : ℂ)) / (c * (t : ℂ))) := by
        field_simp [hc, ht0]
        push_cast
        have htR : t ≠ 0 := by exact_mod_cast ht0
        field_simp [htR]
      have hexp : Complex.exp (c * (t : ℂ)) = e (β * t) := by
        simp only [e, c]
        congr 1
        push_cast
        ring
      rw [hmul, hexp]
    rw [hcongr]
    have hfun : (fun t : ℝ => -(e (β * t) / (c * (t : ℂ))))
        = fun t => -(1 / c) * (e (β * t) / (t : ℂ)) := by
      funext t
      by_cases ht : (t : ℂ) = 0
      · simp [ht]
      · field_simp [hc, ht]
    rw [hfun, intervalIntegral.integral_const_mul]
    ring_nf
  rw [hu'v]
  simp only [c]
  ring_nf

/-- `|Φ₁(β)| ≤ log(N/2) / (π|β|)` for `β ≠ 0`. -/
lemma Phi_one_norm_le (N : ℕ) (hN : 3 ≤ N) (β : ℝ) (hβ : β ≠ 0) :
    ‖Phi N 1 β‖ ≤ Real.log ((N : ℝ) / 2) / (Real.pi * |β|) := by
  have hparts := Phi_one_parts N hN β hβ
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hlognn : (0 : ℝ) ≤ Real.log ((N : ℝ) / 2) := by
    apply Real.log_nonneg
    have h32 : (3 : ℝ) / 2 ≤ (N : ℝ) / 2 := by
      gcongr
      exact_mod_cast hN
    linarith
  rw [hparts]
  have hden : ‖(2 * Real.pi * Complex.I * (β : ℂ))‖ = 2 * Real.pi * |β| := by
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_mul]
    simp [Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hfirst : ‖-((Real.log ((N : ℝ) / 2) : ℂ) * e (2 * β))
        / (2 * Real.pi * Complex.I * (β : ℂ))‖
      = Real.log ((N : ℝ) / 2) / (2 * Real.pi * |β|) := by
    rw [neg_div, norm_neg, norm_div, norm_mul, e_norm, hden]
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlognn]
  have hcontE : ContinuousOn (fun t : ℝ => ‖e (β * t) / (t : ℂ)‖)
      (Set.uIcc (2 : ℝ) (N : ℝ)) := by
    rw [Set.uIcc_of_le hNreal]
    intro t ht
    have ht0 : t ≠ 0 := by
      have h2 : (2 : ℝ) ≤ t := ht.1
      linarith
    unfold e
    exact (ContinuousAt.div (by fun_prop) (by fun_prop)
      (by exact_mod_cast ht0)).norm.continuousWithinAt
  have hcontInv : ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.uIcc (2 : ℝ) (N : ℝ)) := by
    rw [Set.uIcc_of_le hNreal]
    intro t ht
    have ht0 : t ≠ 0 := by
      have h2 : (2 : ℝ) ≤ t := ht.1
      linarith
    exact (continuousAt_const.div continuousAt_id ht0).continuousWithinAt
  have hsecond : ‖(1 / (2 * Real.pi * Complex.I * (β : ℂ)))
        * ∫ t in (2 : ℝ)..(N : ℝ), e (β * t) / (t : ℂ)‖
      ≤ Real.log ((N : ℝ) / 2) / (2 * Real.pi * |β|) := by
    rw [norm_mul, norm_div, norm_one, hden]
    have hint : ‖∫ t in (2 : ℝ)..(N : ℝ), e (β * t) / (t : ℂ)‖
        ≤ ∫ t in (2 : ℝ)..(N : ℝ), (1 / t) := by
      refine le_trans (intervalIntegral.norm_integral_le_integral_norm hNreal) ?_
      apply intervalIntegral.integral_mono_on hNreal
      · exact hcontE.intervalIntegrable
      · exact hcontInv.intervalIntegrable
      · intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1
        rw [norm_div, e_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have hlogint : (∫ t in (2 : ℝ)..(N : ℝ), (1 : ℝ) / t) = Real.log ((N : ℝ) / 2) := by
      rw [show (fun t : ℝ => (1 : ℝ) / t) = fun t => t⁻¹ from by funext t; simp]
      exact integral_inv_of_pos (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < (N : ℝ))
    calc (1 / (2 * Real.pi * |β|)) * ‖∫ t in (2 : ℝ)..(N : ℝ), e (β * t) / (t : ℂ)‖
        ≤ (1 / (2 * Real.pi * |β|)) * ∫ t in (2 : ℝ)..(N : ℝ), (1 / t) := by
          exact mul_le_mul_of_nonneg_left hint (by positivity)
      _ = Real.log ((N : ℝ) / 2) / (2 * Real.pi * |β|) := by
          rw [hlogint]
          ring
  calc ‖-((Real.log ((N : ℝ) / 2) : ℂ) * e (2 * β))
          / (2 * Real.pi * Complex.I * (β : ℂ))
        + (1 / (2 * Real.pi * Complex.I * (β : ℂ)))
          * ∫ t in (2 : ℝ)..(N : ℝ), e (β * t) / (t : ℂ)‖
      ≤ ‖-((Real.log ((N : ℝ) / 2) : ℂ) * e (2 * β))
          / (2 * Real.pi * Complex.I * (β : ℂ))‖
        + ‖(1 / (2 * Real.pi * Complex.I * (β : ℂ)))
          * ∫ t in (2 : ℝ)..(N : ℝ), e (β * t) / (t : ℂ)‖ := norm_add_le _ _
    _ ≤ Real.log ((N : ℝ) / 2) / (2 * Real.pi * |β|)
        + Real.log ((N : ℝ) / 2) / (2 * Real.pi * |β|) := by
          exact add_le_add (le_of_eq hfirst) hsecond
    _ = Real.log ((N : ℝ) / 2) / (Real.pi * |β|) := by ring

/-- `v(β)·e(−Nβ) = v(−β)`, including at `β = 0`. -/
lemma v_mul_e_eq_v_neg (N : ℕ) (β : ℝ) :
    v N β * e (-(N : ℝ) * β) = v N (-β) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp [v_zero, e]
  · exact (v_neg_eq N β hβ).symm

/-- `∫₂ᴺ log(N/t) dt ≤ N`. -/
lemma integral_log_ratio_le_N (N : ℕ) (hN : 2 ≤ N) :
    (∫ t in (2 : ℝ)..(N : ℝ), Real.log ((N : ℝ) / t)) ≤ (N : ℝ) := by
  rw [integral_log_ratio N hN]
  have hdiff : (0 : ℝ) ≤ Real.log (N : ℝ) - Real.log 2 := by
    rw [← Real.log_div (by positivity) (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_nonneg (by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith)
  linarith

/-- `|Φ₁(β)| ≤ ∫₂ᴺ log(N/t) dt`. -/
lemma Phi_one_norm_le_integral (N : ℕ) (hN : 2 ≤ N) (β : ℝ) :
    ‖Phi N 1 β‖ ≤ ∫ t in (2 : ℝ)..(N : ℝ), Real.log ((N : ℝ) / t) := by
  unfold Phi
  simp only [pow_one]
  have hle : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine le_trans (intervalIntegral.norm_integral_le_integral_norm hle) ?_
  apply intervalIntegral.integral_mono_on hle
  · have hcont : ContinuousOn (fun t : ℝ => ‖(Real.log ((N : ℝ) / t) : ℂ) * e (β * t)‖)
        (Set.uIcc (2 : ℝ) (N : ℝ)) := by
      rw [Set.uIcc_of_le hle]
      intro t ht
      have ht0 : t ≠ 0 := by
        have h2 : (2 : ℝ) ≤ t := ht.1
        linarith
      have hdiv : ContinuousAt (fun s : ℝ => (N : ℝ) / s) t :=
        ContinuousAt.div continuousAt_const continuousAt_id ht0
      have hlog : ContinuousAt (fun s : ℝ => Real.log ((N : ℝ) / s)) t :=
        (Real.continuousAt_log (div_ne_zero (by positivity) ht0)).comp hdiv
      unfold e
      exact ((Complex.continuous_ofReal.continuousAt.comp hlog).mul (by fun_prop)).norm.continuousWithinAt
    exact hcont.intervalIntegrable
  · have hcont : ContinuousOn (fun t : ℝ => Real.log ((N : ℝ) / t)) (Set.uIcc (2 : ℝ) (N : ℝ)) := by
      rw [Set.uIcc_of_le hle]
      intro t ht
      have ht0 : t ≠ 0 := by
        have h2 : (2 : ℝ) ≤ t := ht.1
        linarith
      have hdiv : ContinuousAt (fun s : ℝ => (N : ℝ) / s) t :=
        ContinuousAt.div continuousAt_const continuousAt_id ht0
      exact ((Real.continuousAt_log (div_ne_zero (by positivity) ht0)).comp hdiv).continuousWithinAt
    exact hcont.intervalIntegrable
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1
    have hlognn : 0 ≤ Real.log ((N : ℝ) / t) := by
      apply Real.log_nonneg
      rw [one_le_div ht0]
      exact ht.2
    rw [norm_mul, e_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlognn]
    simp

/-- Log-weight on `[-N,-2]`, whose Fourier transform is `Φ₁`. -/
noncomputable def logWeight (N : ℕ) : ℝ → ℂ :=
  (Set.Icc (-(N : ℝ)) (-2 : ℝ)).indicator
    (fun s => ((Real.log ((N : ℝ) / (-s)) : ℝ) : ℂ))

lemma integrable_logWeight (N : ℕ) (hN : 2 ≤ N) : Integrable (logWeight N) := by
  unfold logWeight
  rw [integrable_indicator_iff measurableSet_Icc]
  refine ContinuousOn.integrableOn_Icc ?_
  intro t ht
  have htI : t ∈ Set.Icc (-(N : ℝ)) (-2 : ℝ) := ht
  have hpos : 0 < -t := by
    rw [Set.mem_Icc] at htI
    linarith
  have hne : -t ≠ 0 := ne_of_gt hpos
  have hf : ContinuousAt (fun s : ℝ => (N : ℝ) / (-s)) t :=
    ContinuousAt.div (f := fun _ : ℝ => (N : ℝ)) (g := fun s : ℝ => -s)
      continuousAt_const continuous_neg.continuousAt hne
  have hlog : ContinuousAt (fun s : ℝ => Real.log ((N : ℝ) / (-s))) t :=
    ContinuousAt.comp (f := fun s : ℝ => (N : ℝ) / (-s)) (g := Real.log)
      (Real.continuousAt_log (div_ne_zero (by positivity : (N : ℝ) ≠ 0) hne)) hf
  exact (ContinuousAt.comp (f := fun s : ℝ => Real.log ((N : ℝ) / (-s)))
    (g := fun y : ℝ => (y : ℂ)) Complex.continuous_ofReal.continuousAt
    hlog).continuousWithinAt

open scoped RealInnerProductSpace FourierTransform in
/-- `𝓕(logWeight) = Φ₁`. -/
lemma fourier_logWeight (N : ℕ) (hN : 2 ≤ N) (ξ : ℝ) :
    𝓕 (logWeight N) ξ = Phi N 1 ξ := by
  rw [Real.fourier_eq']
  simp only [RCLike.inner_apply]
  simp_rw [show ∀ x : ℝ, (starRingEnd ℝ) x = x from fun x => by simp]
  let body : ℝ → ℂ := fun s => ((Real.log ((N : ℝ) / (-s)) : ℝ) : ℂ) * e (-(ξ * s))
  have hfun : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * (ξ * x)) * Complex.I) • logWeight N x)
      = (Set.Icc (-(N : ℝ)) (-2 : ℝ)).indicator body := by
    funext x
    by_cases hx : x ∈ Set.Icc (-(N : ℝ)) (-2 : ℝ)
    · rw [logWeight, Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul]
      unfold body e
      rw [mul_comm]
      congr 1
      push_cast
      ring_nf
    · rw [logWeight, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc]
  have hab : (-(N : ℝ)) ≤ (-2 : ℝ) := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hIcc : (∫ x in Set.Icc (-(N : ℝ)) (-2 : ℝ), body x)
      = ∫ x in (-(N : ℝ))..(-2 : ℝ), body x := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [hIcc]
  have hneg : (∫ x in (-(N : ℝ))..(-2 : ℝ), body x)
      = ∫ x in (2 : ℝ)..(N : ℝ), body (-x) := by
    simpa using (intervalIntegral.integral_comp_neg (a := (2 : ℝ)) (b := (N : ℝ)) (f := body)).symm
  rw [hneg]
  unfold Phi
  simp only [pow_one]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [body, e]
  push_cast
  ring_nf

open scoped RealInnerProductSpace FourierTransform Convolution in
/-- On `|x| ≤ 1/2`, the convolution `1_{[0,N]} ⋆ logWeight` is the partial log integral. -/
lemma convolution_logWeight_apply (N : ℕ) (hN : 3 ≤ N) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    ((fun t : ℝ => (Set.Icc (0 : ℝ) (N : ℝ)).indicator (fun _ => (1 : ℂ)) t)
        ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (logWeight N)) x
      = ((∫ s in (2 : ℝ)..((N : ℝ) - max x 0), Real.log ((N : ℝ) / s)) : ℂ) := by
  rw [MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hxI := abs_le.mp hx
  have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let L : ℝ := x + 2
  let U : ℝ := min (N : ℝ) (x + (N : ℝ))
  have hLU : L ≤ U := by
    dsimp [L, U]
    apply le_min
    · linarith
    · linarith
  have hpt : ∀ t : ℝ,
      (Set.Icc (0 : ℝ) (N : ℝ)).indicator (fun _ => (1 : ℂ)) t * logWeight N (x - t)
        = (Set.Icc L U).indicator
            (fun t => ((Real.log ((N : ℝ) / (t - x)) : ℝ) : ℂ)) t := by
    intro t
    by_cases ht : t ∈ Set.Icc L U
    · have ht0 : t ∈ Set.Icc (0 : ℝ) (N : ℝ) := by
        rw [Set.mem_Icc] at ht ⊢
        exact ⟨by linarith [ht.1, hxI.1], le_trans ht.2 (min_le_left _ _)⟩
      have hxt : x - t ∈ Set.Icc (-(N : ℝ)) (-2 : ℝ) := by
        rw [Set.mem_Icc] at ht ⊢
        refine ⟨?_, by linarith [ht.1]⟩
        have hU : -(N : ℝ) ≤ x - U := by
          dsimp [U]
          rcases le_total (N : ℝ) (x + (N : ℝ)) with h | h
          · rw [min_eq_left h]
            linarith
          · rw [min_eq_right h]
            linarith
        linarith [ht.2, hU]
      rw [logWeight, Set.indicator_of_mem ht0, Set.indicator_of_mem hxt, Set.indicator_of_mem ht,
        one_mul]
      congr 1
      rw [show -(x - t) = t - x from by ring]
    · rw [Set.indicator_of_notMem ht]
      by_cases h0 : t ∈ Set.Icc (0 : ℝ) (N : ℝ)
      · have hnot : x - t ∉ Set.Icc (-(N : ℝ)) (-2 : ℝ) := by
          intro hmem
          apply ht
          rw [Set.mem_Icc] at h0 hmem ⊢
          refine ⟨by linarith [hmem.2], ?_⟩
          dsimp [U]
          exact le_min h0.2 (by linarith [hmem.1])
        rw [logWeight, Set.indicator_of_notMem hnot, mul_zero]
      · rw [Set.indicator_of_notMem h0, zero_mul]
  simp_rw [hpt]
  rw [MeasureTheory.integral_indicator (measurableSet_Icc : MeasurableSet (Set.Icc L U))]
  have hIcc : (∫ t in Set.Icc L U, ((Real.log ((N : ℝ) / (t - x)) : ℝ) : ℂ))
      = ∫ t in L..U, ((Real.log ((N : ℝ) / (t - x)) : ℝ) : ℂ) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLU]
  rw [hIcc]
  have hshift : (∫ t in L..U, ((Real.log ((N : ℝ) / (t - x)) : ℝ) : ℂ))
      = ∫ s in (L - x)..(U - x), ((Real.log ((N : ℝ) / s) : ℝ) : ℂ) := by
    simpa using (intervalIntegral.integral_comp_sub_right
      (f := fun s : ℝ => ((Real.log ((N : ℝ) / s) : ℝ) : ℂ)) (d := x)
      (a := L) (b := U))
  rw [hshift]
  have hL : L - x = 2 := by simp [L]
  have hU : U - x = (N : ℝ) - max x 0 := by
    dsimp [U]
    rcases le_total (N : ℝ) (x + (N : ℝ)) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith : (0 : ℝ) ≤ x)]
    · rw [min_eq_right h, max_eq_right (by linarith : x ≤ (0 : ℝ))]
      ring
  rw [hL, hU, intervalIntegral.integral_ofReal]

/-- `v·Φ₁·e(−Nβ)` is integrable: bounded by `N²` near zero and by `1/β²` at infinity. -/
lemma integrable_v_Phi_one_e (N : ℕ) (hN : 3 ≤ N) :
    Integrable (fun β : ℝ => v N β * Phi N 1 β * e (-(N : ℝ) * β)) := by
    have hcont : Continuous (fun β : ℝ => v N β * Phi N 1 β * e (-(N : ℝ) * β)) := by
      refine ((continuous_v N).mul (continuous_Phi_one N (by omega))).mul ?_
      unfold e
      fun_prop
    have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hK : (0 : ℝ) ≤ (N : ℝ) ^ 2 + Real.log ((N : ℝ) / 2) / Real.pi ^ 2 := by
      have hlognn : (0 : ℝ) ≤ Real.log ((N : ℝ) / 2) := Real.log_nonneg (by linarith [hNreal])
      positivity
    have hbound : ∀ β : ℝ, ‖v N β * Phi N 1 β * e (-(N : ℝ) * β)‖
        ≤ ((N : ℝ) ^ 2 + Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * (1 + β ^ 2)⁻¹ := by
      intro β
      have hprod : ‖v N β * Phi N 1 β * e (-(N : ℝ) * β)‖ = ‖v N β‖ * ‖Phi N 1 β‖ := by
        rw [norm_mul, norm_mul, e_norm, mul_one]
      rw [hprod, ← div_eq_mul_inv]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + β ^ 2)]
      have hvN : ‖v N β‖ ≤ (N : ℝ) := norm_v_le_N N β
      have hφN : ‖Phi N 1 β‖ ≤ (N : ℝ) :=
        le_trans (Phi_one_norm_le_integral N (by omega) β) (integral_log_ratio_le_N N (by omega))
      have h1 : ‖v N β‖ * ‖Phi N 1 β‖ ≤ (N : ℝ) ^ 2 := by
        have := mul_le_mul hvN hφN (norm_nonneg _) (by positivity : (0 : ℝ) ≤ (N : ℝ))
        simpa [pow_two] using this
      rcases eq_or_ne β 0 with rfl | hβ
      · have hlog0 : (0 : ℝ) ≤ Real.log ((N : ℝ) / 2) := Real.log_nonneg (by linarith [hNreal])
        have hlognn : (0 : ℝ) ≤ Real.log ((N : ℝ) / 2) / Real.pi ^ 2 :=
          div_nonneg hlog0 (by positivity)
        nlinarith [h1, hlognn]
      · have hvb := v_bound N β hβ
        have hφb := Phi_one_norm_le N hN β hβ
        have hmul := mul_le_mul hvb hφb (norm_nonneg _) (by positivity)
        have hdecay : ‖v N β‖ * ‖Phi N 1 β‖ * β ^ 2
            ≤ Real.log ((N : ℝ) / 2) / Real.pi ^ 2 := by
          have hstep : ‖v N β‖ * ‖Phi N 1 β‖ * β ^ 2
              ≤ (1 / (Real.pi * |β|)) * (Real.log ((N : ℝ) / 2) / (Real.pi * |β|)) * β ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg β)
          have hrew : (1 / (Real.pi * |β|)) * (Real.log ((N : ℝ) / 2) / (Real.pi * |β|)) * β ^ 2
              = Real.log ((N : ℝ) / 2) / Real.pi ^ 2 := by
            field_simp
            rw [← sq_abs β]
            ring
          linarith
        nlinarith
    exact MeasureTheory.Integrable.mono'
      (integrable_inv_one_add_sq.const_mul
        ((N : ℝ) ^ 2 + Real.log ((N : ℝ) / 2) / Real.pi ^ 2))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

open scoped RealInnerProductSpace FourierTransform Convolution in
/-- `∫_ℝ v(β) Φ₁(β) e(−Nβ) dβ = ∫₂ᴺ log(N/t) dt`. -/
lemma integral_v_Phi_one_e_eq (N : ℕ) (hN : 3 ≤ N) :
    ∫ β : ℝ, v N β * Phi N 1 β * e (-(N : ℝ) * β)
      = ((∫ t in (2 : ℝ)..(N : ℝ), Real.log ((N : ℝ) / t)) : ℂ) := by
  let f : ℝ → ℂ := fun t => (Set.Icc (0 : ℝ) (N : ℝ)).indicator (fun _ => (1 : ℂ)) t
  let g : ℝ → ℂ := logWeight N
  have hfin : MeasureTheory.volume (Set.Icc (0 : ℝ) (N : ℝ)) ≠ ⊤ := by simp [Real.volume_Icc]
  have hf : Integrable f := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact MeasureTheory.integrableOn_const hfin
  have hg : Integrable g := integrable_logWeight N (by omega)
  let conv : ℝ → ℂ := f ⋆[ContinuousLinearMap.lsmul ℂ ℂ] g
  have hF : ∀ ξ : ℝ, 𝓕 conv ξ = v N ξ * Phi N 1 ξ * e (-(N : ℝ) * ξ) := by
    intro ξ
    have hconv := Real.fourier_smul_convolution_eq hf hg ξ
    rw [show (f ⋆[ContinuousLinearMap.lsmul ℂ ℂ] g) = conv from rfl] at hconv
    rw [hconv, fourier_indicator_Icc_eq_v, fourier_logWeight N (by omega), smul_eq_mul]
    calc v N (-ξ) * Phi N 1 ξ
        = Phi N 1 ξ * (v N ξ * e (-(N : ℝ) * ξ)) := by
          rw [← v_mul_e_eq_v_neg]
          ring
      _ = v N ξ * Phi N 1 ξ * e (-(N : ℝ) * ξ) := by ring
  have hint : Integrable (fun β : ℝ => v N β * Phi N 1 β * e (-(N : ℝ) * β)) :=
    integrable_v_Phi_one_e N hN
  have hFint : Integrable (𝓕 conv) := by
    have hfeq : 𝓕 conv = fun β : ℝ => v N β * Phi N 1 β * e (-(N : ℝ) * β) := funext hF
    simpa [hfeq] using hint
  have hconv_int : Integrable conv :=
    hf.integrable_convolution (ContinuousLinearMap.lsmul ℂ ℂ) hg
  have hcont0 : ContinuousAt conv 0 := by
    let F : ℝ → ℝ := fun s => s * Real.log ((N : ℝ) / s) + s
    have hFTC : ∀ b : ℝ, (2 : ℝ) ≤ b → b ≤ (N : ℝ) →
        (∫ s in (2 : ℝ)..b, Real.log ((N : ℝ) / s)) = F b - F 2 := by
      intro b hb hbN
      have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) b, HasDerivAt F (Real.log ((N : ℝ) / t)) t := by
        intro t ht
        rw [Set.uIcc_of_le hb] at ht
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1
        exact deriv_log_ratio (N : ℝ) t ht0 (by positivity)
      have hintb : IntervalIntegrable (fun t : ℝ => Real.log ((N : ℝ) / t)) volume (2 : ℝ) b := by
        have hcontb : ContinuousOn (fun t : ℝ => Real.log ((N : ℝ) / t)) (Set.uIcc (2 : ℝ) b) := by
          rw [Set.uIcc_of_le hb]
          intro t ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          exact ((Real.continuousAt_log (div_ne_zero (by positivity) ht0)).comp
            (ContinuousAt.div continuousAt_const continuousAt_id ht0)).continuousWithinAt
        exact hcontb.intervalIntegrable
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintb
    have hnear : ∀ y : ℝ, |y| ≤ 1 / 2 →
        conv y = ((F ((N : ℝ) - max y 0) - F 2 : ℝ) : ℂ) := by
      intro y hy
      have hyv := convolution_logWeight_apply N hN y hy
      have hyI := abs_le.mp hy
      have hNreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hmaxle : max y 0 ≤ 1 / 2 := by
        rcases le_total y 0 with hyneg | hypos
        · rw [max_eq_right hyneg]
          norm_num
        · rw [max_eq_left hypos]
          linarith [hyI.2]
      have hb1 : (2 : ℝ) ≤ (N : ℝ) - max y 0 := by linarith
      have hb2 : (N : ℝ) - max y 0 ≤ (N : ℝ) := by
        have : (0 : ℝ) ≤ max y 0 := le_max_right y 0
        linarith
      simp only [conv, f, g]
      rw [hyv, intervalIntegral.integral_ofReal, hFTC _ hb1 hb2]
    have hFcont : ContinuousAt (fun y : ℝ => ((F ((N : ℝ) - max y 0) - F 2 : ℝ) : ℂ)) 0 := by
      have hbase : ContinuousAt (fun s : ℝ => s * (Real.log (N : ℝ) - Real.log s) + s) (N : ℝ) := by
        have hlog : ContinuousAt (fun s : ℝ => Real.log (N : ℝ) - Real.log s) (N : ℝ) :=
          continuousAt_const.sub (Real.continuousAt_log (by positivity))
        exact (continuousAt_id.mul hlog).add continuousAt_id
      have heq : (fun s : ℝ => s * (Real.log (N : ℝ) - Real.log s) + s) =ᶠ[nhds (N : ℝ)] F := by
        filter_upwards [eventually_ne_nhds (by positivity : (N : ℝ) ≠ 0)] with s hs
        simp [F, Real.log_div (by positivity : (N : ℝ) ≠ 0) hs, mul_sub]
      have hFat : ContinuousAt F (N : ℝ) := hbase.congr_of_eventuallyEq heq.symm
      let arg : ℝ → ℝ := fun y => (N : ℝ) - max y 0
      have harg : ContinuousAt arg 0 := by fun_prop
      have hFat0 : ContinuousAt F (arg 0) := by
        simpa [arg, max_self, sub_zero] using hFat
      have hreal : ContinuousAt (fun y => F (arg y) - F 2) 0 :=
        (hFat0.comp harg).sub continuousAt_const
      have hpi : ContinuousAt (Complex.ofReal ∘ fun y => F (arg y) - F 2) 0 :=
        Complex.continuous_ofReal.continuousAt.comp hreal
      have hfun : (fun y => ((F (arg y) - F 2 : ℝ) : ℂ)) =ᶠ[nhds 0]
          (Complex.ofReal ∘ fun y => F (arg y) - F 2) := by
        filter_upwards with y
        rfl
      exact hpi.congr_of_eventuallyEq hfun.symm
    rw [Metric.continuousAt_iff] at hFcont ⊢
    intro ε hε
    obtain ⟨δ, hδpos, hclose⟩ := hFcont ε hε
    refine ⟨min δ (1 / 2), lt_min hδpos (by norm_num), ?_⟩
    intro y hy
    have hyabs : |y| ≤ 1 / 2 := by
      have hlt : |y| < min δ (1 / 2) := by simpa [Real.dist_eq] using hy
      have hhalf : |y| < 1 / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
      linarith
    have hyd : dist y 0 < δ := by
      have hlt : dist y 0 < min δ (1 / 2) := by simpa [Real.dist_eq] using hy
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    have hyC := hnear y hyabs
    have h0C := hnear 0 (by norm_num)
    simpa [hyC, h0C] using hclose hyd
  have hinv := hconv_int.fourierInv_fourier_eq hFint hcont0
  rw [Real.fourierInv_eq'] at hinv
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul] at hinv
  have h0 := convolution_logWeight_apply N hN 0 (by norm_num)
  rw [show conv 0 = ((∫ t in (2 : ℝ)..(N : ℝ), Real.log ((N : ℝ) / t)) : ℂ) by
    simpa [conv, f, g, max_eq_left (by norm_num : (0 : ℝ) ≤ 0)] using h0] at hinv
  simpa [show (∫ β : ℝ, 𝓕 conv β) = ∫ β : ℝ, v N β * Phi N 1 β * e (-(N : ℝ) * β) from by
    rw [funext hF]] using hinv

/-- `|v·Φ₁·e(−Nβ)| ≤ log(N/2)/(π²β²)` for `β ≠ 0`. -/
lemma norm_v_Phi_e_le (N : ℕ) (hN : 3 ≤ N) (β : ℝ) (hβ : β ≠ 0) :
    ‖v N β * Phi N 1 β * e (-(N : ℝ) * β)‖
      ≤ Real.log ((N : ℝ) / 2) / (Real.pi ^ 2 * β ^ 2) := by
  have hprod : ‖v N β * Phi N 1 β * e (-(N : ℝ) * β)‖ = ‖v N β‖ * ‖Phi N 1 β‖ := by
    rw [norm_mul, norm_mul, e_norm, mul_one]
  rw [hprod]
  have hmul := mul_le_mul (v_bound N β hβ) (Phi_one_norm_le N hN β hβ) (norm_nonneg _)
    (by positivity : (0 : ℝ) ≤ 1 / (Real.pi * |β|))
  have hrew : (1 / (Real.pi * |β|)) * (Real.log ((N : ℝ) / 2) / (Real.pi * |β|))
      = Real.log ((N : ℝ) / 2) / (Real.pi ^ 2 * β ^ 2) := by
    field_simp
    rw [← sq_abs β]
    ring
  linarith

/-- `‖∫_ℝ v·Φ₁·e(−Nβ) − N‖ ≤ 2 log N + 2`. -/
lemma norm_full_integral_sub_N_le (N : ℕ) (hN : 3 ≤ N) :
    ‖(∫ β : ℝ, v N β * Phi N 1 β * e (-(N : ℝ) * β)) - (N : ℂ)‖
      ≤ 2 * Real.log (N : ℝ) + 2 := by
  rw [integral_v_Phi_one_e_eq N hN, intervalIntegral.integral_ofReal,
    integral_log_ratio N (by omega)]
  have hcast : (((N : ℝ) - 2 * Real.log (N : ℝ) + 2 * Real.log 2 - 2 : ℝ) : ℂ) - (N : ℂ)
      = ((-(2 * Real.log (N : ℝ) - 2 * Real.log 2 + 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  have hlog : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
  have hnn : (0 : ℝ) ≤ 2 * Real.log (N : ℝ) - 2 * Real.log 2 + 2 := by linarith
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_of_nonneg hnn]
  linarith [hlog2]

/-- Right-hand tail: `‖∫_{β>Δ} v·Φ₁·e‖ ≤ log(N/2)/(π²Δ)`. -/
lemma norm_integral_Ioi_v_Phi_e_le (N : ℕ) (hN : 3 ≤ N) (Δ : ℝ) (hΔ : 0 < Δ) :
    ‖∫ β in Set.Ioi Δ, v N β * Phi N 1 β * e (-(N : ℝ) * β)‖
      ≤ Real.log ((N : ℝ) / 2) / (Real.pi ^ 2 * Δ) := by
  let C : ℝ := Real.log ((N : ℝ) / 2)
  have hbound : ∀ β ∈ Set.Ioi Δ,
      ‖v N β * Phi N 1 β * e (-(N : ℝ) * β)‖ ≤ C * (1 / (Real.pi ^ 2 * β ^ 2)) := by
    intro β hβ
    have hle := norm_v_Phi_e_le N hN β (ne_of_gt (lt_trans hΔ hβ))
    have hrew : C / (Real.pi ^ 2 * β ^ 2) = C * (1 / (Real.pi ^ 2 * β ^ 2)) := by ring
    linarith
  have hint : IntegrableOn (fun β : ℝ => v N β * Phi N 1 β * e (-(N : ℝ) * β)) (Set.Ioi Δ) :=
    (integrable_v_Phi_one_e N hN).integrableOn
  have hnorm : IntegrableOn (fun β : ℝ => ‖v N β * Phi N 1 β * e (-(N : ℝ) * β)‖) (Set.Ioi Δ) :=
    hint.norm
  have hmaj : IntegrableOn (fun β : ℝ => C * (1 / (Real.pi ^ 2 * β ^ 2))) (Set.Ioi Δ) :=
    (integrableOn_Ioi_inv_sq_mul Δ hΔ).const_mul C
  calc ‖∫ β in Set.Ioi Δ, v N β * Phi N 1 β * e (-(N : ℝ) * β)‖
      ≤ ∫ β in Set.Ioi Δ, ‖v N β * Phi N 1 β * e (-(N : ℝ) * β)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ β in Set.Ioi Δ, C * (1 / (Real.pi ^ 2 * β ^ 2)) := by
        apply integral_mono_ae hnorm hmaj
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hbound x hx
    _ = C / (Real.pi ^ 2 * Δ) := by
        rw [integral_const_mul, integral_Ioi_inv_sq_mul Δ hΔ]
        ring

/-- Left-hand tail, by reflecting the right-hand bound. -/
lemma norm_integral_Iic_v_Phi_e_le (N : ℕ) (hN : 3 ≤ N) (Δ : ℝ) (hΔ : 0 < Δ) :
    ‖∫ β in Set.Iic (-Δ), v N β * Phi N 1 β * e (-(N : ℝ) * β)‖
      ≤ Real.log ((N : ℝ) / 2) / (Real.pi ^ 2 * Δ) := by
  let f : ℝ → ℂ := fun β => v N β * Phi N 1 β * e (-(N : ℝ) * β)
  have hsub : ∫ β in Set.Iic (-Δ), f β = ∫ x in Set.Ioi Δ, f (-x) := by
    simpa using (integral_comp_neg_Ioi Δ f).symm
  rw [hsub]
  let C : ℝ := Real.log ((N : ℝ) / 2)
  have hintNeg : Integrable (fun x : ℝ => f (-x)) := by
    have hf : Integrable f := by simpa [f] using integrable_v_Phi_one_e N hN
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at hf
    rw [measurableEmbedding_neg.integrable_map_iff] at hf
    simpa [f, Function.comp_def] using hf
  have hbound : ∀ x ∈ Set.Ioi Δ, ‖f (-x)‖ ≤ C * (1 / (Real.pi ^ 2 * x ^ 2)) := by
    intro x hx
    have hx0 : -x ≠ 0 := by
      intro h
      exact (ne_of_gt (lt_trans hΔ hx)) (neg_eq_zero.mp h)
    simp only [f]
    have hle := norm_v_Phi_e_le N hN (-x) hx0
    have hsq : Real.pi ^ 2 * (-x) ^ 2 = Real.pi ^ 2 * x ^ 2 := by ring
    rw [hsq] at hle
    have hrew : C / (Real.pi ^ 2 * x ^ 2) = C * (1 / (Real.pi ^ 2 * x ^ 2)) := by ring
    exact le_trans hle (le_of_eq hrew)
  have hint : IntegrableOn (fun x : ℝ => f (-x)) (Set.Ioi Δ) := hintNeg.integrableOn
  have hnorm : IntegrableOn (fun x : ℝ => ‖f (-x)‖) (Set.Ioi Δ) := hint.norm
  have hmaj : IntegrableOn (fun x : ℝ => C * (1 / (Real.pi ^ 2 * x ^ 2))) (Set.Ioi Δ) :=
    (integrableOn_Ioi_inv_sq_mul Δ hΔ).const_mul C
  calc ‖∫ x in Set.Ioi Δ, f (-x)‖
      ≤ ∫ x in Set.Ioi Δ, ‖f (-x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Ioi Δ, C * (1 / (Real.pi ^ 2 * x ^ 2)) := by
        apply integral_mono_ae hnorm hmaj
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hbound x hx
    _ = C / (Real.pi ^ 2 * Δ) := by
        rw [integral_const_mul, integral_Ioi_inv_sq_mul Δ hΔ]
        ring

/-- `|∫_{−Δ}^{Δ} v·Φ₁·e − N| ≤ 2 log(N/2)/(π²Δ) + 2 log N + 2`. -/
lemma norm_integral_Icc_v_Phi_sub_N_le (N : ℕ) (hN : 3 ≤ N) (Δ : ℝ) (hΔ : 0 < Δ) :
    ‖(∫ β in Set.Icc (-Δ) Δ, v N β * Phi N 1 β * e (-(N : ℝ) * β)) - (N : ℂ)‖
      ≤ 2 * Real.log ((N : ℝ) / 2) / (Real.pi ^ 2 * Δ) + (2 * Real.log (N : ℝ) + 2) := by
  let f : ℝ → ℂ := fun β => v N β * Phi N 1 β * e (-(N : ℝ) * β)
  have hfint : Integrable f := by simpa [f] using integrable_v_Phi_one_e N hN
  have hcompl : (Set.Iic (-Δ) : Set ℝ)ᶜ = Set.Ioi (-Δ) := by
    ext x
    simp [Set.mem_Iic, Set.mem_Ioi]
  have hunion : Set.Ici (-Δ) = Set.Icc (-Δ) Δ ∪ Set.Ioi Δ := by
    ext x
    simp only [Set.mem_Ici, Set.mem_Icc, Set.mem_Ioi, Set.mem_union]
    constructor
    · intro h
      by_cases hx : x ≤ Δ
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr (by linarith)
    · rintro (⟨h1, _⟩ | h2)
      · linarith
      · linarith
  have hT : ∫ β, f β = (∫ β in Set.Iic (-Δ), f β) + (∫ β in Set.Ioi (-Δ), f β) := by
    rw [eq_comm, ← integral_add_compl measurableSet_Iic hfint, hcompl]
  have hT2 : ∫ β in Set.Ioi (-Δ), f β = ∫ β in Set.Ici (-Δ), f β := by
    rw [← integral_Ici_eq_integral_Ioi]
  have hdisj : Disjoint (Set.Icc (-Δ) Δ) (Set.Ioi Δ) :=
    Set.disjoint_left.mpr (fun x hx1 hx2 => absurd hx2 (not_lt.mpr hx1.2))
  have hS : ∫ β in Set.Ici (-Δ), f β
      = (∫ β in Set.Icc (-Δ) Δ, f β) + (∫ β in Set.Ioi Δ, f β) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hfint.integrableOn hfint.integrableOn]
  have hkey : (∫ β in Set.Icc (-Δ) Δ, f β)
      = (∫ β, f β) - ((∫ β in Set.Iic (-Δ), f β) + (∫ β in Set.Ioi Δ, f β)) := by
    rw [hT, hT2, hS]
    ring
  rw [hkey]
  have hsplit : (∫ β, f β) - ((∫ β in Set.Iic (-Δ), f β) + (∫ β in Set.Ioi Δ, f β)) - (N : ℂ)
      = ((∫ β, f β) - (N : ℂ))
        - ((∫ β in Set.Iic (-Δ), f β) + (∫ β in Set.Ioi Δ, f β)) := by ring
  rw [hsplit]
  set A := ∫ β in Set.Iic (-Δ), f β
  set B := ∫ β in Set.Ioi Δ, f β
  have htail : ‖A‖ + ‖B‖
      ≤ 2 * Real.log ((N : ℝ) / 2) / (Real.pi ^ 2 * Δ) := by
    have hA := norm_integral_Iic_v_Phi_e_le N hN Δ hΔ
    have hB := norm_integral_Ioi_v_Phi_e_le N hN Δ hΔ
    have hsum := add_le_add hA hB
    simpa [A, B, f, two_mul, add_div] using hsum
  calc ‖((∫ β, f β) - (N : ℂ)) - (A + B)‖
      ≤ ‖(∫ β, f β) - (N : ℂ)‖ + ‖A + B‖ := norm_sub_le _ _
    _ ≤ ‖(∫ β, f β) - (N : ℂ)‖ + (‖A‖ + ‖B‖) :=
        add_le_add le_rfl (norm_add_le A B)
    _ ≤ (2 * Real.log (N : ℝ) + 2) + (‖A‖ + ‖B‖) := by
        simpa [f] using add_le_add_right (norm_full_integral_sub_N_le N hN) (‖A‖ + ‖B‖)
    _ ≤ (2 * Real.log (N : ℝ) + 2)
        + 2 * Real.log ((N : ℝ) / 2) / (Real.pi ^ 2 * Δ) := add_le_add le_rfl htail
    _ = 2 * Real.log ((N : ℝ) / 2) / (Real.pi ^ 2 * Δ) + (2 * Real.log (N : ℝ) + 2) := by ring

/-- `|K_q − N| ≤ (2 log(N/2)/π²)·q·Q + 2 log N + 2`. -/
lemma Kq_sub_N_le (N q : ℕ) (hN : 3 ≤ N) (hq : 0 < q) :
    ‖Kq N q - (N : ℂ)‖
      ≤ (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * ((q : ℝ) * paramQ N)
        + (2 * Real.log (N : ℝ) + 2) := by
  have hΔ : 0 < paramDelta N q := paramDelta_pos N q (by omega) hq
  have hord : -(paramDelta N q) ≤ paramDelta N q := by linarith
  have hset : Kq N q = ∫ β in Set.Icc (-(paramDelta N q)) (paramDelta N q),
      v N β * Phi N 1 β * e (-(N : ℝ) * β) := by
    unfold Kq
    rw [intervalIntegral.integral_of_le hord]
    exact (integral_Icc_eq_integral_Ioc).symm
  rw [hset]
  refine le_trans (norm_integral_Icc_v_Phi_sub_N_le N hN (paramDelta N q) hΔ) ?_
  have hΔinv : 1 / paramDelta N q = (q : ℝ) * paramQ N := by
    unfold paramDelta
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hQ : paramQ N ≠ 0 := by
      unfold paramQ arcScale arcCutoff
      positivity
    field_simp [hq0, hQ]
  have hrew : 2 * Real.log ((N : ℝ) / 2) / (Real.pi ^ 2 * paramDelta N q)
      = (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * ((q : ℝ) * paramQ N) := by
    rw [← hΔinv]
    field_simp
  linarith

/-- The kernel ratio is at most the two Ramanujan sums coming from `|K_q − N|`. -/
lemma kernelDefect_ratio_le (N : ℕ) (hN : 3 ≤ N) :
    ‖kernelDefect N‖ / ((N : ℝ) / (logN N) ^ 2)
      ≤ (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) / paramP N *
          (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
            |ramanujanSum q N| * (moebius q) ^ 2 * (q : ℝ) / (eulerPhi q : ℝ) ^ 2)
        + (2 * Real.log (N : ℝ) + 2) / (N : ℝ) *
          (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
            |ramanujanSum q N| * (moebius q) ^ 2 / (eulerPhi q : ℝ) ^ 2) := by
  set S := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)
  have hLpos : (0 : ℝ) < logN N := by
    unfold logN
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hLne : ((logN N) ^ 2 : ℂ) ≠ 0 := by
    intro h
    have : (logN N) ^ 2 = 0 := by exact_mod_cast h
    exact (ne_of_gt (pow_pos hLpos 2)) this
  have hterm : ∀ q ∈ S,
      ‖(ramanujanSum q N : ℂ) * (muOverPhi q ^ 2 *
          ((∫ β in (-(paramDelta N q))..(paramDelta N q),
              v N β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β))
            - (((N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ)))‖
        ≤ |ramanujanSum q N| * (moebius q) ^ 2 / (eulerPhi q : ℝ) ^ 2
            * ‖Kq N q - (N : ℂ)‖ / (logN N) ^ 2 := by
    intro q hq
    have hqpos : 0 < q := (Finset.mem_filter.mp hq).2
    have hφpos : (0 : ℝ) < eulerPhi q := by
      exact_mod_cast eulerPhi_pos q hqpos
    have hpull : ∀ β : ℝ,
        v N β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β)
          = ((logN N) ^ 2 : ℂ)⁻¹ * (v N β * Phi N 1 β * e (-(N : ℝ) * β)) := by
      intro β
      field_simp [hLne]
    have hI : (∫ β in (-(paramDelta N q))..(paramDelta N q),
          v N β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β))
        = ((logN N) ^ 2 : ℂ)⁻¹ * Kq N q := by
      unfold Kq
      rw [intervalIntegral.integral_congr (fun β _ => hpull β), intervalIntegral.integral_const_mul]
    have hNcast : (((N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ)
        = ((logN N) ^ 2 : ℂ)⁻¹ * (N : ℂ) := by
      push_cast
      field_simp [hLne]
    have hdiff : (∫ β in (-(paramDelta N q))..(paramDelta N q),
          v N β * (Phi N 1 β / (logN N) ^ 2) * e (-(N : ℝ) * β))
        - (((N : ℝ) / (logN N) ^ 2 : ℝ) : ℂ)
        = ((logN N) ^ 2 : ℂ)⁻¹ * (Kq N q - (N : ℂ)) := by
      rw [hI, hNcast]
      ring
    have hμ : ‖muOverPhi q‖ = |moebius q| / eulerPhi q := by
      unfold muOverPhi
      simp [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      rw [abs_of_nonneg hφpos.le]
    rw [hdiff, norm_mul, norm_mul, norm_pow, hμ, norm_mul, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hLpos.le, div_pow, sq_abs]
    apply le_of_eq
    ring
  have hsum : ‖kernelDefect N‖
      ≤ ∑ q ∈ S, |ramanujanSum q N| * (moebius q) ^ 2 / (eulerPhi q : ℝ) ^ 2
          * ‖Kq N q - (N : ℂ)‖ / (logN N) ^ 2 := by
    unfold kernelDefect
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum hterm)
  have hK : ∀ q ∈ S, ‖Kq N q - (N : ℂ)‖
      ≤ (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * ((q : ℝ) * paramQ N)
        + (2 * Real.log (N : ℝ) + 2) := by
    intro q hq
    exact Kq_sub_N_le N q hN (Finset.mem_filter.mp hq).2
  have hsplit : ‖kernelDefect N‖
      ≤ (1 / (logN N) ^ 2) * (∑ q ∈ S,
          |ramanujanSum q N| * (moebius q) ^ 2 / (eulerPhi q : ℝ) ^ 2 *
            ((2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * ((q : ℝ) * paramQ N)
              + (2 * Real.log (N : ℝ) + 2))) := by
    refine le_trans hsum ?_
    have hle : (∑ q ∈ S, |ramanujanSum q N| * (moebius q) ^ 2 / (eulerPhi q : ℝ) ^ 2
          * ‖Kq N q - (N : ℂ)‖ / (logN N) ^ 2)
        ≤ ∑ q ∈ S, |ramanujanSum q N| * (moebius q) ^ 2 / (eulerPhi q : ℝ) ^ 2
          * ((2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * ((q : ℝ) * paramQ N)
              + (2 * Real.log (N : ℝ) + 2)) / (logN N) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      have hnn : (0 : ℝ) ≤ |ramanujanSum q N| * (moebius q) ^ 2 / (eulerPhi q : ℝ) ^ 2
          / (logN N) ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left (hK q hq) hnn
      convert hmul using 1 <;> ring
    refine le_trans hle ?_
    rw [← Finset.sum_div]
    apply le_of_eq
    ring
  have hden : (0 : ℝ) < (N : ℝ) / (logN N) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have hQ : paramQ N = (N : ℝ) / paramP N := by unfold paramQ arcScale; rfl
  have hP : paramP N ≠ 0 := (paramP_pos N).ne'
  -- expand the sum into the two claimed pieces and cancel `L²` against the ratio
  have hsum_split :
      (∑ q ∈ S, |ramanujanSum q N| * (moebius q) ^ 2 / (eulerPhi q : ℝ) ^ 2 *
          ((2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * ((q : ℝ) * paramQ N)
            + (2 * Real.log (N : ℝ) + 2)))
        = (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * paramQ N *
            (∑ q ∈ S, |ramanujanSum q N| * (moebius q) ^ 2 * (q : ℝ) / (eulerPhi q : ℝ) ^ 2)
          + (2 * Real.log (N : ℝ) + 2) *
            (∑ q ∈ S, |ramanujanSum q N| * (moebius q) ^ 2 / (eulerPhi q : ℝ) ^ 2) := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · simp_rw [show ∀ x : ℕ,
          |ramanujanSum x N| * (moebius x) ^ 2 / (eulerPhi x : ℝ) ^ 2 *
              ((2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2) * ((x : ℝ) * paramQ N))
            = (2 * Real.log ((N : ℝ) / 2) / Real.pi ^ 2 * paramQ N) *
              (|ramanujanSum x N| * (moebius x) ^ 2 * (x : ℝ) / (eulerPhi x : ℝ) ^ 2) by
        intro x
        ring]
      rw [← Finset.mul_sum]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
  rw [hsum_split] at hsplit
  have hgoal := hsplit
  rw [hQ] at hgoal
  field_simp [hP, ne_of_gt hLpos] at hgoal ⊢
  linarith

/-- The three major-arc remainder integrals are `o(N/L²)`.

`Vremainder = VcrossRS + VcrossEF + VEFRS` collects `(μ/φ)·v·R_S`,
`(μ/φ)·E_F·Φ₁/L²` and `E_F·R_S`. The kernel defect is already
`o(N/L²)` (`kernelDefect_o` in Chapter 12m); this is the remaining piece of
`Vmin_kernel_remainder_o`, and it is not a restatement of `Vmin_major_arc`. -/
theorem Vremainder_o :
    Tendsto (fun N : ℕ =>
        ‖Vremainder N‖ / ((N : ℝ) / (logN N) ^ 2))
      atTop (nhds 0) := by
  sorry

end Goldbach.VminMajor
