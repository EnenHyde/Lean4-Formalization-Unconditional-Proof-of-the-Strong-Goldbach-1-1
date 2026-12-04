import Goldbach.Chapter12b_MajorArcF
import Goldbach.Chapter12g_MainTermSharp
import Goldbach.Chapter12i_CrossTerm
import Goldbach.Chapter11_MajorArcExpansion
import Goldbach.Chapter9i_Exceptional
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

The kernel defect is `o(N/L²)`. Of the three remainder integrals, `(μ/φ)·E_F·Φ₁/L²`,
`E_F·R_S`, and the secondary `(μ/φ)²·v·Φ₂/L³` piece of `(μ/φ)·v·R_S` are proved here.
The one remaining analytic input is the pointwise bound `RS_remainder_major_bound`
(`‖RS_remainder‖ ≤ C·N/(φ(q) L⁴)` on major arcs). It is not deduced from the
first-order `I`/`C` asymptotics, and this file does not use `Imin_major_arc`.
-/

open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.VminMajor

open Goldbach.MajorArcF Goldbach.MainTerm Goldbach.MainTermSharp Goldbach.CharBound Goldbach.CharAbel
  Goldbach.GaussConj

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

/-! ## The three remainder integrals -/

open Goldbach.CrossTerm Goldbach.KernelL1 Goldbach.EFBound

/-- `‖Φ₁(N, β)‖ ≤ N`. -/
lemma Phi_one_norm_le_N (N : ℕ) (hN : 2 ≤ N) (β : ℝ) :
    ‖Phi N 1 β‖ ≤ (N : ℝ) :=
  le_trans (Phi_one_norm_le_integral N hN β) (integral_log_ratio_le_N N hN)

/-- `1/2 ≤ log 2`. -/
lemma half_le_log_two : (2 : ℝ)⁻¹ ≤ Real.log 2 := by
  rw [inv_eq_one_div]
  linarith [Real.log_two_gt_d9]

/-- `1/(M+1) ≤ log(M+1) − log M`. -/
lemma one_div_succ_le_log_ratio (M : ℕ) (hM : 1 ≤ M) :
    (1 : ℝ) / (M + 1 : ℝ) ≤ Real.log (M + 1 : ℝ) - Real.log (M : ℝ) := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hab : (M : ℝ) ≤ (M + 1 : ℝ) := by linarith
  have hconst : (∫ t in (M : ℝ)..(M + 1 : ℝ), (1 : ℝ) / (M + 1 : ℝ))
      = (1 : ℝ) / (M + 1 : ℝ) := by
    rw [intervalIntegral.integral_const]
    simp [show (M + 1 : ℝ) - (M : ℝ) = 1 by ring]
  have hlog : (∫ t in (M : ℝ)..(M + 1 : ℝ), t⁻¹) = Real.log ((M + 1 : ℝ) / (M : ℝ)) :=
    integral_inv_of_pos hM0 hM1
  have hdiv : Real.log ((M + 1 : ℝ) / (M : ℝ)) =
      Real.log (M + 1 : ℝ) - Real.log (M : ℝ) := Real.log_div (by positivity) (by positivity)
  have hcont : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc (M : ℝ) (M + 1 : ℝ)) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_id.inv₀ fun t ht => ne_of_gt (lt_of_lt_of_le hM0 ht.1)
  have hmono : (∫ t in (M : ℝ)..(M + 1 : ℝ), (1 : ℝ) / (M + 1 : ℝ))
      ≤ ∫ t in (M : ℝ)..(M + 1 : ℝ), t⁻¹ := by
    apply intervalIntegral.integral_mono_on hab
    · exact continuous_const.intervalIntegrable _ _
    · exact hcont.intervalIntegrable
    · intro t ht
      rw [one_div]
      exact inv_anti₀ (lt_of_lt_of_le hM0 ht.1) ht.2
  rw [hconst, hlog, hdiv] at hmono
  exact hmono

/-- `∑_{q=2}^M 1/q ≤ log M`. -/
lemma sum_one_div_Icc_le_log : ∀ M : ℕ, 2 ≤ M →
    (∑ q ∈ Finset.Icc 2 M, (1 : ℝ) / (q : ℝ)) ≤ Real.log (M : ℝ)
  | 0, h => by omega
  | M + 1, h => by
    by_cases h2 : M + 1 = 2
    · simp [h2, Finset.Icc_self, Finset.sum_singleton]
      exact half_le_log_two
    · have hM : 2 ≤ M := by omega
      have hnot : M + 1 ∉ Finset.Icc 2 M := by simp [Finset.mem_Icc]
      have hIcc : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
        ext q; simp [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum := sum_one_div_Icc_le_log M hM
      have hstep := one_div_succ_le_log_ratio M (by omega)
      rw [hIcc, Finset.sum_insert hnot]
      push_cast
      linarith [hsum, hstep]

/-- `∑_{q=2}^M (log q)/q ≤ (log M)²`. -/
lemma sum_log_div_Icc_le (M : ℕ) (hM : 2 ≤ M) :
    (∑ q ∈ Finset.Icc 2 M, Real.log (q : ℝ) / (q : ℝ)) ≤ (Real.log (M : ℝ)) ^ 2 := by
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  calc (∑ q ∈ Finset.Icc 2 M, Real.log (q : ℝ) / (q : ℝ))
      ≤ ∑ q ∈ Finset.Icc 2 M, Real.log (M : ℝ) / (q : ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        rw [Finset.mem_Icc] at hq
        have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        exact div_le_div_of_nonneg_right
          (Real.log_le_log hq0 (by exact_mod_cast hq.2)) (by positivity)
    _ = Real.log (M : ℝ) * ∑ q ∈ Finset.Icc 2 M, (1 : ℝ) / (q : ℝ) := by
        have hrewrite : (∑ q ∈ Finset.Icc 2 M, Real.log (M : ℝ) / (q : ℝ))
            = ∑ q ∈ Finset.Icc 2 M, Real.log (M : ℝ) * ((1 : ℝ) / (q : ℝ)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
        rw [hrewrite, ← Finset.mul_sum]
    _ ≤ Real.log (M : ℝ) * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_one_div_Icc_le_log M hM) hlogM
    _ = (Real.log (M : ℝ)) ^ 2 := by ring

/-- A sum over `majorArcIndex` as a sum over denominators, for real values. -/
lemma sum_majorArcIndex_eq_real (N : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ p ∈ majorArcIndex N, g p.1 p.2)
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), g q a := by
  unfold majorArcIndex
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro q hq
    exact Finset.sum_image (fun a ha b hb hab => by simpa using hab)
  · intro q hq q' hq' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp1 hp2
    obtain ⟨a, -, rfl⟩ := hp1
    obtain ⟨a', -, h2⟩ := hp2
    have hqq : q = q' := by
      have h1 := congrArg Prod.fst h2
      omega
    exact hne hqq

/-- `φ(q)` coprime residues, so `∑_{arcs} φ(q)⁻² = ∑_{q ≤ P} φ(q)⁻¹`. -/
lemma sum_inv_phi_sq_eq (N : ℕ) (hP : 1 ≤ Nat.floor (paramP N)) :
    ((∑ p ∈ (majorArcIndex N).filter (fun p : ℕ × ℕ => 1 ≤ p.2),
        1 / (eulerPhi p.1) ^ 2) + 1 / (eulerPhi 1) ^ 2)
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          1 / eulerPhi q := by
  have hnot : (∑ p ∈ (majorArcIndex N).filter (fun p => ¬ 1 ≤ p.2),
      1 / (eulerPhi p.1) ^ 2) = 1 / (eulerPhi 1) ^ 2 := by
    rw [majorArcIndex_filter_zero N hP, Finset.sum_singleton]
  have hadd := Finset.sum_filter_add_sum_filter_not (majorArcIndex N) (fun p => 1 ≤ p.2)
    (fun p => 1 / (eulerPhi p.1 : ℝ) ^ 2)
  have hsum := sum_majorArcIndex_eq_real N (fun q _ => 1 / (eulerPhi q) ^ 2)
  rw [hnot, hsum] at hadd
  have hbody : ∀ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), 1 / (eulerPhi q) ^ 2)
        = 1 / eulerPhi q := by
    intro q hq
    have hq0 : 0 < q := by rw [Finset.mem_filter] at hq; exact hq.2
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
      have h1 := Nat.totient_eq_card_coprime q
      have hfilter : (Finset.range q).filter (fun a => Nat.Coprime a q)
          = (Finset.range q).filter (fun a => q.Coprime a) := by
        apply Finset.filter_congr
        intro a ha
        rw [Nat.coprime_comm]
      rw [hfilter]
      exact h1.symm
    rw [hcard]
    have hφ : (Nat.totient q : ℝ) = eulerPhi q := rfl
    rw [hφ]
    field_simp [eulerPhi_pos q hq0]
  rw [Finset.sum_congr rfl hbody] at hadd
  exact hadd

/-- `∑_{q ≤ P} 1/φ(q) ≤ 1 + C (log P)²`, from `n/φ(n) ≤ C log n`. -/
lemma sum_inv_eulerPhi_le (C : ℝ)
    (hC : ∀ n : ℕ, 2 ≤ n → (n : ℝ) / eulerPhi n ≤ C * Real.log (n : ℝ))
    (N : ℕ) (hM : 2 ≤ Nat.floor (paramP N)) :
    (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        1 / eulerPhi q) ≤ 1 + C * (Real.log (paramP N)) ^ 2 := by
  set M := Nat.floor (paramP N)
  have hC0 : 0 ≤ C := by
    have h2 := hC 2 (le_refl 2)
    rw [eulerPhi_two] at h2
    nlinarith [h2, Real.log_two_gt_d9]
  have hrange : (Finset.range (M + 1)).filter (fun q => 0 < q) = Finset.Icc 1 M := by
    ext q; simp [Finset.mem_Icc, Finset.mem_range]; omega
  have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext q; simp [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1not : 1 ∉ Finset.Icc 2 M := by simp [Finset.mem_Icc]
  rw [hrange, hIcc, Finset.sum_insert h1not]
  have hphi1 : (1 : ℝ) / eulerPhi 1 = 1 := by simp [eulerPhi_one]
  rw [hphi1]
  have htail : (∑ q ∈ Finset.Icc 2 M, (1 : ℝ) / eulerPhi q) ≤ C * (Real.log (M : ℝ)) ^ 2 := by
    calc (∑ q ∈ Finset.Icc 2 M, (1 : ℝ) / eulerPhi q)
        ≤ ∑ q ∈ Finset.Icc 2 M, C * (Real.log (q : ℝ) / (q : ℝ)) := by
          apply Finset.sum_le_sum
          intro q hq
          rw [Finset.mem_Icc] at hq
          have hq0 : 0 < q := by omega
          have hφ : (0 : ℝ) < eulerPhi q := eulerPhi_pos q hq0
          have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
          have hquot := hC q hq.1
          have hleft : (1 : ℝ) / eulerPhi q = ((q : ℝ) / eulerPhi q) / (q : ℝ) := by
            field_simp
          rw [hleft]
          have hdiv := div_le_div_of_nonneg_right hquot hqpos.le
          simpa [mul_div_assoc] using hdiv
      _ = C * ∑ q ∈ Finset.Icc 2 M, Real.log (q : ℝ) / (q : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ C * (Real.log (M : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_log_div_Icc_le M hM) hC0
  have hlogle : Real.log (M : ℝ) ≤ Real.log (paramP N) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (Nat.floor_le (paramP_pos N).le)
  have hsq : (Real.log (M : ℝ)) ^ 2 ≤ (Real.log (paramP N)) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) hlogle 2
  linarith [mul_le_mul_of_nonneg_left hsq hC0]

/-- `log P = L^{1/4}`. -/
lemma log_paramP_eq (N : ℕ) :
    Real.log (paramP N) = (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
  unfold paramP arcCutoff
  rw [Real.log_exp]

/-- `‖μ(q)/φ(q)‖ ≤ 1`. -/
lemma muOverPhi_norm_le_one (q : ℕ) : ‖muOverPhi q‖ ≤ 1 := by
  unfold muOverPhi
  by_cases hq : q = 0
  · simp [hq, eulerPhi_zero]
  · have hq0 : 0 < q := by omega
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (eulerPhi_pos q hq0).le]
    have hμ : |moebius q| ≤ 1 := moebius_abs_le_one q
    have hφ : (1 : ℝ) ≤ eulerPhi q := eulerPhi_ge_one q hq0
    have hdiv : |moebius q| / eulerPhi q ≤ 1 / eulerPhi q :=
      div_le_div_of_nonneg_right hμ (eulerPhi_pos q hq0).le
    have hone : 1 / eulerPhi q ≤ 1 := by
      rw [div_le_one (eulerPhi_pos q hq0)]; exact hφ
    exact le_trans hdiv hone

/-- `‖μ(q)/φ(q)‖ ≤ 1/φ(q)`. -/
lemma muOverPhi_norm_le (q : ℕ) (hq : 0 < q) : ‖muOverPhi q‖ ≤ 1 / eulerPhi q := by
  unfold muOverPhi
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (eulerPhi_pos q hq).le]
  exact div_le_div_of_nonneg_right (moebius_abs_le_one q) (eulerPhi_pos q hq).le

/-- `‖μ(q)/φ(q)‖² ≤ 1/φ(q)²`. -/
lemma muOverPhi_norm_sq_le (q : ℕ) (hq : 0 < q) :
    ‖muOverPhi q‖ ^ 2 ≤ 1 / (eulerPhi q) ^ 2 := by
  have h1 := muOverPhi_norm_le q hq
  have hsq := mul_le_mul h1 h1 (norm_nonneg _)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (eulerPhi_pos q hq).le)
  have hprod : (1 / eulerPhi q) * (1 / eulerPhi q) = 1 / (eulerPhi q) ^ 2 := by ring
  simpa [pow_two, hprod] using hsq

/-- `‖E₁(N, α)‖ ≤ N + 1`. -/
lemma E1_norm_le (N : ℕ) (hN : 1 < N) (α : ℝ) : ‖E1 N α‖ ≤ (N : ℝ) + 1 := by
  unfold E1
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
      ‖(weight N p : ℂ) * e (α * (p : ℝ))‖ ≤ 1 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hp0 : 0 < p := hp.2.pos
    rw [norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg N p hN hp0 (by omega))]
    exact weight_le_one N p hN hp0
  calc (∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
        ‖(weight N p : ℂ) * e (α * (p : ℝ))‖)
      ≤ ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), (1 : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range (N + 1)).filter (fun p => p.Prime)).card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) + 1 := by
        have hle := Finset.card_filter_le (Finset.range (N + 1)) (fun p => p.Prime)
        rw [Finset.card_range] at hle
        exact_mod_cast hle

/-- `‖E₂(N, α)‖ ≤ N + 1`. -/
lemma E2_norm_le (N : ℕ) (hN : 2 ≤ N) (α : ℝ) : ‖E2 N α‖ ≤ (N : ℝ) + 1 := by
  unfold E2
  have hL : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [norm_mul]
  have hscale : ‖(1 : ℂ) / (logN N : ℂ)‖ = 1 / logN N := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  rw [hscale]
  have hsum : ‖∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
      (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))‖ ≤ ((N : ℝ) + 1) * logN N := by
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
        ‖(Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))‖ ≤ logN N := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hn1 : 1 < n := hn.2.1
      have hn0 : 0 < n := by omega
      rw [norm_mul, e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hnn : 0 ≤ Real.log (Nat.minFac n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.minFac_pos n).ne'))
      rw [abs_of_nonneg hnn]
      have hmin : Nat.minFac n ≤ n := Nat.minFac_le hn0
      have hlog : Real.log (Nat.minFac n : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast Nat.minFac_pos n) (by exact_mod_cast hmin)
      have hlogn : Real.log (n : ℝ) ≤ logN N :=
        Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast (show n ≤ N by omega))
      exact le_trans hlog hlogn
    calc (∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
          ‖(Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))‖)
        ≤ ∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2, logN N := Finset.sum_le_sum hterm
      _ = (((Finset.range (N + 1)).filter isPrimePowerGE2).card : ℝ) * logN N := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) + 1) * logN N := by
          apply mul_le_mul_of_nonneg_right _ hL.le
          have hle := Finset.card_filter_le (Finset.range (N + 1)) isPrimePowerGE2
          rw [Finset.card_range] at hle
          exact_mod_cast hle
  calc (1 / logN N) * ‖∑ n ∈ (Finset.range (N + 1)).filter isPrimePowerGE2,
        (Real.log (Nat.minFac n : ℝ) : ℂ) * e (α * (n : ℝ))‖
      ≤ (1 / logN N) * (((N : ℝ) + 1) * logN N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (N : ℝ) + 1 := by field_simp

/-- `‖R_S‖ ≤ 4N` for `N ≥ 3`. -/
lemma RS_norm_le (N q a : ℕ) (hN : 3 ≤ N) (β : ℝ) : ‖RS N q a β‖ ≤ 4 * (N : ℝ) := by
  unfold RS
  have hlog : (1 : ℝ) ≤ logN N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
      exact Real.exp_one_lt_three
    have hle : Real.log 3 ≤ logN N :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    exact le_trans h3.le hle
  have hterm : ‖(moebius q : ℂ) / (eulerPhi q : ℂ) * (Phi N 1 β / (logN N : ℂ) ^ 2)‖
      ≤ (N : ℝ) := by
    have hμ : ‖muOverPhi q‖ ≤ 1 := muOverPhi_norm_le_one q
    have hL2 : (1 : ℝ) ≤ ‖((logN N : ℂ) ^ 2)‖ := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      unfold logN
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hN1)]
      exact one_le_pow₀ hlog
    have hPhi := Phi_one_norm_le_N N (by omega) β
    rw [show (moebius q : ℂ) / (eulerPhi q : ℂ) = muOverPhi q from rfl]
    rw [norm_mul, norm_div]
    have hdiv : ‖Phi N 1 β‖ / ‖((logN N : ℂ) ^ 2)‖ ≤ ‖Phi N 1 β‖ := by
      rw [div_le_iff₀ (by positivity)]
      nth_rewrite 1 [← mul_one ‖Phi N 1 β‖]
      exact mul_le_mul_of_nonneg_left hL2 (norm_nonneg _)
    calc ‖muOverPhi q‖ * (‖Phi N 1 β‖ / ‖((logN N : ℂ) ^ 2)‖)
        ≤ 1 * ‖Phi N 1 β‖ := by
          apply mul_le_mul hμ hdiv (div_nonneg (norm_nonneg _) (by positivity)) (by norm_num)
      _ ≤ (N : ℝ) := by simpa using hPhi
  have hE1 := E1_norm_le N (by omega) ((a : ℝ) / (q : ℝ) + β)
  have hE2 := E2_norm_le N (by omega) ((a : ℝ) / (q : ℝ) + β)
  have htri : ‖E1 N ((a : ℝ) / (q : ℝ) + β) - E2 N ((a : ℝ) / (q : ℝ) + β)
      - (moebius q : ℂ) / (eulerPhi q : ℂ) * (Phi N 1 β / (logN N : ℂ) ^ 2)‖
      ≤ ‖E1 N ((a : ℝ) / (q : ℝ) + β)‖ + ‖E2 N ((a : ℝ) / (q : ℝ) + β)‖
        + ‖(moebius q : ℂ) / (eulerPhi q : ℂ) * (Phi N 1 β / (logN N : ℂ) ^ 2)‖ := by
    refine le_trans (norm_sub_le _ _) ?_
    exact add_le_add (norm_sub_le _ _) (le_refl _)
  unfold ES
  calc ‖E1 N ((a : ℝ) / (q : ℝ) + β) - E2 N ((a : ℝ) / (q : ℝ) + β)
        - (moebius q : ℂ) / (eulerPhi q : ℂ) * (Phi N 1 β / (logN N : ℂ) ^ 2)‖
      ≤ ‖E1 N ((a : ℝ) / (q : ℝ) + β)‖ + ‖E2 N ((a : ℝ) / (q : ℝ) + β)‖
        + ‖(moebius q : ℂ) / (eulerPhi q : ℂ) * (Phi N 1 β / (logN N : ℂ) ^ 2)‖ := htri
    _ ≤ ((N : ℝ) + 1) + ((N : ℝ) + 1) + (N : ℝ) := by linarith [hE1, hE2, hterm]
    _ ≤ 4 * (N : ℝ) := by
        have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
        linarith

/-- Derivative of `s ↦ s·(log²(N/s) + 2 log(N/s) + 2)` is `log²(N/s)`. -/
lemma deriv_log2_antideriv (N t : ℝ) (ht : 0 < t) (hNt : N / t ≠ 0) :
    HasDerivAt (fun s : ℝ => s * ((Real.log (N / s)) ^ 2 + 2 * Real.log (N / s) + 2))
      ((Real.log (N / t)) ^ 2) t := by
  have hlog : HasDerivAt (fun s : ℝ => Real.log (N / s)) (-(t⁻¹)) t :=
    deriv_log_div N t (ne_of_gt ht) hNt
  have h2 : HasDerivAt (fun s : ℝ => (Real.log (N / s)) ^ 2)
      (2 * Real.log (N / t) * -(t⁻¹)) t := by
    convert ((hasDerivAt_pow 2 (Real.log (N / t))).comp t hlog) using 1
    · ext; rfl
    · ext; rfl
    · funext s; simp
    · norm_num
  have h2m : HasDerivAt (fun s : ℝ => 2 * Real.log (N / s)) (2 * -(t⁻¹)) t := by
    convert ((hasDerivAt_const t 2).mul hlog) using 1
    · ext; rfl
    · ext; rfl
    · funext s; simp
    · ring
  have hsum : HasDerivAt (fun s : ℝ => (Real.log (N / s)) ^ 2 + 2 * Real.log (N / s) + 2)
      (2 * Real.log (N / t) * -(t⁻¹) + 2 * -(t⁻¹) + 0) t := by
    convert (h2.add (h2m.add (hasDerivAt_const t 2))) using 1
    · ext; rfl
    · ext; rfl
    · funext s; simp; ring_nf
    · ring
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hF : HasDerivAt (fun s : ℝ => s * ((Real.log (N / s)) ^ 2 + 2 * Real.log (N / s) + 2))
      (((Real.log (N / t)) ^ 2 + 2 * Real.log (N / t) + 2)
        + t * (2 * Real.log (N / t) * -(t⁻¹) + 2 * -(t⁻¹) + 0)) t := by
    convert (hid.mul hsum) using 1
    · ext; rfl
    · ext; rfl
    · funext s; simp
    · ring
  convert hF using 1
  · ring_nf
    rw [mul_inv_cancel₀ (ne_of_gt ht)]
    ring

/-- `∫₂ᴺ log²(N/t) dt ≤ 2N`. -/
lemma integral_log_sq_bound (N : ℕ) (hN : 2 ≤ N) :
    (∫ t in (2 : ℝ)..(N : ℝ), (Real.log ((N : ℝ) / t)) ^ 2) ≤ 2 * (N : ℝ) := by
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by norm_num) hNreal
  let F : ℝ → ℝ := fun s => s * ((Real.log ((N : ℝ) / s)) ^ 2 + 2 * Real.log ((N : ℝ) / s) + 2)
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) (N : ℝ), HasDerivAt F ((Real.log ((N : ℝ) / t)) ^ 2) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (2 : ℝ) (N : ℝ) := by rwa [Set.uIcc_of_le hNreal] at ht
    have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht'.1
    exact deriv_log2_antideriv (N : ℝ) t htpos (div_ne_zero (ne_of_gt hNpos) (ne_of_gt htpos))
  have hint : IntervalIntegrable (fun t => (Real.log ((N : ℝ) / t)) ^ 2)
      MeasureTheory.volume (2 : ℝ) (N : ℝ) := by
    have hcont : ContinuousOn (fun t => (Real.log ((N : ℝ) / t)) ^ 2)
        (Set.uIcc (2 : ℝ) (N : ℝ)) := by
      rw [Set.uIcc_of_le hNreal]
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hdiv : ContinuousAt (fun s : ℝ => (N : ℝ) / s) t :=
        ContinuousAt.div continuousAt_const continuousAt_id (ne_of_gt htpos)
      exact (((Real.continuousAt_log (div_ne_zero (ne_of_gt hNpos) (ne_of_gt htpos))).comp
        hdiv).pow 2).continuousWithinAt
    exact hcont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun t => (Real.log ((N : ℝ) / t)) ^ 2) (a := (2 : ℝ)) (b := (N : ℝ))
    hderiv hint
  calc (∫ t in (2 : ℝ)..(N : ℝ), (Real.log ((N : ℝ) / t)) ^ 2) = F (N : ℝ) - F 2 := by rw [hFTC]
    _ = 2 * (N : ℝ) - F 2 := by
        unfold F
        simp
        ring
    _ ≤ 2 * (N : ℝ) := by
        have hF2 : 0 ≤ F 2 := by
          unfold F
          have hlog : 0 ≤ Real.log ((N : ℝ) / 2) :=
            Real.log_nonneg (by nlinarith [hNreal])
          have h : 0 ≤ (Real.log ((N : ℝ) / 2)) ^ 2 + 2 * Real.log ((N : ℝ) / 2) + 2 := by
            positivity
          exact mul_nonneg (by norm_num) h
        linarith

/-- `‖Φ₂(N, β)‖ ≤ 2N`. -/
lemma Phi_two_norm_le (N : ℕ) (hN : 2 ≤ N) (β : ℝ) : ‖Phi N 2 β‖ ≤ 2 * (N : ℝ) := by
  unfold Phi
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  calc ‖∫ t in (2 : ℝ)..(N : ℝ), (Real.log ((N : ℝ) / t)) ^ 2 * e (β * t)‖
      ≤ ∫ t in (2 : ℝ)..(N : ℝ), ‖(Real.log ((N : ℝ) / t)) ^ 2 * e (β * t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hNreal
    _ = ∫ t in (2 : ℝ)..(N : ℝ), (Real.log ((N : ℝ) / t)) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp
        rw [norm_mul, e_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ 2 * (N : ℝ) := integral_log_sq_bound N hN

/-- `Φ₂` with a globally continuous logarithm. -/
lemma Phi_two_eq_log_split (N : ℕ) (hN : 2 ≤ N) (β : ℝ) :
    Phi N 2 β
      = ((Real.log (N : ℝ) : ℂ) ^ 2 * (∫ t in (2 : ℝ)..(N : ℝ), e (β * t)))
        - (2 * (Real.log (N : ℝ) : ℂ))
          * (∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (max t 1) : ℝ) : ℂ) * e (β * t))
        + (∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t)) := by
  unfold Phi
  have hNle : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hcongr : (∫ t in (2 : ℝ)..(N : ℝ), (Real.log ((N : ℝ) / t)) ^ 2 * e (β * t))
      = ∫ t in (2 : ℝ)..(N : ℝ),
          ((((Real.log (N : ℝ) - Real.log (max t 1) : ℝ) : ℂ) ^ 2) * e (β * t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hNle] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hmax : max t (1 : ℝ) = t := max_eq_left (by linarith [ht.1])
    have hlog : Real.log ((N : ℝ) / t) = Real.log (N : ℝ) - Real.log (max t 1) := by
      rw [hmax, Real.log_div hN0 ht0]
    dsimp
    rw [hlog]
  rw [hcongr]
  have hpoint : ∀ t : ℝ,
      ((((Real.log (N : ℝ) - Real.log (max t 1) : ℝ) : ℂ) ^ 2) * e (β * t))
        = ((Real.log (N : ℝ) : ℂ) ^ 2 * e (β * t))
          - ((2 * (Real.log (N : ℝ) : ℂ) * ((Real.log (max t 1) : ℝ) : ℂ)) * e (β * t))
          + (((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t)) := by
    intro t
    have hsub : (((Real.log (N : ℝ) - Real.log (max t 1) : ℝ) : ℂ))
        = (Real.log (N : ℝ) : ℂ) - ((Real.log (max t 1) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hsub]
    ring
  have hfun : (∫ t in (2 : ℝ)..(N : ℝ),
        ((((Real.log (N : ℝ) - Real.log (max t 1) : ℝ) : ℂ) ^ 2) * e (β * t)))
      = ∫ t in (2 : ℝ)..(N : ℝ),
          ((Real.log (N : ℝ) : ℂ) ^ 2 * e (β * t))
            - ((2 * (Real.log (N : ℝ) : ℂ) * ((Real.log (max t 1) : ℝ) : ℂ)) * e (β * t))
            + (((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t)) := by
    apply intervalIntegral.integral_congr
    intro t _
    exact hpoint t
  rw [hfun]
  have hE : Continuous (fun t : ℝ => e (β * t)) := by unfold e; fun_prop
  have hA : Continuous (fun t : ℝ => (Real.log (N : ℝ) : ℂ) ^ 2 * e (β * t)) :=
    continuous_const.mul hE
  have hB : Continuous (fun t : ℝ =>
      (2 * (Real.log (N : ℝ) : ℂ) * ((Real.log (max t 1) : ℝ) : ℂ)) * e (β * t)) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_log_max)).mul hE
  have hC : Continuous (fun t : ℝ => ((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t)) :=
    ((Complex.continuous_ofReal.comp continuous_log_max).pow 2).mul hE
  have hsplit : (∫ t in (2 : ℝ)..(N : ℝ),
      ((Real.log (N : ℝ) : ℂ) ^ 2 * e (β * t))
        - ((2 * (Real.log (N : ℝ) : ℂ) * ((Real.log (max t 1) : ℝ) : ℂ)) * e (β * t))
        + (((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t)))
      = (∫ t in (2 : ℝ)..(N : ℝ), (Real.log (N : ℝ) : ℂ) ^ 2 * e (β * t))
        - (∫ t in (2 : ℝ)..(N : ℝ),
            (2 * (Real.log (N : ℝ) : ℂ) * ((Real.log (max t 1) : ℝ) : ℂ)) * e (β * t))
        + ∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t) := by
    have hfull : (fun t : ℝ => ((Real.log (N : ℝ) : ℂ) ^ 2 * e (β * t))
          - ((2 * (Real.log (N : ℝ) : ℂ) * ((Real.log (max t 1) : ℝ) : ℂ)) * e (β * t))
          + (((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t)))
        = ((fun t : ℝ => (Real.log (N : ℝ) : ℂ) ^ 2 * e (β * t))
            - fun t : ℝ => (2 * (Real.log (N : ℝ) : ℂ) * ((Real.log (max t 1) : ℝ) : ℂ)) * e (β * t))
          + fun t : ℝ => ((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t) := by
      funext t
      simp only [Pi.add_apply, Pi.sub_apply]
    rw [hfull]
    change (∫ t in (2 : ℝ)..(N : ℝ),
        ((fun t : ℝ => (Real.log (N : ℝ) : ℂ) ^ 2 * e (β * t))
          - fun t : ℝ => (2 * (Real.log (N : ℝ) : ℂ)
            * ((Real.log (max t 1) : ℝ) : ℂ)) * e (β * t)) t
        + ((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t)) = _
    have hadd := intervalIntegral.integral_add (μ := volume)
      ((hA.sub hB).intervalIntegrable (2 : ℝ) (N : ℝ)) (hC.intervalIntegrable (2 : ℝ) (N : ℝ))
    have hsub := intervalIntegral.integral_sub (μ := volume)
      (hA.intervalIntegrable (2 : ℝ) (N : ℝ)) (hB.intervalIntegrable (2 : ℝ) (N : ℝ))
    rw [hadd]
    change ((∫ t in (2 : ℝ)..(N : ℝ), (Real.log (N : ℝ) : ℂ) ^ 2 * e (β * t)
        - (2 * (Real.log (N : ℝ) : ℂ) * ((Real.log (max t 1) : ℝ) : ℂ)) * e (β * t))
      + ∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t)) = _
    rw [hsub]
  rw [hsplit]
  have hAmul : (∫ t in (2 : ℝ)..(N : ℝ), (Real.log (N : ℝ) : ℂ) ^ 2 * e (β * t))
      = (Real.log (N : ℝ) : ℂ) ^ 2 * ∫ t in (2 : ℝ)..(N : ℝ), e (β * t) := by
    rw [intervalIntegral.integral_const_mul]
  have hBmul : (∫ t in (2 : ℝ)..(N : ℝ),
      (2 * (Real.log (N : ℝ) : ℂ) * ((Real.log (max t 1) : ℝ) : ℂ)) * e (β * t))
      = (2 * (Real.log (N : ℝ) : ℂ))
        * ∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (max t 1) : ℝ) : ℂ) * e (β * t) := by
    have hre : (fun t : ℝ =>
        (2 * (Real.log (N : ℝ) : ℂ) * ((Real.log (max t 1) : ℝ) : ℂ)) * e (β * t))
        = fun t : ℝ => (2 * (Real.log (N : ℝ) : ℂ))
          * (((Real.log (max t 1) : ℝ) : ℂ) * e (β * t)) := by
      funext t; ring
    rw [hre, intervalIntegral.integral_const_mul]
  rw [hAmul, hBmul]

/-- Continuity of `Φ₂(β)` for `N ≥ 2`. -/
lemma continuous_Phi_two (N : ℕ) (hN : 2 ≤ N) : Continuous (fun β : ℝ => Phi N 2 β) := by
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
  have huncurry2 : Continuous (Function.uncurry
      (fun (β : ℝ) (t : ℝ) => ((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t))) := by
    have hlog : Continuous (fun t : ℝ => ((Real.log (max t 1) : ℝ) : ℂ) ^ 2) :=
      (Complex.continuous_ofReal.comp continuous_log_max).pow 2
    unfold Function.uncurry e
    exact (hlog.comp continuous_snd).mul (by fun_prop)
  have h3 : Continuous (fun β : ℝ => ∫ t in (2 : ℝ)..(N : ℝ),
      ((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t)) := by
    simpa using intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume) huncurry2 (2 : ℝ) (N : ℝ)
  have hrepr : (fun β : ℝ => Phi N 2 β)
      = fun β => ((Real.log (N : ℝ) : ℂ) ^ 2 * (∫ t in (2 : ℝ)..(N : ℝ), e (β * t)))
        - (2 * (Real.log (N : ℝ) : ℂ))
          * (∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (max t 1) : ℝ) : ℂ) * e (β * t))
        + (∫ t in (2 : ℝ)..(N : ℝ), ((Real.log (max t 1) : ℝ) : ℂ) ^ 2 * e (β * t)) := by
    funext β
    exact Phi_two_eq_log_split N hN β
  rw [hrepr]
  exact ((continuous_const.mul h1).sub (continuous_const.mul h2)).add h3

/-- `2Δ_q ≤ 2P/N`. -/
lemma two_paramDelta_le (N q : ℕ) (hN : 0 < N) (hq : 1 ≤ q) :
    2 * paramDelta N q ≤ 2 * paramP N / (N : ℝ) := by
  have hΔ : paramDelta N q = paramP N / ((q : ℝ) * (N : ℝ)) := by
    unfold paramDelta paramQ arcScale paramP
    field_simp
  rw [hΔ]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : (N : ℝ) ≤ (q : ℝ) * (N : ℝ) := by nlinarith
  have hdiv : paramP N / ((q : ℝ) * (N : ℝ)) ≤ paramP N / (N : ℝ) :=
    div_le_div_of_nonneg_left (paramP_pos N).le hNpos hden
  have h2 : 2 * (paramP N / ((q : ℝ) * (N : ℝ))) ≤ 2 * (paramP N / (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hdiv (by norm_num)
  have hright : 2 * (paramP N / (N : ℝ)) = 2 * paramP N / (N : ℝ) := by ring
  linarith [h2, hright]

/-- `∫_{−Δ_q}^{Δ_q} ‖v‖ ≤ K₀`. -/
lemma integral_norm_v_paramDelta_le (N q : ℕ) (hN : 0 < N) (hq : 1 ≤ q)
    (hqP : (q : ℝ) ≤ paramP N) :
    (∫ β in (-(paramDelta N q))..(paramDelta N q), ‖v N β‖) ≤ K0 N := by
  have hΔ : 0 < paramDelta N q := paramDelta_pos N q hN (by omega)
  have hΔN := one_le_paramDelta_mul_N N q hN hq hqP
  have hlog := log_paramDelta_mul_N_le N q hN hq hqP
  have hint := integral_norm_v_le N hN (paramDelta N q) hΔ hΔN
  unfold K0 at hint ⊢
  have hcoef : 0 ≤ (2 : ℝ) / Real.pi := by positivity
  linarith [mul_le_mul_of_nonneg_left hlog hcoef]

/-- `(# filtered arcs) + 1 ≤ 8 P²`. -/
lemma card_filter_add_one_le (N : ℕ) :
    ((((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ) + 1)
      ≤ 8 * (paramP N) ^ 2 := by
  have hsub : (majorArcIndex N).filter (fun p => 1 ≤ p.2) ⊆ majorArcIndex N :=
    Finset.filter_subset _ _
  have hcard : ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card ≤ (majorArcIndex N).card :=
    Finset.card_le_card hsub
  have h3 : (majorArcIndex N).card ≤ (Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) :=
    card_majorArcIndex_le N
  have h4 : ((((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ) + 1)
      ≤ (((Nat.floor (paramP N) + 1) * (Nat.floor (paramP N) + 1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (le_trans hcard h3) 1
  exact le_trans h4 (floorP_sq_add_one_le N)

/-- `‖∫ f‖ ≤ C · (b − a)` when `‖f‖ ≤ C` on the interval. -/
lemma norm_integral_le_const (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ) (hf : Continuous f)
    (C : ℝ) (hpoint : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * (b - a) := by
  have hmono : (∫ x in a..b, ‖f x‖) ≤ ∫ x in a..b, C := by
    apply intervalIntegral.integral_mono_on hab
    · exact hf.norm.intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
    · intro x hx
      exact hpoint x hx
  have hconst : (∫ x in a..b, C) = C * (b - a) := by
    rw [intervalIntegral.integral_const]
    ring
  calc ‖∫ x in a..b, f x‖ ≤ ∫ x in a..b, ‖f x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ x in a..b, C := hmono
    _ = C * (b - a) := hconst

set_option maxHeartbeats 1600000 in
/-- On every major arc, `‖E_F‖ ≤ Mg` for large `N`. -/
lemma EF_le_Mg_on_major :
    ∃ e₁ e₂ e₃ K : ℝ, (0 < e₁ ∧ 0 < e₂ ∧ 0 < e₃ ∧ 0 < K) ∧ ∃ N_abs : ℕ,
      ∀ N : ℕ, N_abs ≤ N → 2 * paramP N * paramP N ≤ (N : ℝ) →
        (∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          ∀ β : ℝ, |β| ≤ paramDelta N p.1 → ‖EF N p.1 p.2 β‖ ≤ Mg N e₁ e₂ e₃ K)
        ∧ (∀ β : ℝ, |β| ≤ paramDelta N 1 → ‖EF N 1 0 β‖ ≤ Mg N e₁ e₂ e₃ K) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, K₂, hK₂, q₁, N₀, hVK⟩ := EF_bound_decay
  obtain ⟨d₁, hd₁, d₂, hd₂, C, hC, M₀, hSW₀⟩ := EF_bound_SW (max q₁ 1) (le_max_right q₁ 1)
  have hVK' : ∀ (q : ℕ), 1 ≤ q → q ≠ q₁ → ∀ N : ℕ, N₀ ≤ N → (q : ℝ) ≤ arcCutoff N →
      ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
        ‖EF N q a β‖ ≤ (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) / eulerPhi q
            + Real.sqrt (q : ℝ) * (K₂ * (((N : ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N : ℝ) + 1)
                  * (1 + 4 * Real.pi * (N : ℝ) * |β|))
                + 2 * K₂ * ((q : ℝ) + 1) * Real.log (N : ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N : ℝ) := by
    intro q hq hqne N hN hqP a ha β hβ hβ2
    have h := hVK q hq hqne N hN hqP a ha β hβ hβ2
    calc ‖EF N q a β‖
        ≤ (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) / eulerPhi q
            + Real.sqrt (q : ℝ) * (K₂ * ((N : ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N : ℝ) + 1)
                  * (1 + 4 * Real.pi * (N : ℝ) * |β|)
                + 2 * K₂ * ((q : ℝ) + 1) * Real.log (N : ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N : ℝ) := h
      _ = (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) / eulerPhi q
            + Real.sqrt (q : ℝ) * (K₂ * (((N : ℝ) * Real.exp (-c₂ * gMinus N) + Real.sqrt (N : ℝ) + 1)
                  * (1 + 4 * Real.pi * (N : ℝ) * |β|))
                + 2 * K₂ * ((q : ℝ) + 1) * Real.log (N : ℝ))
            + (2 * arcCutoff N + 2) * Real.log (N : ℝ) := by ring
  set e₁ : ℝ := min c₁ d₁
  set e₂ : ℝ := min c₂ d₂
  set e₃ : ℝ := d₂
  set K : ℝ := 2 * max (max K₂ C) 1 + 2
  have he₁pos : 0 < e₁ := lt_min hc₁ hd₁
  have he₂pos : 0 < e₂ := lt_min hc₂ hd₂
  have he₃pos : 0 < e₃ := hd₂
  have hKpos : 0 < K := by
    have h1 : (0 : ℝ) ≤ max (max K₂ C) 1 := le_trans (by norm_num) (le_max_right _ _)
    linarith
  have hK0 : 0 ≤ K := hKpos.le
  have hKgeK₂ : K₂ ≤ K := by
    have : K₂ ≤ max (max K₂ C) 1 := le_trans (le_max_left K₂ C) (le_max_left _ _)
    linarith
  have hKgeC : C ≤ K := by
    have : C ≤ max (max K₂ C) 1 := le_trans (le_max_right K₂ C) (le_max_left _ _)
    linarith
  have hK₂0 : 0 ≤ K₂ := hK₂.le
  have hC0 : 0 ≤ C := hC.le
  have he₁VK : e₁ ≤ c₁ := min_le_left _ _
  have he₂ : e₂ ≤ c₂ := min_le_left _ _
  have he₁SW : e₁ ≤ d₁ := min_le_right _ _
  have he₃ : e₃ ≤ d₂ := le_refl _
  obtain ⟨Na, hNa⟩ := Filter.eventually_atTop.mp (eventually_const_le_log_sq (max q₁ 1))
  obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.mp (eventually_const_le_arcCutoff (max q₁ 1))
  refine ⟨e₁, e₂, e₃, K, ⟨he₁pos, he₂pos, he₃pos, hKpos⟩,
    max (max (max N₀ M₀) 100) (max Na Nb) + 1, ?_⟩
  intro N hN hstrict
  have hN₀ : N₀ ≤ N := by omega
  have hM₀ : M₀ ≤ N := by omega
  have hN100 : 100 ≤ N := by omega
  have hNa' : (((max q₁ 1 : ℕ) : ℝ)) ≤ (Real.log (N : ℝ)) ^ (2 : ℝ) := hNa N (by omega)
  have hNb' : (((max q₁ 1 : ℕ) : ℝ)) ≤ arcCutoff N := hNb N (by omega)
  have hper : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      ∀ β : ℝ, |β| ≤ paramDelta N p.1 → ‖EF N p.1 p.2 β‖ ≤ Mg N e₁ e₂ e₃ K := by
    intro p hp β hβ
    rw [Finset.mem_filter] at hp
    obtain ⟨hpIdx, _⟩ := hp
    obtain ⟨hq1, hqFloor, _, ha_cop⟩ := mem_majorArcIndex.mp hpIdx
    have hPpos : 0 < paramP N := paramP_pos N
    have hqP : (p.1 : ℝ) ≤ arcCutoff N := by
      have h1 : (p.1 : ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast hqFloor
      have h2 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le hPpos.le
      have h3 : paramP N = arcCutoff N := rfl
      linarith
    by_cases hq₁ : p.1 = q₁
    · have hqmax : max q₁ 1 = p.1 := by omega
      have hcop : Nat.Coprime p.2 (max q₁ 1) := by rw [hqmax]; exact ha_cop
      exact EF_arc_le_Mg_SW (e₂ := e₂) N p.1 p.2 (q₁ := max q₁ 1) (N_abs := M₀) hSW₀ hK0 hKgeC hC0
        he₁SW he₃ hN100 (le_max_right q₁ 1) (by rw [hqmax])
        (by rw [hqmax]; exact hqP) hNa' hcop hstrict hM₀ β hβ
    · exact EF_arc_le_Mg_VK (N := N) (q := p.1) (a := p.2) (q₁ := q₁) (N_abs := N₀) hVK' hK0 hKgeK₂ hK₂0
        he₁VK he₂ hN100 hq1 hq₁ hqP ha_cop hstrict hN₀ β hβ
  have hcop1 : Nat.Coprime 0 1 := by decide
  have hqP1 : (1 : ℝ) ≤ arcCutoff N := by
    have hPge : (1 : ℝ) ≤ paramP N := paramP_ge_one N
    simpa [paramP] using hPge
  have hzero : ∀ β : ℝ, |β| ≤ paramDelta N 1 → ‖EF N 1 0 β‖ ≤ Mg N e₁ e₂ e₃ K := by
    intro β hβ
    by_cases hq₁ : 1 = q₁
    · have hqmax : max q₁ 1 = 1 := by omega
      have hcop : Nat.Coprime 0 (max q₁ 1) := by rw [hqmax]; exact hcop1
      exact EF_arc_le_Mg_SW (e₂ := e₂) N 1 0 (q₁ := max q₁ 1) (N_abs := M₀) hSW₀ hK0 hKgeC hC0
        he₁SW he₃ hN100 (le_max_right q₁ 1) (by rw [hqmax])
        (by simpa [hqmax] using hqP1) (by simpa [hqmax] using hNa') hcop hstrict hM₀ β hβ
    · exact EF_arc_le_Mg_VK (N := N) (q := 1) (a := 0) (q₁ := q₁) (N_abs := N₀) hVK' hK0 hKgeK₂ hK₂0
        he₁VK he₂ hN100 (by norm_num) hq₁ (by simpa using hqP1) hcop1 hstrict hN₀ β hβ
  exact ⟨hper, hzero⟩

/-- A local square-root refinement of the kernel L¹ bound. -/
lemma integral_norm_v_le_sqrt (N : ℕ) (hN : 0 < N) (Δ : ℝ) (hΔ : 0 < Δ) :
    (∫ β in (-Δ)..Δ, ‖v N β‖) ≤ 6 * Real.sqrt (Δ * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hx : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hcontv : Continuous (fun β : ℝ => ‖v N β‖) := (continuous_v N).norm
  have hsym : (∫ β in (-Δ)..0, ‖v N β‖) = ∫ β in (0 : ℝ)..Δ, ‖v N β‖ := by
    have h1 : (∫ β in (-Δ)..0, ‖v N β‖) = ∫ β in (-Δ)..(-0), ‖v N β‖ := by rw [neg_zero]
    rw [h1, ← intervalIntegral.integral_comp_neg]
    apply intervalIntegral.integral_congr
    intro x _
    exact norm_v_neg N x
  have hhalf : (∫ β in (0 : ℝ)..Δ, ‖v N β‖) ≤ 3 * Real.sqrt (Δ * (N : ℝ)) := by
    by_cases hΔx : Δ ≤ 1 / (N : ℝ)
    · have hmono := intervalIntegral.integral_mono_on hΔ.le
        (hcontv.intervalIntegrable _ _)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (N : ℝ)) volume 0 Δ)
        (fun x _ => norm_v_le_N N x)
      have hconst : (∫ _x in (0 : ℝ)..Δ, (N : ℝ)) = (N : ℝ) * Δ := by
        rw [intervalIntegral.integral_const]
        ring
      rw [hconst] at hmono
      have hxle : Δ * (N : ℝ) ≤ 1 := by
        have := (le_div_iff₀ hNpos).mp hΔx
        nlinarith
      have hxnonneg : 0 ≤ Δ * (N : ℝ) := mul_nonneg hΔ.le hNpos.le
      have hsqrt := Real.sqrt_nonneg (Δ * (N : ℝ))
      have hsq := Real.sq_sqrt hxnonneg
      nlinarith
    · have hxΔ : (1 : ℝ) / (N : ℝ) ≤ Δ := le_of_lt (lt_of_not_ge hΔx)
      have hΔN : 1 ≤ Δ * (N : ℝ) := by
        rw [div_le_iff₀ hNpos] at hxΔ
        nlinarith
      have hsplit : (∫ β in (0 : ℝ)..Δ, ‖v N β‖)
          = (∫ β in (0 : ℝ)..(1 / (N : ℝ)), ‖v N β‖)
            + ∫ β in (1 / (N : ℝ))..Δ, ‖v N β‖ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcontv.intervalIntegrable _ _) (hcontv.intervalIntegrable _ _)]
      rw [hsplit]
      have h1 := integral_norm_v_first N hN
      have h2 := integral_norm_v_second N hN Δ hΔ hΔN
      have hxnonneg : 0 ≤ Δ * (N : ℝ) := mul_nonneg hΔ.le hNpos.le
      have hlog := Real.log_le_rpow_div hxnonneg (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at hlog
      norm_num [div_eq_mul_inv] at hlog
      rw [← Real.sqrt_mul hΔ.le] at hlog
      have hpi : (1 : ℝ) / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos]
        exact le_trans (by norm_num) Real.pi_gt_three.le
      have hsqrt1 : 1 ≤ Real.sqrt (Δ * (N : ℝ)) := by
        have hsq := Real.sq_sqrt hxnonneg
        have hs := Real.sqrt_nonneg (Δ * (N : ℝ))
        nlinarith
      have hlog' : (1 / Real.pi) * Real.log (Δ * (N : ℝ))
          ≤ 2 * Real.sqrt (Δ * (N : ℝ)) := by
        calc
          _ ≤ (1 / Real.pi) * (2 * Real.sqrt (Δ * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hlog) (by positivity)
          _ ≤ 1 * (2 * Real.sqrt (Δ * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right hpi (by positivity)
          _ = _ := one_mul _
      nlinarith [h1, h2, hlog', hsqrt1]
  calc
    (∫ β in (-Δ)..Δ, ‖v N β‖)
        = (∫ β in (-Δ)..0, ‖v N β‖) + ∫ β in (0 : ℝ)..Δ, ‖v N β‖ := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            (hcontv.intervalIntegrable _ _) (hcontv.intervalIntegrable _ _)]
    _ = 2 * ∫ β in (0 : ℝ)..Δ, ‖v N β‖ := by rw [hsym]; ring
    _ ≤ 2 * (3 * Real.sqrt (Δ * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hhalf (by norm_num)
    _ = 6 * Real.sqrt (Δ * (N : ℝ)) := by ring

/-- Norm of the first logarithmic kernel after division by `L²`. -/
lemma norm_Phi_one_div_log_sq_le (N : ℕ) (hN : 2 ≤ N) (β : ℝ) :
    ‖Phi N 1 β / (logN N : ℂ) ^ 2‖ ≤ (N : ℝ) / (logN N) ^ 2 := by
  have hL : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (Phi_one_norm_le_N N hN β) (sq_nonneg _)

/-- Summation over the major arcs, with the `q = 1` arc written separately. -/
lemma norm_majorArc_sum_le (N : ℕ) (g : ℕ → ℕ → ℂ) (C : ℝ)
    (hg : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), ‖g p.1 p.2‖ ≤ C)
    (hz : ‖g 1 0‖ ≤ C) :
    ‖(∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
        e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) * g p.1 p.2) + g 1 0‖
      ≤ (((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ) * C + C := by
  have hsum : ‖∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) * g p.1 p.2‖
      ≤ ((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card * C := by
    calc
      _ ≤ ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          ‖e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) * g p.1 p.2‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), C := by
        apply Finset.sum_le_sum
        intro p hp
        rw [norm_mul, e_norm, one_mul]
        exact hg p hp
      _ = _ := by simp [nsmul_eq_mul]
  exact (norm_add_le _ _).trans (add_le_add hsum hz)

/-- Arcwise bound for `(μ/φ)·E_F·Φ₁/L²`. -/
lemma norm_integral_termEFPhi_le (N q a : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q)
    (M : ℝ) (hM : 0 ≤ M) (hEF : ∀ β : ℝ, |β| ≤ paramDelta N q → ‖EF N q a β‖ ≤ M) :
    ‖∫ β in (-(paramDelta N q))..(paramDelta N q), termEFPhi N q a β‖
      ≤ 2 * paramP N * M / (logN N) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hΔ : 0 < paramDelta N q := paramDelta_pos N q (by omega) (by omega)
  have hab : -(paramDelta N q) ≤ paramDelta N q := by linarith
  have hpoint : ∀ β ∈ Set.Icc (-(paramDelta N q)) (paramDelta N q),
      ‖termEFPhi N q a β‖ ≤ M * ((N : ℝ) / (logN N) ^ 2) := by
    intro β hβ
    have hβabs : |β| ≤ paramDelta N q := abs_le.mpr hβ
    unfold termEFPhi
    rw [norm_mul, norm_mul, norm_mul, e_norm, mul_one]
    calc
      ‖muOverPhi q‖ * (‖EF N q a β‖ * ‖Phi N 1 β / (logN N : ℂ) ^ 2‖)
          ≤ 1 * (M * ((N : ℝ) / (logN N) ^ 2)) := by
            gcongr
            · exact muOverPhi_norm_le_one q
            · exact hEF β hβabs
            · exact norm_Phi_one_div_log_sq_le N hN β
      _ = _ := one_mul _
  have hint := norm_integral_le_const (-(paramDelta N q)) (paramDelta N q) hab
    (termEFPhi N q a) (continuous_termEFPhi N q a hN)
    (M * ((N : ℝ) / (logN N) ^ 2)) hpoint
  have hlen : paramDelta N q - -(paramDelta N q) = 2 * paramDelta N q := by ring
  rw [hlen] at hint
  have htwo := two_paramDelta_le N q (by omega) hq
  calc
    _ ≤ (M * ((N : ℝ) / (logN N) ^ 2)) * (2 * paramDelta N q) := hint
    _ ≤ (M * ((N : ℝ) / (logN N) ^ 2)) * (2 * paramP N / (N : ℝ)) := by
      gcongr
    _ = 2 * paramP N * M / (logN N) ^ 2 := by field_simp

/-- Arcwise bound for `(μ/φ)·v·R_S`. -/
lemma norm_integral_termVRS_le (N q a : ℕ) (hN : 3 ≤ N) (hq : 1 ≤ q) :
    ‖∫ β in (-(paramDelta N q))..(paramDelta N q), termVRS N q a β‖
      ≤ 24 * (N : ℝ) * Real.sqrt (paramP N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hΔ : 0 < paramDelta N q := paramDelta_pos N q (by omega) (by omega)
  have hab : -(paramDelta N q) ≤ paramDelta N q := by linarith
  have hcont : Continuous (fun β => ‖v N β * RS N q a β * e (-(N : ℝ) * β)‖) :=
    (((continuous_v N).mul (continuous_RS N q a (by omega))).mul (by unfold e; fun_prop)).norm
  have hpoint : ∀ β ∈ Set.Icc (-(paramDelta N q)) (paramDelta N q),
      ‖v N β * RS N q a β * e (-(N : ℝ) * β)‖ ≤ (4 * (N : ℝ)) * ‖v N β‖ := by
    intro β _
    rw [norm_mul, norm_mul, e_norm, mul_one]
    calc
      ‖v N β‖ * ‖RS N q a β‖ ≤ ‖v N β‖ * (4 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (RS_norm_le N q a hN β) (norm_nonneg _)
      _ = _ := by ring
  have hcontConst : Continuous (fun β : ℝ => (4 * (N : ℝ)) * ‖v N β‖) :=
    continuous_const.mul (continuous_v N).norm
  have hmono :
      (∫ β in (-(paramDelta N q))..(paramDelta N q),
        ‖v N β * RS N q a β * e (-(N : ℝ) * β)‖)
        ≤ ∫ β in (-(paramDelta N q))..(paramDelta N q),
          (4 * (N : ℝ)) * ‖v N β‖ :=
    intervalIntegral.integral_mono_on hab
      (hcont.intervalIntegrable _ _)
      (hcontConst.intervalIntegrable _ _) hpoint
  have hconst : (∫ β in (-(paramDelta N q))..(paramDelta N q),
      (4 * (N : ℝ)) * ‖v N β‖) = (4 * (N : ℝ)) * ∫ β in (-(paramDelta N q))..(paramDelta N q), ‖v N β‖ := by
    rw [intervalIntegral.integral_const_mul]
  have hΔP : paramDelta N q ≤ paramP N / (N : ℝ) := by
    have h := two_paramDelta_le N q (by omega) hq
    have h' := div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)
    calc
      paramDelta N q = (2 * paramDelta N q) / 2 := by ring
      _ ≤ (2 * paramP N / (N : ℝ)) / 2 := h'
      _ = paramP N / (N : ℝ) := by ring
  have hsqrt : Real.sqrt (paramDelta N q * (N : ℝ)) ≤ Real.sqrt (paramP N) := by
    apply Real.sqrt_le_sqrt
    exact (le_div_iff₀ hNpos).mp hΔP
  unfold termVRS
  calc
    ‖∫ β in (-(paramDelta N q))..(paramDelta N q),
        muOverPhi q * (v N β * RS N q a β * e (-(N : ℝ) * β))‖
        ≤ ∫ β in (-(paramDelta N q))..(paramDelta N q),
          ‖muOverPhi q * (v N β * RS N q a β * e (-(N : ℝ) * β))‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ β in (-(paramDelta N q))..(paramDelta N q),
          ‖v N β * RS N q a β * e (-(N : ℝ) * β)‖ := by
      apply intervalIntegral.integral_mono_on hab
      · exact ((continuous_const.mul (((continuous_v N).mul (continuous_RS N q a (by omega))).mul
          (by unfold e; fun_prop))).norm).intervalIntegrable _ _
      · exact hcont.intervalIntegrable _ _
      · intro β _
        rw [norm_mul]
        simpa only [mul_assoc, one_mul] using mul_le_mul_of_nonneg_right (muOverPhi_norm_le_one q)
          (norm_nonneg (v N β * RS N q a β * e (-(N : ℝ) * β)))
    _ ≤ (4 * (N : ℝ)) * ∫ β in (-(paramDelta N q))..(paramDelta N q), ‖v N β‖ := by
      rw [← hconst]
      exact hmono
    _ ≤ (4 * (N : ℝ)) * (6 * Real.sqrt (paramDelta N q * (N : ℝ))) := by
      gcongr
      exact integral_norm_v_le_sqrt N (by omega) (paramDelta N q) hΔ
    _ ≤ 24 * (N : ℝ) * Real.sqrt (paramP N) := by
      nlinarith [mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 4 * (N : ℝ))]

/-- Arcwise bound for `E_F·R_S`. -/
lemma norm_integral_termEFRS_le (N q a : ℕ) (hN : 3 ≤ N) (hq : 1 ≤ q)
    (M : ℝ) (hM : 0 ≤ M) (hEF : ∀ β : ℝ, |β| ≤ paramDelta N q → ‖EF N q a β‖ ≤ M) :
    ‖∫ β in (-(paramDelta N q))..(paramDelta N q), termEFRS N q a β‖
      ≤ 8 * paramP N * M := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hΔ : 0 < paramDelta N q := paramDelta_pos N q (by omega) (by omega)
  have hab : -(paramDelta N q) ≤ paramDelta N q := by linarith
  have hpoint : ∀ β ∈ Set.Icc (-(paramDelta N q)) (paramDelta N q),
      ‖termEFRS N q a β‖ ≤ M * (4 * (N : ℝ)) := by
    intro β hβ
    have hβabs : |β| ≤ paramDelta N q := abs_le.mpr hβ
    unfold termEFRS
    rw [norm_mul, norm_mul, e_norm, mul_one]
    exact mul_le_mul (hEF β hβabs) (RS_norm_le N q a (by omega) β) (norm_nonneg _) hM
  have hint := norm_integral_le_const (-(paramDelta N q)) (paramDelta N q) hab
    (termEFRS N q a) (continuous_termEFRS N q a (by omega)) (M * (4 * (N : ℝ))) hpoint
  have hlen : paramDelta N q - -(paramDelta N q) = 2 * paramDelta N q := by ring
  rw [hlen] at hint
  have htwo := two_paramDelta_le N q (by omega) hq
  calc
    _ ≤ (M * (4 * (N : ℝ))) * (2 * paramDelta N q) := hint
    _ ≤ (M * (4 * (N : ℝ))) * (2 * paramP N / (N : ℝ)) := by gcongr
    _ = 8 * paramP N * M := by field_simp <;> ring

/-- The second-order prime-sum error already contains the whole of `R_S`. -/
lemma RS_eq_ES0_sub_EF_div (N q a : ℕ) (β : ℝ) (hN : 1 < N) :
    RS N q a β = ES0 N q a β - EF N q a β / (logN N : ℂ) := by
  have hweight := weight_decomposition_identity N ((a : ℝ) / (q : ℝ) + β) hN
  have hF := F_major_arc_expansion N q a β
  have hS := S0_major_arc_expansion N q a β
  have hL : (logN N : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos (by exact_mod_cast hN :
      (1 : ℝ) < (N : ℝ))))
  have hES : ES N ((a : ℝ) / (q : ℝ) + β) =
      S0 N ((a : ℝ) / (q : ℝ) + β)
        - F N ((a : ℝ) / (q : ℝ) + β) / (logN N : ℂ) := by
    rw [hweight]
    ring
  unfold RS
  rw [hES, hF, hS]
  unfold ES0
  field_simp [hL]
  ring

/-- Exact location of the missing third-order prime-sum estimate. -/
lemma RS_remainder_eq_ES0_sub_EF_div_sub_Phi2 (N q a : ℕ) (β : ℝ) (hN : 1 < N) :
    RS_remainder N q a β =
      ES0 N q a β - EF N q a β / (logN N : ℂ)
        - muOverPhi q * (Phi N 2 β / (logN N : ℂ) ^ 3) := by
  unfold RS_remainder
  rw [RS_eq_ES0_sub_EF_div N q a β hN]
  unfold muOverPhi
  ring

lemma card_noncoprime_primes_le (N q : ℕ) (hq : 0 < q) (hqN : q ≤ N) :
    ((((Finset.range (N + 1)).filter (fun p => p.Prime)).filter
      (fun p => ¬ Nat.Coprime p q)).card : ℝ) ≤ (q : ℝ) := by
  have hsub : ((Finset.range (N + 1)).filter (fun p => p.Prime)).filter
      (fun p => ¬ Nat.Coprime p q) ⊆ Finset.range (q + 1) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨_, hprime⟩, hnc⟩ := hp
    have hpqdvd : p ∣ q := by
      by_contra hnot
      exact hnc (hprime.coprime_iff_not_dvd.mpr hnot)
    have hpq : p ≤ q := Nat.le_of_dvd hq hpqdvd
    rw [Finset.mem_range]
    omega
  have hone : (1 : ℕ) ∉ ((Finset.range (N + 1)).filter (fun p => p.Prime)).filter
      (fun p => ¬ Nat.Coprime p q) := by
    intro h
    rw [Finset.mem_filter, Finset.mem_filter] at h
    exact Nat.not_prime_one h.1.2
  have hsub' : ((Finset.range (N + 1)).filter (fun p => p.Prime)).filter
      (fun p => ¬ Nat.Coprime p q) ⊆ (Finset.range (q + 1)).erase 1 := by
    intro p hp
    rw [Finset.mem_erase]
    exact ⟨by rintro rfl; exact hone hp, hsub hp⟩
  have hcard := Finset.card_le_card hsub'
  rw [Finset.card_erase_of_mem (by simp; omega), Finset.card_range] at hcard
  exact_mod_cast hcard

lemma charRemainder0_norm_le (N q a : ℕ) (β : ℝ) (hq : 0 < q) (hqN : q ≤ N) :
    ‖charRemainder0 N q a β‖ ≤ (q : ℝ) := by
  unfold charRemainder0
  calc
    _ ≤ ∑ p ∈ ((Finset.range (N + 1)).filter (fun p => p.Prime)).filter
          (fun p => ¬ Nat.Coprime p q), (1 : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      exact Finset.sum_le_sum (fun p _ => by simp [norm_mul, e_norm])
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact card_noncoprime_primes_le N q hq hqN

lemma noncoprime_prime_exp_norm_le (N q : ℕ) (β : ℝ) (hq : 0 < q) (hqN : q ≤ N) :
    ‖∑ p ∈ ((Finset.range (N + 1)).filter (fun p => p.Prime)).filter
        (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ))‖ ≤ (q : ℝ) := by
  calc
    _ ≤ ∑ p ∈ ((Finset.range (N + 1)).filter (fun p => p.Prime)).filter
          (fun p => ¬ Nat.Coprime p q), (1 : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      exact Finset.sum_le_sum (fun p _ => by rw [e_norm])
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact card_noncoprime_primes_le N q hq hqN

lemma Tchi0_principal_eq_sum_coprime (N q : ℕ) (β : ℝ) (hq : 0 < q) :
    Tchi0 N q (principalCharLabel q) β =
      ∑ p ∈ ((Finset.range (N + 1)).filter (fun p => p.Prime)).filter
        (fun p => Nat.Coprime p q), e (β * (p : ℝ)) := by
  unfold Tchi0
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_filter] at hp
  rw [chiValue_principal q p hq, trivial_char_eq_indicator, if_pos hp.2, one_mul]

lemma Tchi0_principal_norm_le (N q : ℕ) (β : ℝ) (hq : 0 < q) (hqN : q ≤ N)
    (C : ℝ) (hC : 0 ≤ C)
    (hprime : ‖(∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
      e (β * (p : ℝ))) - (v N β / logN N + Phi N 1 β / (logN N)^2
        + Phi N 2 β / (logN N)^3)‖ ≤ C * (N : ℝ) / (logN N)^4) :
    ‖Tchi0 N q (principalCharLabel q) β‖ ≤
      ‖v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3‖
        + C * (N : ℝ) / (logN N)^4 + (q : ℝ) := by
  let P := (Finset.range (N + 1)).filter (fun p => p.Prime)
  have hsplit : (∑ p ∈ P, e (β * (p : ℝ))) =
      (∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ))) +
        ∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not P (fun p => Nat.Coprime p q)]
  have hnp := noncoprime_prime_exp_norm_le N q β hq hqN
  have hmain : (∑ p ∈ P, e (β * (p : ℝ))) -
      (∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ))) =
        ∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ)) := by
    rw [hsplit]
    abel
  rw [Tchi0_principal_eq_sum_coprime N q β hq]
  have htri := norm_add_le
    ((∑ p ∈ P, e (β * (p : ℝ))) -
      (∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ))))
    (∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ)))
  have hid : (∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ))) +
      (∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ))) =
      (∑ p ∈ P, e (β * (p : ℝ))) := by rw [hsplit]; abel
  have htri2 := norm_sub_le (∑ p ∈ P, e (β * (p : ℝ)))
    (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)
  have hmainnn : 0 ≤ ‖v N β / logN N + Phi N 1 β / (logN N)^2
      + Phi N 2 β / (logN N)^3‖ := norm_nonneg _
  have hsumle : ‖∑ p ∈ P, e (β * (p : ℝ))‖ ≤
      ‖v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3‖
        + C * (N : ℝ) / (logN N)^4 := by
    have hrev : ‖∑ p ∈ P, e (β * (p : ℝ))‖ ≤
        ‖(∑ p ∈ P, e (β * (p : ℝ))) -
          (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)‖
        + ‖v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3‖ := by
      have ht := norm_add_le ((∑ p ∈ P, e (β * (p : ℝ))) -
        (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3))
        (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)
      rwa [sub_add_cancel] at ht
    have hadd : ‖(∑ p ∈ P, e (β * (p : ℝ))) -
        (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)‖
        + ‖v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3‖
        ≤ C * (N : ℝ) / (logN N)^4
        + ‖v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3‖ :=
      add_le_add hprime (le_refl _)
    exact hrev.trans (by simpa only [add_comm] using hadd)
  change ‖∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ))‖ ≤ _
  have hcop : ‖∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ))‖ ≤
      ‖∑ p ∈ P, e (β * (p : ℝ))‖ + (q : ℝ) := by
    have ht := norm_add_le (∑ p ∈ P, e (β * (p : ℝ)))
      (-∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ)))
    have heq : (∑ p ∈ P, e (β * (p : ℝ))) +
        (-∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ))) =
        ∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ)) := by
      rw [hsplit]
      abel
    rw [heq, norm_neg] at ht
    exact ht.trans (add_le_add le_rfl hnp)
  exact hcop.trans (add_le_add hsumle (le_refl (q : ℝ)))

lemma Tchi0_principal_sub_main_norm_le (N q : ℕ) (β : ℝ) (hq : 0 < q) (hqN : q ≤ N)
    (C : ℝ) (hC : 0 ≤ C)
    (hprime : ‖(∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
      e (β * (p : ℝ))) - (v N β / logN N + Phi N 1 β / (logN N)^2
        + Phi N 2 β / (logN N)^3)‖ ≤ C * (N : ℝ) / (logN N)^4) :
    ‖Tchi0 N q (principalCharLabel q) β -
        (v N β / logN N + Phi N 1 β / (logN N)^2)‖ ≤
      ‖Phi N 2 β / (logN N)^3‖ + C * (N : ℝ) / (logN N)^4 + (q : ℝ) := by
  let P := (Finset.range (N + 1)).filter (fun p => p.Prime)
  let M := v N β / logN N + Phi N 1 β / (logN N)^2
  have hsplit : (∑ p ∈ P, e (β * (p : ℝ))) =
      (∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ))) +
        ∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not P (fun p => Nat.Coprime p q)]
  have hnp := noncoprime_prime_exp_norm_le N q β hq hqN
  have hid : Tchi0 N q (principalCharLabel q) β - M =
      (((∑ p ∈ P, e (β * (p : ℝ))) - (M + Phi N 2 β / (logN N)^3)) -
        ∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ)))
        + Phi N 2 β / (logN N)^3 := by
    rw [Tchi0_principal_eq_sum_coprime N q β hq]
    change (∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ))) - M = _
    rw [hsplit]
    dsimp [M]
    abel
  rw [hid]
  have htri := norm_add_le
    (((∑ p ∈ P, e (β * (p : ℝ))) - (M + Phi N 2 β / (logN N)^3)) -
      ∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ)))
    (Phi N 2 β / (logN N)^3)
  have htri2 := norm_sub_le
    ((∑ p ∈ P, e (β * (p : ℝ))) - (M + Phi N 2 β / (logN N)^3))
    (∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ)))
  change ‖(∑ p ∈ P, e (β * (p : ℝ))) -
    (M + Phi N 2 β / (logN N)^3)‖ ≤ _ at hprime
  have hbound := htri2.trans (add_le_add hprime le_rfl)
  have hbound2 : ‖((∑ p ∈ P, e (β * (p : ℝ))) - (M + Phi N 2 β / (logN N)^3)) -
      ∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ))‖
      ≤ C * (N : ℝ) / (logN N)^4 + (q : ℝ) := by linarith
  have hbound3 := add_le_add hbound2 (le_refl ‖Phi N 2 β / (logN N)^3‖)
  exact htri.trans (by simpa only [add_comm, add_left_comm, add_assoc] using hbound3)

noncomputable def Tchi0B (c K : ℝ) (N : ℕ) : ℝ :=
  (3 / Real.log 2) *
      (K * (((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
          + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))))
          + Real.sqrt (N : ℝ) + 1)
        + 3 * (paramP N + 1) * Real.log (N : ℝ))
      * (1 + 4 * Real.pi * paramP N)
    + 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2

lemma Tchi0B_mono {c c' K : ℝ} (hc : c' ≤ c)
    (hK0 : 0 ≤ K) (N : ℕ) (hN : 100 ≤ N) :
    Tchi0B c K N ≤ Tchi0B c' K N := by
  have hL : 1 < Real.log (N : ℝ) := one_lt_log_of_ge_100 N hN
  have hg : 0 ≤ (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) := by
    exact div_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg hL.le) _)
  have hE1 : Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) ≤
      Real.exp (-c' * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc) hg
  have hE2 : Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) ≤
      Real.exp (-c' * Real.sqrt (Real.log (N : ℝ))) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hc) (Real.sqrt_nonneg _)
  have hS : (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
      + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
      + Real.sqrt (N : ℝ) + 1 ≤
      (N : ℝ) * Real.exp (-c' * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
      + (N : ℝ) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ)))
      + Real.sqrt (N : ℝ) + 1 := by
    have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_left hE1 hNpos,
      mul_le_mul_of_nonneg_left hE2 hNpos]
  have hS0 : 0 ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
      + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
      + Real.sqrt (N : ℝ) + 1 := by positivity
  have hrem : 0 ≤ 3 * (paramP N + 1) * Real.log (N : ℝ) := by
    have := (paramP_pos N).le
    have := Real.log_nonneg hL.le
    positivity
  have hprod : K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
      + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
      + Real.sqrt (N : ℝ) + 1) + 3 * (paramP N + 1) * Real.log (N : ℝ) ≤
      K * ((N : ℝ) * Real.exp (-c' * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
      + (N : ℝ) * Real.exp (-c' * Real.sqrt (Real.log (N : ℝ)))
      + Real.sqrt (N : ℝ) + 1) + 3 * (paramP N + 1) * Real.log (N : ℝ) :=
    add_le_add (mul_le_mul_of_nonneg_left hS hK0) (le_refl _)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hfac : 0 ≤ 1 + 4 * Real.pi * paramP N :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (paramP_pos N).le)
  unfold Tchi0B
  have h3 := mul_le_mul_of_nonneg_right hprod hfac
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 / Real.log 2)
  simpa only [mul_assoc] using
    add_le_add h4 (le_refl (16 * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2)))

lemma Tchi0B_mono_K {c K K' : ℝ} (hK : K ≤ K') (hK0 : 0 ≤ K) (N : ℕ) :
    Tchi0B c K N ≤ Tchi0B c K' N := by
  let S : ℝ := (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
    + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
    + Real.sqrt (N : ℝ) + 1
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hprod : K * S + 3 * (paramP N + 1) * Real.log (N : ℝ) ≤
      K' * S + 3 * (paramP N + 1) * Real.log (N : ℝ) :=
    add_le_add (mul_le_mul_of_nonneg_right hK hS) (le_refl _)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hfac : 0 ≤ 1 + 4 * Real.pi * paramP N :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (paramP_pos N).le)
  unfold Tchi0B
  change (3 / Real.log 2) * (K * S + 3 * (paramP N + 1) * Real.log (N : ℝ)) *
      (1 + 4 * Real.pi * paramP N) + 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ _
  have h3 := mul_le_mul_of_nonneg_right hprod hfac
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 / Real.log 2)
  nlinarith

theorem Tchi0_nonprincipal_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ q₁ e N_abs : ℕ,
      ∀ q : ℕ, 1 ≤ q → ∀ i : ℕ, i ∈ charIndexSet q → i ≠ principalCharLabel q →
        (q, i) ≠ (q₁, e) →
        ∀ N : ℕ, N_abs ≤ N → (q : ℝ) ≤ arcCutoff N →
          ∀ β : ℝ, 2 * Real.pi * |β| ≤ 1 → |β| ≤ paramP N / (N : ℝ) →
            ‖Tchi0 N q i β‖ ≤ Tchi0B c K N := by
  obtain ⟨c, hc, K, hK, q₁, e₀, Na, hpartial⟩ := partial_sum_clean
  let K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKK' : K ≤ K' := le_max_left _ _
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨c, hc, K', hK', q₁, e₀, max Na 100, ?_⟩
  intro q hq i hi hi0 hne N hN hqP β hβ hβP
  have hNa : Na ≤ N := le_trans (le_max_left Na 100) hN
  have hN4 : 4 ≤ N := le_trans (by norm_num : 4 ≤ 100) (le_max_right Na 100) |>.trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let S : ℝ := (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
      + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
      + Real.sqrt (N : ℝ) + 1
  let M := K' * S
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hM : 0 ≤ M := mul_nonneg hK'.le hS
  have hPS : ∀ n : ℕ, n ≤ N →
      ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖ ≤ M := by
    intro n hn
    have h1 := hpartial q hq i hi hi0 hne N hNa hqP n hn
    have hbase : K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
          / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
        + Real.sqrt (N : ℝ) + 1) ≤ M := by
      dsimp [M, S]
      have hpos : 0 ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hKK'
        (by positivity : 0 ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
          / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
          + Real.sqrt (N : ℝ) + 1)]
    exact h1.trans hbase
  have hpartial_twist : ∀ n : ℕ, n ≤ N →
      ‖∑ k ∈ Finset.range (n + 1),
        chiValue q i k * (vonMangoldt k : ℂ) * e (β * (k : ℝ))‖
        ≤ M * (1 + 4 * Real.pi * (n : ℝ) * |β|) := by
    intro n hn
    have hfn : (fun k => chiValue q i k * (vonMangoldt k : ℂ) * e (β * (k : ℝ))) =
        (fun k => (chiValue q i k * (vonMangoldt k : ℂ)) * e (β * (k : ℝ))) := by
      funext k
      ring
    rw [hfn]
    exact twisted_sum_bound n (fun k => chiValue q i k * (vonMangoldt k : ℂ)) β M
      (fun k hk => hPS k (le_trans hk hn)) hM hβ
  have h0 := Tchi0_norm_le_of_partial N q i β (by omega) hN4 M hM
    hpartial_twist hβ
  have h1 : (3 * M / Real.log 2) * (1 + 4 * Real.pi * (N : ℝ) * |β|) ≤
      (3 * K' / Real.log 2) * S * (1 + 4 * Real.pi * paramP N)
        + (3 / Real.log 2) * (3 * (paramP N + 1) * Real.log (N : ℝ))
          * (1 + 4 * Real.pi * paramP N) := by
    have hMdef : 3 * M / Real.log 2 = 3 * K' * S / Real.log 2 := by dsimp [M]; ring
    rw [hMdef]
    have hden : 0 ≤ 3 * K' * S / Real.log 2 := by positivity
    have hf : 1 + 4 * Real.pi * (N : ℝ) * |β| ≤ 1 + 4 * Real.pi * paramP N := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hPnn : 0 ≤ paramP N := (paramP_pos N).le
      have hNβ : (N : ℝ) * |β| ≤ paramP N := by
        simpa [mul_comm] using (le_div_iff₀ hNpos).mp hβP
      nlinarith [hpi, mul_le_mul_of_nonneg_left hNβ
        (by positivity : (0:ℝ) ≤ 4 * Real.pi)]
    calc
      (3 * K' * S / Real.log 2) * (1 + 4 * Real.pi * (N : ℝ) * |β|)
          ≤ (3 * K' * S / Real.log 2) * (1 + 4 * Real.pi * paramP N) :=
            mul_le_mul_of_nonneg_left hf hden
      _ ≤ _ := by
        have hrem : 0 ≤ (3 / Real.log 2) * (3 * (paramP N + 1) * Real.log (N : ℝ)) *
            (1 + 4 * Real.pi * paramP N) := by
          have hP : 0 ≤ paramP N + 1 := by have := (paramP_pos N).le; linarith
          have hfac : 0 ≤ 1 + 4 * Real.pi * paramP N :=
            add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
              (paramP_pos N).le)
          positivity
        convert le_add_of_nonneg_right hrem using 1 <;> ring
  dsimp [S, M] at h0 h1 ⊢
  unfold Tchi0B
  have h2 := add_le_add h1 (le_refl (16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2))
  have h3 : (3 * K' / Real.log 2) *
        ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
          / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
        + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
        + Real.sqrt (N : ℝ) + 1) * (1 + 4 * Real.pi * paramP N)
        + (3 / Real.log 2) * (3 * (paramP N + 1) * Real.log (N : ℝ))
          * (1 + 4 * Real.pi * paramP N)
        + 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 =
      (3 / Real.log 2) *
        (K' * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
          / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
        + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
        + Real.sqrt (N : ℝ) + 1)
          + 3 * (paramP N + 1) * Real.log (N : ℝ))
        * (1 + 4 * Real.pi * paramP N)
        + 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  exact h0.trans (h2.trans h3.le)

lemma nonprincipal_Tchi0_sum_norm_le (N q a : ℕ) (β : ℝ) (hq : 0 < q)
    (B : ℝ) (hB : 0 ≤ B)
    (hT : ∀ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
      ‖Tchi0 N q i β‖ ≤ B) :
    ‖(1 / (eulerPhi q : ℂ)) *
      (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
        gaussSumValConj q i * chiValue q i a * Tchi0 N q i β)‖
      ≤ Real.sqrt (q : ℝ) * B := by
  have hterm : ∀ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
      ‖gaussSumValConj q i * chiValue q i a * Tchi0 N q i β‖ ≤ Real.sqrt (q : ℝ) * B := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hichar, hi0⟩ := hi
    have hτ : ‖gaussSumValConj q i‖ ≤ Real.sqrt (q : ℝ) := gaussSumValConj_norm_le q i hi0
    have hχ : ‖chiValue q i a‖ ≤ 1 := chiValue_norm_le_one q i a
    have hTi : ‖Tchi0 N q i β‖ ≤ B := hT i (by rw [Finset.mem_filter]; exact ⟨hichar, hi0⟩)
    calc
      _ = ‖gaussSumValConj q i‖ * ‖chiValue q i a‖ * ‖Tchi0 N q i β‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ (Real.sqrt (q : ℝ) * 1) * B :=
        mul_le_mul (mul_le_mul hτ hχ (norm_nonneg _) (by positivity)) hTi
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : ‖∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
      gaussSumValConj q i * chiValue q i a * Tchi0 N q i β‖ ≤
      (((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card : ℝ) *
        (Real.sqrt (q : ℝ) * B) := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hφpos : 0 < eulerPhi q := eulerPhi_pos q hq
  have hcard : (((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card : ℝ)
      ≤ eulerPhi q := by
    have h1 : ((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card
        ≤ (charIndexSet q).card := Finset.card_filter_le _ _
    have h2 : (charIndexSet q).card = Nat.totient q := by simp [charIndexSet]
    have h3 : (((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card : ℝ)
        ≤ (Nat.totient q : ℝ) := by rw [← h2]; exact_mod_cast h1
    simpa [eulerPhi] using h3
  calc
    _ ≤ ‖(1 / (eulerPhi q : ℂ))‖ *
        ‖∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi0 N q i β‖ := le_of_eq (norm_mul _ _)
    _ ≤ (1 / eulerPhi q) * ((((charIndexSet q).filter
        (fun i => i ≠ principalCharLabel q)).card : ℝ) * (Real.sqrt (q : ℝ) * B)) := by
      apply mul_le_mul _ hsum (norm_nonneg _) (by positivity)
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφpos]
    _ ≤ (1 / eulerPhi q) * (eulerPhi q * (Real.sqrt (q : ℝ) * B)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by field_simp

lemma Phi_two_div_log_cube_norm_le (N : ℕ) (hN : 2 ≤ N) (β : ℝ) :
    ‖Phi N 2 β / (logN N : ℂ)^3‖ ≤ 2 * (N : ℝ) / (logN N)^3 := by
  have hL : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  exact div_le_div_of_nonneg_right (Phi_two_norm_le N hN β) (by positivity)

lemma ES0_norm_bound :
    ∃ c K C₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < C₀ ∧ ∃ q₁ e₀ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ paramP N → q ≤ N →
        ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ paramDelta N q →
          2 * Real.pi * |β| ≤ 1 →
            ‖ES0 N q a β‖ ≤
              2 * (N : ℝ) / (logN N)^3 + (C₀ + 1) * (N : ℝ) / (logN N)^4
                + 2 * (q : ℝ) + Real.sqrt (q : ℝ) * Tchi0B c K N := by
  obtain ⟨c₀, hc₀, K₀, hK₀, q₁, e₀, Nt, hT⟩ := Tchi0_nonprincipal_bound
  obtain ⟨cs, hcs, Cs, hCs, Ns, hSW⟩ := Tchi0_SW_clean q₁
  obtain ⟨C₀, hC₀, Np, hNp, hprime⟩ := prime_sum_expansion
  obtain ⟨Mlog, hMlog⟩ := Filter.eventually_atTop.mp (eventually_log_sq_ge_nat q₁)
  let c := min c₀ cs
  let K := max (max K₀ Cs) 1
  have hc : 0 < c := lt_min hc₀ hcs
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK₀K : K₀ ≤ K := (le_max_left K₀ Cs).trans (le_max_left _ _)
  have hCsK : Cs ≤ K := (le_max_right K₀ Cs).trans (le_max_left _ _)
  have hcc₀ : c ≤ c₀ := min_le_left c₀ cs
  have hccs : c ≤ cs := min_le_right c₀ cs
  refine ⟨c, K, C₀, hc, hK, hC₀, q₁, e₀, max (max (max (max Nt Ns) Np) Mlog) 100 + 1, ?_⟩
  intro N hN q hq hqP hqN a ha β hβ hβ2
  have hNt : Nt ≤ N := by omega
  have hNs : Ns ≤ N := by omega
  have hNp' : Np ≤ N := by omega
  have hN100 : 100 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hβP : |β| ≤ paramP N / (N : ℝ) := by
    have hΔ := two_paramDelta_le N q (by omega) hq
    have hΔ' : paramDelta N q ≤ paramP N / (N : ℝ) := by
      have hh := div_le_div_of_nonneg_right hΔ (by norm_num : (0 : ℝ) ≤ 2)
      calc
        paramDelta N q = (2 * paramDelta N q) / 2 := by ring
        _ ≤ (2 * paramP N / (N : ℝ)) / 2 := hh
        _ = _ := by ring
    exact hβ.trans hΔ'
  have hTpoint : ∀ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
      ‖Tchi0 N q i β‖ ≤ Tchi0B c K N := by
    intro i hi
    rw [Finset.mem_filter] at hi
    by_cases hne : (q, i) = (q₁, e₀)
    · have hqeq : q = q₁ := congrArg Prod.fst hne
      have hieq : i = e₀ := congrArg Prod.snd hne
      subst q
      subst e₀
      have hqlog : (q₁ : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 : ℝ) :=
        hMlog N (by omega)
      have hh := hSW i hi.1 hi.2 N hNs hqlog β hβ2
      have hE : Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) ≤
          Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (show -cs ≤ -c by linarith) (Real.sqrt_nonneg _))
      have hbase : Cs * ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1) ≤
          K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
            + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
            + Real.sqrt (N : ℝ) + 1) := by
        have h1 : Cs * ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1)
            ≤ Cs * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hE hNpos.le) (le_refl 1)) hCs.le
        have h2 : Cs * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1)
            ≤ K * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1) :=
          mul_le_mul_of_nonneg_right hCsK
            (add_nonneg (mul_nonneg hNpos.le (Real.exp_pos _).le) zero_le_one)
        have h3 : (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1 ≤
            (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
            + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
            + Real.sqrt (N : ℝ) + 1 := by
          have hA : 0 ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by positivity
          have hB : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
          linarith
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hK.le))
      have hf : 1 + 4 * Real.pi * (N : ℝ) * |β| ≤ 1 + 4 * Real.pi * paramP N := by
        have hNβ : (N : ℝ) * |β| ≤ paramP N := by
          simpa [mul_comm] using (le_div_iff₀ hNpos).mp hβP
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hNβ
          (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
      have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hfacP : 0 ≤ 1 + 4 * Real.pi * paramP N :=
        add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
          (paramP_pos N).le)
      have hrem0 : 0 ≤ 3 * (paramP N + 1) * Real.log (N : ℝ) := by
        have hP : 0 ≤ paramP N + 1 := by have := (paramP_pos N).le; linarith
        positivity
      have hrem : 0 ≤ (3 / Real.log 2) *
          (3 * (paramP N + 1) * Real.log (N : ℝ)) * (1 + 4 * Real.pi * paramP N) := by
        positivity
      have hcoef : (3 * Cs / Real.log 2) *
          ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1) ≤
          (3 / Real.log 2) *
            (K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
            + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
            + Real.sqrt (N : ℝ) + 1)) := by
        calc
          _ = (3 / Real.log 2) *
              (Cs * ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)
      unfold Tchi0B
      calc
        ‖Tchi0 N q₁ i β‖ ≤ (3 * Cs / Real.log 2) *
            (((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1) *
              (1 + 4 * Real.pi * (N : ℝ) * |β|))
            + 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hh
        _ ≤ ((3 / Real.log 2) *
            (K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
            + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
            + Real.sqrt (N : ℝ) + 1))) * (1 + 4 * Real.pi * paramP N)
            + 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          apply add_le_add _ (le_refl _)
          calc
            _ = ((3 * Cs / Real.log 2) *
                ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1)) *
                (1 + 4 * Real.pi * (N : ℝ) * |β|) := by ring
            _ ≤ ((3 * Cs / Real.log 2) *
                ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1)) *
                (1 + 4 * Real.pi * paramP N) :=
              mul_le_mul_of_nonneg_left hf (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hfacP
        _ ≤ _ := by
          apply add_le_add _ (le_refl _)
          calc
            _ = (3 / Real.log 2) *
                (K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                  / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
                + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
                + Real.sqrt (N : ℝ) + 1)) * (1 + 4 * Real.pi * paramP N) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrem0) (by positivity)) hfacP
    · have hmono : Tchi0B c₀ K₀ N ≤ Tchi0B c K N :=
        (Tchi0B_mono_K (c := c₀) hK₀K hK₀.le N).trans
          (Tchi0B_mono (K := K) hcc₀ hK.le N hN100)
      exact (hT q hq i hi.1 hi.2 hne N hNt hqP β hβ2 hβP).trans hmono
  have hpr := hprime N hNp' β (hβ.trans (paramDelta_le_inv_arcScale N q (by omega) hq))
  have hmain := Tchi0_principal_sub_main_norm_le N q β (by omega) hqN C₀ hC₀.le hpr
  have hnp := nonprincipal_Tchi0_sum_norm_le N q a β (by omega)
    (Tchi0B c K N) (by
      let S : ℝ := (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
          / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
        + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
        + Real.sqrt (N : ℝ) + 1
      have hlogN : 0 ≤ Real.log (N : ℝ) := hL.le
      have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hP : 0 ≤ paramP N := (paramP_pos N).le
      have hS : 0 ≤ S := by dsimp [S]; positivity
      have hrem : 0 ≤ 3 * (paramP N + 1) * Real.log (N : ℝ) := by positivity
      have hinner : 0 ≤ K * S + 3 * (paramP N + 1) * Real.log (N : ℝ) :=
        add_nonneg (mul_nonneg hK.le hS) hrem
      have hfac : 0 ≤ 1 + 4 * Real.pi * paramP N :=
        add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hP)
      have hprod : 0 ≤ (3 / Real.log 2) *
          (K * S + 3 * (paramP N + 1) * Real.log (N : ℝ)) * (1 + 4 * Real.pi * paramP N) :=
        mul_nonneg (mul_nonneg (by positivity) hinner) hfac
      have hlast : 0 ≤ 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
      unfold Tchi0B
      change 0 ≤ (3 / Real.log 2) *
        (K * S + 3 * (paramP N + 1) * Real.log (N : ℝ)) * (1 + 4 * Real.pi * paramP N) +
        16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2
      exact add_nonneg hprod hlast) hTpoint
  have hrem := charRemainder0_norm_le N q a β (by omega) hqN
  have hPhi := Phi_two_div_log_cube_norm_le N hN2 β
  unfold ES0
  rw [S0_char_decomposition N q a β ha (by omega)]
  change ‖muOverPhi q * Tchi0 N q (principalCharLabel q) β +
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi0 N q i β) +
      charRemainder0 N q a β -
      muOverPhi q * (v N β / logN N + Phi N 1 β / (logN N)^2)‖ ≤ _
  have hgroup : muOverPhi q * Tchi0 N q (principalCharLabel q) β +
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi0 N q i β) +
      charRemainder0 N q a β -
      muOverPhi q * (v N β / logN N + Phi N 1 β / (logN N)^2) =
      muOverPhi q * (Tchi0 N q (principalCharLabel q) β -
        (v N β / logN N + Phi N 1 β / (logN N)^2)) +
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi0 N q i β) +
      charRemainder0 N q a β := by ring
  rw [hgroup]
  have htri := norm_add_le
    (muOverPhi q * (Tchi0 N q (principalCharLabel q) β -
      (v N β / logN N + Phi N 1 β / (logN N)^2)) +
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi0 N q i β))
    (charRemainder0 N q a β)
  have htri2 := norm_add_le
    (muOverPhi q * (Tchi0 N q (principalCharLabel q) β -
      (v N β / logN N + Phi N 1 β / (logN N)^2)))
    ((1 / (eulerPhi q : ℂ)) *
      (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
        gaussSumValConj q i * chiValue q i a * Tchi0 N q i β))
  have hc : ‖muOverPhi q * (Tchi0 N q (principalCharLabel q) β -
      (v N β / logN N + Phi N 1 β / (logN N)^2))‖ ≤
      ‖Tchi0 N q (principalCharLabel q) β -
        (v N β / logN N + Phi N 1 β / (logN N)^2)‖ := by
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_right (muOverPhi_norm_le_one q) (norm_nonneg _)
  have hmain' : ‖Tchi0 N q (principalCharLabel q) β -
      (v N β / logN N + Phi N 1 β / (logN N)^2)‖ ≤
      2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 + (q : ℝ) := by
    linarith [hPhi, hmain]
  have hC0 : 0 ≤ C₀ * (N : ℝ) / (logN N)^4 := by positivity
  have hNdiv : 0 ≤ (N : ℝ) / (logN N)^4 := by positivity
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  rw [show (C₀ + 1) * (N : ℝ) / (logN N)^4 =
    C₀ * (N : ℝ) / (logN N)^4 + (N : ℝ) / (logN N)^4 by ring]
  linarith

lemma Tchi0B_nonneg (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (N : ℕ) :
    0 ≤ Tchi0B c K N := by
  let S : ℝ := (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
    + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
    + Real.sqrt (N : ℝ) + 1
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hrem : 0 ≤ 3 * (paramP N + 1) * Real.log (N : ℝ) := by
    have hP : 0 ≤ paramP N := (paramP_pos N).le
    have hL : 0 ≤ Real.log (N : ℝ) := log_natCast_nonneg N
    positivity
  have hinner : 0 ≤ K * S + 3 * (paramP N + 1) * Real.log (N : ℝ) :=
    add_nonneg (mul_nonneg hK hS) hrem
  have hfac : 0 ≤ 1 + 4 * Real.pi * paramP N :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (paramP_pos N).le)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hprod : 0 ≤ (3 / Real.log 2) *
      (K * S + 3 * (paramP N + 1) * Real.log (N : ℝ)) * (1 + 4 * Real.pi * paramP N) :=
    mul_nonneg (mul_nonneg (by positivity) hinner) hfac
  have hlast : 0 ≤ 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
  unfold Tchi0B
  change 0 ≤ (3 / Real.log 2) *
      (K * S + 3 * (paramP N + 1) * Real.log (N : ℝ)) * (1 + 4 * Real.pi * paramP N) +
    16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2
  exact add_nonneg hprod hlast

lemma Tchi0B_envelope (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) (N : ℕ) (hN : 100 ≤ N) :
    Tchi0B c K N ≤
      ((3 / Real.log 2) * (1 + 4 * Real.pi)) *
        (K * (N : ℝ) * paramP N *
            (Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
              + Real.exp (-c * Real.sqrt (Real.log (N : ℝ))))
          + K * paramP N * Real.sqrt (N : ℝ)
          + K * paramP N + 6 * (paramP N) ^ 2 * Real.log (N : ℝ))
      + 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  let E₁ : ℝ := Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
  let E₂ : ℝ := Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
  let S : ℝ := (N : ℝ) * E₁ + (N : ℝ) * E₂ + Real.sqrt (N : ℝ) + 1
  let U : ℝ := K * ((N : ℝ) * (E₁ + E₂) + Real.sqrt (N : ℝ) + 1)
      + 6 * paramP N * Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hE₁ : E₁ ≤ 1 := by
    dsimp [E₁]
    apply Real.exp_le_one_iff.mpr
    have hlog : 0 ≤ ((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3) /
        (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3) := by
      have hL : 0 ≤ (Real.log (N : ℝ)) / 2 := by
        have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg
          (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ))
        linarith
      have hLL : 0 < Real.log (Real.log (N : ℝ)) :=
        Real.log_pos (one_lt_log_of_ge_100 N hN)
      positivity
    nlinarith
  have hE₂ : E₂ ≤ 1 := by
    dsimp [E₂]
    exact Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log (N : ℝ))])
  have hS : S ≤ (N : ℝ) * (E₁ + E₂) + Real.sqrt (N : ℝ) + 1 := by
    dsimp [S]
    nlinarith [mul_le_mul_of_nonneg_left hE₁ hNpos.le,
      mul_le_mul_of_nonneg_left hE₂ hNpos.le]
  have hinner : K * S + 3 * (paramP N + 1) * Real.log (N : ℝ) ≤ U := by
    have h1 : K * S ≤ K * ((N : ℝ) * (E₁ + E₂) + Real.sqrt (N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hS hK
    have hP : (1 : ℝ) ≤ paramP N := paramP_ge_one N
    have h2 : 3 * (paramP N + 1) * Real.log (N : ℝ) ≤
        6 * paramP N * Real.log (N : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right
        (show paramP N + 1 ≤ 2 * paramP N by linarith)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ)))
      nlinarith
    exact add_le_add h1 h2
  have hP : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hfac : 1 + 4 * Real.pi * paramP N ≤ (1 + 4 * Real.pi) * paramP N := by
    nlinarith [Real.pi_pos]
  have hcoef : 0 ≤ (3 / Real.log 2) * (1 + 4 * Real.pi) := by positivity
  have hU : 0 ≤ U := by
    have hE10 : 0 ≤ E₁ := (Real.exp_pos _).le
    have hE20 : 0 ≤ E₂ := (Real.exp_pos _).le
    dsimp [U]
    positivity
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hprod : (3 / Real.log 2) *
      (K * S + 3 * (paramP N + 1) * Real.log (N : ℝ)) * (1 + 4 * Real.pi * paramP N)
      ≤ ((3 / Real.log 2) * (1 + 4 * Real.pi)) *
        (K * (N : ℝ) * paramP N * (E₁ + E₂)
          + K * paramP N * Real.sqrt (N : ℝ)
          + K * paramP N + 6 * (paramP N) ^ 2 * Real.log (N : ℝ)) := by
    calc
      _ ≤ (3 / Real.log 2) * U * (1 + 4 * Real.pi * paramP N) := by gcongr
      _ ≤ (3 / Real.log 2) * U * ((1 + 4 * Real.pi) * paramP N) := by gcongr
      _ = _ := by dsimp [U]; ring
  unfold Tchi0B
  change (3 / Real.log 2) *
      (K * S + 3 * (paramP N + 1) * Real.log (N : ℝ)) * (1 + 4 * Real.pi * paramP N) +
      16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ _
  exact add_le_add hprod (le_refl _)

lemma tendsto_Pcube_log_Tchi0B_div_N (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    Tendsto (fun N : ℕ => (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ)
        * Tchi0B c K N / (N : ℝ)) atTop (nhds 0) := by
  let C : ℝ := (3 / Real.log 2) * (1 + 4 * Real.pi)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hE₁ := tendsto_P_pow_mul_poly_exp_neg_sqrt (4 : ℝ) 2 c hc (by norm_num) (by norm_num)
  have hE₂ := tendsto_P_pow_mul_poly_exp_neg_gMinus (4 : ℝ) 2 c hc (by norm_num) (by norm_num)
  have hSqrt := tendsto_P_pow_mul_poly_div_sqrtN (4 : ℝ) 2 (by norm_num) (by norm_num)
  have hN := tendsto_P_pow_mul_poly_div_N (4 : ℝ) 2 (by norm_num) (by norm_num)
  have hN5 := tendsto_P_pow_mul_poly_div_N (5 : ℝ) 3 (by norm_num) (by norm_num)
  have hSqrt3 := tendsto_P_pow_mul_poly_div_sqrtN (3 : ℝ) 4 (by norm_num) (by norm_num)
  let F : ℕ → ℝ := fun N =>
      C * K * ((paramP N) ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) *
        Real.exp (-c * gMinus N))
    + C * K * ((paramP N) ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) *
        Real.exp (-c * Real.sqrt (Real.log (N : ℝ))))
    + C * K * ((paramP N) ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) / Real.sqrt (N : ℝ))
    + C * K * ((paramP N) ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
    + C * 6 * ((paramP N) ^ (5 : ℝ) * (Real.log (N : ℝ)) ^ (3 : ℝ) / (N : ℝ))
    + 16 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (4 : ℝ) / Real.sqrt (N : ℝ))
  have hSum : Tendsto F atTop (nhds 0) := by
    have h := hE₂.const_mul (C * K)
    have h := h.add (hE₁.const_mul (C * K))
    have h := h.add (hSqrt.const_mul (C * K))
    have h := h.add (hN.const_mul (C * K))
    have h := h.add (hN5.const_mul (C * 6))
    have h := h.add (hSqrt3.const_mul 16)
    simpa [F] using h
  have hle : ∀ᶠ N : ℕ in atTop,
      (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) * Tchi0B c K N / (N : ℝ)
        ≤ F N := by
    filter_upwards [eventually_ge_atTop 100] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set s := Real.sqrt (N : ℝ) with hsdef
    have hs2 : s * s = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hB := Tchi0B_envelope c K hc hK N hN
    have hW : 0 ≤ (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ) := by
      refine div_nonneg (mul_nonneg (Real.rpow_nonneg (paramP_pos N).le _)
        (Real.rpow_nonneg (log_natCast_nonneg N) _)) (Nat.cast_nonneg N)
    have hm := mul_le_mul_of_nonneg_left hB hW
    have hleft : ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ)) *
        Tchi0B c K N =
        (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) * Tchi0B c K N / (N : ℝ) := by
      ring
    rw [← hleft]
    refine hm.trans ?_
    have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hP : 0 < paramP N := paramP_pos N
    have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hE10 : 0 ≤ Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := (Real.exp_pos _).le
    have hE20 : 0 ≤ Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := (Real.exp_pos _).le
    have hg : gMinus N =
        ((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3) /
          (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3) := rfl
    dsimp only [F, C]
    simp only [hg]
    set P := paramP N with hPdef
    set L := Real.log (N : ℝ) with hLdef
    simp only [← hsdef] at hB hm ⊢
    have hspos : 0 < s := by
      rw [hsdef]
      exact hsqrtN
    have hPpos : (0 : ℝ) < P := by
      rw [hPdef]
      exact paramP_pos N
    have hP4 : P ^ (3 : ℝ) * P = P ^ (4 : ℝ) :=
      calc P ^ (3 : ℝ) * P
          = P ^ (3 : ℝ) * P ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = P ^ ((3 : ℝ) + (1 : ℝ)) := (Real.rpow_add hPpos (3 : ℝ) 1).symm
        _ = P ^ (4 : ℝ) := by norm_num
    have hP5 : P ^ (3 : ℝ) * P ^ (2 : ℝ) = P ^ (5 : ℝ) :=
      calc P ^ (3 : ℝ) * P ^ (2 : ℝ)
          = P ^ ((3 : ℝ) + (2 : ℝ)) := (Real.rpow_add hPpos (3 : ℝ) 2).symm
        _ = P ^ (5 : ℝ) := by norm_num
    have hP4' : P * P ^ (3 : ℝ) = P ^ (4 : ℝ) := by
      rw [mul_comm, hP4]
    have hP5' : P ^ (2 : ℝ) * P ^ (3 : ℝ) = P ^ (5 : ℝ) := by
      rw [mul_comm, hP5]
    have hE10' : 0 ≤ Real.exp (-(c * (L * (1 / 2)) ^ ((1 : ℝ) / 3) *
        (Real.log L ^ ((1 : ℝ) / 3))⁻¹)) := (Real.exp_pos _).le
    have hP1 : (1 : ℝ) ≤ P := by
      rw [hPdef]
      exact paramP_ge_one N
    have hs1 : (1 : ℝ) ≤ s := by
      rw [hsdef]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ N))
    have hLpos : 0 < L := by
      rw [hLdef]
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    set L2 := L ^ (2 : ℝ) with hL2def
    set L3 := L ^ (3 : ℝ) with hL3def
    set L4 := L ^ (4 : ℝ) with hL4def
    have hL3 : L2 * L = L3 := by
      rw [hL2def, hL3def]
      calc L ^ (2 : ℝ) * L = L ^ (2 : ℝ) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = L ^ ((2 : ℝ) + (1 : ℝ)) := (Real.rpow_add hLpos (2 : ℝ) 1).symm
        _ = L ^ (3 : ℝ) := by norm_num
    have hL4 : L2 * L2 = L4 := by
      rw [hL2def, hL4def]
      calc L ^ (2 : ℝ) * L ^ (2 : ℝ)
          = L ^ ((2 : ℝ) + (2 : ℝ)) := (Real.rpow_add hLpos (2 : ℝ) 2).symm
        _ = L ^ (4 : ℝ) := by norm_num
    have hL2sq : L2 * L ^ (2 : ℝ) = L2 ^ 2 := by
      rw [hL2def, pow_two]
    have hsq : s * s = (N : ℝ) := by
      rw [hsdef]
      exact Real.mul_self_sqrt hNpos.le
    apply le_of_mul_le_mul_left _ hspos
    simp only [← hP4, ← hP5, ← hsq, ← hL3, ← hL4]
    field_simp [hsq, hNpos.ne']
    apply le_of_eq
    simp only [hL2def, Real.rpow_two, pow_two, mul_comm, mul_left_comm, mul_assoc]
    ring
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 100] with N hN
    have hT : 0 ≤ Tchi0B c K N := Tchi0B_nonneg c K hc hK N
    have hP : 0 ≤ (paramP N) ^ (3 : ℝ) := (Real.rpow_pos_of_pos (paramP_pos N) _).le
    have hL : 0 ≤ (Real.log (N : ℝ)) ^ (2 : ℝ) := Real.rpow_nonneg
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) _
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h0 := div_nonneg (mul_nonneg (mul_nonneg hP hL) hT) hN
    exact lt_of_lt_of_le ha h0
  · intro b hb
    filter_upwards [hle, hSum.eventually (Iio_mem_nhds hb)] with N hN hF
    exact lt_of_le_of_lt hN hF

/-! ## The three major-arc remainder integrals are `o(N/L²)` -/

set_option maxHeartbeats 1600000 in
/-- `P³ L^A Mg / N → 0`. -/
lemma tendsto_Pcube_log_Mg_div_N {e₁ e₂ e₃ K A : ℝ}
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) (hK : 0 < K) (hA : 0 ≤ A) :
    Tendsto (fun N : ℕ => (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ A
        * Mg N e₁ e₂ e₃ K / (N : ℝ)) atTop (nhds 0) := by
  have hExp := tendsto_P_pow_mul_poly_exp_neg_sqrt (3 : ℝ) A e₁ he₁ (by norm_num) hA
  have hG := tendsto_P_pow_mul_poly_exp_neg_gMinus_ten ((9 : ℝ) / 2) A e₂ he₂ hA (by norm_num)
  have hE3 := tendsto_P_pow_mul_poly_exp_neg_sqrt ((9 : ℝ) / 2) A e₃ he₃ (by norm_num) hA
  have hSq := tendsto_P_pow_mul_poly_div_sqrtN ((9 : ℝ) / 2) A (by norm_num) hA
  have hN := tendsto_P_pow_mul_poly_div_N ((9 : ℝ) / 2) A (by norm_num) hA
  have hNlog := tendsto_P_pow_mul_poly_div_N ((9 : ℝ) / 2) (A + 1) (by norm_num) (by linarith)
  have hP4 := tendsto_P_pow_mul_poly_div_N (4 : ℝ) (A + 1) (by norm_num) (by linarith)
  have hSum : Tendsto (fun N : ℕ =>
      (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ A
          * Real.exp (-e₁ * Real.sqrt (Real.log (N : ℝ)))
        + 5 * Real.pi * |K| * ((paramP N) ^ ((9 : ℝ) / 2) * (Real.log (N : ℝ)) ^ A
            * Real.exp (-e₂ * gMinus N))
        + 5 * Real.pi * |K| * ((paramP N) ^ ((9 : ℝ) / 2) * (Real.log (N : ℝ)) ^ A
            * Real.exp (-e₃ * Real.sqrt (Real.log (N : ℝ))))
        + 5 * Real.pi * |K| * ((paramP N) ^ ((9 : ℝ) / 2) * (Real.log (N : ℝ)) ^ A
            / Real.sqrt (N : ℝ))
        + 5 * Real.pi * |K| * ((paramP N) ^ ((9 : ℝ) / 2) * (Real.log (N : ℝ)) ^ A / (N : ℝ))
        + 4 * |K| * ((paramP N) ^ ((9 : ℝ) / 2) * (Real.log (N : ℝ)) ^ (A + 1) / (N : ℝ))
        + 4 * ((paramP N) ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ (A + 1) / (N : ℝ))) atTop (nhds 0) := by
    have h := hExp.add (hG.const_mul (5 * Real.pi * |K|))
    have h := h.add (hE3.const_mul (5 * Real.pi * |K|))
    have h := h.add (hSq.const_mul (5 * Real.pi * |K|))
    have h := h.add (hN.const_mul (5 * Real.pi * |K|))
    have h := h.add (hNlog.const_mul (4 * |K|))
    have h := h.add (hP4.const_mul 4)
    simpa using h
  have hle : ∀ᶠ N : ℕ in atTop,
      (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ A * Mg N e₁ e₂ e₃ K / (N : ℝ)
        ≤ (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ A
            * Real.exp (-e₁ * Real.sqrt (Real.log (N : ℝ)))
          + 5 * Real.pi * |K| * ((paramP N) ^ ((9 : ℝ) / 2) * (Real.log (N : ℝ)) ^ A
              * Real.exp (-e₂ * gMinus N))
          + 5 * Real.pi * |K| * ((paramP N) ^ ((9 : ℝ) / 2) * (Real.log (N : ℝ)) ^ A
              * Real.exp (-e₃ * Real.sqrt (Real.log (N : ℝ))))
          + 5 * Real.pi * |K| * ((paramP N) ^ ((9 : ℝ) / 2) * (Real.log (N : ℝ)) ^ A
              / Real.sqrt (N : ℝ))
          + 5 * Real.pi * |K| * ((paramP N) ^ ((9 : ℝ) / 2) * (Real.log (N : ℝ)) ^ A / (N : ℝ))
          + 4 * |K| * ((paramP N) ^ ((9 : ℝ) / 2) * (Real.log (N : ℝ)) ^ (A + 1) / (N : ℝ))
          + 4 * ((paramP N) ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ (A + 1) / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 100] with N hN
    have hNpos : 0 < N := by omega
    have hLpos : 0 < Real.log (N : ℝ) := lt_trans (by norm_num) (one_lt_log_of_ge_100 N hN)
    have hPpos : 0 < paramP N := paramP_pos N
    have hbase := Mg_div_N_le N (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) (K := K) hNpos
    have hW : 0 ≤ (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ A :=
      mul_nonneg (Real.rpow_pos_of_pos (paramP_pos N) _).le
        (Real.rpow_nonneg (log_natCast_nonneg N) _)
    have hmul := mul_le_mul_of_nonneg_left hbase hW
    have hleft : ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ A)
        * (Mg N e₁ e₂ e₃ K / (N : ℝ))
        = (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ A
            * Mg N e₁ e₂ e₃ K / (N : ℝ) := by ring
    rw [hleft] at hmul
    refine le_trans hmul ?_
    have h92 : (paramP N) ^ (3 : ℝ) * (paramP N) ^ ((3 : ℝ) / 2) = (paramP N) ^ ((9 : ℝ) / 2) := by
      rw [← Real.rpow_add hPpos]; norm_num
    have h4 : (paramP N) ^ (3 : ℝ) * paramP N = (paramP N) ^ (4 : ℝ) :=
      calc (paramP N) ^ (3 : ℝ) * paramP N
          = (paramP N) ^ (3 : ℝ) * (paramP N) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (paramP N) ^ ((3 : ℝ) + (1 : ℝ)) := (Real.rpow_add hPpos (3 : ℝ) 1).symm
        _ = (paramP N) ^ (4 : ℝ) := by norm_num
    have hLA : (Real.log (N : ℝ)) ^ A * Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ (A + 1) :=
      calc (Real.log (N : ℝ)) ^ A * Real.log (N : ℝ)
          = (Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (Real.log (N : ℝ)) ^ (A + (1 : ℝ)) := (Real.rpow_add hLpos A 1).symm
        _ = (Real.log (N : ℝ)) ^ (A + 1) := by norm_num
    have hsqrt := sqrt_div_self_all N
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hsqrtNpos : 0 < Real.sqrt (N : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hNpos)
    simp only [← h92, ← h4, ← hLA, hsqrt, mul_add,
      mul_assoc, mul_comm, mul_left_comm]
    field_simp [hNne, hsqrtNpos.ne']
    ring_nf
    exact le_refl _
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 100] with N hN
    have hMg : 0 ≤ Mg N e₁ e₂ e₃ K := Mg_nonneg N hN hK
    have hden : 0 ≤ (N : ℝ) := by exact_mod_cast (Nat.zero_le N)
    have hnum : 0 ≤ (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ A * Mg N e₁ e₂ e₃ K := by
      have h1 : 0 ≤ (paramP N) ^ (3 : ℝ) := (Real.rpow_pos_of_pos (paramP_pos N) _).le
      have h2 : 0 ≤ (Real.log (N : ℝ)) ^ A := Real.rpow_nonneg (log_natCast_nonneg N) _
      exact mul_nonneg (mul_nonneg h1 h2) hMg
    have h0 : 0 ≤ (paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ A * Mg N e₁ e₂ e₃ K / (N : ℝ) :=
      div_nonneg hnum hden
    linarith
  · intro b hb
    have h1 := hSum.eventually (Iio_mem_nhds hb)
    filter_upwards [hle, h1] with N hN hb'
    linarith

/-- `K0 N` is nonnegative. -/
lemma K0_nonneg (N : ℕ) : 0 ≤ K0 N := by
  unfold K0
  exact add_nonneg (by norm_num)
    (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
      (Real.rpow_nonneg (log_natCast_nonneg N) _))

/-- `K0 N ≤ 3 · paramP N`. -/
lemma K0_le_three_paramP (N : ℕ) : K0 N ≤ 3 * paramP N := by
  have hPpos : 0 < paramP N := paramP_pos N
  have hcoef : (2 : ℝ) / Real.pi ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hlogP : Real.log (paramP N) ≤ paramP N - 1 := Real.log_le_sub_one_of_pos hPpos
  have hlogP' : Real.log (paramP N) = (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := log_paramP_eq N
  have hlogle : (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) ≤ paramP N - 1 := by
    rw [← hlogP']; exact hlogP
  have hx : 0 ≤ (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_nonneg (log_natCast_nonneg N) _
  have hstep : (2 / Real.pi) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)
      ≤ 2 * (paramP N - 1) :=
    (mul_le_mul_of_nonneg_right hcoef hx).trans
      (mul_le_mul_of_nonneg_left hlogle (by norm_num))
  unfold K0
  linarith

lemma log_paramP_sq_eq_sqrtL (N : ℕ) :
    (Real.log (paramP N)) ^ 2 = Real.sqrt (Real.log (N : ℝ)) := by
  have hL0 : 0 ≤ Real.log (N : ℝ) := log_natCast_nonneg N
  rw [log_paramP_eq N, Real.sqrt_eq_rpow, ← Real.rpow_two,
    ← Real.rpow_mul hL0 ((1 : ℝ) / 4) (2 : ℝ)]
  congr 1
  norm_num

lemma K0_div_log_eq (N : ℕ) (hN : 2 ≤ N) :
    K0 N / Real.log (N : ℝ) = 2 * (Real.log (N : ℝ)) ^ (-(1 : ℝ))
      + (2 / Real.pi) * (Real.log (N : ℝ)) ^ (-((3 : ℝ) / 4)) := by
  have hLpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hdiv : Real.log (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (N : ℝ)
      = Real.log (N : ℝ) ^ (-((3 : ℝ) / 4)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (Real.log (N : ℝ)),
      ← Real.rpow_add hLpos]
    congr 1
    ring
  have h2 : (2 : ℝ) / Real.log (N : ℝ) = 2 * Real.log (N : ℝ) ^ (-(1 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (Real.log (N : ℝ))]
  have h3 : ((2 / Real.pi) * Real.log (N : ℝ) ^ ((1 : ℝ) / 4)) / Real.log (N : ℝ)
      = (2 / Real.pi) * Real.log (N : ℝ) ^ (-((3 : ℝ) / 4)) := by
    rw [mul_div_assoc, hdiv]
  unfold K0
  rw [add_div, h2, h3]

lemma K0_div_sqrtLog_eq (N : ℕ) (hN : 2 ≤ N) :
    K0 N / Real.sqrt (Real.log (N : ℝ))
      = 2 * (Real.log (N : ℝ)) ^ (-((1 : ℝ) / 2))
        + (2 / Real.pi) * (Real.log (N : ℝ)) ^ (-((1 : ℝ) / 4)) := by
  have hLpos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hsq : Real.sqrt (Real.log (N : ℝ)) = Real.log (N : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.sqrt_eq_rpow _
  have h1 : Real.log (N : ℝ) ^ ((1 : ℝ) / 4) / Real.log (N : ℝ) ^ ((1 : ℝ) / 2)
      = Real.log (N : ℝ) ^ (-((1 : ℝ) / 4)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hLpos.le, ← Real.rpow_add hLpos]
    congr 1
    ring
  have h2 : (2 : ℝ) / Real.log (N : ℝ) ^ ((1 : ℝ) / 2)
      = 2 * Real.log (N : ℝ) ^ (-((1 : ℝ) / 2)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hLpos.le]
  unfold K0
  rw [hsq, add_div, h2, mul_div_assoc, h1]

lemma tendsto_inv_log :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma tendsto_K0_div_log :
    Tendsto (fun N : ℕ => K0 N / Real.log (N : ℝ)) atTop (nhds 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-(1 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp hL
  have h2 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-((3 : ℝ) / 4))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp hL
  have hkey : (fun N : ℕ => K0 N / Real.log (N : ℝ)) =ᶠ[atTop]
      (fun N : ℕ => 2 * (Real.log (N : ℝ)) ^ (-(1 : ℝ))
        + (2 / Real.pi) * (Real.log (N : ℝ)) ^ (-((3 : ℝ) / 4))) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact K0_div_log_eq N hN
  simpa using (tendsto_congr' hkey).mpr
    (h1.const_mul 2 |>.add (h2.const_mul (2 / Real.pi)))

lemma tendsto_K0_div_sqrtLog :
    Tendsto (fun N : ℕ => K0 N / Real.sqrt (Real.log (N : ℝ))) atTop (nhds 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-((1 : ℝ) / 2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hL
  have h2 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-((1 : ℝ) / 4))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hL
  have hkey : (fun N : ℕ => K0 N / Real.sqrt (Real.log (N : ℝ))) =ᶠ[atTop]
      (fun N : ℕ => 2 * (Real.log (N : ℝ)) ^ (-((1 : ℝ) / 2))
        + (2 / Real.pi) * (Real.log (N : ℝ)) ^ (-((1 : ℝ) / 4))) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact K0_div_sqrtLog_eq N hN
  simpa using (tendsto_congr' hkey).mpr
    (h1.const_mul 2 |>.add (h2.const_mul (2 / Real.pi)))

lemma tendsto_K0_mul_rpow_div_N (A : ℝ) (hA : 0 ≤ A) :
    Tendsto (fun N : ℕ => K0 N * (Real.log (N : ℝ)) ^ A / (N : ℝ)) atTop (nhds 0) := by
  have hbase := tendsto_P_pow_mul_poly_div_N (1 : ℝ) A (by norm_num) hA
  have hnonneg : ∀ N : ℕ, 0 ≤ K0 N * (Real.log (N : ℝ)) ^ A / (N : ℝ) := by
    intro N
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact mul_nonneg (K0_nonneg N) (Real.rpow_nonneg (log_natCast_nonneg N) _)
  have hle : ∀ᶠ N : ℕ in atTop,
      K0 N * (Real.log (N : ℝ)) ^ A / (N : ℝ)
        ≤ 3 * ((paramP N) ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ A / (N : ℝ)) :=
    Filter.Eventually.of_forall fun N => by
      have hK0 := K0_le_three_paramP N
      have hLA : 0 ≤ (Real.log (N : ℝ)) ^ A := Real.rpow_nonneg (log_natCast_nonneg N) _
      have h1 : K0 N * (Real.log (N : ℝ)) ^ A
          ≤ 3 * paramP N * (Real.log (N : ℝ)) ^ A :=
        mul_le_mul_of_nonneg_right hK0 hLA
      have h2 : 3 * paramP N * (Real.log (N : ℝ)) ^ A / (N : ℝ)
          = 3 * ((paramP N) ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ A / (N : ℝ)) := by
        rw [Real.rpow_one]
        ring
      exact le_trans (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg N)) (le_of_eq h2)
  exact squeeze_zero' (Filter.Eventually.of_forall hnonneg) hle
    (by simpa using hbase.const_mul 3)

lemma tendsto_K0_P2_L2_div_N :
    Tendsto (fun N : ℕ => K0 N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
      atTop (nhds 0) := by
  have hbase := tendsto_P_pow_mul_poly_div_N (3 : ℝ) 2 (by norm_num) (by norm_num)
  have hnonneg : ∀ N : ℕ,
      0 ≤ K0 N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ) := by
    intro N
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg (K0_nonneg N) (sq_nonneg _))
      (Real.rpow_nonneg (log_natCast_nonneg N) _)
  have hle : ∀ᶠ N : ℕ in atTop,
      K0 N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ)
        ≤ 3 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ)) :=
    Filter.Eventually.of_forall fun N => by
      have hK0 := K0_le_three_paramP N
      have hL2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 : ℝ) :=
        Real.rpow_nonneg (log_natCast_nonneg N) _
      have h1 : K0 N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
          ≤ 3 * paramP N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ) := by
        have h : K0 N * ((paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ))
            ≤ 3 * paramP N * ((paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hK0 (mul_nonneg (sq_nonneg _) hL2)
        simpa [mul_assoc] using h
      have h2 : 3 * paramP N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
          / (N : ℝ)
          = 3 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ)) := by
        have h : 3 * paramP N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
            = 3 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ)) := by
          have hPpos : 0 < paramP N := paramP_pos N
          have hcube : (paramP N) ^ (3 : ℝ) = paramP N * (paramP N) ^ 2 := by
            have h3 : (3 : ℝ) = 1 + 2 := by norm_num
            rw [h3, Real.rpow_add hPpos, Real.rpow_one, ← Real.rpow_two]
          rw [hcube]
          ring
        rw [h]
        ring
      exact le_trans (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg N)) (le_of_eq h2)
  exact squeeze_zero' (Filter.Eventually.of_forall hnonneg) hle
    (by simpa using hbase.const_mul 3)

set_option maxHeartbeats 1600000 in
lemma tendsto_K0_P2_L2_Tchi0B_div_N (c K : ℝ) (hc : 0 < c) (hK : 0 ≤ K) :
    Tendsto (fun N : ℕ => K0 N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
        * Tchi0B c K N / (N : ℝ)) atTop (nhds 0) := by
  have hbase := tendsto_Pcube_log_Tchi0B_div_N c K hc hK
  have hnonneg : ∀ N : ℕ, 0 ≤ K0 N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
      * Tchi0B c K N / (N : ℝ) := by
    intro N
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (K0_nonneg N) (sq_nonneg _))
        (Real.rpow_nonneg (log_natCast_nonneg N) _))
      (Tchi0B_nonneg c K hc hK N)
  have hle : ∀ᶠ N : ℕ in atTop,
      K0 N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ) * Tchi0B c K N / (N : ℝ)
        ≤ 3 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ) * Tchi0B c K N / (N : ℝ)) :=
    Filter.Eventually.of_forall fun N => by
      have hK0 := K0_le_three_paramP N
      have hL2 : 0 ≤ (Real.log (N : ℝ)) ^ (2 : ℝ) :=
        Real.rpow_nonneg (log_natCast_nonneg N) _
      have hT : 0 ≤ Tchi0B c K N := Tchi0B_nonneg c K hc hK N
      have h1 : K0 N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ) * Tchi0B c K N
          ≤ 3 * paramP N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
              * Tchi0B c K N := by
        have h : K0 N * ((paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ) * Tchi0B c K N)
            ≤ 3 * paramP N
                * ((paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ) * Tchi0B c K N) :=
          mul_le_mul_of_nonneg_right hK0
            (mul_nonneg (mul_nonneg (sq_nonneg _) hL2) hT)
        simpa [mul_assoc] using h
      have h2 : 3 * paramP N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
            * Tchi0B c K N / (N : ℝ)
          = 3 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ)
              * Tchi0B c K N / (N : ℝ)) := by
        have h : 3 * paramP N * (paramP N) ^ 2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
            * Tchi0B c K N
            = 3 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ)
              * Tchi0B c K N) := by
          have hPpos : 0 < paramP N := paramP_pos N
          have hcube : (paramP N) ^ (3 : ℝ) = paramP N * (paramP N) ^ 2 := by
            have h3 : (3 : ℝ) = 1 + 2 := by norm_num
            rw [h3, Real.rpow_add hPpos, Real.rpow_one, ← Real.rpow_two]
          rw [hcube]
          ring
        rw [h]
        ring
      exact le_trans (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg N)) (le_of_eq h2)
  exact squeeze_zero' (Filter.Eventually.of_forall hnonneg) hle
    (by simpa using hbase.const_mul 3)

set_option maxHeartbeats 1600000 in
/-- All nonprincipal `Tchi0` on major arcs are bounded by `Tchi0B c K N`. -/
lemma Tchi0_nonprincipal_le_Tchi0B :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∃ q₁ e₀ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ paramP N →
        ∀ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
        ∀ β : ℝ, |β| ≤ paramDelta N q → 2 * Real.pi * |β| ≤ 1 →
          ‖Tchi0 N q i β‖ ≤ Tchi0B c K N := by
  obtain ⟨c₀, hc₀, K₀, hK₀, q₁, e₀, Nt, hT⟩ := Tchi0_nonprincipal_bound
  obtain ⟨cs, hcs, Cs, hCs, Ns, hSW⟩ := Tchi0_SW_clean q₁
  obtain ⟨Mlog, hMlog⟩ := Filter.eventually_atTop.mp (eventually_log_sq_ge_nat q₁)
  let c := min c₀ cs
  let K := max (max K₀ Cs) 1
  have hc : 0 < c := lt_min hc₀ hcs
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK₀K : K₀ ≤ K := (le_max_left K₀ Cs).trans (le_max_left _ _)
  have hCsK : Cs ≤ K := (le_max_right K₀ Cs).trans (le_max_left _ _)
  have hcc₀ : c ≤ c₀ := min_le_left c₀ cs
  have hccs : c ≤ cs := min_le_right c₀ cs
  refine ⟨c, K, hc, hK, q₁, e₀, max (max (max Nt Ns) Mlog) 100 + 1, ?_⟩
  intro N hN q hq hqP i hi β hβ hβ2
  have hNt : Nt ≤ N := by omega
  have hNs : Ns ≤ N := by omega
  have hN100 : 100 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [Finset.mem_filter] at hi
  have hβP : |β| ≤ paramP N / (N : ℝ) := by
    have hΔ := two_paramDelta_le N q (by omega) hq
    have hh := div_le_div_of_nonneg_right hΔ (by norm_num : (0 : ℝ) ≤ 2)
    have hΔ' : paramDelta N q ≤ paramP N / (N : ℝ) := by
      calc paramDelta N q = (2 * paramDelta N q) / 2 := by ring
        _ ≤ (2 * paramP N / (N : ℝ)) / 2 := hh
        _ = _ := by ring
    exact hβ.trans hΔ'
  by_cases hne : (q, i) = (q₁, e₀)
  · have hqeq : q = q₁ := congrArg Prod.fst hne
    have hieq : i = e₀ := congrArg Prod.snd hne
    subst q
    subst e₀
    have hqlog : (q₁ : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 : ℝ) :=
      hMlog N (by omega)
    have hh := hSW i hi.1 hi.2 N hNs hqlog β hβ2
    have hE : Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) ≤
        Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := by
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (show -cs ≤ -c by linarith) (Real.sqrt_nonneg _))
    have hbase : Cs * ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1) ≤
        K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
          + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
          + Real.sqrt (N : ℝ) + 1) := by
      have h1 : Cs * ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1)
          ≤ Cs * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hE hNpos.le) (le_refl 1)) hCs.le
      have h2 : Cs * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1)
          ≤ K * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1) :=
        mul_le_mul_of_nonneg_right hCsK
          (add_nonneg (mul_nonneg hNpos.le (Real.exp_pos _).le) zero_le_one)
      have h3 : (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1 ≤
          (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
          + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
          + Real.sqrt (N : ℝ) + 1 := by
        have hA : 0 ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by positivity
        have hB : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
        linarith
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hK.le))
    have hf : 1 + 4 * Real.pi * (N : ℝ) * |β| ≤ 1 + 4 * Real.pi * paramP N := by
      have hNβ : (N : ℝ) * |β| ≤ paramP N := by
        simpa [mul_comm] using (le_div_iff₀ hNpos).mp hβP
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hNβ
        (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
    have hfacP : 0 ≤ 1 + 4 * Real.pi * paramP N :=
      add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
        (paramP_pos N).le)
    have hrem0 : 0 ≤ 3 * (paramP N + 1) * Real.log (N : ℝ) := by
      have hP : 0 ≤ paramP N + 1 := by have := (paramP_pos N).le; linarith
      positivity
    have hcoef : (3 * Cs / Real.log 2) *
        ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1) ≤
        (3 / Real.log 2) *
          (K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
          + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
          + Real.sqrt (N : ℝ) + 1)) := by
      calc
        _ = (3 / Real.log 2) *
            (Cs * ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)
    unfold Tchi0B
    calc
      ‖Tchi0 N q₁ i β‖ ≤ (3 * Cs / Real.log 2) *
          (((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1) *
            (1 + 4 * Real.pi * (N : ℝ) * |β|))
          + 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hh
      _ ≤ ((3 / Real.log 2) *
          (K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
          + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
          + Real.sqrt (N : ℝ) + 1))) * (1 + 4 * Real.pi * paramP N)
          + 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        apply add_le_add _ (le_refl _)
        calc
          _ = ((3 * Cs / Real.log 2) *
              ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1)) *
              (1 + 4 * Real.pi * (N : ℝ) * |β|) := by ring
          _ ≤ ((3 * Cs / Real.log 2) *
              ((N : ℝ) * Real.exp (-cs * Real.sqrt (Real.log (N : ℝ))) + 1)) *
              (1 + 4 * Real.pi * paramP N) :=
            mul_le_mul_of_nonneg_left hf (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hfacP
      _ ≤ _ := by
        apply add_le_add _ (le_refl _)
        calc
          _ = (3 / Real.log 2) *
              (K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
              + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
              + Real.sqrt (N : ℝ) + 1)) * (1 + 4 * Real.pi * paramP N) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hrem0) (by positivity)) hfacP
  · exact ((hT q hq i hi.1 hi.2 hne N hNt hqP β hβ2 hβP).trans
      ((Tchi0B_mono_K (c := c₀) hK₀K hK₀.le N).trans
        (Tchi0B_mono (K := K) hcc₀ hK.le N hN100)))

/-- The principal-character part of `Tchi0` matches the main terms up to `C·N/L⁴ + q`. -/
lemma Tchi0_principal_sub_main3_norm_le (N q : ℕ) (β : ℝ) (hq : 0 < q) (hqN : q ≤ N)
    (C : ℝ) (hC : 0 ≤ C)
    (hprime : ‖(∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
      e (β * (p : ℝ))) - (v N β / logN N + Phi N 1 β / (logN N)^2
        + Phi N 2 β / (logN N)^3)‖ ≤ C * (N : ℝ) / (logN N)^4) :
    ‖Tchi0 N q (principalCharLabel q) β - (v N β / logN N + Phi N 1 β / (logN N)^2
        + Phi N 2 β / (logN N)^3)‖ ≤ C * (N : ℝ) / (logN N)^4 + (q : ℝ) := by
  let P := (Finset.range (N + 1)).filter (fun p => p.Prime)
  let M := v N β / logN N + Phi N 1 β / (logN N)^2
  have hsplit : (∑ p ∈ P, e (β * (p : ℝ))) =
      (∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ))) +
        ∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not P (fun p => Nat.Coprime p q)]
  have hnp := noncoprime_prime_exp_norm_le N q β hq hqN
  have hid : Tchi0 N q (principalCharLabel q) β - (M + Phi N 2 β / (logN N)^3) =
      ((∑ p ∈ P, e (β * (p : ℝ))) - (M + Phi N 2 β / (logN N)^3)) -
        ∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ)) := by
    rw [Tchi0_principal_eq_sum_coprime N q β hq]
    change (∑ p ∈ P.filter (fun p => Nat.Coprime p q), e (β * (p : ℝ)))
      - (M + Phi N 2 β / (logN N)^3) = _
    rw [hsplit]
    dsimp [M]
    abel
  rw [hid]
  have htri2 := norm_sub_le
    ((∑ p ∈ P, e (β * (p : ℝ))) - (M + Phi N 2 β / (logN N)^3))
    (∑ p ∈ P.filter (fun p => ¬ Nat.Coprime p q), e (β * (p : ℝ)))
  change ‖(∑ p ∈ P, e (β * (p : ℝ))) - (M + Phi N 2 β / (logN N)^3)‖
    ≤ C * (N : ℝ) / (logN N)^4 at hprime
  exact htri2.trans (add_le_add hprime hnp)

set_option maxHeartbeats 1600000 in
/-- Refined bound for `ES0 - (μ/φ)·Φ₂/L³`. -/
lemma ES0_sub_main_norm_bound :
    ∃ c K C₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 ≤ C₀ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ paramP N → q ≤ N →
        ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ paramDelta N q →
          2 * Real.pi * |β| ≤ 1 →
            ‖ES0 N q a β - muOverPhi q * (Phi N 2 β / (logN N : ℂ) ^ 3)‖ ≤
              (1 / eulerPhi q) * (C₀ * (N : ℝ) / (logN N) ^ 4 + (q : ℝ))
                + Real.sqrt (q : ℝ) * Tchi0B c K N + (q : ℝ) := by
  obtain ⟨c, K, hc, hK, q₁, e₀, Nt, hTchi⟩ := Tchi0_nonprincipal_le_Tchi0B
  obtain ⟨C₀, hC₀, Np, hNp, hprime⟩ := prime_sum_expansion
  refine ⟨c, K, C₀, hc, hK, hC₀.le, max Nt Np + 1, ?_⟩
  intro N hN q hq hqP hqN a ha β hβ hβ2
  have hNt : Nt ≤ N := by omega
  have hNp' : Np ≤ N := by omega
  have hL : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hTpoint : ∀ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
      ‖Tchi0 N q i β‖ ≤ Tchi0B c K N :=
    fun i hi => hTchi N hNt q hq hqP i hi β hβ hβ2
  have hpr := hprime N hNp' β (hβ.trans (paramDelta_le_inv_arcScale N q (by omega) hq))
  have hmain := Tchi0_principal_sub_main3_norm_le N q β (by omega) hqN C₀ hC₀.le hpr
  have hnp := nonprincipal_Tchi0_sum_norm_le N q a β (by omega)
    (Tchi0B c K N) (by
      let S : ℝ := (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
          / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
        + (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))
        + Real.sqrt (N : ℝ) + 1
      have hlogN : 0 ≤ Real.log (N : ℝ) := hL.le
      have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hP : 0 ≤ paramP N := (paramP_pos N).le
      have hS : 0 ≤ S := by dsimp [S]; positivity
      have hrem : 0 ≤ 3 * (paramP N + 1) * Real.log (N : ℝ) := by positivity
      have hinner : 0 ≤ K * S + 3 * (paramP N + 1) * Real.log (N : ℝ) :=
        add_nonneg (mul_nonneg hK.le hS) hrem
      have hfac : 0 ≤ 1 + 4 * Real.pi * paramP N :=
        add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hP)
      have hprod : 0 ≤ (3 / Real.log 2) *
          (K * S + 3 * (paramP N + 1) * Real.log (N : ℝ)) * (1 + 4 * Real.pi * paramP N) :=
        mul_nonneg (mul_nonneg (by positivity) hinner) hfac
      have hlast : 0 ≤ 16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
      unfold Tchi0B
      change 0 ≤ (3 / Real.log 2) *
        (K * S + 3 * (paramP N + 1) * Real.log (N : ℝ)) * (1 + 4 * Real.pi * paramP N) +
        16 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2
      exact add_nonneg hprod hlast) hTpoint
  have hrem := charRemainder0_norm_le N q a β (by omega) hqN
  have hφpos : 0 < eulerPhi q := eulerPhi_pos q (by omega)
  have hmu : ‖muOverPhi q‖ ≤ 1 / eulerPhi q := muOverPhi_norm_le q (by omega)
  have h2 : ‖muOverPhi q * (Tchi0 N q (principalCharLabel q) β -
        (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3))‖
      ≤ (1 / eulerPhi q) * (C₀ * (N : ℝ) / (logN N)^4 + (q : ℝ)) := by
    rw [norm_mul]
    exact mul_le_mul hmu hmain (norm_nonneg _) (div_nonneg zero_le_one hφpos.le)
  unfold ES0
  rw [S0_char_decomposition N q a β ha (by omega)]
  change ‖muOverPhi q * Tchi0 N q (principalCharLabel q) β +
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi0 N q i β) +
      charRemainder0 N q a β -
      muOverPhi q * (v N β / logN N + Phi N 1 β / (logN N)^2)
      - muOverPhi q * (Phi N 2 β / (logN N)^3)‖ ≤ _
  have hgroup : muOverPhi q * Tchi0 N q (principalCharLabel q) β +
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi0 N q i β) +
      charRemainder0 N q a β -
      muOverPhi q * (v N β / logN N + Phi N 1 β / (logN N)^2)
      - muOverPhi q * (Phi N 2 β / (logN N)^3) =
      muOverPhi q * (Tchi0 N q (principalCharLabel q) β -
        (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)) +
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi0 N q i β) +
      charRemainder0 N q a β := by ring
  rw [hgroup]
  have htri := norm_add_le
    (muOverPhi q * (Tchi0 N q (principalCharLabel q) β -
      (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)) +
      (1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi0 N q i β))
    (charRemainder0 N q a β)
  have htri2 := norm_add_le
    (muOverPhi q * (Tchi0 N q (principalCharLabel q) β -
      (v N β / logN N + Phi N 1 β / (logN N)^2 + Phi N 2 β / (logN N)^3)))
    ((1 / (eulerPhi q : ℂ)) *
      (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
        gaussSumValConj q i * chiValue q i a * Tchi0 N q i β))
  linarith

set_option maxHeartbeats 1600000 in
/-- Refined per-arc bound for the `RS` integral. -/
lemma norm_integral_termVRS_refined (N q a : ℕ) (hN : 3 ≤ N) (hq : 1 ≤ q)
    (hqP : (q : ℝ) ≤ paramP N) (B0 Bef : ℝ) (hB0 : 0 ≤ B0) (hBef : 0 ≤ Bef)
    (hES0 : ∀ β : ℝ, |β| ≤ paramDelta N q →
      ‖ES0 N q a β - muOverPhi q * (Phi N 2 β / (logN N : ℂ) ^ 3)‖ ≤ B0)
    (hEF : ∀ β : ℝ, |β| ≤ paramDelta N q → ‖EF N q a β‖ ≤ Bef) :
    ‖∫ β in (-(paramDelta N q))..(paramDelta N q), termVRS N q a β‖ ≤
      (1 / eulerPhi q) * (K0 N * ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3)
        + B0 + Bef / logN N)) := by
  have hL : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hφpos : 0 < eulerPhi q := eulerPhi_pos q (by omega)
  have hcoef0 : 0 ≤ (1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3) + B0 + Bef / logN N := by
    have h1 : 0 ≤ 1 / eulerPhi q := div_nonneg zero_le_one hφpos.le
    have h2 : 0 ≤ 2 * (N : ℝ) / (logN N)^3 := by positivity
    have h3 : 0 ≤ Bef / logN N := div_nonneg hBef hL.le
    exact add_nonneg (add_nonneg (mul_nonneg h1 h2) hB0) h3
  have hΔle : -(paramDelta N q) ≤ paramDelta N q := by
    have := (paramDelta_pos N q (by omega) (by omega)).le
    linarith
  have hpoint : ∀ β ∈ Set.Icc (-(paramDelta N q)) (paramDelta N q),
      ‖termVRS N q a β‖ ≤ (1 / eulerPhi q) *
        ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3) + B0 + Bef / logN N) * ‖v N β‖ := by
    intro β hβ
    have hβΔ : |β| ≤ paramDelta N q := abs_le.mpr ⟨by
      have h1 := hβ.1
      have h2 := hβ.2
      have hΔ : 0 ≤ paramDelta N q := (paramDelta_pos N q (by omega) (by omega)).le
      linarith, hβ.2⟩
    have hE0 := hES0 β hβΔ
    have hRS : RS N q a β = (ES0 N q a β - muOverPhi q * (Phi N 2 β / (logN N : ℂ)^3))
        + (muOverPhi q * (Phi N 2 β / (logN N : ℂ)^3) - EF N q a β / (logN N : ℂ)) := by
      rw [RS_eq_ES0_sub_EF_div N q a β (by omega)]
      ring
    have hΦ : ‖Phi N 2 β / (logN N : ℂ) ^ 3‖ ≤ 2 * (N : ℝ) / (logN N) ^ 3 :=
      Phi_two_div_log_cube_norm_le N (by omega) β
    have hmuΦ : ‖muOverPhi q * (Phi N 2 β / (logN N : ℂ)^3)‖ ≤ (1 / eulerPhi q) *
        (2 * (N : ℝ) / (logN N)^3) :=
      calc ‖muOverPhi q * (Phi N 2 β / (logN N : ℂ)^3)‖
          = ‖muOverPhi q‖ * ‖Phi N 2 β / (logN N : ℂ)^3‖ := norm_mul _ _
        _ ≤ (1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3) :=
          mul_le_mul (muOverPhi_norm_le q (by omega)) hΦ (norm_nonneg _) (by positivity)
    have h3 : ‖EF N q a β / (logN N : ℂ)‖ ≤ Bef / logN N := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
      exact div_le_div_of_nonneg_right (hEF β hβΔ) hL.le
    have hRSnorm : ‖RS N q a β‖ ≤ (1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3)
        + B0 + Bef / logN N := by
      rw [hRS]
      have h1 := norm_add_le (ES0 N q a β - muOverPhi q * (Phi N 2 β / (logN N : ℂ)^3))
        (muOverPhi q * (Phi N 2 β / (logN N : ℂ)^3) - EF N q a β / (logN N : ℂ))
      have h2 := norm_sub_le (muOverPhi q * (Phi N 2 β / (logN N : ℂ)^3))
        (EF N q a β / (logN N : ℂ))
      linarith
    calc ‖termVRS N q a β‖
        = ‖muOverPhi q‖ * ‖v N β‖ * ‖RS N q a β‖ := by
          unfold termVRS
          rw [norm_mul, norm_mul, norm_mul, e_norm, mul_one]
          ring
      _ ≤ (1 / eulerPhi q) * ‖v N β‖ *
          ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3) + B0 + Bef / logN N) := by
          have hmu_v : ‖muOverPhi q‖ * ‖v N β‖ ≤ (1 / eulerPhi q) * ‖v N β‖ :=
            mul_le_mul (muOverPhi_norm_le q (by omega)) (le_refl ‖v N β‖)
              (norm_nonneg _) (div_nonneg zero_le_one hφpos.le)
          exact mul_le_mul hmu_v hRSnorm (norm_nonneg _)
            (mul_nonneg (div_nonneg zero_le_one hφpos.le) (norm_nonneg _))
      _ = (1 / eulerPhi q) *
          ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3) + B0 + Bef / logN N) * ‖v N β‖ := by
          ring
  have hcont : Continuous (termVRS N q a) := continuous_termVRS N q a (by omega)
  have hint : ‖∫ β in (-(paramDelta N q))..(paramDelta N q), termVRS N q a β‖
      ≤ ∫ β in (-(paramDelta N q))..(paramDelta N q), ‖termVRS N q a β‖ :=
    intervalIntegral.norm_integral_le_integral_norm hΔle
  have hmono : ∫ β in (-(paramDelta N q))..(paramDelta N q), ‖termVRS N q a β‖
      ≤ ∫ β in (-(paramDelta N q))..(paramDelta N q),
          (1 / eulerPhi q) * ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3)
            + B0 + Bef / logN N) * ‖v N β‖ :=
    intervalIntegral.integral_mono_on hΔle
      (hcont.norm.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_v N).norm).intervalIntegrable _ _)
      hpoint
  have hconst : ∫ β in (-(paramDelta N q))..(paramDelta N q),
      (1 / eulerPhi q) * ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3)
        + B0 + Bef / logN N) * ‖v N β‖
      = (1 / eulerPhi q) * ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3)
          + B0 + Bef / logN N) *
        ∫ β in (-(paramDelta N q))..(paramDelta N q), ‖v N β‖ :=
    intervalIntegral.integral_const_mul
      ((1 / eulerPhi q) * ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3) + B0 + Bef / logN N))
      (fun x => ‖v N x‖)
  have hv := integral_norm_v_paramDelta_le N q (by omega) hq hqP
  calc ‖∫ β in (-(paramDelta N q))..(paramDelta N q), termVRS N q a β‖
      ≤ ∫ β in (-(paramDelta N q))..(paramDelta N q), ‖termVRS N q a β‖ := hint
    _ ≤ ∫ β in (-(paramDelta N q))..(paramDelta N q),
          (1 / eulerPhi q) * ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3)
            + B0 + Bef / logN N) * ‖v N β‖ := hmono
    _ = (1 / eulerPhi q) * ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3)
          + B0 + Bef / logN N) *
        ∫ β in (-(paramDelta N q))..(paramDelta N q), ‖v N β‖ := hconst
    _ ≤ (1 / eulerPhi q) * ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3)
          + B0 + Bef / logN N) * K0 N :=
      mul_le_mul_of_nonneg_left hv
        (mul_nonneg (div_nonneg zero_le_one hφpos.le) hcoef0)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- Bound for `VcrossEF`. -/
lemma norm_VcrossEF_le (N : ℕ) (hN : 100 ≤ N) (e₁ e₂ e₃ K' : ℝ) (hK' : 0 < K')
    (hEFper : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), ∀ β : ℝ,
      |β| ≤ paramDelta N p.1 → ‖EF N p.1 p.2 β‖ ≤ Mg N e₁ e₂ e₃ K')
    (hEFzero : ∀ β : ℝ, |β| ≤ paramDelta N 1 →
      ‖EF N 1 0 β‖ ≤ Mg N e₁ e₂ e₃ K') :
    ‖VcrossEF N‖ ≤ 16 * (paramP N)^3 * (Mg N e₁ e₂ e₃ K') / (logN N)^2 := by
  have hMg : 0 ≤ Mg N e₁ e₂ e₃ K' := Mg_nonneg N (by omega) hK'
  have hg : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      ‖∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFPhi N p.1 p.2 β‖
        ≤ 2 * paramP N * (Mg N e₁ e₂ e₃ K') / (logN N)^2 := by
    intro p hp
    have hp1 : 1 ≤ p.1 := by
      have := mem_majorArcIndex.mp (Finset.mem_filter.mp hp).1
      omega
    exact norm_integral_termEFPhi_le N p.1 p.2 (by omega) hp1
      (Mg N e₁ e₂ e₃ K') hMg (fun β hβ => hEFper p hp β hβ)
  have hz : ‖∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFPhi N 1 0 β‖
      ≤ 2 * paramP N * (Mg N e₁ e₂ e₃ K') / (logN N)^2 :=
    norm_integral_termEFPhi_le N 1 0 (by omega) (by norm_num)
      (Mg N e₁ e₂ e₃ K') hMg (fun β hβ => hEFzero β hβ)
  have hsum := norm_majorArc_sum_le N
    (fun q a => ∫ β in (-(paramDelta N q))..(paramDelta N q), termEFPhi N q a β)
    (2 * paramP N * (Mg N e₁ e₂ e₃ K') / (logN N)^2) hg hz
  have hC0 : 0 ≤ 2 * paramP N * (Mg N e₁ e₂ e₃ K') / (logN N)^2 := by
    have hP : 0 < paramP N := paramP_pos N
    have hL : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    positivity
  unfold VcrossEF
  calc ‖(∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
            (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFPhi N p.1 p.2 β)) +
        (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFPhi N 1 0 β)‖
      ≤ (((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ) *
          (2 * paramP N * (Mg N e₁ e₂ e₃ K') / (logN N)^2)
        + 2 * paramP N * (Mg N e₁ e₂ e₃ K') / (logN N)^2 := hsum
    _ = ((((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ) + 1) *
          (2 * paramP N * (Mg N e₁ e₂ e₃ K') / (logN N)^2) := by ring
    _ ≤ 8 * (paramP N)^2 * (2 * paramP N * (Mg N e₁ e₂ e₃ K') / (logN N)^2) :=
        mul_le_mul_of_nonneg_right (card_filter_add_one_le N) hC0
    _ = 16 * (paramP N)^3 * (Mg N e₁ e₂ e₃ K') / (logN N)^2 := by ring

set_option maxHeartbeats 1600000 in
/-- Bound for `VEFRS`. -/
lemma norm_VEFRS_le (N : ℕ) (hN : 100 ≤ N) (e₁ e₂ e₃ K' : ℝ) (hK' : 0 < K')
    (hEFper : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), ∀ β : ℝ,
      |β| ≤ paramDelta N p.1 → ‖EF N p.1 p.2 β‖ ≤ Mg N e₁ e₂ e₃ K')
    (hEFzero : ∀ β : ℝ, |β| ≤ paramDelta N 1 →
      ‖EF N 1 0 β‖ ≤ Mg N e₁ e₂ e₃ K') :
    ‖VEFRS N‖ ≤ 64 * (paramP N)^3 * (Mg N e₁ e₂ e₃ K') := by
  have hMg : 0 ≤ Mg N e₁ e₂ e₃ K' := Mg_nonneg N (by omega) hK'
  have hg : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      ‖∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFRS N p.1 p.2 β‖
        ≤ 8 * paramP N * (Mg N e₁ e₂ e₃ K') := by
    intro p hp
    have hp1 : 1 ≤ p.1 := by
      have := mem_majorArcIndex.mp (Finset.mem_filter.mp hp).1
      omega
    exact norm_integral_termEFRS_le N p.1 p.2 (by omega) hp1
      (Mg N e₁ e₂ e₃ K') hMg (fun β hβ => hEFper p hp β hβ)
  have hz : ‖∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFRS N 1 0 β‖
      ≤ 8 * paramP N * (Mg N e₁ e₂ e₃ K') :=
    norm_integral_termEFRS_le N 1 0 (by omega) (by norm_num)
      (Mg N e₁ e₂ e₃ K') hMg (fun β hβ => hEFzero β hβ)
  have hsum := norm_majorArc_sum_le N
    (fun q a => ∫ β in (-(paramDelta N q))..(paramDelta N q), termEFRS N q a β)
    (8 * paramP N * (Mg N e₁ e₂ e₃ K')) hg hz
  have hC0 : 0 ≤ 8 * paramP N * (Mg N e₁ e₂ e₃ K') := by
    have hP : 0 < paramP N := paramP_pos N
    positivity
  unfold VEFRS
  calc ‖(∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
            (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termEFRS N p.1 p.2 β)) +
        (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termEFRS N 1 0 β)‖
      ≤ (((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ) *
          (8 * paramP N * (Mg N e₁ e₂ e₃ K'))
        + 8 * paramP N * (Mg N e₁ e₂ e₃ K') := hsum
    _ = ((((majorArcIndex N).filter (fun p => 1 ≤ p.2)).card : ℝ) + 1) *
          (8 * paramP N * (Mg N e₁ e₂ e₃ K')) := by ring
    _ ≤ 8 * (paramP N)^2 * (8 * paramP N * (Mg N e₁ e₂ e₃ K')) :=
        mul_le_mul_of_nonneg_right (card_filter_add_one_le N) hC0
    _ = 64 * (paramP N)^3 * (Mg N e₁ e₂ e₃ K') := by ring

set_option maxHeartbeats 1600000 in
/-- Bound for `VcrossRS`. -/
lemma norm_VcrossRS_le (N : ℕ) (hN : 100 ≤ N)
    (hsep : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP4 : (4 : ℝ) ≤ paramP N)
    (c K C₀ Cphi : ℝ) (hc : 0 < c) (hK : 0 < K) (hC₀ : 0 ≤ C₀) (hCphi : 0 ≤ Cphi)
    (hphi : ∀ n : ℕ, 2 ≤ n → (n : ℝ) / eulerPhi n ≤ Cphi * Real.log (n : ℝ))
    (hES0 : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ paramP N → q ≤ N → ∀ a : ℕ, Nat.Coprime a q →
      ∀ β : ℝ, |β| ≤ paramDelta N q → 2 * Real.pi * |β| ≤ 1 →
        ‖ES0 N q a β - muOverPhi q * (Phi N 2 β / (logN N : ℂ) ^ 3)‖ ≤
          (1 / eulerPhi q) * (C₀ * (N : ℝ) / (logN N)^4 + (q : ℝ))
            + Real.sqrt (q : ℝ) * Tchi0B c K N + (q : ℝ))
    (e₁ e₂ e₃ K' : ℝ) (hK' : 0 < K')
    (hEFper : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), ∀ β : ℝ,
      |β| ≤ paramDelta N p.1 → ‖EF N p.1 p.2 β‖ ≤ Mg N e₁ e₂ e₃ K')
    (hEFzero : ∀ β : ℝ, |β| ≤ paramDelta N 1 →
      ‖EF N 1 0 β‖ ≤ Mg N e₁ e₂ e₃ K') :
    ‖VcrossRS N‖ ≤ K0 N *
        ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 + 1) *
          (2 + Cphi * (Real.log (paramP N))^2)
        + 2 * (paramP N)^2 * (2 + Tchi0B c K N)
        + (2 + Tchi0B c K N)
        + (paramP N + 1) * (Mg N e₁ e₂ e₃ K' / logN N)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : 0 < paramP N := paramP_pos N
  have hfloor4 : 4 ≤ Nat.floor (paramP N) := Nat.le_floor hP4
  have hfloor2 : 2 ≤ Nat.floor (paramP N) := by omega
  have hfloor1 : 1 ≤ Nat.floor (paramP N) := by omega
  have hfloorP : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le hPpos.le
  have hπP : 2 * Real.pi * paramP N ≤ (N : ℝ) := by
    have hπ4 : Real.pi ≤ paramP N := Real.pi_le_four.trans hP4
    nlinarith [hπ4, hsep, hPpos.le]
  have hPleN : paramP N ≤ (N : ℝ) := by
    nlinarith [hπP, Real.pi_gt_three, hPpos.le]
  have h2β : ∀ q : ℕ, 1 ≤ q → ∀ β : ℝ, |β| ≤ paramDelta N q →
      2 * Real.pi * |β| ≤ 1 := by
    intro q hq β hβ
    have hΔ := two_paramDelta_le N q (by omega) hq
    have hβ'' : 2 * |β| ≤ 2 * paramP N / (N : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hβ (by norm_num)) hΔ
    calc 2 * Real.pi * |β| = Real.pi * (2 * |β|) := by ring
      _ ≤ Real.pi * (2 * paramP N / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hβ'' Real.pi_pos.le
      _ = (2 * Real.pi * paramP N) / (N : ℝ) := by ring
      _ ≤ 1 := by rw [div_le_one hNpos]; exact hπP
  have hT0 : 0 ≤ Tchi0B c K N := Tchi0B_nonneg c K hc hK.le N
  have hMg0 : 0 ≤ Mg N e₁ e₂ e₃ K' := Mg_nonneg N (by omega) hK'
  have hMgL0 : 0 ≤ Mg N e₁ e₂ e₃ K' / logN N := div_nonneg hMg0 hL.le
  have hA34 : 0 ≤ 2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 := by positivity
  have hx : 0 ≤ Cphi * (Real.log (paramP N))^2 := mul_nonneg hCphi (sq_nonneg _)
  set G : ℕ → ℕ → ℝ := fun q _ => (1 / eulerPhi q) * (K0 N *
    ((1 / eulerPhi q) * (2 * (N : ℝ) / (logN N)^3) +
      ((1 / eulerPhi q) * (C₀ * (N : ℝ) / (logN N)^4 + (q : ℝ)) +
        Real.sqrt (q : ℝ) * Tchi0B c K N + (q : ℝ)) + Mg N e₁ e₂ e₃ K' / logN N))
  have hbound : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      ‖∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termVRS N p.1 p.2 β‖
        ≤ G p.1 p.2 := by
    intro p hp
    have hpIdx := (Finset.mem_filter.mp hp).1
    have hp1 : 1 ≤ p.1 := (mem_majorArcIndex.mp hpIdx).1
    have hpfloor : p.1 ≤ Nat.floor (paramP N) := (mem_majorArcIndex.mp hpIdx).2.1
    have hp1P : (p.1 : ℝ) ≤ paramP N :=
      le_trans (Nat.cast_le.mpr hpfloor) hfloorP
    have hp1N : p.1 ≤ N := by exact_mod_cast (le_trans hp1P hPleN)
    have hcop : Nat.Coprime p.2 p.1 := (mem_majorArcIndex.mp hpIdx).2.2.2
    have hr := norm_integral_termVRS_refined N p.1 p.2 (by omega) hp1 hp1P
      ((1 / eulerPhi p.1) * (C₀ * (N : ℝ) / (logN N)^4 + (p.1 : ℝ)) +
        Real.sqrt (p.1 : ℝ) * Tchi0B c K N + (p.1 : ℝ))
      (Mg N e₁ e₂ e₃ K')
      (add_nonneg (add_nonneg
        (mul_nonneg (div_nonneg zero_le_one (eulerPhi_pos p.1 (by omega)).le)
          (by positivity))
        (mul_nonneg (Real.sqrt_nonneg _) hT0)) (Nat.cast_nonneg _))
      hMg0
      (fun β hβ => hES0 p.1 hp1 hp1P hp1N p.2 hcop β hβ (h2β p.1 hp1 β hβ))
      (fun β hβ => hEFper p hp β hβ)
    dsimp only [G]
    exact hr
  have hzero : ‖∫ β in (-(paramDelta N 1))..(paramDelta N 1), termVRS N 1 0 β‖
      ≤ G 1 0 := by
    have hr := norm_integral_termVRS_refined N 1 0 (by omega) (by norm_num)
      (by simpa using hP1)
      ((1 / eulerPhi 1) * (C₀ * (N : ℝ) / (logN N)^4 + ((1 : ℕ) : ℝ)) +
        Real.sqrt ((1 : ℕ) : ℝ) * Tchi0B c K N + ((1 : ℕ) : ℝ))
      (Mg N e₁ e₂ e₃ K')
      (add_nonneg (add_nonneg
        (mul_nonneg (div_nonneg zero_le_one (eulerPhi_pos 1 (by norm_num)).le)
          (by positivity))
        (mul_nonneg (Real.sqrt_nonneg _) hT0)) (Nat.cast_nonneg _))
      hMg0
      (fun β hβ => by
        have h := hES0 1 (by norm_num) (by simpa using hP1) (by omega) 0 (by decide) β hβ
          (h2β 1 (by norm_num) β hβ)
        simpa [Nat.cast_one] using h)
      hEFzero
    dsimp only [G]
    exact hr
  set Sset := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)
  have hsumG : (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), G p.1 p.2) + G 1 0
      = ∑ q ∈ Sset,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), G q a := by
    have hnot : (∑ p ∈ (majorArcIndex N).filter (fun p => ¬ 1 ≤ p.2), G p.1 p.2)
        = G 1 0 := by
      rw [majorArcIndex_filter_zero N hfloor1, Finset.sum_singleton]
    have hadd := Finset.sum_filter_add_sum_filter_not (majorArcIndex N)
      (fun p => 1 ≤ p.2) (fun p => G p.1 p.2)
    have hsum := sum_majorArcIndex_eq_real N G
    rw [hnot, hsum] at hadd
    exact hadd
  have hSsub : Sset ⊆ Finset.Icc 1 (Nat.floor (paramP N)) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hScard : Sset.card ≤ Nat.floor (paramP N) := by
    have hSeq : Sset = (Finset.range (Nat.floor (paramP N))).image (fun k => k + 1) := by
      ext q
      simp only [Sset, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hqrange, hqpos⟩
        exact ⟨q - 1, by omega, by omega⟩
      · rintro ⟨k, hkrange, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hSeq]
    exact Finset.card_image_le.trans (by rw [Finset.card_range])
  have hScardR : (Sset.card : ℝ) ≤ paramP N :=
    (by exact_mod_cast hScard : (Sset.card : ℝ) ≤ (Nat.floor (paramP N) : ℝ)).trans hfloorP
  have hSumq : (∑ q ∈ Sset, (q : ℝ)) ≤ paramP N * paramP N := by
    have h1 : (∑ q ∈ Sset, (q : ℝ)) ≤ Sset.card • (Nat.floor (paramP N) : ℝ) :=
      Finset.sum_le_card_nsmul Sset (fun q => (q : ℝ)) (Nat.floor (paramP N) : ℝ)
        (fun q hq => by exact_mod_cast (Finset.mem_Icc.mp (hSsub hq)).2)
    calc (∑ q ∈ Sset, (q : ℝ)) ≤ Sset.card • (Nat.floor (paramP N) : ℝ) := h1
      _ = (Sset.card : ℝ) * (Nat.floor (paramP N) : ℝ) := by rw [nsmul_eq_mul]
      _ ≤ (Nat.floor (paramP N) : ℝ) * (Nat.floor (paramP N) : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hScard) (Nat.cast_nonneg _)
      _ ≤ paramP N * paramP N :=
        mul_le_mul hfloorP hfloorP (Nat.cast_nonneg _) hPpos.le
  have hSumqphi : (∑ q ∈ Sset, (q : ℝ) / eulerPhi q) ≤ paramP N * paramP N := by
    have hterm : ∀ q ∈ Sset, (q : ℝ) / eulerPhi q ≤ (q : ℝ) := by
      intro q hq
      have hq0 : 0 < q := (Finset.mem_filter.mp hq).2
      have h1 : (1 : ℝ) ≤ eulerPhi q := by
        have hpos : 0 < Nat.totient q := Nat.totient_pos.mpr hq0
        have hle : 1 ≤ Nat.totient q := Nat.succ_le_of_lt hpos
        have hR : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast hle
        simpa [eulerPhi] using hR
      rw [div_le_iff₀ (eulerPhi_pos q hq0)]
      calc (q : ℝ) = (q : ℝ) * 1 := (mul_one _).symm
        _ ≤ (q : ℝ) * eulerPhi q :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
    exact (Finset.sum_le_sum hterm).trans hSumq
  have hSumsqrt : (∑ q ∈ Sset, Real.sqrt (q : ℝ)) ≤ paramP N * paramP N := by
    have hterm : ∀ q ∈ Sset, Real.sqrt (q : ℝ) ≤ (q : ℝ) := by
      intro q hq
      have hq0 : 0 < q := (Finset.mem_filter.mp hq).2
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (show 1 ≤ q from by omega)
      exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg q, by nlinarith⟩
    exact (Finset.sum_le_sum hterm).trans hSumq
  have hSuminv : (∑ q ∈ Sset, 1 / eulerPhi q) ≤ 1 + Cphi * (Real.log (paramP N))^2 :=
    sum_inv_eulerPhi_le Cphi hphi N hfloor2
  have hGq : ∀ q ∈ Sset,
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), G q a)
        = K0 N * ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 + (q : ℝ))
              / eulerPhi q
            + Real.sqrt (q : ℝ) * Tchi0B c K N + (q : ℝ) + Mg N e₁ e₂ e₃ K' / logN N) := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_filter.mp hq).2
    simp only [G]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
      have h1 := Nat.totient_eq_card_coprime q
      have hfilter : (Finset.range q).filter (fun a => Nat.Coprime a q)
          = (Finset.range q).filter (fun a => q.Coprime a) := by
        apply Finset.filter_congr
        intro a ha
        rw [Nat.coprime_comm]
      rw [hfilter]
      exact h1.symm
    rw [hcard]
    have hφ : (Nat.totient q : ℝ) = eulerPhi q := rfl
    rw [hφ]
    field_simp [(eulerPhi_pos q hq0).ne', hL.ne']
    ring
  have hdec : (∑ q ∈ Sset,
        ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 + (q : ℝ)) / eulerPhi q
          + Real.sqrt (q : ℝ) * Tchi0B c K N + (q : ℝ) + Mg N e₁ e₂ e₃ K' / logN N))
      = (2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4)
          * (∑ q ∈ Sset, 1 / eulerPhi q)
        + (∑ q ∈ Sset, (q : ℝ) / eulerPhi q)
        + (∑ q ∈ Sset, Real.sqrt (q : ℝ)) * Tchi0B c K N
        + ∑ q ∈ Sset, (q : ℝ)
        + (Sset.card : ℝ) * (Mg N e₁ e₂ e₃ K' / logN N) := by
    rw [Finset.sum_congr rfl (fun q _ => by rw [add_div]),
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib,
      show (∑ q ∈ Sset, Real.sqrt (q : ℝ) * Tchi0B c K N)
        = (∑ q ∈ Sset, Real.sqrt (q : ℝ)) * Tchi0B c K N from by
        rw [← Finset.sum_mul],
      show (∑ q ∈ Sset, Mg N e₁ e₂ e₃ K' / logN N)
        = (Sset.card : ℝ) * (Mg N e₁ e₂ e₃ K' / logN N) from by
        rw [Finset.sum_const, nsmul_eq_mul],
      show (∑ q ∈ Sset,
          (2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4) / eulerPhi q)
        = (2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4)
            * (∑ q ∈ Sset, 1 / eulerPhi q) from by
        rw [Finset.sum_congr rfl (fun q _ => by rw [div_eq_mul_one_div]),
          ← Finset.mul_sum]]
  have hSumAll : (∑ q ∈ Sset,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), G q a)
      ≤ K0 N * ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4)
          * (1 + Cphi * (Real.log (paramP N))^2)
        + 2 * (paramP N * paramP N)
        + paramP N * paramP N * Tchi0B c K N
        + paramP N * (Mg N e₁ e₂ e₃ K' / logN N)) := by
    have h2 : (∑ q ∈ Sset,
          ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 + (q : ℝ)) / eulerPhi q
            + Real.sqrt (q : ℝ) * Tchi0B c K N + (q : ℝ) + Mg N e₁ e₂ e₃ K' / logN N))
        ≤ (2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4)
            * (1 + Cphi * (Real.log (paramP N))^2)
          + paramP N * paramP N
          + paramP N * paramP N * Tchi0B c K N
          + paramP N * paramP N
          + paramP N * (Mg N e₁ e₂ e₃ K' / logN N) := by
      rw [hdec]
      have ha := mul_le_mul_of_nonneg_left hSuminv hA34
      have hb := mul_le_mul_of_nonneg_right hSumsqrt hT0
      have hc := mul_le_mul_of_nonneg_right hScardR hMgL0
      linarith
    calc (∑ q ∈ Sset,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), G q a)
        = K0 N * (∑ q ∈ Sset,
            ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 + (q : ℝ)) / eulerPhi q
              + Real.sqrt (q : ℝ) * Tchi0B c K N + (q : ℝ)
              + Mg N e₁ e₂ e₃ K' / logN N)) := by
          rw [Finset.sum_congr rfl hGq, ← Finset.mul_sum]
      _ ≤ K0 N * ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4)
            * (1 + Cphi * (Real.log (paramP N))^2)
          + paramP N * paramP N
          + paramP N * paramP N * Tchi0B c K N
          + paramP N * paramP N
          + paramP N * (Mg N e₁ e₂ e₃ K' / logN N)) :=
        mul_le_mul_of_nonneg_left h2 (K0_nonneg N)
      _ ≤ K0 N * ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4)
            * (1 + Cphi * (Real.log (paramP N))^2)
          + 2 * (paramP N * paramP N)
          + paramP N * paramP N * Tchi0B c K N
          + paramP N * (Mg N e₁ e₂ e₃ K' / logN N)) := by
        apply mul_le_mul_of_nonneg_left _ (K0_nonneg N)
        ring_nf
        exact le_refl _
  have hnormsum : ‖∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
        e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
          (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termVRS N p.1 p.2 β)‖
      ≤ ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), G p.1 p.2 := by
    calc ‖∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
            e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termVRS N p.1 p.2 β)‖
        ≤ ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
            ‖e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
              (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termVRS N p.1 p.2 β)‖ :=
          norm_sum_le _ _
      _ = ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
            ‖∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termVRS N p.1 p.2 β‖ := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [norm_mul, e_norm, one_mul]
      _ ≤ ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), G p.1 p.2 :=
          Finset.sum_le_sum hbound
  unfold VcrossRS
  calc ‖(∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
            (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termVRS N p.1 p.2 β)) +
        (∫ β in (-(paramDelta N 1))..(paramDelta N 1), termVRS N 1 0 β)‖
      ≤ ‖∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N : ℝ) * ((p.2 : ℝ) / (p.1 : ℝ))) *
            (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), termVRS N p.1 p.2 β)‖ +
        ‖∫ β in (-(paramDelta N 1))..(paramDelta N 1), termVRS N 1 0 β‖ := norm_add_le _ _
    _ ≤ (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2), G p.1 p.2) + G 1 0 :=
        add_le_add hnormsum hzero
    _ = ∑ q ∈ Sset,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), G q a := hsumG
    _ ≤ K0 N * ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4)
          * (1 + Cphi * (Real.log (paramP N))^2)
        + 2 * (paramP N * paramP N)
        + paramP N * paramP N * Tchi0B c K N
        + paramP N * (Mg N e₁ e₂ e₃ K' / logN N)) := hSumAll
    _ ≤ K0 N *
        ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 + 1) *
          (2 + Cphi * (Real.log (paramP N))^2)
        + 2 * (paramP N)^2 * (2 + Tchi0B c K N)
        + (2 + Tchi0B c K N)
        + (paramP N + 1) * (Mg N e₁ e₂ e₃ K' / logN N)) := by
        apply mul_le_mul_of_nonneg_left _ (K0_nonneg N)
        have e1 : (2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4)
              * (1 + Cphi * (Real.log (paramP N))^2)
            ≤ (2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4)
              * (2 + Cphi * (Real.log (paramP N))^2) :=
          mul_le_mul_of_nonneg_left (by linarith) hA34
        have e2 : (2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4)
              * (2 + Cphi * (Real.log (paramP N))^2)
            ≤ (2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 + 1)
              * (2 + Cphi * (Real.log (paramP N))^2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith [hx])
        have e3 : 2 * (paramP N * paramP N) + paramP N * paramP N * Tchi0B c K N
            ≤ 2 * (paramP N)^2 * (2 + Tchi0B c K N) + (2 + Tchi0B c K N) := by
          have hP2 : 0 ≤ paramP N * paramP N := mul_self_nonneg _
          have hP2T : 0 ≤ paramP N * paramP N * Tchi0B c K N :=
            mul_nonneg hP2 hT0
          have hdiff : 2 * (paramP N)^2 * (2 + Tchi0B c K N)
                + (2 + Tchi0B c K N)
              = (2 * (paramP N * paramP N)
                    + paramP N * paramP N * Tchi0B c K N)
                  + (2 * (paramP N * paramP N)
                    + paramP N * paramP N * Tchi0B c K N
                    + 2 + Tchi0B c K N) := by ring
          rw [hdiff]
          linarith [hP2, hP2T, hT0]
        have e4 : paramP N * (Mg N e₁ e₂ e₃ K' / logN N)
            ≤ (paramP N + 1) * (Mg N e₁ e₂ e₃ K' / logN N) :=
          mul_le_mul_of_nonneg_right (by linarith [hP1]) hMgL0
        linarith [e1.trans e2, e3, e4]

/-- `K0 · (P+1) · L · Mg / N → 0`. -/
lemma tendsto_K0_P1_L_Mg_div_N {e₁ e₂ e₃ K' : ℝ}
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) (he₃ : 0 < e₃) (hK' : 0 < K') :
    Tendsto (fun N : ℕ => K0 N * (paramP N + 1) * Real.log (N : ℝ)
        * Mg N e₁ e₂ e₃ K' / (N : ℝ)) atTop (nhds 0) := by
  have hkey : (fun N : ℕ => (6 * (paramP N * paramP N * paramP N * Real.log (N : ℝ)
          * Mg N e₁ e₂ e₃ K')) / (N : ℝ)) =ᶠ[atTop]
      (fun N : ℕ => 6 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (1 : ℝ)
        * Mg N e₁ e₂ e₃ K' / (N : ℝ))) :=
    by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      field_simp [hNne]
      simp only [Real.rpow_one]
      rw [show (paramP N) ^ (3 : ℝ) = (paramP N) ^ (3 : ℕ)
        from Real.rpow_natCast (paramP N) 3]
      ring
  have hbase : Tendsto (fun N : ℕ => (6 * (paramP N * paramP N * paramP N
        * Real.log (N : ℝ) * Mg N e₁ e₂ e₃ K')) / (N : ℝ)) atTop (nhds 0) := by
    simpa using (tendsto_congr' hkey).mpr
      ((tendsto_Pcube_log_Mg_div_N he₁ he₂ he₃ hK'
        (by norm_num : (0 : ℝ) ≤ 1)).const_mul 6)
  have hnonneg : ∀ᶠ N : ℕ in atTop,
      0 ≤ K0 N * (paramP N + 1) * Real.log (N : ℝ) * Mg N e₁ e₂ e₃ K' / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 100] with N hN
    have hMg : 0 ≤ Mg N e₁ e₂ e₃ K' := Mg_nonneg N hN hK'
    have hL0 : 0 ≤ Real.log (N : ℝ) := log_natCast_nonneg N
    have hP : 0 ≤ paramP N + 1 := by
      have := (paramP_pos N).le
      linarith
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (K0_nonneg N) hP) hL0) hMg)
      (Nat.cast_nonneg N)
  have hle : ∀ᶠ N : ℕ in atTop,
      K0 N * (paramP N + 1) * Real.log (N : ℝ) * Mg N e₁ e₂ e₃ K' / (N : ℝ)
        ≤ (6 * (paramP N * paramP N * paramP N * Real.log (N : ℝ)
          * Mg N e₁ e₂ e₃ K')) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 100] with N hN
    have hMg : 0 ≤ Mg N e₁ e₂ e₃ K' := Mg_nonneg N hN hK'
    have hL0 : 0 ≤ Real.log (N : ℝ) := log_natCast_nonneg N
    have hP1 : 1 ≤ paramP N := paramP_ge_one N
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 0 < N from by omega)
    have h1 : K0 N ≤ 3 * paramP N := K0_le_three_paramP N
    have h2 : paramP N + 1 ≤ 2 * paramP N := by linarith
    have h3 : K0 N * (paramP N + 1) ≤ 6 * (paramP N * paramP N * paramP N) := by
      calc K0 N * (paramP N + 1) ≤ (3 * paramP N) * (2 * paramP N) :=
          mul_le_mul h1 h2 (by linarith) (by linarith [hP1])
        _ ≤ 6 * (paramP N * paramP N * paramP N) := by nlinarith [hP1]
    have h4 : K0 N * (paramP N + 1) * Real.log (N : ℝ) * Mg N e₁ e₂ e₃ K'
        ≤ 6 * (paramP N * paramP N * paramP N * Real.log (N : ℝ)
          * Mg N e₁ e₂ e₃ K') := by
      have hnn := mul_nonneg hL0 hMg
      nlinarith [h3, hnn]
    exact div_le_div_of_nonneg_right h4 hNpos.le
  exact squeeze_zero' hnonneg hle hbase

set_option maxHeartbeats 3200000 in
/-- The three major-arc remainder integrals are `o(N/L²)`.

`Vremainder = VcrossRS + VcrossEF + VEFRS` collects `(μ/φ)·v·R_S`,
`(μ/φ)·E_F·Φ₁/L²` and `E_F·R_S`. The kernel defect is already
`o(N/L²)` (`kernelDefect_o` in Chapter 12m); this is the remaining piece of
`Vmin_kernel_remainder_o`, and it is not a restatement of `Vmin_major_arc`. -/
theorem Vremainder_o :
    Tendsto (fun N : ℕ =>
        ‖Vremainder N‖ / ((N : ℝ) / (logN N) ^ 2))
      atTop (nhds 0) := by
  obtain ⟨e₁, e₂, e₃, K', hpos, Nabs, hEFall⟩ := EF_le_Mg_on_major
  obtain ⟨he₁, he₂, he₃, hK'⟩ := hpos
  obtain ⟨c, K, C₀, hc, hK, hC₀, N₀, hES0all⟩ := ES0_sub_main_norm_bound
  obtain ⟨Cphi, hCphi, hphi⟩ := eulerPhi_quotient_log_bound
  -- The `VcrossEF` piece: dominated by `16 · P³ · L⁰ · Mg / N → 0`.
  have hEFdom : ∀ᶠ N : ℕ in atTop,
      ‖VcrossEF N‖ / ((N : ℝ) / (logN N) ^ 2)
        ≤ 16 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (0 : ℝ)
          * Mg N e₁ e₂ e₃ K' / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max Nabs 100),
      eventually_two_paramP_sq_le_N] with N hN hsep
    have hN1 : 1 < N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hL : 0 < logN N := Real.log_pos (by exact_mod_cast hN1)
    have hLne : logN N ≠ 0 := ne_of_gt hL
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hden : 0 < (N : ℝ) / (logN N)^2 := div_pos hNpos (pow_pos hL 2)
    have hb := norm_VcrossEF_le N (by omega) e₁ e₂ e₃ K' hK'
      (hEFall N (by omega) hsep).1 (hEFall N (by omega) hsep).2
    calc ‖VcrossEF N‖ / ((N : ℝ) / (logN N)^2)
        ≤ (16 * (paramP N)^3 * (Mg N e₁ e₂ e₃ K') / (logN N)^2) /
          ((N : ℝ) / (logN N)^2) := div_le_div_of_nonneg_right hb hden.le
      _ = 16 * (paramP N)^3 * (Mg N e₁ e₂ e₃ K') / (N : ℝ) := by
          field_simp [hLne, hNne]
      _ = 16 * ((paramP N)^(3:ℝ) * (Real.log (N:ℝ))^(0:ℝ)
            * Mg N e₁ e₂ e₃ K' / (N:ℝ)) := by
          field_simp [hNne]
          simp only [Real.rpow_zero, mul_one, ← Real.rpow_natCast]
          ring
  have hEFbase : Tendsto (fun N : ℕ => 16 * ((paramP N) ^ (3 : ℝ)
      * (Real.log (N : ℝ)) ^ (0 : ℝ) * Mg N e₁ e₂ e₃ K' / (N : ℝ)))
      atTop (nhds 0) := by
    simpa using (tendsto_Pcube_log_Mg_div_N he₁ he₂ he₃ hK'
      (by norm_num : (0 : ℝ) ≤ 0)).const_mul 16
  -- The `VEFRS` piece: dominated by `64 · P³ · L² · Mg / N → 0`.
  have hEFRSdom : ∀ᶠ N : ℕ in atTop,
      ‖VEFRS N‖ / ((N : ℝ) / (logN N) ^ 2)
        ≤ 64 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ)
          * Mg N e₁ e₂ e₃ K' / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max Nabs 100),
      eventually_two_paramP_sq_le_N] with N hN hsep
    have hN1 : 1 < N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hL : 0 < logN N := Real.log_pos (by exact_mod_cast hN1)
    have hLne : logN N ≠ 0 := ne_of_gt hL
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hden : 0 < (N : ℝ) / (logN N)^2 := div_pos hNpos (pow_pos hL 2)
    have hb := norm_VEFRS_le N (by omega) e₁ e₂ e₃ K' hK'
      (hEFall N (by omega) hsep).1 (hEFall N (by omega) hsep).2
    calc ‖VEFRS N‖ / ((N : ℝ) / (logN N)^2)
        ≤ (64 * (paramP N)^3 * (Mg N e₁ e₂ e₃ K')) / ((N : ℝ) / (logN N)^2) :=
          div_le_div_of_nonneg_right hb hden.le
      _ = 64 * (paramP N)^3 * (Mg N e₁ e₂ e₃ K') * (logN N)^2 / (N : ℝ) := by
          field_simp [hLne, hNne]
      _ = 64 * ((paramP N)^(3:ℝ) * (Real.log (N:ℝ))^(2:ℝ)
            * Mg N e₁ e₂ e₃ K' / (N:ℝ)) := by
          simp only [logN, ← Real.rpow_natCast]
          ring
  have hEFRSbase : Tendsto (fun N : ℕ => 64 * ((paramP N) ^ (3 : ℝ)
      * (Real.log (N : ℝ)) ^ (2 : ℝ) * Mg N e₁ e₂ e₃ K' / (N : ℝ)))
      atTop (nhds 0) := by
    simpa using (tendsto_Pcube_log_Mg_div_N he₁ he₂ he₃ hK'
      (by norm_num : (0 : ℝ) ≤ 2)).const_mul 64
  -- The `VcrossRS` piece: dominated by an explicit sum of `→ 0` functions.
  have hRSdom : ∀ᶠ N : ℕ in atTop,
      ‖VcrossRS N‖ / ((N : ℝ) / (logN N) ^ 2)
        ≤ 4 * (K0 N / Real.log (N : ℝ))
          + (2 * Cphi) * (K0 N / Real.sqrt (Real.log (N : ℝ)))
          + (2 * C₀) * ((K0 N / Real.log (N : ℝ)) * (Real.log (N : ℝ))⁻¹)
          + (C₀ * Cphi)
              * ((K0 N / Real.sqrt (Real.log (N : ℝ))) * (Real.log (N : ℝ))⁻¹)
          + 2 * (K0 N * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + Cphi * (K0 N * (Real.log (N : ℝ)) ^ (3 : ℝ) / (N : ℝ))
          + 4 * (K0 N * (paramP N)^2 * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + 3 * (K0 N * (paramP N)^2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
              * Tchi0B c K N / (N : ℝ))
          + 2 * (K0 N * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + (K0 N * (paramP N + 1) * Real.log (N : ℝ) * Mg N e₁ e₂ e₃ K' / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max (max N₀ Nabs) 100),
      eventually_two_paramP_sq_le_N, eventually_const_le_arcCutoff 4]
      with N hN hsep hP4'
    have hN0 : N₀ ≤ N := by omega
    have hNabs : Nabs ≤ N := by omega
    have hN100 : 100 ≤ N := by omega
    have hN1 : 1 < N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hL : 0 < logN N := Real.log_pos (by exact_mod_cast hN1)
    have hL1 : 1 ≤ logN N := (one_lt_log_of_ge_100 N hN100).le
    have hLne : logN N ≠ 0 := ne_of_gt hL
    have hP4 : (4 : ℝ) ≤ paramP N := by exact_mod_cast hP4'
    have hden : 0 < (N : ℝ) / (logN N)^2 := div_pos hNpos (pow_pos hL 2)
    have hb := norm_VcrossRS_le N hN100 hsep hP4 c K C₀ Cphi hc hK hC₀ hCphi.le
      hphi (hES0all N hN0) e₁ e₂ e₃ K' hK'
      (hEFall N hNabs hsep).1 (hEFall N hNabs hsep).2
    have hsqL : Real.sqrt (logN N) * Real.sqrt (logN N) = logN N :=
      Real.mul_self_sqrt hL.le
    have hsqrtL0 : 0 < Real.sqrt (logN N) := Real.sqrt_pos.mpr hL
    have hsqrtLne : Real.sqrt (logN N) ≠ 0 := ne_of_gt hsqrtL0
    have hsL : Real.sqrt (logN N) ≤ logN N :=
      Real.sqrt_le_iff.mpr ⟨hL.le, by nlinarith [hL1]⟩
    have hlogP2 : (Real.log (paramP N))^2 = Real.sqrt (logN N) :=
      log_paramP_sq_eq_sqrtL N
    have hT0 : 0 ≤ Tchi0B c K N := Tchi0B_nonneg c K hc hK.le N
    have hMg0 : 0 ≤ Mg N e₁ e₂ e₃ K' := Mg_nonneg N hN100 hK'
    have hMgL : 0 ≤ Mg N e₁ e₂ e₃ K' / logN N := div_nonneg hMg0 hL.le
    have hA34 : 0 ≤ 2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 := by positivity
    have hx : 0 ≤ Cphi * Real.sqrt (logN N) := mul_nonneg hCphi.le (Real.sqrt_nonneg _)
    have hP2 : 0 ≤ (paramP N)^2 := sq_nonneg _
    have h2N : (2 * (N : ℝ) / (logN N)^3) * ((logN N)^2 / (N : ℝ)) = 2 / logN N := by
      field_simp [hLne, hNne]
    have hsqr : Real.sqrt (logN N) / logN N = 1 / Real.sqrt (logN N) := by
      rw [div_eq_div_iff hLne hsqrtLne, one_mul]
      exact hsqL
    have hC0N : ((N : ℝ) / (logN N)^4) * ((logN N)^2 / (N : ℝ))
        = 1 / (logN N)^2 := by
      field_simp [hLne, hNne]
    have hsq2 : Real.sqrt (logN N) / (logN N)^2
        = 1 / (Real.sqrt (logN N) * logN N) := by
      field_simp [hsqrtLne, hLne]
      nlinarith [hsqL]
    have hp1a : K0 N * ((2 * (N : ℝ) / (logN N)^3) * (2 : ℝ))
        * ((logN N)^2 / (N : ℝ)) = 4 * (K0 N / logN N) := by
      field_simp [hLne, hNne]
      ring
    have hp1b : K0 N * ((2 * (N : ℝ) / (logN N)^3) * (Cphi * Real.sqrt (logN N)))
        * ((logN N)^2 / (N : ℝ)) = (2 * Cphi) * (K0 N / Real.sqrt (logN N)) :=
      calc K0 N * ((2 * (N : ℝ) / (logN N)^3) * (Cphi * Real.sqrt (logN N)))
            * ((logN N)^2 / (N : ℝ))
          = K0 N * Cphi * (Real.sqrt (logN N) *
              ((2 * (N : ℝ) / (logN N)^3) * ((logN N)^2 / (N : ℝ)))) := by ring
        _ = K0 N * Cphi * (Real.sqrt (logN N) * (2 / logN N)) := by rw [h2N]
        _ = (2 * Cphi) * (K0 N * (Real.sqrt (logN N) / logN N)) := by ring
        _ = (2 * Cphi) * (K0 N * (1 / Real.sqrt (logN N))) := by rw [hsqr]
        _ = (2 * Cphi) * (K0 N / Real.sqrt (logN N)) := by
            field_simp [hsqrtLne]
    have hp1c : K0 N * ((C₀ * (N : ℝ) / (logN N)^4) * (2 : ℝ))
        * ((logN N)^2 / (N : ℝ))
        = (2 * C₀) * ((K0 N / logN N) * (logN N)⁻¹) := by
      field_simp [hLne, hNne]
    have hp1d : K0 N * ((C₀ * (N : ℝ) / (logN N)^4)
          * (Cphi * Real.sqrt (logN N))) * ((logN N)^2 / (N : ℝ))
        = (C₀ * Cphi) * ((K0 N / Real.sqrt (logN N)) * (logN N)⁻¹) :=
      calc K0 N * ((C₀ * (N : ℝ) / (logN N)^4) * (Cphi * Real.sqrt (logN N)))
            * ((logN N)^2 / (N : ℝ))
          = K0 N * C₀ * Cphi * (Real.sqrt (logN N) *
              (((N : ℝ) / (logN N)^4) * ((logN N)^2 / (N : ℝ)))) := by ring
        _ = K0 N * C₀ * Cphi * (Real.sqrt (logN N) * (1 / (logN N)^2)) := by rw [hC0N]
        _ = K0 N * C₀ * Cphi * (Real.sqrt (logN N) / (logN N)^2) := by ring
        _ = K0 N * C₀ * Cphi * (1 / (Real.sqrt (logN N) * logN N)) := by rw [hsq2]
        _ = (C₀ * Cphi) * ((K0 N / Real.sqrt (logN N)) * (logN N)⁻¹) := by
            field_simp [hsqrtLne, hLne]
    have hcast2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    have hcast3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    have hp1e : K0 N * ((1 : ℝ) * (2 : ℝ)) * ((logN N)^2 / (N : ℝ))
        = 2 * (K0 N * (logN N)^(2:ℝ) / (N : ℝ)) := by
      field_simp [hNne]
      simp only [hcast2, ← Real.rpow_natCast]
    have hsq3 : Real.sqrt (logN N) * (logN N)^2 ≤ (logN N)^(3:ℝ) := by
      rw [hcast3, Real.rpow_natCast]
      calc Real.sqrt (logN N) * (logN N)^2 ≤ logN N * (logN N)^2 :=
          mul_le_mul_of_nonneg_right hsL (pow_two_nonneg _)
        _ = (logN N)^3 := by ring
    have hp1f : K0 N * ((1 : ℝ) * (Cphi * Real.sqrt (logN N)))
        * ((logN N)^2 / (N : ℝ))
        ≤ Cphi * (K0 N * (logN N)^(3:ℝ) / (N : ℝ)) := by
      have hmid : K0 N * ((1 : ℝ) * (Cphi * Real.sqrt (logN N)))
          * ((logN N)^2 / (N : ℝ))
          = Cphi * (K0 N * (Real.sqrt (logN N) * (logN N)^2) / (N : ℝ)) := by
        field_simp [hNne]
      rw [hmid]
      apply mul_le_mul_of_nonneg_left _ hCphi.le
      apply div_le_div_of_nonneg_right _ hNpos.le
      exact mul_le_mul_of_nonneg_left hsq3 (K0_nonneg N)
    have hp2 : K0 N * (2 * (paramP N)^2 * (2 + Tchi0B c K N))
        * ((logN N)^2 / (N : ℝ))
        = 4 * (K0 N * (paramP N)^2 * (logN N)^(2:ℝ) / (N : ℝ))
          + 2 * (K0 N * (paramP N)^2 * (logN N)^(2:ℝ) * Tchi0B c K N / (N : ℝ)) := by
      field_simp [hNne]
      simp only [hcast2, ← Real.rpow_natCast]
      ring
    have hP2ge1 : (1 : ℝ) ≤ (paramP N)^2 := by
      have h1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
      nlinarith
    have hkey3 : K0 N * ((2 : ℝ) + Tchi0B c K N) * ((logN N)^2 / (N : ℝ))
        = 2 * (K0 N * (logN N)^(2:ℝ) / (N : ℝ))
          + K0 N * (logN N)^(2:ℝ) * Tchi0B c K N / (N : ℝ) := by
      field_simp [hNne]
      simp only [hcast2, ← Real.rpow_natCast]
    have hstep3 : K0 N * (logN N)^(2:ℝ) * Tchi0B c K N / (N : ℝ)
        ≤ K0 N * (paramP N)^2 * (logN N)^(2:ℝ) * Tchi0B c K N / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      have hnn : 0 ≤ K0 N * (logN N)^(2:ℝ) * Tchi0B c K N :=
        mul_nonneg (mul_nonneg (K0_nonneg N)
          (Real.rpow_nonneg (log_natCast_nonneg N) _)) hT0
      calc K0 N * (logN N)^(2:ℝ) * Tchi0B c K N
          = (K0 N * (logN N)^(2:ℝ) * Tchi0B c K N) * 1 := (mul_one _).symm
        _ ≤ (K0 N * (logN N)^(2:ℝ) * Tchi0B c K N) * (paramP N)^2 :=
          mul_le_mul_of_nonneg_left hP2ge1 hnn
        _ = K0 N * (paramP N)^2 * (logN N)^(2:ℝ) * Tchi0B c K N := by ring
    have hp3 : K0 N * ((2 : ℝ) + Tchi0B c K N) * ((logN N)^2 / (N : ℝ))
        ≤ 2 * (K0 N * (logN N)^(2:ℝ) / (N : ℝ))
          + K0 N * (paramP N)^2 * (logN N)^(2:ℝ) * Tchi0B c K N / (N : ℝ) := by
      rw [hkey3]
      exact add_le_add (le_refl _) hstep3
    have hp4 : K0 N * ((paramP N + 1) * (Mg N e₁ e₂ e₃ K' / logN N))
        * ((logN N)^2 / (N : ℝ))
        = K0 N * (paramP N + 1) * logN N * Mg N e₁ e₂ e₃ K' / (N : ℝ) := by
      field_simp [hLne, hNne]
    have hdist : K0 N *
        ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 + 1) *
          (2 + Cphi * Real.sqrt (logN N))
        + 2 * (paramP N)^2 * (2 + Tchi0B c K N)
        + (2 + Tchi0B c K N)
        + (paramP N + 1) * (Mg N e₁ e₂ e₃ K' / logN N)) * ((logN N)^2 / (N : ℝ))
        = K0 N * ((2 * (N : ℝ) / (logN N)^3) * (2 : ℝ))
            * ((logN N)^2 / (N : ℝ))
          + K0 N * ((2 * (N : ℝ) / (logN N)^3) * (Cphi * Real.sqrt (logN N)))
            * ((logN N)^2 / (N : ℝ))
          + K0 N * ((C₀ * (N : ℝ) / (logN N)^4) * (2 : ℝ))
            * ((logN N)^2 / (N : ℝ))
          + K0 N * ((C₀ * (N : ℝ) / (logN N)^4) * (Cphi * Real.sqrt (logN N)))
            * ((logN N)^2 / (N : ℝ))
          + K0 N * ((1 : ℝ) * (2 : ℝ)) * ((logN N)^2 / (N : ℝ))
          + K0 N * ((1 : ℝ) * (Cphi * Real.sqrt (logN N)))
            * ((logN N)^2 / (N : ℝ))
          + K0 N * (2 * (paramP N)^2 * (2 + Tchi0B c K N))
            * ((logN N)^2 / (N : ℝ))
          + K0 N * ((2 : ℝ) + Tchi0B c K N) * ((logN N)^2 / (N : ℝ))
          + K0 N * ((paramP N + 1) * (Mg N e₁ e₂ e₃ K' / logN N))
            * ((logN N)^2 / (N : ℝ)) := by ring
    calc ‖VcrossRS N‖ / ((N : ℝ) / (logN N)^2)
        ≤ (K0 N *
            ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 + 1) *
              (2 + Cphi * (Real.log (paramP N))^2)
            + 2 * (paramP N)^2 * (2 + Tchi0B c K N)
            + (2 + Tchi0B c K N)
            + (paramP N + 1) * (Mg N e₁ e₂ e₃ K' / logN N))) /
            ((N : ℝ) / (logN N)^2) := div_le_div_of_nonneg_right hb hden.le
      _ = (K0 N *
            ((2 * (N : ℝ) / (logN N)^3 + C₀ * (N : ℝ) / (logN N)^4 + 1) *
              (2 + Cphi * Real.sqrt (logN N))
            + 2 * (paramP N)^2 * (2 + Tchi0B c K N)
            + (2 + Tchi0B c K N)
            + (paramP N + 1) * (Mg N e₁ e₂ e₃ K' / logN N)))
            * ((logN N)^2 / (N : ℝ)) := by
          rw [div_div_eq_mul_div, hlogP2]
          ring
      _ ≤ 4 * (K0 N / logN N)
          + (2 * Cphi) * (K0 N / Real.sqrt (logN N))
          + (2 * C₀) * ((K0 N / logN N) * (logN N)⁻¹)
          + (C₀ * Cphi) * ((K0 N / Real.sqrt (logN N)) * (logN N)⁻¹)
          + 2 * (K0 N * (logN N) ^ (2 : ℝ) / (N : ℝ))
          + Cphi * (K0 N * (logN N) ^ (3 : ℝ) / (N : ℝ))
          + 4 * (K0 N * (paramP N)^2 * (logN N) ^ (2 : ℝ) / (N : ℝ))
          + 3 * (K0 N * (paramP N)^2 * (logN N) ^ (2 : ℝ)
              * Tchi0B c K N / (N : ℝ))
          + 2 * (K0 N * (logN N) ^ (2 : ℝ) / (N : ℝ))
          + (K0 N * (paramP N + 1) * logN N * Mg N e₁ e₂ e₃ K' / (N : ℝ)) := by
          rw [hdist]
          linarith [hp1a, hp1b, hp1c, hp1d, hp1e, hp1f, hp2, hp3, hp4]
  have hRSbase : Tendsto (fun N : ℕ =>
      4 * (K0 N / Real.log (N : ℝ))
        + (2 * Cphi) * (K0 N / Real.sqrt (Real.log (N : ℝ)))
        + (2 * C₀) * ((K0 N / Real.log (N : ℝ)) * (Real.log (N : ℝ))⁻¹)
        + (C₀ * Cphi)
            * ((K0 N / Real.sqrt (Real.log (N : ℝ))) * (Real.log (N : ℝ))⁻¹)
        + 2 * (K0 N * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
        + Cphi * (K0 N * (Real.log (N : ℝ)) ^ (3 : ℝ) / (N : ℝ))
        + 4 * (K0 N * (paramP N)^2 * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
        + 3 * (K0 N * (paramP N)^2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
            * Tchi0B c K N / (N : ℝ))
        + 2 * (K0 N * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
        + (K0 N * (paramP N + 1) * Real.log (N : ℝ) * Mg N e₁ e₂ e₃ K' / (N : ℝ)))
      atTop (nhds 0) := by
    have t1 := tendsto_K0_div_log
    have t2 := tendsto_K0_div_sqrtLog
    have t3 := tendsto_inv_log
    have t4 := tendsto_K0_mul_rpow_div_N (2 : ℝ) (by norm_num)
    have t5 := tendsto_K0_mul_rpow_div_N (3 : ℝ) (by norm_num)
    have t6 := tendsto_K0_P2_L2_div_N
    have t7 := tendsto_K0_P2_L2_Tchi0B_div_N c K hc hK.le
    have t8 := tendsto_K0_P1_L_Mg_div_N he₁ he₂ he₃ hK'
    have h := t1.const_mul (4 : ℝ)
    have h := h.add (t2.const_mul (2 * Cphi))
    have h := h.add ((t1.mul t3).const_mul (2 * C₀))
    have h := h.add ((t2.mul t3).const_mul (C₀ * Cphi))
    have h := h.add (t4.const_mul (2 : ℝ))
    have h := h.add (t5.const_mul Cphi)
    have h := h.add (t6.const_mul (4 : ℝ))
    have h := h.add (t7.const_mul (3 : ℝ))
    have h := h.add (t4.const_mul (2 : ℝ))
    have h := h.add t8
    simpa using h
  have hnonneg : ∀ N : ℕ, 0 ≤ ‖Vremainder N‖ / ((N : ℝ) / (logN N) ^ 2) := by
    intro N
    exact div_nonneg (norm_nonneg _)
      (div_nonneg (Nat.cast_nonneg N) (sq_nonneg _))
  have hbig : ∀ᶠ N : ℕ in atTop,
      ‖Vremainder N‖ / ((N : ℝ) / (logN N) ^ 2)
        ≤ (‖VcrossRS N‖ + ‖VcrossEF N‖ + ‖VEFRS N‖) / ((N : ℝ) / (logN N) ^ 2) := by
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hdec : ‖Vremainder N‖ ≤ ‖VcrossRS N‖ + ‖VcrossEF N‖ + ‖VEFRS N‖ := by
      have h1 : Vremainder N = VcrossRS N + VcrossEF N + VEFRS N := rfl
      rw [h1]
      have h2 := norm_add_le (VcrossRS N + VcrossEF N) (VEFRS N)
      have h3 := norm_add_le (VcrossRS N) (VcrossEF N)
      linarith
    have hden : 0 < (N : ℝ) / (logN N)^2 := by
      have hL : 0 < logN N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      exact div_pos hNp (pow_pos hL 2)
    exact div_le_div_of_nonneg_right hdec hden.le
  have hdom : ∀ᶠ N : ℕ in atTop,
      (‖VcrossRS N‖ + ‖VcrossEF N‖ + ‖VEFRS N‖) / ((N : ℝ) / (logN N) ^ 2)
        ≤ (4 * (K0 N / Real.log (N : ℝ))
          + (2 * Cphi) * (K0 N / Real.sqrt (Real.log (N : ℝ)))
          + (2 * C₀) * ((K0 N / Real.log (N : ℝ)) * (Real.log (N : ℝ))⁻¹)
          + (C₀ * Cphi)
              * ((K0 N / Real.sqrt (Real.log (N : ℝ))) * (Real.log (N : ℝ))⁻¹)
          + 2 * (K0 N * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + Cphi * (K0 N * (Real.log (N : ℝ)) ^ (3 : ℝ) / (N : ℝ))
          + 4 * (K0 N * (paramP N)^2 * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + 3 * (K0 N * (paramP N)^2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
              * Tchi0B c K N / (N : ℝ))
          + 2 * (K0 N * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + (K0 N * (paramP N + 1) * Real.log (N : ℝ)
              * Mg N e₁ e₂ e₃ K' / (N : ℝ)))
        + 16 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (0 : ℝ)
            * Mg N e₁ e₂ e₃ K' / (N : ℝ))
        + 64 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ)
            * Mg N e₁ e₂ e₃ K' / (N : ℝ)) := by
    filter_upwards [hRSdom, hEFdom, hEFRSdom] with N hRS hEF hEFRS
    rw [add_div, add_div]
    exact add_le_add (add_le_add hRS hEF) hEFRS
  have hbig' : ∀ᶠ N : ℕ in atTop,
      ‖Vremainder N‖ / ((N : ℝ) / (logN N) ^ 2)
        ≤ (4 * (K0 N / Real.log (N : ℝ))
          + (2 * Cphi) * (K0 N / Real.sqrt (Real.log (N : ℝ)))
          + (2 * C₀) * ((K0 N / Real.log (N : ℝ)) * (Real.log (N : ℝ))⁻¹)
          + (C₀ * Cphi)
              * ((K0 N / Real.sqrt (Real.log (N : ℝ))) * (Real.log (N : ℝ))⁻¹)
          + 2 * (K0 N * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + Cphi * (K0 N * (Real.log (N : ℝ)) ^ (3 : ℝ) / (N : ℝ))
          + 4 * (K0 N * (paramP N)^2 * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + 3 * (K0 N * (paramP N)^2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
              * Tchi0B c K N / (N : ℝ))
          + 2 * (K0 N * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + (K0 N * (paramP N + 1) * Real.log (N : ℝ)
              * Mg N e₁ e₂ e₃ K' / (N : ℝ)))
        + 16 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (0 : ℝ)
            * Mg N e₁ e₂ e₃ K' / (N : ℝ))
        + 64 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ)
            * Mg N e₁ e₂ e₃ K' / (N : ℝ)) :=
    hbig.and hdom |>.mono fun N h => le_trans h.1 h.2
  have hbase : Tendsto (fun N : ℕ =>
      (4 * (K0 N / Real.log (N : ℝ))
          + (2 * Cphi) * (K0 N / Real.sqrt (Real.log (N : ℝ)))
          + (2 * C₀) * ((K0 N / Real.log (N : ℝ)) * (Real.log (N : ℝ))⁻¹)
          + (C₀ * Cphi)
              * ((K0 N / Real.sqrt (Real.log (N : ℝ))) * (Real.log (N : ℝ))⁻¹)
          + 2 * (K0 N * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + Cphi * (K0 N * (Real.log (N : ℝ)) ^ (3 : ℝ) / (N : ℝ))
          + 4 * (K0 N * (paramP N)^2 * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + 3 * (K0 N * (paramP N)^2 * (Real.log (N : ℝ)) ^ (2 : ℝ)
              * Tchi0B c K N / (N : ℝ))
          + 2 * (K0 N * (Real.log (N : ℝ)) ^ (2 : ℝ) / (N : ℝ))
          + (K0 N * (paramP N + 1) * Real.log (N : ℝ)
              * Mg N e₁ e₂ e₃ K' / (N : ℝ)))
        + 16 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (0 : ℝ)
            * Mg N e₁ e₂ e₃ K' / (N : ℝ))
        + 64 * ((paramP N) ^ (3 : ℝ) * (Real.log (N : ℝ)) ^ (2 : ℝ)
            * Mg N e₁ e₂ e₃ K' / (N : ℝ))) atTop (nhds 0) := by
    simpa using ((hRSbase.add hEFbase).add hEFRSbase)
  exact squeeze_zero' (Filter.Eventually.of_forall hnonneg) hbig' hbase

end Goldbach.VminMajor
