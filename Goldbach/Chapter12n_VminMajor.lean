import Goldbach.Chapter12b_MajorArcF
import Goldbach.Chapter12g_MainTermSharp
import Goldbach.Chapter11_MajorArcExpansion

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

/-- **Analytic input for Theorem 12.2.**

`kernelDefect` is `L⁻² · Σ_{q≤P} c_q(−N) (μ(q)/φ(q))² (K_q − N)`, with
`K_q = ∫_{−Δ_q}^{Δ_q} v(β) Φ₁(N,β) e(−Nβ) dβ`, and `Vremainder` is the sum of the three
integrals `(μ/φ)·v·R_S`, `(μ/φ)·E_F·Φ₁/L²` and `E_F·R_S` over the major arcs.
Both are `o(N/L²)`. The truncated singular series is removed afterwards by the already
proved bound `|𝔖_{≤P} − 𝔖| → 0`; this lemma is the only missing estimate, and it is not
a restatement of `Vmin_major_arc`. -/
theorem Vmin_kernel_remainder_o :
    Tendsto (fun N : ℕ =>
        ‖kernelDefect N + Vremainder N‖ / ((N : ℝ) / (logN N) ^ 2))
      atTop (nhds 0) := by
  sorry

end Goldbach.VminMajor
