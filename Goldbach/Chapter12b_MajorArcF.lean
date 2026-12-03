import Goldbach.Chapter16b_MajorArcDecomp
import Goldbach.Chapter12_MajorArcEstimate

/-!
# Chapter 12b: Major-arc decomposition of F² (step 1 of the original Theorem 12.1 / equation (12.2))

Original §12.1: from Lemma 7.4 (disjointness) and (11.1),

$$\mathcal C_{\mathfrak M}=\sum_{q\le P}\sum_{(a,q)=1}e\Big(-\frac{Na}q\Big)
  \int_{-\Delta_q}^{\Delta_q}\Big[\frac{\mu^2}{\varphi^2}v^2+\frac{2\mu}{\varphi}v\mathcal E_F+\mathcal E_F^2\Big]e(-N\beta)d\beta .$$

This file generalizes the machinery already built in Ch16/Ch16b for `F₁²` (`majorArc_integral_decomp`,
`F1sq_single_arc_decomp`, `F1sq_majorArc_one_zero_decomp`) **to `F²`**:

* `majorArc_integral_decomp_gen`: for any continuous `g`, `∫_majorArcs g = Σ_p ∫_{majorArc p} g`;
* `Fsq_single_arc_decomp`: on a single arc, `F² = (μ/φ)²v² + 2(μ/φ)v·E_F + E_F²`;
* `Fsq_majorArc_one_zero_decomp`: translation for the `a = 0` arc (across periods);
* `Cmin_majorArcs_decomp`: equation (12.2).
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.MajorArcF

/-- **Generalization**: for any continuous function `g`, `∫_majorArcs g = Σ_{p∈majorArcIndex} ∫_{majorArc p} g`. -/
lemma majorArc_integral_decomp_gen (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N : ℝ))
    (g : ℝ → ℂ) (hg : Continuous g) :
    (∫ α in majorArcs N, g α) = ∑ p ∈ majorArcIndex N, ∫ α in majorArc N p.1 p.2, g α := by
  have hNle : 2 * paramP N * paramP N ≤ (N : ℝ) := le_of_lt hstrict
  rw [majorArcs_eq_biUnion N]
  rw [MeasureTheory.integral_biUnion_finset]
  · -- measurability
    rintro ⟨q, a⟩ hp
    rw [mem_majorArcIndex] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    by_cases h0 : a = 0
    · subst h0
      have hq1 : q = 1 := by
        have hc : Nat.Coprime 0 q := h4
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_zero_left] at hc
        exact hc
      subst hq1
      rw [majorArc_one_zero N hNle]
      exact measurableSet_Icc.union measurableSet_Icc
    · have h2pos : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr h0
      rw [majorArc_eq_Icc N q a hNle h1 h2pos h3]
      exact measurableSet_Icc
  · -- pairwise disjointness
    intro p hp q hq hpq
    rw [Finset.mem_coe] at hp hq
    rw [mem_majorArcIndex] at hp hq
    obtain ⟨h1, h2, h3, h4⟩ := hp
    obtain ⟨h1', h2', h3', h4'⟩ := hq
    have hP1 : 1 ≤ paramP N := paramP_ge_one N
    have hPpos : (0 : ℝ) < paramP N := by linarith
    have hfloor : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (le_of_lt hPpos)
    have hqP : (p.1 : ℝ) ≤ paramP N := by
      have : (p.1 : ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast h2
      linarith
    have hq'P : (q.1 : ℝ) ≤ paramP N := by
      have : (q.1 : ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast h2'
      linarith
    have hne : (p.1, p.2) ≠ (q.1, q.2) := by
      intro h
      exact hpq (by rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q)]; exact h)
    exact majorArc_disjoint N p.1 p.2 q.1 q.2 hstrict h1 h1' hqP hq'P h3 h3' h4 h4' hne
  · -- integrability
    intro p hp
    have hsub : majorArc N p.1 p.2 ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.1⟩
    exact (hg.integrableOn_Icc).mono_set hsub

/-- Algebraic expansion on a single arc: `F² = (μ/φ)²v² + 2(μ/φ)v·E_F + E_F²` (by the definition `F = (μ/φ)v + E_F`). -/
lemma Fsq_single_arc_algebra (N q a : ℕ) (β : ℝ) :
    F N ((a : ℝ) / (q : ℝ) + β) * F N ((a : ℝ) / (q : ℝ) + β)
      = ((moebius q : ℂ) / (eulerPhi q : ℂ)) ^ 2 * (v N β * v N β)
        + 2 * ((moebius q : ℂ) / (eulerPhi q : ℂ)) * (v N β * EF N q a β)
        + EF N q a β * EF N q a β := by
  have hexp : F N ((a : ℝ) / (q : ℝ) + β)
      = (moebius q : ℂ) / (eulerPhi q : ℂ) * v N β + EF N q a β := by
    unfold EF
    ring
  rw [hexp]
  ring
/-- 1-periodicity of `F`. -/
lemma F_periodic (N : ℕ) (α : ℝ) : F N (α + 1) = F N α := by
  unfold F
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hshift : (α + 1) * (n : ℝ) = α * (n : ℝ) + (n : ℝ) := by ring
  rw [hshift, ← e_add]
  have h1 : e ((n : ℝ)) = 1 := by
    have hcast : ((n : ℝ)) = ((n : ℤ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact e_int (n : ℤ)
  rw [h1, mul_one]

/-- 1-periodicity of `F²e(−Nα)`. -/
lemma Fsq_e_periodic (N : ℕ) (α : ℝ) :
    F N (α+1) * F N (α+1) * e (-(N:ℝ)*(α+1)) = F N α * F N α * e (-(N:ℝ)*α) := by
  rw [F_periodic]
  have : e (-(N:ℝ)*(α+1)) = e (-(N:ℝ)*α) * e (-(N:ℝ)) := by
    rw [show -(N:ℝ)*(α+1) = (-(N:ℝ)*α) + (-(N:ℝ)) from by ring, e_add]
  rw [this]
  have hN : e (-(N:ℝ)) = 1 := by
    have hone : e (-(1:ℝ)) = 1 := by
      have h := e_int (-(1:ℤ))
      simpa using h
    rw [show -(N:ℝ) = (N:ℝ) * (-(1:ℝ)) from by ring, ← e_pow, hone, one_pow]
  rw [hN, mul_one]

/-- Continuity of `E_F`. -/
lemma continuous_EF (N q a : ℕ) : Continuous (fun β : ℝ => EF N q a β) := by
  unfold EF
  exact ((continuous_F N).comp (continuous_const.add continuous_id)).sub
    (continuous_const.mul (continuous_v N))

/-- The `a = 0` term: `∫_{majorArc 1 0} F²e = ∫_{−Δ₁}^{Δ₁}[principal + cross + square]`. -/
lemma Fsq_majorArc_one_zero_decomp (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    (∫ α in majorArc N 1 0, F N α * F N α * e (-(N:ℝ)*α))
      = ∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          (((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))
           + 2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF N 1 0 β * e (-(N:ℝ)*β))
           + (EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β))) := by
  have hN : 2 * paramP N * paramP N ≤ (N:ℝ) := le_of_lt hstrict
  have hcont : Continuous (fun α : ℝ => F N α * F N α * e (-(N:ℝ)*α)) :=
    ((continuous_F N).mul (continuous_F N)).mul (by unfold e; fun_prop)
  rw [integral_majorArc_one_zero_general N hN hstrict
    (fun α => F N α * F N α * e (-(N:ℝ)*α)) hcont (fun α => Fsq_e_periodic N α)]
  rw [interval_integral_eq_setIntegral_Icc' (-(paramDelta N 1)) (paramDelta N 1)
    (by linarith [paramDelta_one_pos N hN])
    (fun β => (((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))
           + 2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF N 1 0 β * e (-(N:ℝ)*β))
           + (EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β))))]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  intro β _
  have hexp : F N β = (moebius 1 : ℂ)/(eulerPhi 1 : ℂ) * v N β + EF N 1 0 β := by
    have h := F_major_arc_expansion N 1 0 β
    simpa using h
  show F N β * F N β * e (-(N:ℝ)*β) = _
  rw [hexp]
  ring
/-- Translation/phase separation for a single arc: `∫_{majorArc q a} F²e = e(−Na/q)·∫_{−Δ}^{Δ}F(a/q+β)²e(−Nβ)` (`a ≥ 1`). -/
lemma Fsq_single_arc (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ))
    (hq : 1 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) :
    (∫ α in majorArc N q a, F N α * F N α * e (-(N:ℝ)*α))
      = e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F N ((a:ℝ)/(q:ℝ) + β) * F N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β) := by
  let f : ℝ → ℂ := fun β => F N β * F N β * e (-(N:ℝ)*β)
  have h1 : (∫ β in ((a:ℝ)/(q:ℝ) - paramDelta N q)..((a:ℝ)/(q:ℝ) + paramDelta N q), f β)
      = ∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)) := by
    have h : (∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)))
        = ∫ x in (-(paramDelta N q)) + (a:ℝ)/(q:ℝ)..(paramDelta N q) + (a:ℝ)/(q:ℝ), f x :=
      intervalIntegral.integral_comp_add_right f ((a:ℝ)/(q:ℝ))
    rw [show (-(paramDelta N q)) + (a:ℝ)/(q:ℝ) = (a:ℝ)/(q:ℝ) - paramDelta N q from by ring] at h
    rw [show (paramDelta N q) + (a:ℝ)/(q:ℝ) = (a:ℝ)/(q:ℝ) + paramDelta N q from by ring] at h
    exact h.symm
  have h2 : (∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)))
      = ∫ x in (-(paramDelta N q))..(paramDelta N q),
          e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) * (F N (x + (a:ℝ)/(q:ℝ)) * F N (x + (a:ℝ)/(q:ℝ)) * e (-(N:ℝ)*x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [f]
    rw [show -(N:ℝ)*(x + (a:ℝ)/(q:ℝ)) = (-(N:ℝ)*((a:ℝ)/(q:ℝ))) + (-(N:ℝ)*x) from by ring]
    rw [show e ((-(N:ℝ)*((a:ℝ)/(q:ℝ))) + (-(N:ℝ)*x)) = e (-(N:ℝ)*((a:ℝ)/(q:ℝ))) * e (-(N:ℝ)*x) from (e_add _ _).symm]
    ring
  have h3 : (∫ x in (-(paramDelta N q))..(paramDelta N q),
        e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) * (F N (x + (a:ℝ)/(q:ℝ)) * F N (x + (a:ℝ)/(q:ℝ)) * e (-(N:ℝ)*x)))
      = e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F N ((a:ℝ)/(q:ℝ) + β) * F N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β) := by
    rw [mul_comm (e _), ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  calc (∫ α in majorArc N q a, F N α * F N α * e (-(N:ℝ)*α))
      = ∫ β in ((a:ℝ)/(q:ℝ) - paramDelta N q)..((a:ℝ)/(q:ℝ) + paramDelta N q), f β := by
          rw [majorArc_integral_eq_interval N q a hN hq ha1 haq]
    _ = ∫ x in (-(paramDelta N q))..(paramDelta N q), f (x + (a:ℝ)/(q:ℝ)) := h1
    _ = ∫ x in (-(paramDelta N q))..(paramDelta N q),
          e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) * (F N (x + (a:ℝ)/(q:ℝ)) * F N (x + (a:ℝ)/(q:ℝ)) * e (-(N:ℝ)*x)) := h2
    _ = e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) *
          ∫ β in (-(paramDelta N q))..(paramDelta N q),
            F N ((a:ℝ)/(q:ℝ) + β) * F N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β) := h3

/-- **Single-arc decomposition** (`a ≥ 1`): `∫_{arc} F²e = e(−Na/q)·[main + cross + square]`. -/
lemma Fsq_single_arc_decomp (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ))
    (hq : 1 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) :
    (∫ α in majorArc N q a, F N α * F N α * e (-(N:ℝ)*α))
      = e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) *
        ( ((moebius q : ℂ)/(eulerPhi q : ℂ))^2
            * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))
        + 2*((moebius q : ℂ)/(eulerPhi q : ℂ))
            * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * EF N q a β * e (-(N:ℝ)*β))
        + (∫ β in (-(paramDelta N q))..(paramDelta N q), EF N q a β * EF N q a β * e (-(N:ℝ)*β)) ) := by
  rw [Fsq_single_arc N q a hN hq ha1 haq]
  congr 1
  have hsplit : ∀ β : ℝ, F N ((a:ℝ)/(q:ℝ) + β) * F N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β)
      = ((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))
        + 2*((moebius q : ℂ)/(eulerPhi q : ℂ)) * (v N β * EF N q a β * e (-(N:ℝ)*β))
        + (EF N q a β * EF N q a β * e (-(N:ℝ)*β)) := by
    intro β
    rw [Fsq_single_arc_algebra N q a β]
    ring
  have hcontE : Continuous (fun β : ℝ => e (-(N:ℝ)*β)) := by unfold e; fun_prop
  have hcontEF : Continuous (fun β : ℝ => EF N q a β) := continuous_EF N q a
  have hf1 : Continuous (fun β : ℝ => ((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))) :=
    continuous_const.mul (((continuous_v N).mul (continuous_v N)).mul hcontE)
  have hf2 : Continuous (fun β : ℝ => 2*((moebius q : ℂ)/(eulerPhi q : ℂ)) * (v N β * EF N q a β * e (-(N:ℝ)*β))) :=
    continuous_const.mul (((continuous_v N).mul hcontEF).mul hcontE)
  have hf3 : Continuous (fun β : ℝ => EF N q a β * EF N q a β * e (-(N:ℝ)*β)) :=
    (hcontEF.mul hcontEF).mul hcontE
  rw [show (∫ β in (-(paramDelta N q))..(paramDelta N q), F N ((a:ℝ)/(q:ℝ) + β) * F N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β))
        = ∫ β in (-(paramDelta N q))..(paramDelta N q),
            (((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))
              + 2*((moebius q : ℂ)/(eulerPhi q : ℂ)) * (v N β * EF N q a β * e (-(N:ℝ)*β))
              + (EF N q a β * EF N q a β * e (-(N:ℝ)*β))) from by
      apply intervalIntegral.integral_congr
      intro β _
      exact hsplit β]
  rw [intervalIntegral.integral_add
        ((hf1.intervalIntegrable _ _).add (hf2.intervalIntegrable _ _)) (hf3.intervalIntegrable _ _),
      intervalIntegral.integral_add (hf1.intervalIntegrable _ _) (hf2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
/-- `C_𝔐 = ∫_{majorArcs} F²e(−Nα)`. -/
lemma Cmin_eq_integral_majorArcs (N : ℕ) :
    Cmin (minorArcs N) N = ∫ α in majorArcs N, F N α * F N α * e (-(N:ℝ)*α) := by
  unfold Cmin minorArcIntegral
  rw [Icc_diff_minorArcs_eq_majorArcs N]

/-- **Equation (12.2)**: `C_𝔐 = Σ_{q≤P}Σ_{(a,q)=1} e(−Na/q)∫[μ²/φ²v² + 2μ/φ vE_F + E_F²]e(−Nβ)dβ`.
(the `a = 0` term corresponds to `(1,0)`, where `e(−Na/q) = 1`.) -/
lemma Cmin_majorArcs_decomp (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    Cmin (minorArcs N) N
      = ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
            ( ((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))^2
                * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * v N β * e (-(N:ℝ)*β))
            + 2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))
                * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF N p.1 p.2 β * e (-(N:ℝ)*β))
            + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), EF N p.1 p.2 β * EF N p.1 p.2 β * e (-(N:ℝ)*β)) )
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
            (((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))
             + 2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF N 1 0 β * e (-(N:ℝ)*β))
             + (EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β)))) := by
  have hP1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
  have hfloor : 1 ≤ Nat.floor (paramP N) := Nat.le_floor (by exact_mod_cast hP1)
  have hcont : Continuous (fun α : ℝ => F N α * F N α * e (-(N:ℝ)*α)) :=
    ((continuous_F N).mul (continuous_F N)).mul (by unfold e; fun_prop)
  rw [Cmin_eq_integral_majorArcs N]
  rw [majorArc_integral_decomp_gen N hstrict (fun α => F N α * F N α * e (-(N:ℝ)*α)) hcont]
  rw [← Finset.sum_filter_add_sum_filter_not (majorArcIndex N) (fun p => 1 ≤ p.2)]
  -- a = 0 part
  rw [show (∑ p ∈ (majorArcIndex N).filter (fun p => ¬ 1 ≤ p.2),
              ∫ α in majorArc N p.1 p.2, F N α * F N α * e (-(N:ℝ)*α))
        = (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
            (((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))
             + 2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF N 1 0 β * e (-(N:ℝ)*β))
             + (EF N 1 0 β * EF N 1 0 β * e (-(N:ℝ)*β)))) from by
    rw [majorArcIndex_filter_zero N hfloor, Finset.sum_singleton]
    exact Fsq_majorArc_one_zero_decomp N hstrict]
  -- a ≥ 1 part
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpIdx, hp2⟩ := hp
  obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndex.mp hpIdx
  exact Fsq_single_arc_decomp N p.1 p.2 (le_of_lt hstrict) h1 hp2 h3

end Goldbach.MajorArcF
