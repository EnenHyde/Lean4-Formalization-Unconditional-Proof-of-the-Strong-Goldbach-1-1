import Goldbach.Chapter16_LaplaceMellin
import Goldbach.Mertens

/-!
# Chapter 16b: Major-Arc Decomposition of the F1^2 Integral (B.4)

Single-arc decomposition of `∫_{arc} F1^2 e` into main + cross + square terms.
Split from Chapter16 to keep the elaboration graph manageable.
-/

open scoped BigOperators

noncomputable section

/-- **B.4 single-arc decomposition**: `∫_{arc} F₁²e` = main + cross + square -/
lemma F1sq_single_arc_decomp (N q a : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ))
    (hq : 1 ≤ q) (ha1 : 1 ≤ a) (haq : a < q) :
    (∫ α in majorArc N q a, F1 N α * F1 N α * e (-(N:ℝ)*α))
      = e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) *
        ( ((moebius q : ℂ)/(eulerPhi q : ℂ))^2
            * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))
        + 2*((moebius q : ℂ)/(eulerPhi q : ℂ))
            * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * EF1 N q a β * e (-(N:ℝ)*β))
        + (∫ β in (-(paramDelta N q))..(paramDelta N q), EF1 N q a β * EF1 N q a β * e (-(N:ℝ)*β)) ) := by
  rw [F1sq_single_arc N q a hN hq ha1 haq]
  congr 1
  have hsplit : ∀ β : ℝ, F1 N ((a:ℝ)/(q:ℝ) + β) * F1 N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β)
      = ((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))
        + 2*((moebius q : ℂ)/(eulerPhi q : ℂ)) * (v N β * EF1 N q a β * e (-(N:ℝ)*β))
        + (EF1 N q a β * EF1 N q a β * e (-(N:ℝ)*β)) := by
    intro β
    rw [F1_major_arc_expansion]
    ring
  have hcontE : Continuous (fun β : ℝ => e (-(N:ℝ)*β)) := by unfold e; fun_prop
  have hcontEF : Continuous (fun β : ℝ => EF1 N q a β) := by
    unfold EF1
    exact ((continuous_F1 N).comp (continuous_const.add continuous_id)).sub (continuous_const.mul (continuous_v N))
  have hf1 : Continuous (fun β : ℝ => ((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))) :=
    continuous_const.mul (((continuous_v N).mul (continuous_v N)).mul hcontE)
  have hf2 : Continuous (fun β : ℝ => 2*((moebius q : ℂ)/(eulerPhi q : ℂ)) * (v N β * EF1 N q a β * e (-(N:ℝ)*β))) :=
    continuous_const.mul (((continuous_v N).mul hcontEF).mul hcontE)
  have hf3 : Continuous (fun β : ℝ => EF1 N q a β * EF1 N q a β * e (-(N:ℝ)*β)) :=
    (hcontEF.mul hcontEF).mul hcontE
  rw [show (∫ β in (-(paramDelta N q))..(paramDelta N q), F1 N ((a:ℝ)/(q:ℝ) + β) * F1 N ((a:ℝ)/(q:ℝ) + β) * e (-(N:ℝ)*β))
        = ∫ β in (-(paramDelta N q))..(paramDelta N q),
            (((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))
              + 2*((moebius q : ℂ)/(eulerPhi q : ℂ)) * (v N β * EF1 N q a β * e (-(N:ℝ)*β))
              + (EF1 N q a β * EF1 N q a β * e (-(N:ℝ)*β))) from by
      apply intervalIntegral.integral_congr
      intro β _
      exact hsplit β]
  rw [intervalIntegral.integral_add
        ((hf1.intervalIntegrable _ _).add (hf2.intervalIntegrable _ _)) (hf3.intervalIntegrable _ _),
      intervalIntegral.integral_add (hf1.intervalIntegrable _ _) (hf2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- `F1` is a 1-periodic function -/
lemma F1_periodic (N : ℕ) (α : ℝ) : F1 N (α + 1) = F1 N α := by
  rw [F1_moebius_expansion, F1_moebius_expansion]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  congr 1
  have h1 : (α + 1) * (d:ℝ) * (m:ℝ) = α * (d:ℝ) * (m:ℝ) + ((d:ℝ) * (m:ℝ)) := by ring
  rw [h1, ← e_add]
  have hint : e ((d:ℝ) * (m:ℝ)) = 1 := by
    have h2 := e_int ((d * m : ℕ) : ℤ)
    rw [show (((d * m : ℕ) : ℤ) : ℝ) = (d:ℝ) * (m:ℝ) from by push_cast; ring] at h2
    exact h2
  rw [hint, mul_one]

/-- **B.4 main-term error**: `∫_{−Δ_q}^{Δ_q} v²e = N + O(qQ) -/
lemma integral_v_sq_e_interval_error (N q : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) (hq : 1 ≤ q) :
    ‖(∫ β in Set.Icc (-(paramDelta N q)) (paramDelta N q), v N β * v N β * e (-(N:ℝ)*β)) - (N:ℂ)‖
      ≤ 2 * ((q:ℝ) * paramQ N) / Real.pi^2 := by
  have hNpos : 0 < N := by
    have hP1 := paramP_ge_one N
    have h2 : (2:ℝ) ≤ 2 * paramP N * paramP N := by nlinarith [paramP_pos N]
    have h3 : (2:ℝ) ≤ (N:ℝ) := le_trans h2 hN
    exact_mod_cast (by linarith : (0:ℝ) < (N:ℝ))
  have hqpos : 0 < q := by omega
  have hΔpos : 0 < paramDelta N q := paramDelta_pos N q hNpos hqpos
  have h := norm_integral_Icc_v_sq_e_sub_le N (paramDelta N q) hΔpos
  have hΔ : paramDelta N q = 1/((q:ℝ) * paramQ N) := rfl
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hqpos
  have hQpos : (0:ℝ) < paramQ N := by
    unfold paramQ
    exact div_pos (by exact_mod_cast hNpos) (paramP_pos N)
  rw [hΔ] at h
  have heq : 2 / (Real.pi^2 * (1/((q:ℝ) * paramQ N))) = 2 * ((q:ℝ) * paramQ N) / Real.pi^2 := by
    field_simp
  rw [heq] at h
  exact h


/-- The `a = 0` entry in `majorArcIndex` is exactly `(1, 0)` -/
lemma majorArcIndex_filter_zero (N : ℕ) (hP : 1 ≤ Nat.floor (paramP N)) :
    (majorArcIndex N).filter (fun p => ¬ 1 ≤ p.2) = {(1, 0)} := by
  ext ⟨q, a⟩
  simp only [Finset.mem_filter, mem_majorArcIndex, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    have hz : a = 0 := by omega
    have h4' : Nat.Coprime 0 q := by rw [← hz]; exact h4
    have hq1 : q = 1 := (Nat.coprime_zero_left q).mp h4'
    exact ⟨hq1, hz⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨le_refl 1, hP, by norm_num, (Nat.coprime_zero_left 1).mpr rfl⟩, by omega⟩

/-- **B.4c global assembly**: `∫_M F₁²e` = sum of main/cross/square over the arcs + the `a=0` arc -/
lemma integral_F1sq_majorArcs_decomp (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    (∫ α in majorArcs N, F1 N α * F1 N α * e (-(N:ℝ)*α))
      = ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
            ( ((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))^2
                * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * v N β * e (-(N:ℝ)*β))
            + 2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))
                * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF1 N p.1 p.2 β * e (-(N:ℝ)*β))
            + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), EF1 N p.1 p.2 β * EF1 N p.1 p.2 β * e (-(N:ℝ)*β)) )
        + (∫ α in majorArc N 1 0, F1 N α * F1 N α * e (-(N:ℝ)*α)) := by
  have hP1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
  have hfloor : 1 ≤ Nat.floor (paramP N) := Nat.le_floor (by exact_mod_cast hP1)
  rw [majorArc_integral_decomp N hstrict]
  rw [← Finset.sum_filter_add_sum_filter_not (majorArcIndex N) (fun p => 1 ≤ p.2)]
  rw [show (∑ p ∈ (majorArcIndex N).filter (fun p => ¬ 1 ≤ p.2),
              ∫ α in majorArc N p.1 p.2, F1 N α * F1 N α * e (-(N:ℝ)*α))
        = ∫ α in majorArc N 1 0, F1 N α * F1 N α * e (-(N:ℝ)*α) from by
    rw [majorArcIndex_filter_zero N hfloor, Finset.sum_singleton]]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpIdx, hp2⟩ := hp
  obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndex.mp hpIdx
  exact F1sq_single_arc_decomp N p.1 p.2 (le_of_lt hstrict) h1 hp2 h3

/-- A sum over `majorArcIndex` = a double sum over `q` and `a` -/
lemma sum_majorArcIndex_eq (N : ℕ) (g : ℕ → ℕ → ℂ) :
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


lemma ramanujanSumGeo_im_zero (q : ℕ) (m : ℤ) (hq : 0 < q) :
    (ramanujanSumGeo q m).im = 0 := by
  rw [ramanujanSumGeo_moebius_z q m hq]
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro d hd
  split_ifs with hh <;> simp

lemma ramanujanSumGeo_eq_ramanujanSum (q : ℕ) (m : ℤ) (hq : 0 < q) :
    ramanujanSumGeo q m = (ramanujanSum q m.natAbs : ℂ) := by
  have him := ramanujanSumGeo_im_zero q m hq
  have hre := ramanujanSumGeo_re_eq q m hq
  apply Complex.ext
  · simp [hre]
  · simp [him]

lemma sum_e_coprime_eq_ramanujanSum (N q : ℕ) (hq : 0 < q) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))))
      = (ramanujanSum q N : ℂ) := by
  have h := ramanujanSumGeo_eq_ramanujanSum q (-(N:ℤ)) hq
  unfold ramanujanSumGeo at h
  have hconv : (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))))
      = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          e ((((-(N:ℤ)) : ℤ) : ℝ) * (a:ℝ) / (q:ℝ)) := by
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    push_cast
    ring
  rw [hconv, h]
  rw [show (Int.natAbs (-(N:ℤ))) = N from Int.natAbs_neg N]

/-- Interval integrals agree with `Set.Icc` integrals -/
lemma interval_integral_eq_setIntegral_Icc (N q : ℕ) (hΔ : 0 ≤ paramDelta N q) :
    (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))
      = ∫ β in Set.Icc (-(paramDelta N q)) (paramDelta N q), v N β * v N β * e (-(N:ℝ)*β) := by
  rw [intervalIntegral.integral_of_le (by linarith : -(paramDelta N q) ≤ paramDelta N q)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- **B.4d' arc-integral main-term error** (interval-integral form) -/
lemma integral_v_sq_e_interval_error' (N q : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) (hq : 1 ≤ q) :
    ‖(∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β)) - (N:ℂ)‖
      ≤ 2 * ((q:ℝ) * paramQ N) / Real.pi^2 := by
  have hNpos : 0 < N := by
    have hP1 := paramP_ge_one N
    have h2 : (2:ℝ) ≤ 2 * paramP N * paramP N := by nlinarith [paramP_pos N]
    have h3 : (2:ℝ) ≤ (N:ℝ) := le_trans h2 hN
    exact_mod_cast (by linarith : (0:ℝ) < (N:ℝ))
  have hqpos : 0 < q := by omega
  have hΔpos : 0 < paramDelta N q := paramDelta_pos N q hNpos hqpos
  rw [interval_integral_eq_setIntegral_Icc N q (le_of_lt hΔpos)]
  exact integral_v_sq_e_interval_error N q hN hq

lemma sum_arc_main_term (N : ℕ) :
    (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
        e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) * (((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))^2
          * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * v N β * e (-(N:ℝ)*β))))
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q),
          (ramanujanSum q N : ℂ) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2
            * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))) := by
  rw [Finset.sum_filter]
  have key := sum_majorArcIndex_eq N (fun q a => if 1 ≤ a then
        e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2
          * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))) else 0)
  beta_reduce at key
  rw [key]
  rw [← Finset.sum_subset
        (s₁ := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q))
        (s₂ := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q))]
  · apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hq1, hq2⟩ := hq
    have hif : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), 1 ≤ a := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨ha1, ha2⟩ := ha
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        exact absurd ((Nat.coprime_zero_left q).mp ha2) (by omega)
      · exact h
    calc (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            (if 1 ≤ a then e (-(N:ℝ) * ((a:ℝ)/(q:ℝ)))
              * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2
                * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))) else 0))
        = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            e (-(N:ℝ) * ((a:ℝ)/(q:ℝ)))
              * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2
                * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))) := by
          apply Finset.sum_congr rfl
          intro a ha
          simp only [if_pos (hif a ha)]
      _ = (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            e (-(N:ℝ) * ((a:ℝ)/(q:ℝ))))
            * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2
              * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))) := by
          rw [Finset.sum_mul]
      _ = (ramanujanSum q N : ℂ) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2
            * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))) := by
          rw [sum_e_coprime_eq_ramanujanSum N q (by omega)]
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, by omega⟩
  · intro q hq hqnot
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [Finset.mem_filter, Finset.mem_range] at hqnot
    obtain ⟨hq1, hq2⟩ := hq
    have hqeq : q = 1 := by omega
    subst hqeq
    rw [show (Finset.range 1).filter (fun a => Nat.Coprime a 1) = {0} from by decide]
    simp

lemma sum_truncated_sub_one (N P : ℕ) (hP : 1 ≤ P) :
    (∑ q ∈ (Finset.range (P + 1)).filter (fun q => 1 < q),
        (ramanujanSum q N : ℂ) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2))
      = (singularSeriesTruncated N P : ℂ) - 1 := by
  have htrunc : (singularSeriesTruncated N P : ℂ)
      = ∑ q ∈ Finset.range (P + 1),
          (((moebius q)^2 * ramanujanSum q N / (eulerPhi q : ℝ)^2) : ℝ) := by
    unfold singularSeriesTruncated
    push_cast
    ring
  have hpt : ∀ q : ℕ, (ramanujanSum q N : ℂ) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2)
      = (((moebius q)^2 * ramanujanSum q N / (eulerPhi q : ℝ)^2) : ℝ) := by
    intro q
    push_cast
    ring
  rw [htrunc]
  simp only [hpt]
  rw [eq_sub_iff_add_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (P + 1)) (fun q => 1 < q)
    (fun q => (((moebius q)^2 * ramanujanSum q N / (eulerPhi q : ℝ)^2) : ℂ))
  have hsmall : (∑ q ∈ (Finset.range (P + 1)).filter (fun q => ¬ 1 < q),
      (((moebius q)^2 * ramanujanSum q N / (eulerPhi q : ℝ)^2) : ℂ)) = 1 := by
    have hset : (Finset.range (P + 1)).filter (fun q => ¬ 1 < q) = {0, 1} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hset, Finset.sum_pair (by norm_num : (0:ℕ) ≠ 1)]
    simp [ramanujanSum_zero, ramanujanSum_one_m_eq_one, moebius, eulerPhi]
  rw [hsmall] at hsplit
  push_cast
  exact hsplit


lemma main_term_first_order (N : ℕ) :
    (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q),
        (ramanujanSum q N : ℂ) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (N:ℂ)))
      = (N:ℂ) * ((singularSeriesTruncated N (Nat.floor (paramP N)) : ℂ) - 1) := by
  have hP : 1 ≤ Nat.floor (paramP N) := Nat.le_floor (by exact_mod_cast (paramP_ge_one N))
  rw [← sum_truncated_sub_one N (Nat.floor (paramP N)) hP, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  ring

/-- Main term = first-order main term + correction term (the decomposition in (12.4) of the paper) -/
lemma main_term_split (N : ℕ) :
    (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q),
        (ramanujanSum q N : ℂ) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2
          * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))))
      = (N:ℂ) * ((singularSeriesTruncated N (Nat.floor (paramP N)) : ℂ) - 1)
        + ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q),
            (ramanujanSum q N : ℂ) * ((((moebius q : ℂ)/(eulerPhi q : ℂ))^2
                * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β)))
              - ((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (N:ℂ)) := by
  rw [← main_term_first_order N, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  ring

lemma sum_range_inv_succ_le_log (n : ℕ) :
    (∑ k ∈ Finset.range n, (1:ℝ)/((k:ℝ)+1)) ≤ 1 + Real.log (n:ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      norm_num
    · have hm : (0:ℝ) < (m:ℝ) := by exact_mod_cast hmpos
      have hstep : 1/((m:ℝ)+1) ≤ Real.log ((m:ℝ)+1) - Real.log (m:ℝ) := by
        have hx : (0:ℝ) < (m:ℝ)/((m:ℝ)+1) := by positivity
        have h := Real.log_le_sub_one_of_pos hx
        rw [Real.log_div (ne_of_gt hm) (by positivity)] at h
        have heq : (m:ℝ)/((m:ℝ)+1) - 1 = -(1/((m:ℝ)+1)) := by
          field_simp
          ring
        rw [heq] at h
        linarith
      linarith


/-- **Core of Lemma 12.5**: when `(q,N)=1`, `c_q(N) = μ(q)` -/
lemma ramanujanSum_eq_moebius_of_coprime (q N : ℕ) (hq : 0 < q) (h : Nat.Coprime q N) :
    ramanujanSum q N = moebius q := by
  rw [ramanujanSum_holder q N]
  have hg : Nat.gcd q N = 1 := Nat.coprime_iff_gcd_eq_one.mp h
  rw [hg, Nat.div_one]
  have hφpos : (0:ℝ) < (eulerPhi q : ℝ) := by
    have h1 : 0 < eulerPhi q := by simpa [eulerPhi] using Nat.totient_pos.mpr hq
    exact_mod_cast h1
  have hφ : (eulerPhi q : ℝ) ≠ 0 := ne_of_gt hφpos
  field_simp



/-- Per-term estimate: q/φ(q)² ≤ C²(log q)²/q (q ≥ 2) -/
lemma div_phi_sq_le_log_sq (C : ℝ) (hCpos : 0 < C)
    (hC : ∀ n : ℕ, 2 ≤ n → (n:ℝ)/eulerPhi n ≤ C * Real.log (n:ℝ))
    (q : ℕ) (hq : 2 ≤ q) :
    (q:ℝ)/(eulerPhi q : ℝ)^2 ≤ C^2 * (Real.log (q:ℝ))^2 / (q:ℝ) := by
  have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hφpos : (0:ℝ) < (eulerPhi q : ℝ) := by
    have h1 : 0 < eulerPhi q := by simpa [eulerPhi] using Nat.totient_pos.mpr (by omega : 0 < q)
    exact_mod_cast h1
  have hlog : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have h1 : (q:ℝ)/(eulerPhi q : ℝ) ≤ C * Real.log (q:ℝ) := hC q hq
  have h2 : 1/(eulerPhi q : ℝ) ≤ C * Real.log (q:ℝ) / (q:ℝ) := by
    have h3 : ((q:ℝ)/(eulerPhi q : ℝ))/(q:ℝ) ≤ (C * Real.log (q:ℝ))/(q:ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hqpos)
    have heq : ((q:ℝ)/(eulerPhi q : ℝ))/(q:ℝ) = 1/(eulerPhi q : ℝ) := by
      field_simp
    rwa [heq] at h3
  calc (q:ℝ)/(eulerPhi q : ℝ)^2 = ((q:ℝ)/(eulerPhi q : ℝ)) * (1/(eulerPhi q : ℝ)) := by
        field_simp
    _ ≤ (C * Real.log (q:ℝ)) * (C * Real.log (q:ℝ) / (q:ℝ)) := by
        apply mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = C^2 * (Real.log (q:ℝ))^2 / (q:ℝ) := by ring



/-- `Σ_{q∈range(M+1)} q/φ(q)² ≪ (log M)^4` -/
lemma sum_mul_div_phi_sq_bound (C : ℝ) (hCpos : 0 < C)
    (hC : ∀ n : ℕ, 2 ≤ n → (n:ℝ)/eulerPhi n ≤ C * Real.log (n:ℝ))
    (M : ℕ) :
    (∑ q ∈ Finset.range (M + 1), (q:ℝ)/(eulerPhi q : ℝ)^2)
      ≤ (1 + C^2) * (Real.log (M:ℝ) + 2)^4 := by
  have hpt : ∀ q ∈ Finset.range (M + 1), (q:ℝ)/(eulerPhi q : ℝ)^2
      ≤ 1/(q:ℝ) + C^2 * (Real.log (q:ℝ))^2 / (q:ℝ) := by
    intro q hq
    rw [Finset.mem_range] at hq
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · subst h0; simp [eulerPhi]
    · rcases Nat.eq_or_lt_of_le hpos with h1 | h2
      · subst h1; simp [eulerPhi]
      · have hb := div_phi_sq_le_log_sq C hCpos hC q (by omega)
        have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast hpos
        have hp : 0 < 1/(q:ℝ) := by positivity
        linarith
  have hH : (∑ q ∈ Finset.range (M + 1), (1:ℝ)/(q:ℝ)) ≤ 1 + Real.log (M:ℝ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, zero_add]
    have := sum_range_inv_succ_le_log M
    simpa using this
  have hlogM : 0 ≤ Real.log (M:ℝ) := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · subst h0; simp [eulerPhi]
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hQ : (∑ q ∈ Finset.range (M + 1), (Real.log (q:ℝ))^2 / (q:ℝ))
      ≤ (Real.log (M:ℝ))^2 * (1 + Real.log (M:ℝ)) := by
    calc (∑ q ∈ Finset.range (M + 1), (Real.log (q:ℝ))^2 / (q:ℝ))
        ≤ ∑ q ∈ Finset.range (M + 1), (Real.log (M:ℝ))^2 * ((1:ℝ)/(q:ℝ)) := by
          apply Finset.sum_le_sum
          intro q hq
          rw [Finset.mem_range] at hq
          rcases Nat.eq_zero_or_pos q with h0 | hpos
          · subst h0; simp
          · have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast hpos
            have hqM : (q:ℝ) ≤ (M:ℝ) := by exact_mod_cast (by omega : q ≤ M)
            have hlogle : Real.log (q:ℝ) ≤ Real.log (M:ℝ) := Real.log_le_log hqpos hqM
            have hlogq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
            have hlogM2 : 0 ≤ Real.log (M:ℝ) := le_trans hlogq hlogle
            have hsq : (Real.log (q:ℝ))^2 ≤ (Real.log (M:ℝ))^2 := by
              nlinarith [mul_nonneg (show (0:ℝ) ≤ Real.log (M:ℝ) - Real.log (q:ℝ) by linarith)
                (show (0:ℝ) ≤ Real.log (M:ℝ) + Real.log (q:ℝ) by linarith)]
            calc (Real.log (q:ℝ))^2 / (q:ℝ) ≤ (Real.log (M:ℝ))^2 / (q:ℝ) := by gcongr
              _ = (Real.log (M:ℝ))^2 * ((1:ℝ)/(q:ℝ)) := by ring
      _ = (Real.log (M:ℝ))^2 * (∑ q ∈ Finset.range (M + 1), (1:ℝ)/(q:ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (Real.log (M:ℝ))^2 * (1 + Real.log (M:ℝ)) := by
          apply mul_le_mul_of_nonneg_left hH (by positivity)
  calc (∑ q ∈ Finset.range (M + 1), (q:ℝ)/(eulerPhi q : ℝ)^2)
      ≤ ∑ q ∈ Finset.range (M + 1), ((1:ℝ)/(q:ℝ) + C^2 * (Real.log (q:ℝ))^2 / (q:ℝ)) :=
        Finset.sum_le_sum hpt
    _ = (∑ q ∈ Finset.range (M + 1), (1:ℝ)/(q:ℝ))
          + C^2 * (∑ q ∈ Finset.range (M + 1), (Real.log (q:ℝ))^2 / (q:ℝ)) := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        ring
    _ ≤ (1 + Real.log (M:ℝ)) + C^2 * ((Real.log (M:ℝ))^2 * (1 + Real.log (M:ℝ))) := by
        apply add_le_add hH (mul_le_mul_of_nonneg_left hQ (by positivity))
    _ ≤ (1 + C^2) * (Real.log (M:ℝ) + 2)^4 := by
        nlinarith [sq_nonneg C, sq_nonneg (Real.log (M:ℝ)), sq_nonneg (Real.log (M:ℝ) + 1),
          sq_nonneg (Real.log (M:ℝ) + 2), sq_nonneg (C * Real.log (M:ℝ))]


/-- Per-term estimate from the gcd decomposition: `g·a/φ(a)² ≤ (g/φ(g))²·(a'/φ(a')²)` with `g=gcd(a,b)`, `a'=a/g` -/
lemma gcd_mul_div_phi_sq_le (a b : ℕ) (ha : 1 ≤ a) :
    (Nat.gcd a b : ℝ) * (a:ℝ) / (eulerPhi a : ℝ)^2
      ≤ ((Nat.gcd a b : ℝ)/(eulerPhi (Nat.gcd a b) : ℝ))^2
          * (((a / Nat.gcd a b : ℕ) : ℝ) / (eulerPhi (a / Nat.gcd a b) : ℝ)^2) := by
  set g := Nat.gcd a b with hg
  set q := a / g with hq
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hqa : g * q = a := Nat.mul_div_cancel' hga
  have hapos : 0 < a := by omega
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h] at hqa; simp at hqa; omega
    · exact h
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hqa; simp at hqa; omega
    · exact h
  have hφg : (0:ℝ) < (eulerPhi g : ℝ) := by
    have h1 : 0 < eulerPhi g := by simpa [eulerPhi] using Nat.totient_pos.mpr hgpos
    exact_mod_cast h1
  have hφq : (0:ℝ) < (eulerPhi q : ℝ) := by
    have h1 : 0 < eulerPhi q := by simpa [eulerPhi] using Nat.totient_pos.mpr hqpos
    exact_mod_cast h1
  have hφa : (0:ℝ) < (eulerPhi a : ℝ) := by
    have h1 : 0 < eulerPhi a := by simpa [eulerPhi] using Nat.totient_pos.mpr hapos
    exact_mod_cast h1
  have hsup : (eulerPhi g : ℝ) * (eulerPhi q : ℝ) ≤ (eulerPhi a : ℝ) := by
    rw [← hqa]
    have h1 : g.totient * q.totient ≤ (g * q).totient := Nat.totient_super_multiplicative g q
    have h2 : (g.totient : ℝ) * (q.totient : ℝ) ≤ ((g * q).totient : ℝ) := by
      exact_mod_cast h1
    simpa [eulerPhi] using h2
  have hain : (a:ℝ) = (g:ℝ) * (q:ℝ) := by rw [← hqa]; push_cast; ring
  have hden : ((eulerPhi g : ℝ) * (eulerPhi q : ℝ))^2 ≤ (eulerPhi a : ℝ)^2 := by
    have h0 : (0:ℝ) ≤ (eulerPhi g : ℝ) * (eulerPhi q : ℝ) := by positivity
    nlinarith [hsup, hφa]
  rw [hain]
  have key : (g:ℝ) * ((g:ℝ) * (q:ℝ)) / (eulerPhi a : ℝ)^2
      = ((g:ℝ) * (q:ℝ) * (g:ℝ)) / (eulerPhi a : ℝ)^2 := by ring
  rw [show ((g:ℝ)/(eulerPhi g : ℝ))^2 * ((q:ℝ)/(eulerPhi q : ℝ)^2)
        = ((g:ℝ) * (g:ℝ) * (q:ℝ)) / (((eulerPhi g : ℝ) * (eulerPhi q : ℝ))^2) from by
    field_simp]
  rw [show (g:ℝ) * ((g:ℝ) * (q:ℝ)) / (eulerPhi a : ℝ)^2
        = ((g:ℝ) * (g:ℝ) * (q:ℝ)) / ((eulerPhi a : ℝ)^2) from by ring]
  gcongr

/-- Rearrangement by divisibility: `Σ_{q≤P, g|q} f q = Σ_{m≤P/g} f (g*m)` -/
lemma sum_range_filter_dvd_eq (P g : ℕ) (hg : 0 < g) (f : ℕ → ℝ) :
    (∑ q ∈ (Finset.range (P + 1)).filter (fun q => g ∣ q), f q)
      = ∑ m ∈ Finset.range (P / g + 1), f (g * m) := by
  symm
  refine Finset.sum_bij (fun m _ => g * m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ⟨m, rfl⟩⟩
    have h1 : g * m ≤ g * (P / g) := Nat.mul_le_mul_left g (by omega)
    have h2 : g * (P / g) ≤ P := Nat.mul_div_le P g
    omega
  · intro m₁ hm₁ m₂ hm₂ heq
    exact Nat.mul_left_cancel hg heq
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqP, hgdvd⟩ := hq
    refine ⟨q / g, ?_, Nat.mul_div_cancel' hgdvd⟩
    rw [Finset.mem_range]
    have hle : q / g ≤ P / g := Nat.div_le_div_right (by omega)
    omega
  · intro m hm
    rfl

/-- Term by term: `(g*m)/φ(g*m)² ≤ (g/φ(g)²)·(m/φ(m)²)` -/
lemma mul_div_phi_sq_le (g m : ℕ) (hg : 0 < g) :
    ((g * m : ℕ) : ℝ)/(eulerPhi (g*m) : ℝ)^2
      ≤ ((g:ℝ)/(eulerPhi g : ℝ)^2) * ((m:ℝ)/(eulerPhi m : ℝ)^2) := by
  rcases Nat.eq_zero_or_pos m with h0 | hmpos
  · subst h0; simp
  · have hφg : (0:ℝ) < (eulerPhi g : ℝ) := by
      have h1 : 0 < eulerPhi g := by simpa [eulerPhi] using Nat.totient_pos.mpr hg
      exact_mod_cast h1
    have hφm : (0:ℝ) < (eulerPhi m : ℝ) := by
      have h1 : 0 < eulerPhi m := by simpa [eulerPhi] using Nat.totient_pos.mpr hmpos
      exact_mod_cast h1
    have hφgm : (0:ℝ) < (eulerPhi (g*m) : ℝ) := by
      have h1 : 0 < eulerPhi (g*m) := by
        simpa [eulerPhi] using Nat.totient_pos.mpr (Nat.mul_pos hg hmpos)
      exact_mod_cast h1
    have hsup : (eulerPhi g : ℝ) * (eulerPhi m : ℝ) ≤ (eulerPhi (g*m) : ℝ) := by
      have h1 : g.totient * m.totient ≤ (g * m).totient := Nat.totient_super_multiplicative g m
      have h2 : (g.totient : ℝ) * (m.totient : ℝ) ≤ ((g * m).totient : ℝ) := by exact_mod_cast h1
      simpa [eulerPhi] using h2
    have hden : ((eulerPhi g : ℝ) * (eulerPhi m : ℝ))^2 ≤ (eulerPhi (g*m) : ℝ)^2 := by
      have h0 : (0:ℝ) ≤ (eulerPhi g : ℝ) * (eulerPhi m : ℝ) := by positivity
      nlinarith [hsup, hφgm]
    have hcast : ((g * m : ℕ) : ℝ) = (g:ℝ) * (m:ℝ) := by push_cast; ring
    rw [hcast]
    have hden' : (eulerPhi g : ℝ)^2 * (eulerPhi m : ℝ)^2 ≤ (eulerPhi (g*m) : ℝ)^2 := by
      have h3 : (eulerPhi g : ℝ)^2 * (eulerPhi m : ℝ)^2
          = ((eulerPhi g : ℝ) * (eulerPhi m : ℝ))^2 := by ring
      rw [h3]
      exact hden
    have hA : (0:ℝ) < (g:ℝ) * (m:ℝ) := by positivity
    have h1 : (0:ℝ) < (eulerPhi (g*m) : ℝ)^2 := by positivity
    have h2 : (0:ℝ) < (eulerPhi g : ℝ)^2 * (eulerPhi m : ℝ)^2 := by positivity
    field_simp
    nlinarith [hden']

/-- `gcd(q,N) ≤ Σ_{d|N} d·[d|q]` (N > 0) -/
lemma gcd_le_sum_dvd_indicator (q N : ℕ) (hN : 0 < N) :
    (Nat.gcd q N : ℝ) ≤ ∑ d ∈ N.divisors, (d:ℝ) * (if d ∣ q then 1 else 0) := by
  classical
  have hmem : Nat.gcd q N ∈ N.divisors := by
    rw [Nat.mem_divisors]
    exact ⟨Nat.gcd_dvd_right q N, by omega⟩
  have hdvd : Nat.gcd q N ∣ q := Nat.gcd_dvd_left q N
  have herase := Finset.add_sum_erase N.divisors
    (fun d => (d:ℝ) * (if d ∣ q then 1 else 0)) hmem
  have hnonneg : 0 ≤ ∑ d ∈ N.divisors.erase (Nat.gcd q N), (d:ℝ) * (if d ∣ q then 1 else 0) := by
    apply Finset.sum_nonneg
    intro d hd
    split_ifs <;> positivity
  rw [if_pos hdvd, mul_one] at herase
  linarith [herase, hnonneg]

/-- Summation by gcd class: Σ_q gcd(q,N)q/φ(q)² ≤ Σ_{d|N} d·Σ_{q≤P, d|q} q/φ(q)² -/
lemma sum_gcd_mul_div_phi_sq_le (N P : ℕ) (hN : 0 < N) :
    (∑ q ∈ Finset.range (P + 1), (Nat.gcd q N : ℝ) * (q:ℝ) / (eulerPhi q : ℝ)^2)
      ≤ ∑ d ∈ N.divisors, (d:ℝ) * (∑ q ∈ (Finset.range (P + 1)).filter (fun q => d ∣ q),
          (q:ℝ) / (eulerPhi q : ℝ)^2) := by
  classical
  have hstep : ∀ q : ℕ, (Nat.gcd q N : ℝ) * (q:ℝ) / (eulerPhi q : ℝ)^2
      ≤ (∑ d ∈ N.divisors, (d:ℝ) * (if d ∣ q then 1 else 0)) * ((q:ℝ) / (eulerPhi q : ℝ)^2) := by
    intro q
    have hq : (0:ℝ) ≤ (q:ℝ) / (eulerPhi q : ℝ)^2 := by positivity
    calc (Nat.gcd q N : ℝ) * (q:ℝ) / (eulerPhi q : ℝ)^2
        = (Nat.gcd q N : ℝ) * ((q:ℝ) / (eulerPhi q : ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (gcd_le_sum_dvd_indicator q N hN) hq
  calc (∑ q ∈ Finset.range (P + 1), (Nat.gcd q N : ℝ) * (q:ℝ) / (eulerPhi q : ℝ)^2)
      ≤ ∑ q ∈ Finset.range (P + 1), (∑ d ∈ N.divisors, (d:ℝ) * (if d ∣ q then 1 else 0)) * ((q:ℝ) / (eulerPhi q : ℝ)^2) :=
        Finset.sum_le_sum (fun q _ => hstep q)
    _ = ∑ q ∈ Finset.range (P + 1), ∑ d ∈ N.divisors, (d:ℝ) * (if d ∣ q then 1 else 0) * ((q:ℝ) / (eulerPhi q : ℝ)^2) := by
        apply Finset.sum_congr rfl
        intro q hq
        simp only [Finset.sum_mul]
    _ = ∑ d ∈ N.divisors, ∑ q ∈ Finset.range (P + 1), (d:ℝ) * (if d ∣ q then 1 else 0) * ((q:ℝ) / (eulerPhi q : ℝ)^2) :=
        Finset.sum_comm
    _ = ∑ d ∈ N.divisors, (d:ℝ) * (∑ q ∈ (Finset.range (P + 1)).filter (fun q => d ∣ q), (q:ℝ) / (eulerPhi q : ℝ)^2) := by
        apply Finset.sum_congr rfl
        intro d hd
        have hlhs : (∑ q ∈ Finset.range (P + 1), (d:ℝ) * (if d ∣ q then 1 else 0) * ((q:ℝ) / (eulerPhi q : ℝ)^2))
            = ∑ q ∈ Finset.range (P + 1), (if d ∣ q then ((d:ℝ) * ((q:ℝ) / (eulerPhi q : ℝ)^2)) else 0) := by
          apply Finset.sum_congr rfl
          intro q hq
          by_cases h : d ∣ q <;> simp [h]
        rw [hlhs, Finset.mul_sum, ← Finset.sum_filter]

/-- `Σ_{q≤P, d|q} q/φ(q)² ≤ (d/φ(d)²)(1+C²)(log P+2)^4` -/
lemma sum_dvd_mul_div_phi_sq_le (C : ℝ) (hCpos : 0 < C)
    (hC : ∀ n : ℕ, 2 ≤ n → (n:ℝ)/eulerPhi n ≤ C * Real.log (n:ℝ))
    (P d : ℕ) (hd : 0 < d) :
    (∑ q ∈ (Finset.range (P + 1)).filter (fun q => d ∣ q), (q:ℝ) / (eulerPhi q : ℝ)^2)
      ≤ ((d:ℝ)/(eulerPhi d : ℝ)^2) * ((1 + C^2) * (Real.log (P:ℝ) + 2)^4) := by
  rw [sum_range_filter_dvd_eq P d hd]
  have hlog : Real.log ((P / d : ℕ) : ℝ) ≤ Real.log (P:ℝ) := by
    rcases Nat.eq_zero_or_pos P with hP0 | hPpos
    · subst hP0; simp
    · rcases Nat.eq_zero_or_pos (P / d) with h0 | hpos
      · rw [h0]
        simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast hPpos)
      · have hle : ((P / d : ℕ) : ℝ) ≤ (P:ℝ) := by
          exact_mod_cast Nat.div_le_self P d
        exact Real.log_le_log (by exact_mod_cast hpos) hle
  have hpt : ∀ m ∈ Finset.range (P / d + 1), ((d * m : ℕ) : ℝ)/(eulerPhi (d*m) : ℝ)^2
      ≤ ((d:ℝ)/(eulerPhi d : ℝ)^2) * ((m:ℝ)/(eulerPhi m : ℝ)^2) :=
    fun m _ => mul_div_phi_sq_le d m hd
  have hbase : (1 + C^2) * (Real.log ((P / d : ℕ) : ℝ) + 2)^4 ≤ (1 + C^2) * (Real.log (P:ℝ) + 2)^4 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity) (by linarith) 4
  calc (∑ m ∈ Finset.range (P / d + 1), ((d * m : ℕ) : ℝ)/(eulerPhi (d*m) : ℝ)^2)
      ≤ ∑ m ∈ Finset.range (P / d + 1), ((d:ℝ)/(eulerPhi d : ℝ)^2) * ((m:ℝ)/(eulerPhi m : ℝ)^2) :=
        Finset.sum_le_sum hpt
    _ = ((d:ℝ)/(eulerPhi d : ℝ)^2) * ∑ m ∈ Finset.range (P / d + 1), (m:ℝ)/(eulerPhi m : ℝ)^2 := by
        rw [Finset.mul_sum]
    _ ≤ ((d:ℝ)/(eulerPhi d : ℝ)^2) * ((1 + C^2) * (Real.log ((P / d : ℕ) : ℝ) + 2)^4) := by
        apply mul_le_mul_of_nonneg_left (sum_mul_div_phi_sq_bound C hCpos hC (P / d)) (by positivity)
    _ ≤ ((d:ℝ)/(eulerPhi d : ℝ)^2) * ((1 + C^2) * (Real.log (P:ℝ) + 2)^4) := by
        apply mul_le_mul_of_nonneg_left hbase (by positivity)

lemma sum_gcd_mul_div_phi_sq_bound (C : ℝ) (hCpos : 0 < C)
    (hC : ∀ n : ℕ, 2 ≤ n → (n:ℝ)/eulerPhi n ≤ C * Real.log (n:ℝ))
    (N P : ℕ) (hN : 1 < N) :
    (∑ q ∈ Finset.range (P + 1), (Nat.gcd q N : ℝ) * (q:ℝ) / (eulerPhi q : ℝ)^2)
      ≤ (N.divisors.card : ℝ) * (1 + C^2) * (1 + C^2 * (Real.log (N:ℝ) + 2)^2)
          * (Real.log (P:ℝ) + 2)^4 := by
  have hNpos : 0 < N := by omega
  have hdvdpos : ∀ d ∈ N.divisors, 0 < d := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    exact Nat.pos_of_dvd_of_pos hd.1 hNpos
  have hlogN0 : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hpt : ∀ d ∈ N.divisors, ((d:ℝ)/(eulerPhi d : ℝ))^2 ≤ 1 + C^2 * (Real.log (N:ℝ) + 2)^2 := by
    intro d hd
    have hdpos := hdvdpos d hd
    have hdN : (d:ℝ) ≤ (N:ℝ) := by
      rw [Nat.mem_divisors] at hd
      exact_mod_cast Nat.le_of_dvd hNpos hd.1
    rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ d) with h1 | h2
    · subst h1
      have h1' : (eulerPhi 1 : ℝ) = 1 := by simp [eulerPhi]
      rw [h1']
      norm_num
      positivity
    · have hd2 : 2 ≤ d := by omega
      have hle : ((d:ℝ)/(eulerPhi d : ℝ)) ≤ C * Real.log (d:ℝ) := hC d hd2
      have hlogd : Real.log (d:ℝ) ≤ Real.log (N:ℝ) := by
        apply Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) hdN
      have hφpos : (0:ℝ) < (eulerPhi d : ℝ) := by
        have h1 : 0 < eulerPhi d := by simpa [eulerPhi] using Nat.totient_pos.mpr hdpos
        exact_mod_cast h1
      have hratio : (0:ℝ) ≤ (d:ℝ)/(eulerPhi d : ℝ) := by positivity
      have hbound : (d:ℝ)/(eulerPhi d : ℝ) ≤ C * (Real.log (N:ℝ) + 2) := by nlinarith
      have hsq : ((d:ℝ)/(eulerPhi d : ℝ))^2 ≤ (C * (Real.log (N:ℝ) + 2))^2 := by
        apply pow_le_pow_left₀ hratio hbound
      nlinarith [hsq, sq_nonneg C, sq_nonneg (Real.log (N:ℝ) + 2), hCpos, hlogN0]
  calc (∑ q ∈ Finset.range (P + 1), (Nat.gcd q N : ℝ) * (q:ℝ) / (eulerPhi q : ℝ)^2)
      ≤ ∑ d ∈ N.divisors, (d:ℝ) * (∑ q ∈ (Finset.range (P + 1)).filter (fun q => d ∣ q), (q:ℝ) / (eulerPhi q : ℝ)^2) :=
        sum_gcd_mul_div_phi_sq_le N P hNpos
    _ ≤ ∑ d ∈ N.divisors, (d:ℝ) * (((d:ℝ)/(eulerPhi d : ℝ)^2) * ((1 + C^2) * (Real.log (P:ℝ) + 2)^4)) := by
        apply Finset.sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left (sum_dvd_mul_div_phi_sq_le C hCpos hC P d (hdvdpos d hd)) (by positivity)
    _ = ((1 + C^2) * (Real.log (P:ℝ) + 2)^4) * ∑ d ∈ N.divisors, ((d:ℝ)/(eulerPhi d : ℝ))^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hpos : (eulerPhi d : ℝ) ≠ 0 := by
          have h1 : 0 < eulerPhi d := by simpa [eulerPhi] using Nat.totient_pos.mpr (hdvdpos d hd)
          exact_mod_cast ne_of_gt h1
        field_simp
    _ ≤ ((1 + C^2) * (Real.log (P:ℝ) + 2)^4) * ((N.divisors.card : ℝ) * (1 + C^2 * (Real.log (N:ℝ) + 2)^2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ∑ d ∈ N.divisors, ((d:ℝ)/(eulerPhi d : ℝ))^2
            ≤ ∑ d ∈ N.divisors, (1 + C^2 * (Real.log (N:ℝ) + 2)^2) := Finset.sum_le_sum hpt
          _ = (N.divisors.card : ℝ) * (1 + C^2 * (Real.log (N:ℝ) + 2)^2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    _ = (N.divisors.card : ℝ) * (1 + C^2) * (1 + C^2 * (Real.log (N:ℝ) + 2)^2)
          * (Real.log (P:ℝ) + 2)^4 := by ring

/-- Fejér correction sum bound: `Σ μ²|c_q(N)|q/φ(q)² ≤ d(N)(1+C²)(1+C²(log N+2)²)(log P+2)^4` -/
lemma sum_abs_ramanujan_mul_q_div_phi_sq_le (C : ℝ) (hCpos : 0 < C)
    (hC : ∀ n : ℕ, 2 ≤ n → (n:ℝ)/eulerPhi n ≤ C * Real.log (n:ℝ))
    (N P : ℕ) (hN : 1 < N) :
    (∑ q ∈ Finset.range (P + 1), (moebius q)^2 * |ramanujanSum q N| * (q:ℝ) / (eulerPhi q : ℝ)^2)
      ≤ (N.divisors.card : ℝ) * (1 + C^2) * (1 + C^2 * (Real.log (N:ℝ) + 2)^2)
          * (Real.log (P:ℝ) + 2)^4 := by
  have hmu : ∀ q : ℕ, (moebius q)^2 ≤ 1 := by
    intro q
    have h1 : |moebius q| ≤ 1 := by
      unfold moebius
      rw [← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    nlinarith [abs_nonneg (moebius q), sq_abs (moebius q)]
  calc (∑ q ∈ Finset.range (P + 1), (moebius q)^2 * |ramanujanSum q N| * (q:ℝ) / (eulerPhi q : ℝ)^2)
      ≤ ∑ q ∈ Finset.range (P + 1), (Nat.gcd q N : ℝ) * (q:ℝ) / (eulerPhi q : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro q hq
        have hc : |ramanujanSum q N| ≤ (Nat.gcd q N : ℝ) := ramanujanSum_abs_le_gcd q N
        have hq0 : (0:ℝ) ≤ (q:ℝ) / (eulerPhi q : ℝ)^2 := by positivity
        have hφ : (0:ℝ) ≤ (eulerPhi q : ℝ)^2 := by positivity
        have h1 : (moebius q)^2 * |ramanujanSum q N| ≤ 1 * (Nat.gcd q N : ℝ) := by
          apply mul_le_mul (hmu q) hc (abs_nonneg _) (by norm_num)
        rw [div_eq_mul_inv, div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (moebius q)^2 * |ramanujanSum q N| * (q:ℝ)
            = (moebius q)^2 * |ramanujanSum q N| * (q:ℝ) := rfl
          _ ≤ 1 * (Nat.gcd q N : ℝ) * (q:ℝ) := by
              apply mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (Nat.gcd q N : ℝ) * (q:ℝ) := by ring
    _ ≤ (N.divisors.card : ℝ) * (1 + C^2) * (1 + C^2 * (Real.log (N:ℝ) + 2)^2)
          * (Real.log (P:ℝ) + 2)^4 :=
        sum_gcd_mul_div_phi_sq_bound C hCpos hC N P hN

/-- **B.4 global main-term separation**: `∫_M F₁²e = Σ_q c_q·(μ/φ)²J_q + (a=0 arc + cross/square terms)` -/
lemma integral_F1sq_majorArcs_eq_main_add (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    (∫ α in majorArcs N, F1 N α * F1 N α * e (-(N:ℝ)*α))
      = (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q),
            (ramanujanSum q N : ℂ) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2
              * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))))
        + ((∫ α in majorArc N 1 0, F1 N α * F1 N α * e (-(N:ℝ)*α))
           + ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
              e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
                (2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))
                   * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF1 N p.1 p.2 β * e (-(N:ℝ)*β))
                 + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), EF1 N p.1 p.2 β * EF1 N p.1 p.2 β * e (-(N:ℝ)*β)))) := by
  rw [integral_F1sq_majorArcs_decomp N hstrict]
  have hsplit : ∀ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
      e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
        (((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))^2
            * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * v N β * e (-(N:ℝ)*β))
          + 2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))
              * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF1 N p.1 p.2 β * e (-(N:ℝ)*β))
          + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), EF1 N p.1 p.2 β * EF1 N p.1 p.2 β * e (-(N:ℝ)*β)))
      = e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
          (((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))^2
            * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * v N β * e (-(N:ℝ)*β)))
        + e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
            (2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))
              * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF1 N p.1 p.2 β * e (-(N:ℝ)*β))
             + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), EF1 N p.1 p.2 β * EF1 N p.1 p.2 β * e (-(N:ℝ)*β))) := by
    intro p hp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_arc_main_term N]
  ring

/-- `F₁²e(−Nα)` is a 1-periodic function -/
lemma f1sq_e_periodic (N : ℕ) (α : ℝ) :
    F1 N (α + 1) * F1 N (α + 1) * e (-(N:ℝ)*(α+1))
      = F1 N α * F1 N α * e (-(N:ℝ)*α) := by
  rw [F1_periodic N α]
  have h1 : -(N:ℝ)*(α+1) = -(N:ℝ)*α + (-(N:ℝ)) := by ring
  rw [h1, ← e_add]
  have h2 : e (-(N:ℝ)) = 1 := by
    have h3 := e_int (-(N:ℤ))
    simpa using h3
  rw [h2, mul_one]

/-- `majorArc N 1 0 = [0,Δ] ∪ [1−Δ,1]` (the a=0 arc splits into two ends) -/
lemma majorArc_one_zero_eq (N : ℕ) (hΔ0 : 0 < paramDelta N 1) (hΔ1 : paramDelta N 1 ≤ 1) :
    majorArc N 1 0 = Set.Icc (0:ℝ) (paramDelta N 1) ∪ Set.Icc (1 - paramDelta N 1) 1 := by
  ext x
  simp only [majorArc, Set.mem_setOf_eq, Set.mem_union, Set.mem_Icc, Nat.cast_zero, Nat.cast_one,
    zero_div, sub_zero]
  constructor
  · rintro ⟨h0, h1, hdist⟩
    rcases (distToInteger_le_iff_of_unit x (paramDelta N 1) h0 h1).mp hdist with h | h
    · exact Or.inl ⟨h0, h⟩
    · exact Or.inr ⟨by linarith, h1⟩
  · rintro (⟨h0, hle⟩ | ⟨hle, h1⟩)
    · have hx1 : x ≤ 1 := by linarith
      exact ⟨h0, hx1, (distToInteger_le_iff_of_unit x (paramDelta N 1) h0 hx1).mpr (Or.inl hle)⟩
    · have hx0 : (0:ℝ) ≤ x := by linarith
      have h1' : 1 - x ≤ paramDelta N 1 := by linarith
      exact ⟨hx0, h1, (distToInteger_le_iff_of_unit x (paramDelta N 1) hx0 h1).mpr (Or.inr h1')⟩

/-- Interval integrals agree with `Set.Icc` integrals (general functions) -/
lemma interval_integral_eq_setIntegral_Icc' (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℂ) :
    (∫ x in a..b, f x) = ∫ x in Set.Icc a b, f x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]

lemma paramDelta_one_eq (N : ℕ) : paramDelta N 1 = 1/paramQ N := by
  unfold paramDelta
  norm_num

lemma paramQ_ge_two (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) : (2:ℝ) ≤ paramQ N := by
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hQeq : paramQ N = (N:ℝ)/paramP N := by unfold paramQ arcScale; rfl
  rw [hQeq, le_div_iff₀ hPpos]
  have hP1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
  nlinarith [hN, hPpos, hP1]

lemma paramDelta_one_pos (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) : 0 < paramDelta N 1 := by
  have hQ : (0:ℝ) < paramQ N := by linarith [paramQ_ge_two N hN]
  rw [paramDelta_one_eq]
  positivity

lemma paramDelta_one_le_half (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) :
    paramDelta N 1 ≤ 1/2 := by
  have hQ2 : (2:ℝ) ≤ paramQ N := paramQ_ge_two N hN
  have hQpos : (0:ℝ) < paramQ N := by linarith
  rw [paramDelta_one_eq, div_le_iff₀ hQpos]
  linarith

lemma paramDelta_one_lt_half (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ))
    (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    paramDelta N 1 < 1/2 := by
  have hPpos : (0:ℝ) < paramP N := paramP_pos N
  have hP1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
  have hQeq : paramQ N = (N:ℝ)/paramP N := by unfold paramQ arcScale; rfl
  have hQ2 : (2:ℝ) < paramQ N := by
    rw [hQeq, lt_div_iff₀ hPpos]
    nlinarith [hstrict, hP1, hPpos]
  have hQpos : (0:ℝ) < paramQ N := by linarith
  rw [paramDelta_one_eq, div_lt_iff₀ hQpos]
  linarith

/-- Translation invariance of 1-periodic functions -/
lemma integral_translate_periodic (f : ℝ → ℂ) (hper : ∀ x : ℝ, f (x + 1) = f x) (a b : ℝ) :
    (∫ x in (a + 1)..(b + 1), f x) = ∫ x in a..b, f x := by
  rw [← intervalIntegral.integral_comp_add_right]
  simp only [hper]

/-- Integral of a general 1-periodic continuous function over the `a=0` arc = the integral over `[−Δ,Δ]` -/
lemma integral_majorArc_one_zero_general (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ))
    (hstrict : 2 * paramP N * paramP N < (N:ℝ))
    (f : ℝ → ℂ) (hcont : Continuous f) (hper : ∀ x : ℝ, f (x + 1) = f x) :
    (∫ x in majorArc N 1 0, f x) = ∫ x in Set.Icc (-(paramDelta N 1)) (paramDelta N 1), f x := by
  have hΔpos : 0 < paramDelta N 1 := paramDelta_one_pos N hN
  have hΔhalf : paramDelta N 1 < 1/2 := paramDelta_one_lt_half N hN hstrict
  rw [majorArc_one_zero N hN]
  have hdisj : Disjoint (Set.Icc (0:ℝ) (paramDelta N 1)) (Set.Icc (1 - paramDelta N 1) 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    rcases hx0 with ⟨_, hx0hi⟩
    rcases hx1 with ⟨hx1lo, _⟩
    nlinarith [hx0hi, hx1lo, hΔhalf]
  have hmeas : MeasurableSet (Set.Icc (1 - paramDelta N 1) (1:ℝ)) := isClosed_Icc.measurableSet
  have hf1 : MeasureTheory.IntegrableOn f (Set.Icc (0:ℝ) (paramDelta N 1)) MeasureTheory.volume :=
    hcont.integrableOn_Icc
  have hf2 : MeasureTheory.IntegrableOn f (Set.Icc (1 - paramDelta N 1) (1:ℝ)) MeasureTheory.volume :=
    hcont.integrableOn_Icc
  rw [MeasureTheory.setIntegral_union hdisj hmeas hf1 hf2]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hΔpos] : (0:ℝ) ≤ paramDelta N 1)]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hΔhalf] : 1 - paramDelta N 1 ≤ (1:ℝ))]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hΔpos] : -(paramDelta N 1) ≤ paramDelta N 1)]
  have hfold : (∫ x in (1 - paramDelta N 1)..(1:ℝ), f x) = ∫ x in (-(paramDelta N 1))..(0:ℝ), f x := by
    rw [show (1:ℝ) - paramDelta N 1 = (-(paramDelta N 1) + 1) from by ring]
    nth_rw 2 [show (1:ℝ) = (0:ℝ) + 1 from by norm_num]
    exact integral_translate_periodic f hper (-(paramDelta N 1)) 0
  rw [hfold]
  have hI : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b := fun a b => hcont.intervalIntegrable a b
  rw [add_comm]
  rw [intervalIntegral.integral_add_adjacent_intervals (hI (-(paramDelta N 1)) 0) (hI 0 (paramDelta N 1))]

lemma integral_majorArc_one_zero_F1sq (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    (∫ α in majorArc N 1 0, F1 N α * F1 N α * e (-(N:ℝ)*α))
      = ∫ β in (-(paramDelta N 1))..(paramDelta N 1), F1 N β * F1 N β * e (-(N:ℝ)*β) := by
  have hN : 2 * paramP N * paramP N ≤ (N:ℝ) := le_of_lt hstrict
  have hcont : Continuous (fun α : ℝ => F1 N α * F1 N α * e (-(N:ℝ)*α)) :=
    ((continuous_F1 N).mul (continuous_F1 N)).mul (by unfold e; fun_prop)
  have hper : ∀ α : ℝ, F1 N (α+1) * F1 N (α+1) * e (-(N:ℝ)*(α+1))
      = F1 N α * F1 N α * e (-(N:ℝ)*α) := f1sq_e_periodic N
  rw [integral_majorArc_one_zero_general N hN hstrict
    (fun α => F1 N α * F1 N α * e (-(N:ℝ)*α)) hcont hper]
  rw [interval_integral_eq_setIntegral_Icc' (-(paramDelta N 1)) (paramDelta N 1)
    (by linarith [paramDelta_one_pos N hN]) (fun β => F1 N β * F1 N β * e (-(N:ℝ)*β))]

lemma F1sq_majorArc_one_zero_decomp (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    (∫ α in majorArc N 1 0, F1 N α * F1 N α * e (-(N:ℝ)*α))
      = ∫ β in (-(paramDelta N 1))..(paramDelta N 1),
          (((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))
           + 2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF1 N 1 0 β * e (-(N:ℝ)*β))
           + (EF1 N 1 0 β * EF1 N 1 0 β * e (-(N:ℝ)*β))) := by
  rw [integral_majorArc_one_zero_F1sq N hstrict]
  apply intervalIntegral.integral_congr
  intro β hβ
  beta_reduce
  have hexp : F1 N β = (moebius 1 : ℂ)/(eulerPhi 1 : ℂ) * v N β + EF1 N 1 0 β := by
    have h := F1_major_arc_expansion N 1 0 β
    simpa using h
  rw [hexp]
  ring

/-- main/cross/square separation for the `a=0` arc -/
lemma F1sq_majorArc_one_zero_split (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    (∫ α in majorArc N 1 0, F1 N α * F1 N α * e (-(N:ℝ)*α))
      = (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
            ((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β)))
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
            2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF1 N 1 0 β * e (-(N:ℝ)*β)))
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
            EF1 N 1 0 β * EF1 N 1 0 β * e (-(N:ℝ)*β)) := by
  rw [F1sq_majorArc_one_zero_decomp N hstrict]
  have hcontA : Continuous (fun β : ℝ => ((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))) :=
    continuous_const.mul (((continuous_v N).mul (continuous_v N)).mul (by unfold e; fun_prop))
  have hcontEF : Continuous (fun β : ℝ => EF1 N 1 0 β) := by
    unfold EF1
    exact ((continuous_F1 N).comp (continuous_const.add continuous_id)).sub (continuous_const.mul (continuous_v N))
  have hcontB : Continuous (fun β : ℝ => 2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF1 N 1 0 β * e (-(N:ℝ)*β))) :=
    continuous_const.mul (((continuous_v N).mul hcontEF).mul (by unfold e; fun_prop))
  have hcontC : Continuous (fun β : ℝ => EF1 N 1 0 β * EF1 N 1 0 β * e (-(N:ℝ)*β)) :=
    (hcontEF.mul hcontEF).mul (by unfold e; fun_prop)
  have hIA : IntervalIntegrable (fun β : ℝ => ((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 * (v N β * v N β * e (-(N:ℝ)*β))) MeasureTheory.volume (-(paramDelta N 1)) (paramDelta N 1) :=
    hcontA.intervalIntegrable _ _
  have hIB : IntervalIntegrable (fun β : ℝ => 2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF1 N 1 0 β * e (-(N:ℝ)*β))) MeasureTheory.volume (-(paramDelta N 1)) (paramDelta N 1) :=
    hcontB.intervalIntegrable _ _
  have hIC : IntervalIntegrable (fun β : ℝ => EF1 N 1 0 β * EF1 N 1 0 β * e (-(N:ℝ)*β)) MeasureTheory.volume (-(paramDelta N 1)) (paramDelta N 1) :=
    hcontC.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hIA.add hIB) hIC]
  rw [intervalIntegral.integral_add hIA hIB]

/-- **B.4h global main-term assembly**: complete decomposition of ∫_M F₁²e -/
lemma moebius_one_eq_one : moebius 1 = (1:ℝ) := by simp [moebius]
lemma eulerPhi_one_eq_one : (eulerPhi 1 : ℂ) = 1 := by
  have h : eulerPhi 1 = 1 := by simp [eulerPhi]
  rw [h]; norm_num

lemma F1sq_majorArcs_decomp2 (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    (∫ α in majorArcs N, F1 N α * F1 N α * e (-(N:ℝ)*α))
      = (N:ℂ) * ((singularSeriesTruncated N (Nat.floor (paramP N)) : ℂ) - 1)
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), v N β * v N β * e (-(N:ℝ)*β))
        + (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q),
            (ramanujanSum q N : ℂ) * ((((moebius q : ℂ)/(eulerPhi q : ℂ))^2
                * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β)))
              - ((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (N:ℂ)))
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1),
            2*((moebius 1 : ℂ)/(eulerPhi 1 : ℂ)) * (v N β * EF1 N 1 0 β * e (-(N:ℝ)*β)))
        + (∫ β in (-(paramDelta N 1))..(paramDelta N 1), EF1 N 1 0 β * EF1 N 1 0 β * e (-(N:ℝ)*β))
        + ∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
            e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) *
              (2*((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))
                 * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * EF1 N p.1 p.2 β * e (-(N:ℝ)*β))
               + (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), EF1 N p.1 p.2 β * EF1 N p.1 p.2 β * e (-(N:ℝ)*β))) := by
  rw [integral_F1sq_majorArcs_eq_main_add N hstrict]
  rw [F1sq_majorArc_one_zero_split N hstrict]
  have hC1 : ((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2 = 1 := by
    rw [moebius_one_eq_one, eulerPhi_one_eq_one]
    norm_num
  rw [hC1]
  simp only [one_mul]
  rw [main_term_split N]
  ring

lemma integral_v_sq_e_one_error (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) :
    ‖(∫ β in (-(paramDelta N 1))..(paramDelta N 1), v N β * v N β * e (-(N:ℝ)*β)) - (N:ℂ)‖
      ≤ 2 * paramQ N / Real.pi^2 := by
  have h := integral_v_sq_e_interval_error' N 1 hN (by norm_num)
  simpa using h

lemma paramQ_div_eq (N : ℕ) (hN : N ≠ 0) : paramQ N / (N:ℝ) = 1 / paramP N := by
  unfold paramQ arcScale paramP
  have hN' : ((N:ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp

lemma paramQ_div_N_tendsto_zero :
    Filter.Tendsto (fun N : ℕ => paramQ N / (N:ℝ)) Filter.atTop (nhds 0) := by
  have h : (fun N : ℕ => 1 / paramP N) =ᶠ[Filter.atTop] (fun N : ℕ => paramQ N / (N:ℝ)) := by
    filter_upwards [Filter.eventually_ne_atTop (0:ℕ)] with N hN
    exact (paramQ_div_eq N hN).symm
  exact (arcCutoff_tendsto_atTop.const_div_atTop (1:ℝ)).congr' h

/-- Prime factor bound: `(p−1)/(p−2) ≤ (1+1/p)^3` (p ≥ 3) -/
lemma prime_ratio_le_cube (p : ℕ) (hp : 3 ≤ p) :
    ((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ) ≤ (1 + 1/(p:ℝ))^3 := by
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p:ℝ) - 1 := by
    have : 1 ≤ p := by omega
    push_cast [this]; ring
  have hp2 : ((p - 2 : ℕ) : ℝ) = (p:ℝ) - 2 := by
    have : 2 ≤ p := by omega
    push_cast [this]; ring
  have hpR : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  rw [hp1, hp2]
  rw [div_le_iff₀ (by linarith : (0:ℝ) < (p:ℝ) - 2)]
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith
  field_simp
  nlinarith [sq_nonneg ((p:ℝ) - 1), sq_nonneg ((p:ℝ) - 2), sq_nonneg ((p:ℝ) - 3),
    mul_nonneg (by linarith : (0:ℝ) ≤ (p:ℝ) - 3) (by linarith : (0:ℝ) ≤ (p:ℝ) - 2)]

/-- Three product lemmas for 𝔖(N) ≪ (log N)^3 -/
lemma ratio_le_cube (p : ℕ) (hp : 3 ≤ p) :
    ((p:ℝ) - 1) / ((p:ℝ) - 2) ≤ (1 + 1/(p:ℝ))^3 := by
  have hp3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith
  have hden : (0:ℝ) < (p:ℝ) - 2 := by linarith
  rw [div_le_iff₀ hden]
  have hcube : (1 + 1/(p:ℝ))^3 = ((p:ℝ)+1)^3/(p:ℝ)^3 := by
    field_simp
  rw [hcube, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) < (p:ℝ)^3)]
  nlinarith [sq_nonneg ((p:ℝ)-3), sq_nonneg ((p:ℝ)-2),
    mul_nonneg (by linarith : (0:ℝ) ≤ (p:ℝ)-3) (by linarith : (0:ℝ) ≤ (p:ℝ)-2),
    mul_pos hp0 hp0]
lemma prod_ratio_bound (N : ℕ) :
    (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
        (((p:ℝ) - 1) / ((p:ℝ) - 2)))
      ≤ (∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 + 1/(p:ℝ)))^3 := by
  have h1 : (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
        (((p:ℝ) - 1) / ((p:ℝ) - 2)))
      ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
          (1 + 1/(p:ℝ))^3 := by
    apply Finset.prod_le_prod
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      have hp3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      have hden : (0:ℝ) < (p:ℝ) - 2 := by linarith
      exact div_nonneg (by linarith) (le_of_lt hden)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact ratio_le_cube p (by omega)
  have h2 : (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
          (1 + 1/(p:ℝ))^3)
      ≤ (∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 + 1/(p:ℝ)))^3 := by
    rw [← Finset.prod_pow]
    have hsub : (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N)
        ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    rw [← Finset.prod_sdiff hsub]
    have hone : (1:ℝ) ≤ ∏ p ∈ ((Finset.range (N + 1)).filter Nat.Prime) \
        ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N)), (1 + 1/(p:ℝ))^3 := by
      apply Finset.one_le_prod
      intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hp
      have hp2 : Nat.Prime p := hp.1.2
      have h2' : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2.two_le
      have hp0 : (0:ℝ) < (p:ℝ) := by linarith
      have hbase : (1:ℝ) ≤ 1 + 1/(p:ℝ) := by
        have : (0:ℝ) ≤ 1/(p:ℝ) := by positivity
        linarith
      exact one_le_pow₀ hbase
    have hnonneg : (0:ℝ) ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N), (1 + 1/(p:ℝ))^3 := by
      apply Finset.prod_nonneg
      intro p hp
      positivity
    nlinarith [hone, hnonneg]
  exact le_trans h1 h2

lemma prod_one_add_le_inv (N : ℕ) :
    (∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 + 1/(p:ℝ)))
      ≤ ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - 1/(p:ℝ))⁻¹ := by
  apply Finset.prod_le_prod
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.2.two_le
    have hp0 : (0:ℝ) < (p:ℝ) := by linarith
    have : (0:ℝ) ≤ 1/(p:ℝ) := by positivity
    linarith
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hp2 : Nat.Prime p := hp.2
    have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2.two_le
    have hp0 : (0:ℝ) < (p:ℝ) := by linarith
    have hp1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
    rw [show (1:ℝ) - 1/(p:ℝ) = ((p:ℝ)-1)/(p:ℝ) from by field_simp]
    rw [inv_div, le_div_iff₀ hp1]
    field_simp
    nlinarith

set_option maxHeartbeats 800000 in
lemma singularSeries_le_log_cube :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → singularSeries N ≤ C * (Real.log (N:ℝ))^3 := by
  obtain ⟨Cm, hCm, hm⟩ := mertens_third_theorem
  have hTPC : 0 ≤ twinPrimeConst := twin_prime_constant_nonneg
  refine ⟨2 * twinPrimeConst * Cm^3 + 1, ?_, ?_⟩
  · have h := twin_prime_constant_pos
    have h2 : (0:ℝ) < Cm^3 := by positivity
    nlinarith
  intro N hN
  have hbase : (0:ℝ) ≤ ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 + 1/(p:ℝ)) := by
    apply Finset.prod_nonneg
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have h2' : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.2.two_le
    have : (0:ℝ) ≤ 1/(p:ℝ) := by positivity
    linarith
  have hinvnn : (0:ℝ) ≤ ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - 1/(p:ℝ))⁻¹ := by
    apply Finset.prod_nonneg
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have h2' : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.2.two_le
    have hp0 : (0:ℝ) < (p:ℝ) := by linarith
    have : (0:ℝ) < 1 - 1/(p:ℝ) := by rw [sub_pos, div_lt_one hp0]; linarith
    positivity
  have hratio := prod_ratio_bound N
  have hinv := prod_one_add_le_inv N
  have hM := hm N hN
  have hP : (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
      (((p:ℝ) - 1) / ((p:ℝ) - 2))) ≤ (Cm * Real.log (N:ℝ))^3 := by
    calc (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
          (((p:ℝ) - 1) / ((p:ℝ) - 2)))
        ≤ (∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 + 1/(p:ℝ)))^3 := hratio
      _ ≤ (∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - 1/(p:ℝ))⁻¹)^3 :=
          pow_le_pow_left₀ hbase hinv 3
      _ ≤ (Cm * Real.log (N:ℝ))^3 := pow_le_pow_left₀ hinvnn hM 3
  have hPnn : (0:ℝ) ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
      (((p:ℝ) - 1) / ((p:ℝ) - 2)) := by
    apply Finset.prod_nonneg
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    have hden : (0:ℝ) < (p:ℝ) - 2 := by linarith
    exact div_nonneg (by linarith) (le_of_lt hden)
  have hind : (if 2 ∣ N then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  calc singularSeries N
      = 2 * twinPrimeConst * (∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
          (((p:ℝ) - 1) / ((p:ℝ) - 2))) * (if 2 ∣ N then (1:ℝ) else 0) :=
        singular_series_euler_product N
    _ ≤ 2 * twinPrimeConst * (Cm * Real.log (N:ℝ))^3 * 1 := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hP (by positivity)
        · exact hind
        · split_ifs <;> norm_num
        · exact mul_nonneg (by positivity) (pow_nonneg (by positivity) 3)
    _ = 2 * twinPrimeConst * Cm^3 * (Real.log (N:ℝ))^3 := by ring
    _ ≤ (2 * twinPrimeConst * Cm^3 + 1) * (Real.log (N:ℝ))^3 := by
        have hpos : (0:ℝ) ≤ (Real.log (N:ℝ))^3 := by positivity
        nlinarith [hpos]

/-- Eventual form of `singular_series_truncation` (real variable) -/
lemma singular_series_truncation_eventually :
    ∃ C : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
      |singularSeriesTruncated (2 * (Nat.floor x)) (Nat.floor (arcCutoff (2 * (Nat.floor x))))
          - singularSeries (2 * (Nat.floor x))|
        ≤ C * |singularSeries (2 * (Nat.floor x))
            * (Real.log (Real.log (2 * (Nat.floor x) : ℝ))
              / (Real.log (2 * (Nat.floor x) : ℝ)) ^ (1/4 : ℝ))| := by
  obtain ⟨c, x₀, hc, hb⟩ := singular_series_truncation
  refine ⟨c, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop x₀] with x hx
  have h1 : (0:ℝ) ≤ |singularSeries (2 * (Nat.floor x))
      * (Real.log (Real.log (2 * (Nat.floor x) : ℝ)) / (Real.log (2 * (Nat.floor x) : ℝ)) ^ (1/4 : ℝ))| := abs_nonneg _
  have h2 : c ≤ max c 1 := le_max_left c 1
  calc |singularSeriesTruncated (2 * (Nat.floor x)) (Nat.floor (arcCutoff (2 * (Nat.floor x))))
        - singularSeries (2 * (Nat.floor x))|
      = ‖((fun n : ℕ => |singularSeriesTruncated (2 * n) (Nat.floor (arcCutoff (2 * n)))
          - singularSeries (2 * n)|) (Nat.floor x) : ℝ)‖ := by simp [Real.norm_eq_abs]
    _ ≤ c * |singularSeries (2 * (Nat.floor x))
          * (Real.log (Real.log (2 * (Nat.floor x) : ℝ)) / (Real.log (2 * (Nat.floor x) : ℝ)) ^ (1/4 : ℝ))| := by
        simpa [Real.norm_eq_abs, abs_mul, abs_div, abs_pow] using hb x hx
    _ ≤ c * |singularSeries (2 * (Nat.floor x))
          * (Real.log (Real.log (2 * (Nat.floor x) : ℝ)) / (Real.log (2 * (Nat.floor x) : ℝ)) ^ (1/4 : ℝ))| := by
        exact le_refl _

/-- Basis for the ω(N) bound: (ω(N))! ≤ N -/
lemma factorial_le_prod_of_pos (X : Finset ℕ) (hpos : ∀ x ∈ X, 0 < x) :
    X.card.factorial ≤ ∏ x ∈ X, x := by
  induction X using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => absurd (hlt a h) (lt_irrefl a)
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Nat.factorial_succ]
    have hs : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Finset.mem_insert_of_mem hx)
    have hapos : 0 < a := hpos a (Finset.mem_insert_self a s)
    have ih' := ih hs
    have hka : s.card + 1 ≤ a := by
      have hsub : s ⊆ Finset.Icc 1 (a - 1) := by
        intro x hx
        simp only [Finset.mem_Icc]
        exact ⟨hs x hx, by have := hlt x hx; omega⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    exact mul_le_mul hka ih' (Nat.zero_le _) (Nat.zero_le _)

lemma factorial_card_primeFactors_le (N : ℕ) (hN : 0 < N) :
    (N.primeFactors.card).factorial ≤ N := by
  have hpos : ∀ p ∈ N.primeFactors, 0 < p := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    exact hp.1.pos
  calc (N.primeFactors.card).factorial ≤ ∏ p ∈ N.primeFactors, p := factorial_le_prod_of_pos _ hpos
    _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)

/-- Factorial lower bound: (k/2)^{k/2} ≤ k! -/
lemma pow_half_le_factorial (k : ℕ) :
    ((k:ℝ)/2)^(k/2) ≤ (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · subst h0; simp
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · interval_cases k
    norm_num
  have hbase : (1:ℝ) ≤ (k:ℝ)/2 := by
    have h2 : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk2
    linarith
  have hfac : (k.factorial : ℝ) = ∏ j ∈ Finset.range k, ((j:ℝ)+1) := by
    rw [Nat.factorial_eq_prod_range_add_one]
    push_cast
    rfl
  rw [hfac]
  have hk2' : ((k:ℝ)) ≤ 2 * ((k/2 : ℕ) : ℝ) + 1 := by
    have h1 : k ≤ 2 * (k/2) + 1 := by
      have h2 := Nat.div_add_mod k 2
      have h3 := Nat.mod_lt k (by norm_num : 0 < 2)
      omega
    exact_mod_cast h1
  have hval : ∀ j ∈ Finset.Ico (k/2) k, ((k:ℝ)/2) ≤ ((j:ℝ)+1) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    have h1 : ((k/2 : ℕ) : ℝ) ≤ (j:ℝ) := by exact_mod_cast hj.1
    linarith
  have hsplit : (∏ j ∈ Finset.Ico (k/2) k, ((j:ℝ)+1)) ≤ ∏ j ∈ Finset.range k, ((j:ℝ)+1) := by
    have hsub : Finset.Ico (k/2) k ⊆ Finset.range k := by
      intro j hj
      simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
      omega
    rw [← Finset.prod_sdiff hsub]
    have hone : (1:ℝ) ≤ ∏ j ∈ (Finset.range k) \ (Finset.Ico (k/2) k), ((j:ℝ)+1) := by
      apply Finset.one_le_prod
      intro j hj
      have : (0:ℝ) ≤ (j:ℝ) := by positivity
      linarith
    have hnonneg : (0:ℝ) ≤ ∏ j ∈ Finset.Ico (k/2) k, ((j:ℝ)+1) := by
      apply Finset.prod_nonneg
      intro j hj
      have : (0:ℝ) ≤ (j:ℝ) := by positivity
      linarith
    nlinarith [hone, hnonneg]
  have hlower : ((k:ℝ)/2)^((Finset.Ico (k/2) k).card) ≤ ∏ j ∈ Finset.Ico (k/2) k, ((j:ℝ)+1) := by
    calc ((k:ℝ)/2)^((Finset.Ico (k/2) k).card)
        = ∏ j ∈ Finset.Ico (k/2) k, ((k:ℝ)/2) := by rw [Finset.prod_const]
      _ ≤ ∏ j ∈ Finset.Ico (k/2) k, ((j:ℝ)+1) :=
          Finset.prod_le_prod (fun j hj => by positivity) hval
  have hcard : k/2 ≤ (Finset.Ico (k/2) k).card := by
    rw [Nat.card_Ico]; omega
  calc ((k:ℝ)/2)^(k/2)
      ≤ ((k:ℝ)/2)^((Finset.Ico (k/2) k).card) := pow_le_pow_right₀ hbase hcard
    _ ≤ ∏ j ∈ Finset.Ico (k/2) k, ((j:ℝ)+1) := hlower
    _ ≤ ∏ j ∈ Finset.range k, ((j:ℝ)+1) := hsplit

/-- Combine: `((ω)/2)^(ω/2) ≤ N` -/
lemma pow_half_omega_le (N : ℕ) (hN : 0 < N) :
    ((N.primeFactors.card : ℝ)/2)^(N.primeFactors.card/2) ≤ (N:ℝ) := by
  have h1 := pow_half_le_factorial N.primeFactors.card
  have h2 : ((N.primeFactors.card).factorial : ℝ) ≤ (N:ℝ) := by
    exact_mod_cast factorial_card_primeFactors_le N hN
  linarith

/-- Take logarithms: `(ω/2)·log(ω/2) ≤ log N` -/
lemma omega_log_bound (N : ℕ) (hN : 0 < N) :
    ((N.primeFactors.card / 2 : ℕ) : ℝ) * Real.log ((N.primeFactors.card : ℝ)/2) ≤ Real.log (N:ℝ) := by
  set k := N.primeFactors.card with hk
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have h1 : ((k:ℝ)/2)^(k/2) ≤ (N:ℝ) := pow_half_omega_le N hN
  by_cases hk0 : k = 0
  · rw [hk0]
    simp only [Nat.cast_zero, zero_div, Real.log_zero, mul_zero]
    exact Real.log_nonneg (by exact_mod_cast hN)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hbase : (0:ℝ) < (k:ℝ)/2 := by
      have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hkpos
      linarith
    have h2 : Real.log (((k:ℝ)/2)^(k/2)) ≤ Real.log (N:ℝ) := Real.log_le_log (by positivity) h1
    simpa [Real.log_pow] using h2

/-- Product bound for distinct positive integers: Π(1+1/x) ≤ |X|+1 -/
lemma prod_one_add_inv_le_card_add_one (X : Finset ℕ) (hX : ∀ x ∈ X, 0 < x) :
    (∏ x ∈ X, (1 + 1/(x:ℝ))) ≤ (X.card : ℝ) + 1 := by
  induction X using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => absurd (hlt a h) (lt_irrefl a)
    have hs : ∀ x ∈ s, 0 < x := fun x hx => hX x (Finset.mem_insert_of_mem hx)
    have ha_nat : 0 < a := hX a (Finset.mem_insert_self a s)
    have hapos : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha_nat
    have ih' := ih hs
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have hcardle : (s.card : ℝ) + 1 ≤ (a:ℝ) := by
      have hsub : s ⊆ Finset.Icc 1 (a - 1) := by
        intro x hx
        simp only [Finset.mem_Icc]
        exact ⟨hs x hx, by have := hlt x hx; omega⟩
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      have h2 : ((s.card : ℕ) : ℝ) ≤ ((a - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((a - 1 : ℕ) : ℝ) = (a:ℝ) - 1 := by
        have : 1 ≤ a := by omega
        push_cast [this]; ring
      rw [h3] at h2
      linarith
    have hpos : (0:ℝ) ≤ 1 + 1/(a:ℝ) := by positivity
    have hmain : (1 + 1/(a:ℝ)) * ((s.card : ℝ) + 1) ≤ (s.card : ℝ) + 1 + 1 := by
      have hkey : ((s.card : ℝ) + 1) / (a:ℝ) ≤ 1 := by
        rw [div_le_one hapos]
        linarith
      have : (1 + 1/(a:ℝ)) * ((s.card : ℝ) + 1) = ((s.card : ℝ) + 1) + ((s.card : ℝ) + 1)/(a:ℝ) := by
        field_simp
      rw [this]
      linarith
    calc (1 + 1/(a:ℝ)) * ∏ x ∈ s, (1 + 1/(x:ℝ))
        ≤ (1 + 1/(a:ℝ)) * ((s.card : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left ih' hpos
      _ ≤ (s.card : ℝ) + 1 + 1 := hmain
      _ = ((((s.card + 1 : ℕ)) : ℝ)) + 1 := by push_cast; ring

/-! ## Relation between Cmin/Vmin/Imin and the minor-arc integral (`minorArcIntegral` is the complementary integral) -/

/-- Decomposition of `Cmin (majorArcs N) N`: `= ∫_0^1 F²e − ∫_major F²e` (i.e. the minor-arc integral) -/
lemma Cmin_eq_integral01_sub_major (N : ℕ) :
    Cmin (majorArcs N) N
      = integral01 (fun α => F N α * F N α * e (-(N : ℝ) * α))
        - ∫ α in majorArcs N, F N α * F N α * e (-(N : ℝ) * α) := by
  have hf : MeasureTheory.IntegrableOn (fun α : ℝ => F N α * F N α * e (-(N : ℝ) * α))
      (Set.Icc (0 : ℝ) 1) := by
    apply Continuous.integrableOn_Icc
    unfold F e
    fun_prop
  have hmaj : MeasurableSet (majorArcs N) := measurableSet_majorArcs N
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.1⟩
  unfold Cmin minorArcIntegral
  rw [show (∫ x in (Set.Icc (0 : ℝ) 1) \ majorArcs N, F N x * F N x * e (-(N : ℝ) * x))
      = (∫ x in Set.Icc (0 : ℝ) 1, F N x * F N x * e (-(N : ℝ) * x))
        - (∫ x in majorArcs N, F N x * F N x * e (-(N : ℝ) * x)) from by
    rw [MeasureTheory.setIntegral_sdiff hmaj hf hsub]]
  rw [← integral01_eq_setIntegral]
/-- Decomposition of `Vmin (majorArcs N) N` (minor-arc integral) -/
lemma Vmin_eq_integral01_sub_major (N : ℕ) :
    Vmin (majorArcs N) N
      = integral01 (fun α => F N α * ES N α * e (-(N : ℝ) * α))
        - ∫ α in majorArcs N, F N α * ES N α * e (-(N : ℝ) * α) := by
  have hf : MeasureTheory.IntegrableOn (fun α : ℝ => F N α * ES N α * e (-(N : ℝ) * α))
      (Set.Icc (0 : ℝ) 1) := by
    apply Continuous.integrableOn_Icc
    unfold F ES E1 E2 e
    fun_prop
  have hmaj : MeasurableSet (majorArcs N) := measurableSet_majorArcs N
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.1⟩
  unfold Vmin minorArcIntegral
  rw [show (∫ x in (Set.Icc (0 : ℝ) 1) \ majorArcs N, F N x * ES N x * e (-(N : ℝ) * x))
      = (∫ x in Set.Icc (0 : ℝ) 1, F N x * ES N x * e (-(N : ℝ) * x))
        - (∫ x in majorArcs N, F N x * ES N x * e (-(N : ℝ) * x)) from by
    rw [MeasureTheory.setIntegral_sdiff hmaj hf hsub]]
  rw [← integral01_eq_setIntegral]

/-- Decomposition of `Imin (majorArcs N) N` (minor-arc integral) -/
lemma Imin_eq_integral01_sub_major (N : ℕ) :
    Imin (majorArcs N) N
      = integral01 (fun α => F N α * S0 N α * e (-(N : ℝ) * α))
        - ∫ α in majorArcs N, F N α * S0 N α * e (-(N : ℝ) * α) := by
  have hf : MeasureTheory.IntegrableOn (fun α : ℝ => F N α * S0 N α * e (-(N : ℝ) * α))
      (Set.Icc (0 : ℝ) 1) := by
    apply Continuous.integrableOn_Icc
    unfold F S0 e
    fun_prop
  have hmaj : MeasurableSet (majorArcs N) := measurableSet_majorArcs N
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.1⟩
  unfold Imin minorArcIntegral
  rw [show (∫ x in (Set.Icc (0 : ℝ) 1) \ majorArcs N, F N x * S0 N x * e (-(N : ℝ) * x))
      = (∫ x in Set.Icc (0 : ℝ) 1, F N x * S0 N x * e (-(N : ℝ) * x))
        - (∫ x in majorArcs N, F N x * S0 N x * e (-(N : ℝ) * x)) from by
    rw [MeasureTheory.setIntegral_sdiff hmaj hf hsub]]
  rw [← integral01_eq_setIntegral]

end
