import Goldbach.Chapter12j_MainTerm

open scoped BigOperators
open Complex Classical MeasureTheory
open Filter
open scoped Topology

set_option maxHeartbeats 1600000

noncomputable section

namespace Goldbach.MainTermAux

open Goldbach.MainTermSharp Goldbach.MainTerm Goldbach.CrossTerm

/-- For `q ≥ 1`: `q^{−1/2} ≤ 1`. -/
lemma rpow_neg_half_le_one (q : ℕ) (hq : 1 ≤ q) : (q:ℝ) ^ (-(1/2:ℝ)) ≤ 1 := by
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1) hq1 (by norm_num : (-(1/2:ℝ)) ≤ 0)
  rwa [Real.one_rpow] at h

/-- `Σ_{q=1}^{X} q^{−1/2} ≤ 4·X^{3/4}`. -/
lemma sum_rpow_neg_half_le (X : ℕ) :
    (∑ q ∈ (Finset.range (X + 1)).filter (fun q => 1 ≤ q), (q:ℝ) ^ (-(1/2:ℝ)))
      ≤ 4 * (X:ℝ) ^ (3/4:ℝ) := by
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX
    rw [show (Finset.range (0 + 1)).filter (fun q => 1 ≤ q) = ∅ from by
      ext q
      simp]
    simp
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast hX
  have hXpos : (0:ℝ) < (X:ℝ) := by linarith
  set Y : ℕ := Nat.floor (Real.sqrt (X:ℝ)) + 1 with hY
  -- split
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.range (X + 1)).filter (fun q => 1 ≤ q)) (fun q => q < Y) (fun q => (q:ℝ) ^ (-(1/2:ℝ)))
  rw [← hsplit]
  -- basic fact
  have hYpos : (0:ℝ) < (Y:ℝ) := by
    have : 0 < Y := by omega
    exact_mod_cast this
  have hYge : Real.sqrt (X:ℝ) < (Y:ℝ) := by
    rw [hY]
    have hlt := Nat.lt_floor_add_one (Real.sqrt (X:ℝ))
    have hlt2 : Real.sqrt (X:ℝ) < ((Nat.floor (Real.sqrt (X:ℝ)) : ℕ) : ℝ) + 1 := by
      simpa using hlt
    push_cast
    linarith
  have hsqrtpos : (0:ℝ) < Real.sqrt (X:ℝ) := Real.sqrt_pos.mpr hXpos
  -- Part A: q < Y
  have hA : (∑ q ∈ ((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => q < Y),
        (q:ℝ) ^ (-(1/2:ℝ))) ≤ 2 * (X:ℝ) ^ (3/4:ℝ) := by
    have h1 : ∀ q ∈ ((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => q < Y),
        (q:ℝ) ^ (-(1/2:ℝ)) ≤ 1 := by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hq1, hqY⟩ := hq
      rw [Finset.mem_filter] at hq1
      exact rpow_neg_half_le_one q hq1.2
    have hsum1 : (∑ q ∈ ((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => q < Y),
        (q:ℝ) ^ (-(1/2:ℝ))) ≤ (((Finset.range Y).filter (fun q => 1 ≤ q)).card : ℝ) := by
      calc (∑ q ∈ ((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => q < Y),
            (q:ℝ) ^ (-(1/2:ℝ)))
          ≤ ∑ q ∈ ((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => q < Y), (1:ℝ) :=
            Finset.sum_le_sum h1
        _ = (((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => q < Y)).card := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (((Finset.range Y).filter (fun q => 1 ≤ q)).card : ℝ) := by
            apply Nat.cast_le.mpr
            apply Finset.card_le_card
            intro q hq
            simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
            exact ⟨hq.2, hq.1.2⟩
    have hcardY : (((Finset.range Y).filter (fun q => 1 ≤ q)).card : ℝ) ≤ (Y:ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) |>.trans (by simp)
    have hYle : (Y:ℝ) ≤ 2 * Real.sqrt (X:ℝ) := by
      rw [hY]
      have hfl : ((Nat.floor (Real.sqrt (X:ℝ)) : ℕ) : ℝ) ≤ Real.sqrt (X:ℝ) :=
        Nat.floor_le (Real.sqrt_nonneg (X:ℝ))
      push_cast
      nlinarith [Real.sqrt_pos.mpr hXpos, Real.one_le_sqrt.mpr hX1]
    have hsq : Real.sqrt (X:ℝ) = (X:ℝ) ^ (1/2:ℝ) := Real.sqrt_eq_rpow X |>.trans (by norm_num)
    calc (∑ q ∈ ((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => q < Y),
          (q:ℝ) ^ (-(1/2:ℝ)))
        ≤ (Y:ℝ) := le_trans hsum1 hcardY
      _ ≤ 2 * Real.sqrt (X:ℝ) := hYle
      _ = 2 * (X:ℝ) ^ (1/2:ℝ) := by rw [hsq]
      _ ≤ 2 * (X:ℝ) ^ (3/4:ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  -- Part B: Y ≤ q
  have hB : (∑ q ∈ ((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => ¬ q < Y),
        (q:ℝ) ^ (-(1/2:ℝ))) ≤ 2 * (X:ℝ) ^ (3/4:ℝ) := by
    have hYrpow : (Y:ℝ) ^ (-(1/2:ℝ)) ≤ (X:ℝ) ^ (-(1/4:ℝ)) := by
      have h := Real.rpow_le_rpow_of_nonpos hsqrtpos (le_of_lt hYge) (by norm_num : (-(1/2:ℝ)) ≤ 0)
      -- h : (Y:ℝ)^{−1/2} ≤ (√X)^{−1/2}
      calc (Y:ℝ) ^ (-(1/2:ℝ))
          ≤ (Real.sqrt (X:ℝ)) ^ (-(1/2:ℝ)) := h
        _ = ((X:ℝ) ^ (1/2:ℝ)) ^ (-(1/2:ℝ)) := by rw [Real.sqrt_eq_rpow]
        _ = (X:ℝ) ^ ((1/2:ℝ) * (-(1/2:ℝ))) := by rw [Real.rpow_mul (le_of_lt hXpos)]
        _ = (X:ℝ) ^ (-(1/4:ℝ)) := by congr 1; norm_num
    have h1 : ∀ q ∈ ((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => ¬ q < Y),
        (q:ℝ) ^ (-(1/2:ℝ)) ≤ (X:ℝ) ^ (-(1/4:ℝ)) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      have hqY : Y ≤ q := by omega
      have hqpos : (0:ℝ) < (q:ℝ) := by
        have : 0 < q := by
          rw [Finset.mem_filter] at hq
          omega
        exact_mod_cast this
      exact le_trans (Real.rpow_le_rpow_of_nonpos hYpos (by exact_mod_cast hqY) (by norm_num : (-(1/2:ℝ)) ≤ 0)) hYrpow
    have hcard : ((((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => ¬ q < Y)).card : ℝ) ≤ (X:ℝ) + 1 := by
      have hle : (((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => ¬ q < Y)).card
          ≤ (Finset.range (X + 1)).card :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _))
          (Finset.card_le_card (Finset.filter_subset _ _))
      have hcast : ((((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => ¬ q < Y)).card : ℝ)
          ≤ ((Finset.range (X + 1)).card : ℝ) := Nat.cast_le.mpr hle
      simpa using hcast
    calc (∑ q ∈ ((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => ¬ q < Y),
          (q:ℝ) ^ (-(1/2:ℝ)))
        ≤ ∑ q ∈ ((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => ¬ q < Y),
            (X:ℝ) ^ (-(1/4:ℝ)) := Finset.sum_le_sum h1
      _ = ((((Finset.range (X + 1)).filter (fun q => 1 ≤ q)).filter (fun q => ¬ q < Y)).card : ℝ)
            * (X:ℝ) ^ (-(1/4:ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((X:ℝ) + 1) * (X:ℝ) ^ (-(1/4:ℝ)) := by
          apply mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (le_of_lt hXpos) _)
      _ = (X:ℝ) ^ (3/4:ℝ) + (X:ℝ) ^ (-(1/4:ℝ)) := by
          rw [add_mul, one_mul]
          congr 1
          rw [show (3/4:ℝ) = 1 + (-(1/4:ℝ)) from by norm_num, Real.rpow_add hXpos, Real.rpow_one]
      _ ≤ (X:ℝ) ^ (3/4:ℝ) + (X:ℝ) ^ (3/4:ℝ) := by
          have h1 : (X:ℝ) ^ (-(1/4:ℝ)) ≤ 1 := by
            have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1) hX1 (by norm_num : (-(1/4:ℝ)) ≤ 0)
            rwa [Real.one_rpow] at this
          have h2 : (1:ℝ) ≤ (X:ℝ) ^ (3/4:ℝ) := Real.one_le_rpow hX1 (by norm_num)
          linarith
      _ = 2 * (X:ℝ) ^ (3/4:ℝ) := by ring
  linarith [hA, hB]




/-- Per-term bound: `‖μ(q)·q/φ(q)²‖ ≤ q/φ(q)²`. -/
lemma norm_mu_q_div_phi_sq_le (q : ℕ) (hq : 0 < q) :
    ‖(moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2‖ ≤ (q:ℝ) / (eulerPhi q)^2 := by
  have hφ1 : (1:ℝ) ≤ eulerPhi q := eulerPhi_ge_one q (by omega)
  have hφ2pos : (0:ℝ) < (eulerPhi q)^2 := by positivity
  have hqnn : (0:ℝ) ≤ (q:ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hqnn,
    abs_of_nonneg (le_of_lt hφ2pos)]
  apply div_le_div_of_nonneg_right _ hφ2pos.le
  have hμ : |(moebius q : ℝ)| ≤ 1 := by
    simpa using moebius_abs_le_one q
  nlinarith [hμ, hqnn]

/-- `|Σ_{q≤X} μ(q)·q/φ(q)²| ≤ C·X^{3/4}`. -/
lemma sum_mu_q_div_phi_sq_abs_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |∑ q ∈ (Finset.range (X + 1)).filter (fun q => 0 < q),
          (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2|
        ≤ C * (X:ℝ) ^ (3/4:ℝ) := by
  rcases eulerPhi_invSq_le_rpow with ⟨C₀, hC₀pos, hQ₀ev⟩
  obtain ⟨Q₀raw, hQ₀⟩ := Filter.eventually_atTop.mp hQ₀ev
  set Q₀ : ℕ := max Q₀raw 2 with hQ₀def
  have hQ₀ge : ∀ q : ℕ, Q₀ ≤ q → 1 / (eulerPhi q)^2 ≤ C₀ * (q:ℝ) ^ (-(3/2:ℝ)) := by
    intro q hq
    exact hQ₀ q (le_trans (le_max_left _ _) hq)
  refine ⟨4 * (Q₀:ℝ)^2 + 4 * C₀, by positivity, ?_⟩
  intro X hX2
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hXpos : (0:ℝ) < (X:ℝ) := by linarith
  set S := (Finset.range (X + 1)).filter (fun q => 0 < q) with hS
  have h1 : |∑ q ∈ S, (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2|
      ≤ ∑ q ∈ S, (q:ℝ) / (eulerPhi q)^2 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro q hq
    rw [hS, Finset.mem_filter, Finset.mem_range] at hq
    exact norm_mu_q_div_phi_sq_le q hq.2
  -- split
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun q => q ≤ Q₀)
    (fun q => (q:ℝ) / (eulerPhi q)^2)
  -- small segment
  have hsmall : (∑ q ∈ S.filter (fun q => q ≤ Q₀), (q:ℝ) / (eulerPhi q)^2)
      ≤ 4 * (Q₀:ℝ)^2 := by
    have hterm : ∀ q ∈ S.filter (fun q => q ≤ Q₀), (q:ℝ) / (eulerPhi q)^2 ≤ (q:ℝ) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      have hqpos : 0 < q := by
        rw [hS, Finset.mem_filter, Finset.mem_range] at hq
        exact hq.1.2
      have hφ1 : (1:ℝ) ≤ eulerPhi q := eulerPhi_ge_one q (by omega)
      have hφ2ge : (1:ℝ) ≤ (eulerPhi q)^2 := by nlinarith [hφ1]
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (eulerPhi q)^2)]
      nlinarith [hφ2ge, (by positivity : (0:ℝ) ≤ (q:ℝ))]
    calc (∑ q ∈ S.filter (fun q => q ≤ Q₀), (q:ℝ) / (eulerPhi q)^2)
        ≤ ∑ q ∈ S.filter (fun q => q ≤ Q₀), (q:ℝ) := Finset.sum_le_sum hterm
      _ ≤ ∑ q ∈ Finset.range (Q₀ + 1), (q:ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            rw [Finset.mem_filter] at hq
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le hq.2)
          · intro q hq hqnot
            positivity
      _ ≤ ∑ q ∈ Finset.range (Q₀ + 1), ((Q₀:ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro q hq
          have hqle : q ≤ Q₀ := by
            rw [Finset.mem_range] at hq
            omega
          have hqcast : (q:ℝ) ≤ (Q₀:ℝ) := by exact_mod_cast hqle
          linarith
      _ = ((Q₀:ℝ) + 1) * ((Q₀:ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (((Finset.range (Q₀ + 1)).card : ℕ) : ℝ) = (Q₀:ℝ) + 1 := by
            rw [Finset.card_range]
            push_cast
            ring
          rw [hcard]
          -- already closed by rw
      _ ≤ 4 * (Q₀:ℝ)^2 := by
          have h2 : (2:ℝ) ≤ (Q₀:ℝ) := by
            have h : 2 ≤ Q₀ := le_max_right _ _
            exact_mod_cast h
          nlinarith
  -- large segment
  have hlarge : (∑ q ∈ S.filter (fun q => ¬ q ≤ Q₀), (q:ℝ) / (eulerPhi q)^2)
      ≤ 4 * C₀ * (X:ℝ) ^ (3/4:ℝ) := by
    have hterm : ∀ q ∈ S.filter (fun q => ¬ q ≤ Q₀), (q:ℝ) / (eulerPhi q)^2
        ≤ C₀ * (q:ℝ) ^ (-(1/2:ℝ)) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      have hqQ : Q₀ < q := by omega
      have hqpos : (0:ℝ) < (q:ℝ) := by
        rw [hS, Finset.mem_filter, Finset.mem_range] at hq
        exact_mod_cast hq.1.2
      have hinv : 1 / (eulerPhi q)^2 ≤ C₀ * (q:ℝ) ^ (-(3/2:ℝ)) := hQ₀ge q (le_of_lt hqQ)
      have hrpow : (q:ℝ) * (q:ℝ) ^ (-(3/2:ℝ)) = (q:ℝ) ^ (-(1/2:ℝ)) := by
        have h1 : (q:ℝ) * (q:ℝ) ^ (-(3/2:ℝ))
            = (q:ℝ) ^ (1:ℝ) * (q:ℝ) ^ (-(3/2:ℝ)) := by rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add hqpos]
        norm_num
      calc (q:ℝ) / (eulerPhi q)^2 = (q:ℝ) * (1 / (eulerPhi q)^2) := by ring
        _ ≤ (q:ℝ) * (C₀ * (q:ℝ) ^ (-(3/2:ℝ))) :=
            mul_le_mul_of_nonneg_left hinv (le_of_lt hqpos)
        _ = C₀ * ((q:ℝ) * (q:ℝ) ^ (-(3/2:ℝ))) := by ring
        _ = C₀ * (q:ℝ) ^ (-(1/2:ℝ)) := by rw [hrpow]
    calc (∑ q ∈ S.filter (fun q => ¬ q ≤ Q₀), (q:ℝ) / (eulerPhi q)^2)
        ≤ ∑ q ∈ S.filter (fun q => ¬ q ≤ Q₀), C₀ * (q:ℝ) ^ (-(1/2:ℝ)) := Finset.sum_le_sum hterm
      _ = C₀ * (∑ q ∈ S.filter (fun q => ¬ q ≤ Q₀), (q:ℝ) ^ (-(1/2:ℝ))) := by
          rw [Finset.mul_sum]
      _ ≤ C₀ * (∑ q ∈ (Finset.range (X + 1)).filter (fun q => 1 ≤ q), (q:ℝ) ^ (-(1/2:ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hC₀pos.le
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            rw [Finset.mem_filter] at hq
            obtain ⟨hqS, -⟩ := hq
            rw [hS, Finset.mem_filter] at hqS
            rw [Finset.mem_filter]
            exact ⟨hqS.1, by omega⟩
          · intro q hq hqnot
            exact Real.rpow_nonneg (by positivity) _
      _ ≤ C₀ * (4 * (X:ℝ) ^ (3/4:ℝ)) := by
          apply mul_le_mul_of_nonneg_left (sum_rpow_neg_half_le X) hC₀pos.le
      _ = 4 * C₀ * (X:ℝ) ^ (3/4:ℝ) := by ring
  -- merge
  have hX34 : (1:ℝ) ≤ (X:ℝ) ^ (3/4:ℝ) := Real.one_le_rpow hX1 (by norm_num)
  calc |∑ q ∈ S, (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2|
      ≤ ∑ q ∈ S, (q:ℝ) / (eulerPhi q)^2 := h1
    _ = (∑ q ∈ S.filter (fun q => q ≤ Q₀), (q:ℝ) / (eulerPhi q)^2)
        + (∑ q ∈ S.filter (fun q => ¬ q ≤ Q₀), (q:ℝ) / (eulerPhi q)^2) := by rw [← hsplit]
    _ ≤ 4 * (Q₀:ℝ)^2 + 4 * C₀ * (X:ℝ) ^ (3/4:ℝ) := add_le_add hsmall hlarge
    _ ≤ (4 * (Q₀:ℝ)^2 + 4 * C₀) * (X:ℝ) ^ (3/4:ℝ) := by
        have h1 : 4 * (Q₀:ℝ)^2 ≤ 4 * (Q₀:ℝ)^2 * (X:ℝ) ^ (3/4:ℝ) := by
          nlinarith [hX34, sq_nonneg (Q₀:ℝ)]
        nlinarith [h1, hX34, hC₀pos]


/-- Summation telescoping: `Σ_{q≤P} q·a_q = P·Σ_{q≤P}a_q − Σ_{j<P}Σ_{q≤j}a_q`. -/
lemma sum_range_mul_eq (a : ℕ → ℝ) (P : ℕ) :
    (∑ q ∈ Finset.range (P + 1), (q:ℝ) * a q)
      = (P:ℝ) * (∑ q ∈ Finset.range (P + 1), a q)
        - ∑ j ∈ Finset.range P, (∑ q ∈ Finset.range (j + 1), a q) := by
  induction P with
  | zero => simp
  | succ n ih =>
    have hL : (∑ q ∈ Finset.range (n + 1 + 1), (q:ℝ) * a q)
        = (∑ q ∈ Finset.range (n + 1), (q:ℝ) * a q) + ((n:ℝ) + 1) * a (n + 1) := by
      rw [Finset.sum_range_succ]
      push_cast
      ring
    have hR : (∑ q ∈ Finset.range (n + 1 + 1), a q)
        = (∑ q ∈ Finset.range (n + 1), a q) + a (n + 1) := by
      rw [Finset.sum_range_succ]
    have hT : (∑ j ∈ Finset.range (n + 1), (∑ q ∈ Finset.range (j + 1), a q))
        = (∑ j ∈ Finset.range n, (∑ q ∈ Finset.range (j + 1), a q))
          + (∑ q ∈ Finset.range (n + 1), a q) := by
      rw [Finset.sum_range_succ]
    rw [hL, hR, hT, ih]
    push_cast
    ring

/-- **Telescoping identity for the Fejér sum**:
`FejerSumR N = P·𝔖_trunc(N,P) − Σ_{q<P} 𝔖_trunc(N,q)`,`P = ⌊paramP N⌋`. -/
lemma fejerSumR_eq_telescope (N : ℕ) :
    FejerSumR N = (Nat.floor (paramP N) : ℝ) * singularSeriesTruncated N (Nat.floor (paramP N))
      - ∑ q ∈ Finset.range (Nat.floor (paramP N)), singularSeriesTruncated N q := by
  set P := Nat.floor (paramP N) with hP
  set a : ℕ → ℝ := fun q => (moebius q)^2 * ramanujanSum q N / (eulerPhi q)^2 with ha
  have h := sum_range_mul_eq a P
  have hL : FejerSumR N = ∑ q ∈ Finset.range (P + 1), (q:ℝ) * a q := by
    unfold FejerSumR
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_range] at hq
    by_cases h0 : 0 < q
    · rw [if_pos h0]
      simp only [ha]
      ring
    · rw [if_neg h0]
      have hq0 : q = 0 := by omega
      subst hq0
      simp
  have hR1 : singularSeriesTruncated N P = ∑ q ∈ Finset.range (P + 1), a q := rfl
  have hR2 : ∀ j : ℕ, singularSeriesTruncated N j = ∑ q ∈ Finset.range (j + 1), a q := fun j => rfl
  have hRsum : (∑ q ∈ Finset.range P, singularSeriesTruncated N q)
      = ∑ j ∈ Finset.range P, (∑ q ∈ Finset.range (j + 1), a q) :=
    Finset.sum_congr rfl (fun j _ => hR2 j)
  rw [hL, hR1, hRsum, h]

end Goldbach.MainTermAux
