import Goldbach.Chapter9f_TchiUniform
import Goldbach.Chapter8b_GaussConj
import Goldbach.Chapter11b_ErrorBounds

/-!
# Chapter 11c: Bound for the non-principal character term of `E_F` (second term of (11.8))

From Ch8b `nonprincipal_char_sum_bound_conj` (structure √q·max|T_χ|) and
Ch9f `Tchi_uniform` (explicit bound for the max).
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.EFBound

open Goldbach.CharBound Goldbach.CharAbel Goldbach.GaussConj Goldbach.ErrorBounds

/-- **Bound for `E_F^{(2)}`** (second term of (11.8)). -/
theorem EF_nonprincipal_bound (q : ℕ) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ a : ℕ, ∀ β : ℝ, 2 * Real.pi * |β| ≤ 1 →
        ‖(1 / (eulerPhi q : ℂ)) *
          (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖
          ≤ Real.sqrt (q : ℝ) * (K * BNat c N * (1 + 4 * Real.pi * (N : ℝ) * |β|)
              + 2 * K * ((q : ℝ) + 1) * Real.log (N : ℝ)) := by
  obtain ⟨c, hc, C, hC, N₀, hbound⟩ := Tchi_uniform q hq
  refine ⟨c, hc, C + 1, by linarith, N₀, ?_⟩
  intro N hN a β hβ
  set Bn : ℝ := BNat c N * (1 + 4 * Real.pi * (N : ℝ) * |β|) with hBn
  set M : ℝ := C * Bn + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) with hM
  have hBnn : 0 ≤ BNat c N := by
    rw [BNat]
    have h2 : (0:ℝ) ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by positivity
    have h3 : (0:ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have h4 : (0:ℝ) ≤ (N : ℝ) := by positivity
    linarith
  have hLnn : (0:ℝ) ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hBnn' : 0 ≤ Bn := by
    rw [hBn]
    exact mul_nonneg hBnn (by positivity)
  have hMn : 0 ≤ M := by
    rw [hM]
    have h1 : (0:ℝ) ≤ 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) := by positivity
    have h2 : (0:ℝ) ≤ C * Bn := mul_nonneg (le_of_lt hC) hBnn'
    linarith
  have hMbound : ∀ i ∈ charIndexSet q, i ≠ principalCharLabel q → ‖Tchi N q i β‖ ≤ M := by
    intro i hi hine
    have h1 := hbound N hN i hi β hβ
    rw [hM, hBn]
    linarith
  -- sum of norms ≤ card(F)·√q·M
  have hsum_bound : (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
        ‖gaussSumValConj q i * chiValue q i a * Tchi N q i β‖)
      ≤ ((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card * (Real.sqrt (q : ℝ) * M) := by
    calc (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          ‖gaussSumValConj q i * chiValue q i a * Tchi N q i β‖)
        ≤ ∑ _i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            (Real.sqrt (q : ℝ) * M) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_filter] at hi
          obtain ⟨hichar, hine⟩ := hi
          have hτ : ‖gaussSumValConj q i‖ ≤ Real.sqrt (q : ℝ) := gaussSumValConj_norm_le q i hine
          have hχ : ‖chiValue q i a‖ ≤ 1 := chiValue_norm_le_one q i a
          have hT : ‖Tchi N q i β‖ ≤ M := hMbound i hichar hine
          have h1 : ‖gaussSumValConj q i‖ * ‖chiValue q i a‖ ≤ Real.sqrt (q : ℝ) * 1 :=
            mul_le_mul hτ hχ (norm_nonneg _) (by positivity)
          have h2 : ‖gaussSumValConj q i‖ * ‖chiValue q i a‖ * ‖Tchi N q i β‖
              ≤ (Real.sqrt (q : ℝ) * 1) * M :=
            mul_le_mul h1 hT (norm_nonneg _) (by positivity)
          simpa [norm_mul] using h2
      _ = ((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card
            * (Real.sqrt (q : ℝ) * M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- 1/φ factor
  have h1φ : ‖(1 / (eulerPhi q : ℂ))‖ ≤ 1 / eulerPhi q := by
    have hφpos : 0 < eulerPhi q := eulerPhi_pos q hq
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφpos]
  have hphi_pos : 0 < eulerPhi q := eulerPhi_pos q hq
  have hcard_le : (((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card : ℝ) ≤ eulerPhi q := by
    have h1 : ((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card ≤ (charIndexSet q).card :=
      Finset.card_filter_le _ _
    have h2 : (charIndexSet q).card = Nat.totient q := by simp [charIndexSet]
    have h3 : (((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card : ℝ)
        ≤ (Nat.totient q : ℝ) := by
      rw [← h2]; exact_mod_cast h1
    simpa [eulerPhi] using h3
  calc ‖(1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖
      ≤ ‖(1 / (eulerPhi q : ℂ))‖ *
          (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            ‖gaussSumValConj q i * chiValue q i a * Tchi N q i β‖) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ (1 / eulerPhi q) *
          (((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card * (Real.sqrt (q : ℝ) * M)) := by
          apply mul_le_mul h1φ hsum_bound (by positivity) (by positivity)
    _ ≤ (1 / eulerPhi q) * (eulerPhi q * (Real.sqrt (q : ℝ) * M)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = Real.sqrt (q : ℝ) * M := by field_simp
    _ = Real.sqrt (q : ℝ) * (C * Bn + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ)) := by rw [hM]
    _ ≤ Real.sqrt (q : ℝ) * ((C + 1) * Bn + 2 * (C + 1) * ((q : ℝ) + 1) * Real.log (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          have h1 : (0:ℝ) ≤ Bn := hBnn'
          have h2 : (0:ℝ) ≤ 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) := by positivity
          have h3 : (0:ℝ) ≤ C := le_of_lt hC
          nlinarith
    _ = Real.sqrt (q : ℝ) * ((C + 1) * BNat c N * (1 + 4 * Real.pi * (N : ℝ) * |β|)
          + 2 * (C + 1) * ((q : ℝ) + 1) * Real.log (N : ℝ)) := by rw [hBn]; ring
/-! ## Complete bound for `E_F` (equation (11.8)) -/

/-- `arcCutoff N · log N ≤ N` (for sufficiently large `N`, from Ch9 `arcCutoff_log_absorb`). -/
lemma arcCutoff_log_le_N : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → arcCutoff N * Real.log (N : ℝ) ≤ (N : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := arcCutoff_log_absorb
  refine ⟨N₀ + 1, ?_⟩
  intro N hN
  have hN' : N₀ < N := by omega
  have h1 := hN₀ N hN'
  have h2 : Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h3 : 0 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_nonneg _
    nlinarith
  have h4 : arcCutoff N * Real.log (N : ℝ)
      ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) := h1
  have h5 : (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) ≤ (N : ℝ) * 1 := by
    apply mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

set_option maxHeartbeats 1600000 in
/-- **Complete bound for `E_F` (equation (11.8))**:
`‖E_F‖ ≤ K·√q·(B(N)(1+4πN|β|) + 2(q+1)L)`. -/
theorem EF_bound :
    ∃ N₀ : ℕ, ∀ q : ℕ, 0 < q →
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ N₁ : ℕ,
        ∀ N : ℕ, max N₀ N₁ ≤ N →
          ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ,
            (q : ℝ) ≤ paramP N → |β| ≤ (paramQ N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
              ‖EF N q a β‖
                ≤ K * Real.sqrt (q : ℝ) *
                    (BNat c N * (1 + 4 * Real.pi * (N : ℝ) * |β|)
                      + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ)) := by
  obtain ⟨c₁, hc₁, Np, hp⟩ := EF_principal_bound
  obtain ⟨Ncut, hcut⟩ := arcCutoff_log_le_N
  refine ⟨max Ncut (Np + 1), fun q hq => ?_⟩
  obtain ⟨c₂, hc₂, K₂, hK₂, N₂, h₂⟩ := EF_nonprincipal_bound q hq
  refine ⟨c₂, hc₂, 3 * max K₂ 4, by positivity, max N₂ (Np + 1), ?_⟩
  intro N hN a hac β hqP hβ hβ2π
  have hNNcut : Ncut ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNNp : Np < N := by
    have h1 : Np + 1 ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
    omega
  have hNN₂ : N₂ ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hPP : paramP N = arcCutoff N := rfl
  have hQQ : paramQ N = arcScale N := rfl
  have hqle : (q : ℝ) ≤ arcCutoff N := by rw [← hPP]; exact hqP
  have hβ' : |β| ≤ (arcScale N)⁻¹ := by rw [← hQQ]; exact hβ
  have hE1 := hp N hNNp q hq hqle a β hβ'
  have hE2 := h₂ N hNN₂ a β hβ2π
  have hPge : 1 ≤ arcCutoff N := by
    have h1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
    rw [← hPP]; exact h1
  have hE3 := charRemainder_norm_le N q a hq hPge hqle β
  have hcut' : arcCutoff N * Real.log (N : ℝ) ≤ (N : ℝ) := hcut N hNNcut
  -- basic quantities
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h1 : (0:ℕ) < N := by omega
    exact_mod_cast h1
  have hfac : (1:ℝ) ≤ 1 + 4 * Real.pi * (N : ℝ) * |β| := by
    have h1 : (0:ℝ) ≤ 4 * Real.pi * (N : ℝ) * |β| := by positivity
    linarith
  have hLnn : (0:ℝ) ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  have hB_ge_N : (N : ℝ) ≤ BNat c₂ N := by
    rw [BNat]
    have h1 : (0:ℝ) ≤ (N : ℝ) * Real.exp (-c₂ * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by positivity
    have h2 : (0:ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    linarith
  have hBnn : (0:ℝ) ≤ BNat c₂ N := le_trans (le_of_lt hNpos) hB_ge_N
  have hsq_ge_one : (1:ℝ) ≤ Real.sqrt (q : ℝ) := by
    have h1 : (1:ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    calc (1:ℝ) ≤ Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt h1
  set B' : ℝ := BNat c₂ N with hB'
  set fac : ℝ := 1 + 4 * Real.pi * (N : ℝ) * |β| with hfacdef
  set L' : ℝ := Real.log (N : ℝ) with hL'
  set K' : ℝ := max K₂ 4 with hK'
  have hK'pos : 0 < K' := lt_of_lt_of_le (by norm_num) (le_max_right K₂ 4)
  have hK₂le : K₂ ≤ K' := le_max_left K₂ 4
  have h4le : (4:ℝ) ≤ K' := le_max_right K₂ 4
  set RHS : ℝ := K' * Real.sqrt (q : ℝ) * (B' * fac + 2 * ((q : ℝ) + 1) * L') with hRHS
  have hRHSnn : 0 ≤ RHS := by
    rw [hRHS]
    have h1 : (0:ℝ) ≤ (q : ℝ) + 1 := by positivity
    have h2 : (0:ℝ) ≤ B' * fac := mul_nonneg hBnn (by linarith)
    have h3 : (0:ℝ) ≤ 2 * ((q : ℝ) + 1) * L' := by positivity
    positivity
  -- each of the three terms ≤ RHS
  have hterm1 : ‖(moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β)‖ ≤ RHS := by
    have hφ1 : (1:ℝ) ≤ eulerPhi q := by
      have hφpos' : 1 ≤ Nat.totient q := Nat.succ_le_of_lt ((Nat.totient_pos).2 hq)
      have : (1:ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast hφpos'
      simpa [eulerPhi] using this
    have h2 : (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) / eulerPhi q ≤ (N : ℝ) := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < eulerPhi q)]
      have h3 : Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h4 : 0 ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_nonneg _
        nlinarith
      have hNnn : (0:ℝ) ≤ (N : ℝ) := le_of_lt hNpos
      nlinarith
    have h3 : (N : ℝ) ≤ RHS := by
      have hBfac : B' ≤ B' * fac := by
        calc B' = B' * 1 := (mul_one _).symm
          _ ≤ B' * fac := by
              apply mul_le_mul_of_nonneg_left hfac hBnn
      have hBfac' : B' * fac ≤ B' * fac + 2 * ((q : ℝ) + 1) * L' := by
        have h4 : (0:ℝ) ≤ 2 * ((q : ℝ) + 1) * L' := by positivity
        linarith
      have h5 : (N : ℝ) ≤ B' * fac + 2 * ((q : ℝ) + 1) * L' := le_trans hB_ge_N (le_trans hBfac hBfac')
      have h6 : (1:ℝ) ≤ K' * Real.sqrt (q : ℝ) := by
        have hK'1 : (1:ℝ) ≤ K' := le_trans (by norm_num) h4le
        calc (1:ℝ) = 1 * 1 := by ring
          _ ≤ K' * Real.sqrt (q : ℝ) := mul_le_mul hK'1 hsq_ge_one (by norm_num) (by linarith)
      have h7 : (0:ℝ) ≤ B' * fac + 2 * ((q : ℝ) + 1) * L' := by linarith [h5, hNpos]
      calc (N : ℝ) ≤ B' * fac + 2 * ((q : ℝ) + 1) * L' := h5
        _ ≤ (K' * Real.sqrt (q : ℝ)) * (B' * fac + 2 * ((q : ℝ) + 1) * L') := by
            calc B' * fac + 2 * ((q : ℝ) + 1) * L' = 1 * (B' * fac + 2 * ((q : ℝ) + 1) * L') := by ring
              _ ≤ (K' * Real.sqrt (q : ℝ)) * (B' * fac + 2 * ((q : ℝ) + 1) * L') := by
                  apply mul_le_mul_of_nonneg_right h6 h7
        _ = RHS := by rw [hRHS]
    linarith
  have hterm2 : ‖(1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖ ≤ RHS := by
    have h1 := hE2
    have h2 : Real.sqrt (q : ℝ) * (K₂ * B' * fac + 2 * K₂ * ((q : ℝ) + 1) * L') ≤ RHS := by
      have hBfac_nn : (0:ℝ) ≤ B' * fac := mul_nonneg hBnn (by linarith)
      have hLterm_nn : (0:ℝ) ≤ 2 * ((q : ℝ) + 1) * L' := by positivity
      have hstep : K₂ * B' * fac ≤ K' * B' * fac := by
        have hfac_pos : (0:ℝ) ≤ fac := le_trans (by norm_num) hfac
        nlinarith [hK₂le, hBnn, hfac_pos, mul_nonneg hBnn hfac_pos]
      have hstep2 : 2 * K₂ * ((q : ℝ) + 1) * L' ≤ 2 * K' * ((q : ℝ) + 1) * L' := by
        have hq1 : (0:ℝ) ≤ (q : ℝ) + 1 := by positivity
        have hall : (0:ℝ) ≤ 2 * ((q : ℝ) + 1) * L' := hLterm_nn
        nlinarith
      have hsum : K₂ * B' * fac + 2 * K₂ * ((q : ℝ) + 1) * L'
          ≤ K' * B' * fac + 2 * K' * ((q : ℝ) + 1) * L' := by linarith
      calc Real.sqrt (q : ℝ) * (K₂ * B' * fac + 2 * K₂ * ((q : ℝ) + 1) * L')
          ≤ Real.sqrt (q : ℝ) * (K' * B' * fac + 2 * K' * ((q : ℝ) + 1) * L') := by
              apply mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
        _ = RHS := by
            rw [hRHS]
            have hKdef : K' = max K₂ 4 := hK'
            ring
    linarith
  have hterm3 : ‖charRemainder N q a β‖ ≤ RHS := by
    have h1 : ‖charRemainder N q a β‖ ≤ (2 * arcCutoff N + 2) * Real.log (N : ℝ) := hE3
    have hPLe : arcCutoff N * L' ≤ (N : ℝ) := by rw [hL']; exact hcut'
    have h2 : (2 * arcCutoff N + 2) * Real.log (N : ℝ) ≤ 4 * (N : ℝ) := by
      rw [← hL']
      have hPL : 2 * arcCutoff N * Real.log (N : ℝ) ≤ 2 * (N : ℝ) := by nlinarith
      have hLnn2 : 0 ≤ Real.log (N : ℝ) := hLnn
      have hLN : Real.log (N : ℝ) ≤ (N : ℝ) := by
        have := Real.log_le_self (le_of_lt hNpos); linarith
      nlinarith
    have h3 : (4:ℝ) * (N : ℝ) ≤ RHS := by
      have h4N : 4 * (N : ℝ) ≤ 4 * B' := by nlinarith [hB_ge_N]
      have h4B : 4 * B' ≤ 4 * (B' * fac) := by
        have hBfac_nn : (0:ℝ) ≤ B' := hBnn
        nlinarith [hfac, hBfac_nn]
      have hsum_nn : (0:ℝ) ≤ B' * fac + 2 * ((q : ℝ) + 1) * L' := by
        have h1 : (0:ℝ) ≤ B' * fac := mul_nonneg hBnn (by linarith)
        have h2 : (0:ℝ) ≤ 2 * ((q : ℝ) + 1) * L' := by positivity
        linarith
      have hK4 : (4:ℝ) ≤ K' * Real.sqrt (q : ℝ) := by
        calc (4:ℝ) = 4 * 1 := by ring
          _ ≤ K' * Real.sqrt (q : ℝ) := mul_le_mul h4le hsq_ge_one (by norm_num) (by linarith)
      calc 4 * (N : ℝ) ≤ 4 * B' := h4N
        _ ≤ 4 * (B' * fac) := h4B
        _ ≤ 4 * (B' * fac + 2 * ((q : ℝ) + 1) * L') := by nlinarith [hsum_nn]
        _ ≤ (K' * Real.sqrt (q : ℝ)) * (B' * fac + 2 * ((q : ℝ) + 1) * L') := by
            apply mul_le_mul_of_nonneg_right hK4 hsum_nn
        _ = RHS := by rw [hRHS]
    linarith
  -- assembly
  have hdecomp := EF_decomposition N q a β hac hq
  have htri : ‖(moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β)
        + (1 / (eulerPhi q : ℂ)) * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            gaussSumValConj q i * chiValue q i a * Tchi N q i β)
        + charRemainder N q a β‖
      ≤ ‖(moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β)‖
        + ‖(1 / (eulerPhi q : ℂ)) * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖
        + ‖charRemainder N q a β‖ := by
    have h1 := norm_add_le
      ((moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β))
      ((1 / (eulerPhi q : ℂ)) * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            gaussSumValConj q i * chiValue q i a * Tchi N q i β))
    have h2 := norm_add_le
      ((moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β)
        + (1 / (eulerPhi q : ℂ)) * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            gaussSumValConj q i * chiValue q i a * Tchi N q i β))
      (charRemainder N q a β)
    linarith
  rw [hdecomp]
  have hsum3 : ‖(moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β)‖
        + ‖(1 / (eulerPhi q : ℂ)) * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖
        + ‖charRemainder N q a β‖ ≤ RHS + RHS + RHS := by
    linarith [hterm1, hterm2, hterm3]
  have hfinal : RHS + RHS + RHS = (3 * K') * Real.sqrt (q : ℝ) *
      (B' * fac + 2 * ((q : ℝ) + 1) * L') := by
    rw [hRHS]; ring
  have hgoal : (3 * K') * Real.sqrt (q : ℝ) * (B' * fac + 2 * ((q : ℝ) + 1) * L')
      = (3 * max K₂ 4) * Real.sqrt (q : ℝ) *
          (BNat c₂ N * (1 + 4 * Real.pi * (N : ℝ) * |β|) + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ)) := by
    rw [hB', hfacdef, hL', hK']
  linarith [htri, hsum3, hfinal, hgoal]

end Goldbach.EFBound
