import Goldbach.Chapter11d_EFDecay
import Goldbach.Chapter9i_Exceptional

/-!
# Chapter 11e: Siegel exceptional-branch bound for `E_F` (modulus `q₁`, SW decay)

For the fixed Siegel exceptional modulus `q₁`, using Ch9i `Tchi_SW_clean` (Siegel–Walfisz) we give
the SW decay bound for `E_F`, replacing `EF_bound_decay` (which excludes `q = q₁`).

* `EF_nonprincipal_SW`: non-principal character part, decaying like `e^{−c√log N}`;
* `EF_bound_SW`: complete `E_F` bound (principal term + non-principal term + non-coprime remainder).
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

set_option maxHeartbeats 1600000

noncomputable section

namespace Goldbach.EFBound

open Goldbach.CharBound Goldbach.CharAbel Goldbach.GaussConj Goldbach.ErrorBounds

/-- **SW decay bound for the non-principal character part** (fixed modulus `q`, including the Siegel exceptional case). -/
theorem EF_nonprincipal_SW (q : ℕ) (hq : 1 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → (q:ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ) →
        ∀ a : ℕ, ∀ β : ℝ, 2 * Real.pi * |β| ≤ 1 →
          ‖(1 / (eulerPhi q : ℂ)) *
            (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
              gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖
            ≤ Real.sqrt (q : ℝ)
                * (K * (((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1)
                    * (1 + 4 * Real.pi * (N : ℝ) * |β|))
                  + 2 * K * ((q : ℝ) + 1) * Real.log (N : ℝ)) := by
  obtain ⟨c, hc, C, hC, N₀, hSW⟩ := Tchi_SW_clean q
  refine ⟨c, hc, max C 1, by positivity, N₀, ?_⟩
  intro N hN hqle a β hβ
  have hqpos : 0 < q := by omega
  have hfac : 0 ≤ 1 + 4 * Real.pi * (N : ℝ) * |β| := by positivity
  have hLnn : 0 ≤ Real.log (N : ℝ) := by
    rcases Nat.lt_or_ge N 2 with h | h
    · interval_cases N <;> simp
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  set Bn : ℝ := C * (((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1)
      * (1 + 4 * Real.pi * (N : ℝ) * |β|))
      + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) with hBn
  have hBnn : 0 ≤ Bn := by rw [hBn]; positivity
  have hbound : ∀ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
      ‖Tchi N q i β‖ ≤ Bn := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hichar, hi0⟩ := hi
    have h1 := hSW i hichar hi0 N hN hqle β hβ
    rw [hBn]
    exact h1
  have hterm : ∀ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
      ‖gaussSumValConj q i * chiValue q i a * Tchi N q i β‖ ≤ Real.sqrt (q:ℝ) * Bn := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hichar, hi0⟩ := hi
    have hτ : ‖gaussSumValConj q i‖ ≤ Real.sqrt (q : ℝ) := gaussSumValConj_norm_le q i hi0
    have hχ : ‖chiValue q i a‖ ≤ 1 := chiValue_norm_le_one q i a
    have hT : ‖Tchi N q i β‖ ≤ Bn := hbound i (by rw [Finset.mem_filter]; exact ⟨hichar, hi0⟩)
    have h1 : ‖gaussSumValConj q i‖ * ‖chiValue q i a‖ ≤ Real.sqrt (q : ℝ) * 1 :=
      mul_le_mul hτ hχ (norm_nonneg _) (by positivity)
    have h2 : ‖gaussSumValConj q i‖ * ‖chiValue q i a‖ * ‖Tchi N q i β‖
        ≤ (Real.sqrt (q : ℝ) * 1) * Bn :=
      mul_le_mul h1 hT (norm_nonneg _) (by positivity)
    simpa [norm_mul, mul_assoc] using h2
  have hsum : ‖(∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
        gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖
      ≤ ((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card
          * (Real.sqrt (q : ℝ) * Bn) := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have h1φ : ‖(1 / (eulerPhi q : ℂ))‖ ≤ 1 / eulerPhi q := by
    have hφpos : 0 < eulerPhi q := eulerPhi_pos q hqpos
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφpos]
  have hcard_le : (((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card : ℝ) ≤ eulerPhi q := by
    have h1 : ((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card ≤ (charIndexSet q).card :=
      Finset.card_filter_le _ _
    have h2 : (charIndexSet q).card = Nat.totient q := by simp [charIndexSet]
    have h3 : (((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card : ℝ)
        ≤ (Nat.totient q : ℝ) := by
      rw [← h2]; exact_mod_cast h1
    simpa [eulerPhi] using h3
  have hφpos : 0 < eulerPhi q := eulerPhi_pos q hqpos
  calc ‖(1 / (eulerPhi q : ℂ)) *
        (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
          gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖
      ≤ ‖(1 / (eulerPhi q : ℂ))‖ *
          ‖(∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖ := le_of_eq (norm_mul _ _)
    _ ≤ (1 / eulerPhi q) * (((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card
          * (Real.sqrt (q : ℝ) * Bn)) := by
        apply mul_le_mul h1φ hsum (norm_nonneg _) (by positivity)
    _ ≤ (1 / eulerPhi q) * (eulerPhi q * (Real.sqrt (q : ℝ) * Bn)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = Real.sqrt (q : ℝ) * Bn := by field_simp
    _ ≤ Real.sqrt (q : ℝ) * ((max C 1) * (((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1)
          * (1 + 4 * Real.pi * (N : ℝ) * |β|))
        + 2 * (max C 1) * ((q : ℝ) + 1) * Real.log (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        rw [hBn]
        have hfac : (0:ℝ) ≤ 1 + 4 * Real.pi * (N : ℝ) * |β| := hfac
        have hNE : (0:ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) + 1 := by positivity
        have h1 : C ≤ max C 1 := le_max_left _ _
        have h2 : (1:ℝ) ≤ max C 1 := le_max_right _ _
        have hq1 : (0:ℝ) ≤ ((q : ℝ) + 1) * Real.log (N : ℝ) := by positivity
        nlinarith [mul_nonneg hNE hfac, hq1, h1, h2, hC.le]


/-- **SW (exceptional-branch) bound for `E_F`** (fixed modulus `q`, `q ≤ (log N)^2`):
principal term `N e^{−c₁√L}/φ`, non-principal term with SW decay, non-coprime remainder `(2P+2)L`. -/
theorem EF_bound_SW (q : ℕ) (hq : 1 ≤ q) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → (q:ℝ) ≤ arcCutoff N → (q:ℝ) ≤ (Real.log (N:ℝ)) ^ (2:ℝ) →
        ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
          ‖EF N q a β‖
            ≤ (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) / eulerPhi q
              + Real.sqrt (q : ℝ) * (C * (((N : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (N : ℝ))) + 1)
                    * (1 + 4 * Real.pi * (N : ℝ) * |β|))
                  + 2 * C * ((q : ℝ) + 1) * Real.log (N : ℝ))
              + (2 * arcCutoff N + 2) * Real.log (N : ℝ) := by
  obtain ⟨c₁, hc₁, N₀₁, hprinc⟩ := EF_principal_bound
  obtain ⟨c₂, hc₂, C, hC, N₀₂, hnp⟩ := EF_nonprincipal_SW q hq
  refine ⟨c₁, hc₁, c₂, hc₂, C, hC, max (max N₀₁ N₀₂) 100 + 1, ?_⟩
  intro N hN hqP hqle a ha β hβ hβ2
  have hN₁ : N₀₁ < N := by
    have h1 : N₀₁ ≤ max (max N₀₁ N₀₂) 100 := by omega
    omega
  have hN₂ : N₀₂ ≤ N := by
    have h1 : N₀₂ ≤ max (max N₀₁ N₀₂) 100 := by omega
    omega
  have hLnn : (0:ℝ) ≤ Real.log (N:ℝ) := by
    have h1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
    exact Real.log_nonneg h1.le
  have hPge : 1 ≤ arcCutoff N := by
    unfold arcCutoff
    rw [Real.one_le_exp_iff]
    exact Real.rpow_nonneg hLnn _
  have hA : ‖(moebius q : ℂ) / (eulerPhi q : ℂ) *
      (Tchi N q (principalCharLabel q) β - v N β)‖
      ≤ (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) / eulerPhi q :=
    hprinc N hN₁ q (by omega) hqP a β hβ
  have hB : ‖(1 / (eulerPhi q : ℂ)) *
      (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
        gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖
      ≤ Real.sqrt (q : ℝ) * (C * (((N : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (N : ℝ))) + 1)
            * (1 + 4 * Real.pi * (N : ℝ) * |β|))
          + 2 * C * ((q : ℝ) + 1) * Real.log (N : ℝ)) :=
    hnp N hN₂ hqle a β hβ2
  have hR : ‖charRemainder N q a β‖ ≤ (2 * arcCutoff N + 2) * Real.log (N : ℝ) :=
    charRemainder_norm_le N q a (by omega) hPge hqP β
  rw [EF_decomposition N q a β ha (by omega)]
  have htri := norm_add_le ((moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β)
      + (1 / (eulerPhi q : ℂ)) * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            gaussSumValConj q i * chiValue q i a * Tchi N q i β)) (charRemainder N q a β)
  have htri2 := norm_add_le ((moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β))
    ((1 / (eulerPhi q : ℂ)) * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            gaussSumValConj q i * chiValue q i a * Tchi N q i β))
  linarith [htri, htri2, hA, hB, hR]



end Goldbach.EFBound
