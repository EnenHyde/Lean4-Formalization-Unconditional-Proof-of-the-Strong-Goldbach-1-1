import Goldbach.Chapter11b_ErrorBounds
import Goldbach.Chapter9h_TchiClean
import Goldbach.Chapter8b_GaussConj

/-!
# Chapter 11d: Decay bound for `E_F` (clean form of the original (11.8))

`E_F = (μ/φ)(T_{χ₀} − v) + (1/φ)Σ_{χ≠χ₀} τ(χ̄)χ(a)T_χ + R_np`(`EF_decomposition`),
The three terms are controlled respectively by `EF_principal_bound`, Ch9h `Tchi_clean` (via Ch11d `EF_nonprincipal_decay`)
and `charRemainder_norm_le`, yielding an explicit decay bound usable for the sums in Ch12.
`q ≠ q₁` excludes the Siegel exceptional modulus.
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

set_option maxHeartbeats 1600000

noncomputable section

namespace Goldbach.EFBound

open Goldbach.CharBound Goldbach.CharAbel Goldbach.GaussConj Goldbach.ErrorBounds

/-- **Decay bound for the non-principal character part** (`q ≠ q₁` excludes the Siegel exceptional modulus). -/
theorem EF_nonprincipal_decay :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ q₁ N_abs : ℕ,
      ∀ q : ℕ, 1 ≤ q → q ≠ q₁ →
        ∀ N : ℕ, N_abs ≤ N → (q : ℝ) ≤ arcCutoff N →
          ∀ a : ℕ, ∀ β : ℝ, 2 * Real.pi * |β| ≤ 1 →
            ‖(1 / (eulerPhi q : ℂ)) *
              (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
                gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖
              ≤ Real.sqrt (q : ℝ)
                  * (K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) + Real.sqrt (N : ℝ) + 1)
                    * (1 + 4 * Real.pi * (N : ℝ) * |β|)
                    + 2 * K * ((q : ℝ) + 1) * Real.log (N : ℝ)) := by
  obtain ⟨c, hc, K₀, hK₀, q₁, e₀, N_abs, hclean⟩ := Tchi_clean
  refine ⟨c, hc, K₀ + 1, by linarith, q₁, max N_abs 100, ?_⟩
  intro q hq hqne N hN hqP a β hβ
  have hNabs : N_abs ≤ N := le_trans (le_max_left _ _) hN
  have hN100 : 100 ≤ N := le_trans (le_max_right _ _) hN
  have hfac : 0 ≤ 1 + 4 * Real.pi * (N : ℝ) * |β| := by positivity
  have hLnn : 0 ≤ Real.log (N : ℝ) := by
    have : (1:ℕ) ≤ N := by omega
    exact Real.log_nonneg (by exact_mod_cast this)
  set E : ℝ := Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) with hE
  set Bn : ℝ := K₀ * ((N : ℝ) * E + Real.sqrt (N : ℝ) + 1) * (1 + 4 * Real.pi * (N : ℝ) * |β|)
      + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) with hBn
  have hBnn : 0 ≤ Bn := by rw [hBn]; positivity
  have hbound : ∀ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
      ‖Tchi N q i β‖ ≤ Bn := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hichar, hi0⟩ := hi
    have hne : (q, i) ≠ (q₁, e₀) := by
      intro h
      exact hqne (Prod.ext_iff.mp h).1
    have h1 := hclean q hq i hichar hi0 hne N hNabs hqP β hβ
    rw [hBn, hE]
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
    have hφpos : 0 < eulerPhi q := eulerPhi_pos q hq
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφpos]
  have hcard_le : (((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card : ℝ) ≤ eulerPhi q := by
    have h1 : ((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card ≤ (charIndexSet q).card :=
      Finset.card_filter_le _ _
    have h2 : (charIndexSet q).card = Nat.totient q := by simp [charIndexSet]
    have h3 : (((charIndexSet q).filter (fun i => i ≠ principalCharLabel q)).card : ℝ)
        ≤ (Nat.totient q : ℝ) := by
      rw [← h2]; exact_mod_cast h1
    simpa [eulerPhi] using h3
  have hφpos : 0 < eulerPhi q := eulerPhi_pos q hq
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
    _ ≤ Real.sqrt (q : ℝ) * ((K₀ + 1) * ((N : ℝ) * E + Real.sqrt (N : ℝ) + 1)
          * (1 + 4 * Real.pi * (N : ℝ) * |β|)
          + 2 * (K₀ + 1) * ((q : ℝ) + 1) * Real.log (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        rw [hBn]
        have h0 : (0:ℝ) ≤ (1 + 4 * Real.pi * (N : ℝ) * |β|) := hfac
        have h1 : (0:ℝ) ≤ (N : ℝ) * E + Real.sqrt (N : ℝ) + 1 := by positivity
        have h2 : (0:ℝ) ≤ 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) := by positivity
        have h3 : (0:ℝ) ≤ K₀ := le_of_lt hK₀
        nlinarith
    _ = Real.sqrt (q : ℝ) * ((K₀ + 1) * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) + Real.sqrt (N : ℝ) + 1)
          * (1 + 4 * Real.pi * (N : ℝ) * |β|)
          + 2 * (K₀ + 1) * ((q : ℝ) + 1) * Real.log (N : ℝ)) := by
        rw [hE]




/-- **Decay bound for `E_F`** (explicit clean form of the original (11.8); `q ≠ q₁` excludes the Siegel exceptional modulus).

Keeps the original constants of each component (principal `c₁`, non-principal `c₂, K₂`), **without absorbing constants** —
used directly by the cross-term / E_F² term sums in Ch12. -/
theorem EF_bound_decay :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ K₂ : ℝ, 0 < K₂ ∧ ∃ q₁ N_abs : ℕ,
      ∀ q : ℕ, 1 ≤ q → q ≠ q₁ →
        ∀ N : ℕ, N_abs ≤ N → (q : ℝ) ≤ arcCutoff N →
          ∀ a : ℕ, Nat.Coprime a q → ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ → 2 * Real.pi * |β| ≤ 1 →
            ‖EF N q a β‖
              ≤ (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) / eulerPhi q
                + Real.sqrt (q : ℝ) * (K₂ * ((N : ℝ) * Real.exp (-c₂ * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) + Real.sqrt (N : ℝ) + 1)
                    * (1 + 4 * Real.pi * (N : ℝ) * |β|)
                  + 2 * K₂ * ((q : ℝ) + 1) * Real.log (N : ℝ))
                + (2 * arcCutoff N + 2) * Real.log (N : ℝ) := by
  obtain ⟨c₁, hc₁, N₀₁, hprinc⟩ := EF_principal_bound
  obtain ⟨c₂, hc₂, K₂, hK₂, q₁, N₀₂, hnp⟩ := EF_nonprincipal_decay
  refine ⟨c₁, hc₁, c₂, hc₂, K₂, hK₂, q₁, max (max N₀₁ N₀₂) 100 + 1, ?_⟩
  intro q hq hqne N hN hqP a ha β hβ hβ2
  have hN₁ : N₀₁ < N := by
    have h1 : N₀₁ ≤ max (max N₀₁ N₀₂) 100 := by omega
    omega
  have hN₂ : N₀₂ ≤ N := by
    have h1 : N₀₂ ≤ max (max N₀₁ N₀₂) 100 := by omega
    omega
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLnn : (0:ℝ) ≤ Real.log (N:ℝ) := by
    have h1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
    exact Real.log_nonneg h1.le
  have hPge : 1 ≤ arcCutoff N := by
    unfold arcCutoff
    rw [Real.one_le_exp_iff]
    exact Real.rpow_nonneg hLnn _
  -- bounds for each of the three terms (shape matches the final statement verbatim)
  have hA : ‖(moebius q : ℂ) / (eulerPhi q : ℂ) *
      (Tchi N q (principalCharLabel q) β - v N β)‖
      ≤ (N : ℝ) * Real.exp (-c₁ * Real.sqrt (Real.log (N : ℝ))) / eulerPhi q :=
    hprinc N hN₁ q hq hqP a β hβ
  have hB : ‖(1 / (eulerPhi q : ℂ)) *
      (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
        gaussSumValConj q i * chiValue q i a * Tchi N q i β)‖
      ≤ Real.sqrt (q : ℝ) * (K₂ * ((N : ℝ) * Real.exp (-c₂ * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) + Real.sqrt (N : ℝ) + 1)
            * (1 + 4 * Real.pi * (N : ℝ) * |β|)
          + 2 * K₂ * ((q : ℝ) + 1) * Real.log (N : ℝ)) :=
    hnp q hq hqne N hN₂ hqP a β hβ2
  have hR : ‖charRemainder N q a β‖ ≤ (2 * arcCutoff N + 2) * Real.log (N : ℝ) :=
    charRemainder_norm_le N q a hq hPge hqP β
  -- decomposition + triangle inequality
  rw [EF_decomposition N q a β ha hq]
  have h1 := norm_add_le ((moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β)
      + (1 / (eulerPhi q : ℂ)) * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            gaussSumValConj q i * chiValue q i a * Tchi N q i β)) (charRemainder N q a β)
  have h2 := norm_add_le ((moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β))
    ((1 / (eulerPhi q : ℂ)) * (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
            gaussSumValConj q i * chiValue q i a * Tchi N q i β))
  linarith [h1, h2, hA, hB, hR]

end Goldbach.EFBound
