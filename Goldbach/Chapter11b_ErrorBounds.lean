import Goldbach.Chapter11_MajorArcExpansion
import Goldbach.Chapter9_PNTSmoothApproximation

/-!
# Chapter 11b: Bounds for the error term `E_F` in §11.4 (first step of (11.8))

Original §11.4 (11.8):

$$\|\mathcal E_F\|\ll\frac{Ne^{-c\sqrt L}}{\varphi(q)}
  +\sqrt qN\exp\Big(L^{1/4}-c\frac{(\log N)^{1/3}}{(\log\log N)^{1/3}}\Big)L^{O(1)}+L^{5/4}.$$

The three terms come from (original §11.4):

1. **Principal character term**: PNT error of Corollary 9.4, $\frac{Ne^{-c''\sqrt L}}{\varphi(q)}$;
   corresponds to the already-proven `principal_char_smooth` in Ch9;
2. **Non-principal character term**: Corollary 9.7 (VK) combined with the Gauss sum bound $|\tau(\chi)|\le\sqrt q$;
3. **Non-coprime classes**: contribution $+L^{5/4}$ from $n=p^k$, $p\mid q$.

This file first gives:

* `charRemainder_eq`: definitional unfolding of the non-coprime remainder;
* `EF_decomposition`: the three-part decomposition of `E_F` (from `F_char_decomposition`);
* `EF_principal_bound`: bound for term 1 (principal character) (using `principal_char_smooth`);
* `charRemainder_norm_le`: bound for term 3 (non-coprime classes).

The non-principal character term (term 2) is left to the next step (needs the VK axiom + Abel summation by blocks).
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.ErrorBounds

/-- Non-coprime remainder: `charRemainder` is the partial sum over `n` not coprime to `q`. -/
lemma charRemainder_eq (N q a : ℕ) (β : ℝ) :
    charRemainder N q a β
      = ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
          (vonMangoldt n : ℂ) * (e ((a : ℝ) / (q : ℝ) * (n : ℝ)) * e (β * (n : ℝ))) := rfl

/-- **Three-part decomposition of `E_F`** (principal character error + non-principal character sum + non-coprime remainder). -/
theorem EF_decomposition (N q a : ℕ) (β : ℝ) (ha : Nat.Coprime a q) (hq : 0 < q) :
    EF N q a β
      = (moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β)
        + (1 / (eulerPhi q : ℂ)) *
            (∑ i ∈ (charIndexSet q).filter (fun i => i ≠ principalCharLabel q),
              gaussSumValConj q i * chiValue q i a * Tchi N q i β)
        + charRemainder N q a β := by
  unfold EF
  rw [F_char_decomposition N q a β ha hq]
  ring

/-- **Bound for term 1 (principal character error)**: `‖(μ/φ)(T_χ₀ − v)‖ ≤ N e^{−c√L}/φ(q)`.
(divided by φ(q) as in the original Corollary 9.4.) -/
theorem EF_principal_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ < N → ∀ q : ℕ, 0 < q →
      (q : ℝ) ≤ arcCutoff N → ∀ a : ℕ, ∀ β : ℝ, |β| ≤ (arcScale N)⁻¹ →
        ‖(moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β)‖
          ≤ (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) / eulerPhi q := by
  rcases principal_char_smooth with ⟨c, hc, N₀, hN₀⟩
  refine ⟨c, hc, N₀, ?_⟩
  intro N hN q hq hqle a β hβ
  have hφpos : 0 < eulerPhi q := eulerPhi_pos q hq
  have hbound := hN₀ N hN q hq hqle β hβ
  -- ‖μ/φ‖ = |μ|/φ ≤ 1/φ
  have hμ : ‖(moebius q : ℂ) / (eulerPhi q : ℂ)‖ ≤ 1 / eulerPhi q := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hφpos]
    exact div_le_div_of_nonneg_right (moebius_abs_le_one q) (le_of_lt hφpos)
  calc ‖(moebius q : ℂ) / (eulerPhi q : ℂ) * (Tchi N q (principalCharLabel q) β - v N β)‖
      = ‖(moebius q : ℂ) / (eulerPhi q : ℂ)‖ * ‖Tchi N q (principalCharLabel q) β - v N β‖ := norm_mul _ _
    _ ≤ (1 / eulerPhi q) * ((N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) := by
        apply mul_le_mul hμ hbound (norm_nonneg _) (by positivity)
    _ = (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ))) / eulerPhi q := by ring

/-- Basic bound for the non-coprime remainder: `‖R_np‖ ≤ ω(q)·L`, where `ω(q) = #{p prime : p ∣ q}`.
(Same method as Ch9 `nonCoprime_norm_le`: after reducing phases mod 1 it reduces to a sum of `Λ` over non-coprime classes.) -/
theorem charRemainder_norm_le_omega (N q a : ℕ) (hq : 0 < q) (β : ℝ) :
    ‖charRemainder N q a β‖
      ≤ ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card * Real.log (N : ℝ) := by
  have h1 : ‖charRemainder N q a β‖
      ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), vonMangoldt n := by
    rw [charRemainder_eq]
    calc ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
          (vonMangoldt n : ℂ) * (e ((a : ℝ) / (q : ℝ) * (n : ℝ)) * e (β * (n : ℝ)))‖
        ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
            ‖(vonMangoldt n : ℂ) * (e ((a : ℝ) / (q : ℝ) * (n : ℝ)) * e (β * (n : ℝ)))‖ := norm_sum_le _ _
      _ = ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), vonMangoldt n := by
          apply Finset.sum_congr rfl
          intro n _
          rw [norm_mul, norm_mul, e_norm, e_norm, mul_one, mul_one, norm_ofReal_abs,
            abs_of_nonneg (vonMangoldt_nonneg n)]
  exact le_trans h1 (sum_vonMangoldt_nonCoprime_le N q hq)

/-- Enlarged version of the non-coprime remainder bound: `‖R_np‖ ≤ (2P+2)·L` (`ω(q) ≤ q+1 ≤ P+1 ≤ 2P+2`). -/
theorem charRemainder_norm_le (N q a : ℕ) (hq : 0 < q) (hPge : 1 ≤ arcCutoff N)
    (hqle : (q : ℝ) ≤ arcCutoff N) (β : ℝ) :
    ‖charRemainder N q a β‖ ≤ (2 * arcCutoff N + 2) * Real.log (N : ℝ) := by
  have hω : (((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card : ℝ) ≤ 2 * arcCutoff N + 2 := by
    have hcard : ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card ≤ q + 1 := by
      refine le_trans (Finset.card_filter_le _ _) ?_
      rw [Finset.card_range]
    have h1 : (((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card : ℝ) ≤ (q : ℝ) + 1 := by
      exact_mod_cast hcard
    have h2 : (q : ℝ) + 1 ≤ arcCutoff N + 1 := by linarith
    have h3 : arcCutoff N + 1 ≤ 2 * arcCutoff N := by linarith
    linarith
  have hlog : (0:ℝ) ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  calc ‖charRemainder N q a β‖
      ≤ (((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card : ℝ) * Real.log (N : ℝ) :=
        charRemainder_norm_le_omega N q a hq β
    _ ≤ (2 * arcCutoff N + 2) * Real.log (N : ℝ) := by
        apply mul_le_mul_of_nonneg_right hω hlog

end Goldbach.ErrorBounds
