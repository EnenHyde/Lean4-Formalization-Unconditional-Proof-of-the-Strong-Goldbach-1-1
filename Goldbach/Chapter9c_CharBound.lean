import Goldbach.Chapter9b_CharAbel

/-!
# Chapter 9c: Complete bound for twisted non-principal character sums (original (3.6b)(3.6c))

Continuing `Chapter9b_CharAbel`: this file combines the VK pointwise bound (`vk_char_pointwise`) with
the Abel upper bound (`twisted_sum_bound`), obtaining

$$\|T_\chi(\beta)\|\le K\,N\,e^{L^{1/4}}e^{-c'L^{1/3}(\log L)^{-1/3}}+\text{constant term},\qquad
L=\log N,\quad |\beta|\le(\mathrm{arcScale}\,N)^{-1}.$$

**Derivative-free substitute** (a bound equivalent to the original): the original uses the monotonicity of $g(t)=(\log t)^{1/3}(\log\log t)^{-1/3}$;
here we instead use the two-range estimate $t\le\sqrt N$ / $t>\sqrt N$, which only needs monotonicity of $\log$.
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

open Goldbach.CharAbel

noncomputable section

namespace Goldbach.CharBound

/-- VK pointwise bound (integer-point form; including the constant `K`, the Siegel exception `(q₁,e)`, and the restriction `q ≤ arcCutoff n`). -/
lemma psi_chi_pointwise :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ q₁ e N_abs : ℕ,
      ∀ q : ℕ, 1 ≤ q →
        ∀ i : ℕ, i ∈ charIndexSet q → (q, i) ≠ (q₁, e) →
          ∀ n : ℕ, N_abs ≤ n → (q : ℝ) ≤ arcCutoff n →
            ‖dirichletCharLSum (chiValue q i) (n : ℝ)‖
              ≤ K * (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
                    / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)))
                + K * (n : ℝ) :=
  vk_char_pointwise

/-- Bound for the non-coprime part: `≤ ω(q)·L` (phases and character values have modulus ≤ 1). -/
lemma noncoprime_chi_part_le (N q i : ℕ) (hq : 0 < q) (β : ℝ) :
    ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
        chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card * Real.log (N : ℝ) := by
  have h1 : ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
        chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q), vonMangoldt n := by
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum
    intro n _
    have hχ : ‖chiValue q i n‖ ≤ 1 := chiValue_norm_le_one q i n
    calc ‖chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
        = ‖chiValue q i n‖ * ‖(vonMangoldt n : ℂ)‖ * ‖e (β * (n : ℝ))‖ := by
          rw [norm_mul, norm_mul]
      _ = ‖chiValue q i n‖ * vonMangoldt n := by
          rw [e_norm, mul_one, norm_ofReal_abs, abs_of_nonneg (vonMangoldt_nonneg n)]
      _ ≤ 1 * vonMangoldt n := mul_le_mul_of_nonneg_right hχ (vonMangoldt_nonneg n)
      _ = vonMangoldt n := one_mul _
  exact le_trans h1 (sum_vonMangoldt_nonCoprime_le N q hq)

/-- Expansion of `T_χ` as the full sum minus the non-coprime part. -/
lemma Tchi_eq_twisted_sum_sub (N q i : ℕ) (β : ℝ) :
    Tchi N q i β
      = (∑ n ∈ Finset.range (N + 1),
          chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ)))
        - ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
            chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ)) := by
  unfold Tchi
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun n => Nat.Coprime n q)]
  ring

end Goldbach.CharBound
