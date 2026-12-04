import Goldbach.Chapter9g_CleanVK

/-!
# Chapter 9h: Clean (decaying) bound for `T_χ`

From Ch9g `partial_sum_clean` (clean partial sums) + Ch9b `twisted_sum_bound` (discrete Abel)
+ Ch9e `noncoprime_chi_part_le'` (non-coprime remainder) we obtain the decaying version of the original Corollary 9.7:

for non-principal, non-Siegel-exceptional `χ (mod q)` with `q ≤ arcCutoff N` and `2π|β| ≤ 1`,
`|T_χ(β)| ≤ K·(N e^{−c g_−(N)} + √N + 1)(1 + 4πN|β|) + 2(q+1)log N`.

This is the direct input for the `E_F` decay estimate (original (11.8)).
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

set_option maxHeartbeats 1600000

noncomputable section

namespace Goldbach.CharBound

open Goldbach.CharAbel

/-- **Clean (decaying) bound for `T_χ`** (decaying version of the original Cor 9.7). -/
theorem Tchi_clean :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ q₁ e N_abs : ℕ,
      ∀ q : ℕ, 1 ≤ q → ∀ i : ℕ, i ∈ charIndexSet q → i ≠ principalCharLabel q →
        (q, i) ≠ (q₁, e) →
        ∀ N : ℕ, N_abs ≤ N → (q : ℝ) ≤ arcCutoff N →
          ∀ β : ℝ, 2 * Real.pi * |β| ≤ 1 →
            ‖Tchi N q i β‖
              ≤ K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                    / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
                  + Real.sqrt (N : ℝ) + 1) * (1 + 4 * Real.pi * (N : ℝ) * |β|)
                + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) := by
  obtain ⟨c, hc, K₀, hK₀, q₁, e₀, N_abs, hPS⟩ := partial_sum_clean
  refine ⟨c, hc, max K₀ 1, by positivity, q₁, e₀, max N_abs 100, ?_⟩
  intro q hq i hi hi0 hne N hN hqP β hβ
  have hNabs : N_abs ≤ N := le_trans (le_max_left _ _) hN
  set E : ℝ := Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) with hE
  set M : ℝ := K₀ * ((N : ℝ) * E + Real.sqrt (N : ℝ) + 1) with hMdef
  have hEnn : 0 ≤ E := (Real.exp_pos _).le
  have hMnn : 0 ≤ M := by rw [hMdef]; positivity
  -- partial-sum bound
  have hPSum : ∀ n : ℕ, n ≤ N →
      ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖ ≤ M := by
    intro n hn
    have h1 := hPS q hq i hi hi0 hne N hNabs hqP n hn
    rw [hMdef, hE]
    exact h1
  -- Abel enlargement
  have habel : ‖∑ n ∈ Finset.range (N + 1),
      chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ M * (1 + 4 * Real.pi * (N : ℝ) * |β|) := by
    have hfun : (fun n => chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ)))
        = fun n => (chiValue q i n * (vonMangoldt n : ℂ)) * e (β * (n : ℝ)) := by
      funext n; ring
    rw [hfun]
    exact twisted_sum_bound N (fun n => chiValue q i n * (vonMangoldt n : ℂ)) β M
      (fun n hn => hPSum n hn) hMnn hβ
  -- non-coprime part
  have hnc : ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
      chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ ((q : ℝ) + 1) * Real.log (N : ℝ) :=
    noncoprime_chi_part_le' N q i hq β
  -- merge
  have hLnn : (0:ℝ) ≤ Real.log (N : ℝ) := by
    have : 1 ≤ N := by omega
    have h1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast this
    exact Real.log_nonneg h1
  rw [Tchi_eq_twisted_sum_sub]
  have hfac : (0:ℝ) ≤ 1 + 4 * Real.pi * (N : ℝ) * |β| := by positivity
  calc ‖(∑ n ∈ Finset.range (N + 1),
          chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ)))
        - ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
            chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ ‖∑ n ∈ Finset.range (N + 1),
          chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
        + ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
            chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖ := norm_sub_le _ _
    _ ≤ M * (1 + 4 * Real.pi * (N : ℝ) * |β|) + ((q : ℝ) + 1) * Real.log (N : ℝ) := by
        apply add_le_add habel hnc
    _ ≤ (max K₀ 1) * ((N : ℝ) * E + Real.sqrt (N : ℝ) + 1) * (1 + 4 * Real.pi * (N : ℝ) * |β|)
          + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) := by
        have h1 : M * (1 + 4 * Real.pi * (N : ℝ) * |β|)
            ≤ (max K₀ 1) * ((N : ℝ) * E + Real.sqrt (N : ℝ) + 1)
                * (1 + 4 * Real.pi * (N : ℝ) * |β|) := by
          rw [hMdef]
          have h2 : K₀ ≤ max K₀ 1 := le_max_left _ _
          have h3 : (0:ℝ) ≤ (N : ℝ) * E + Real.sqrt (N : ℝ) + 1 := by positivity
          have h4 : K₀ * ((N : ℝ) * E + Real.sqrt (N : ℝ) + 1)
              ≤ (max K₀ 1) * ((N : ℝ) * E + Real.sqrt (N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right h2 h3
          exact mul_le_mul_of_nonneg_right h4 hfac
        have h2 : ((q : ℝ) + 1) * Real.log (N : ℝ)
            ≤ 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) := by
          have hq1 : (0:ℝ) ≤ (q : ℝ) + 1 := by positivity
          nlinarith [mul_nonneg hq1 hLnn]
        linarith

/-- The same clean bound without the spurious non-coprime remainder. -/
theorem Tchi_clean_sharp :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ q₁ e N_abs : ℕ,
      ∀ q : ℕ, 1 ≤ q → ∀ i : ℕ, i ∈ charIndexSet q → i ≠ principalCharLabel q →
        (q, i) ≠ (q₁, e) →
        ∀ N : ℕ, N_abs ≤ N → (q : ℝ) ≤ arcCutoff N →
          ∀ β : ℝ, 2 * Real.pi * |β| ≤ 1 →
            ‖Tchi N q i β‖
              ≤ K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                    / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
                  + Real.sqrt (N : ℝ) + 1) * (1 + 4 * Real.pi * (N : ℝ) * |β|) := by
  obtain ⟨c, hc, K₀, hK₀, q₁, e₀, N_abs, hPS⟩ := partial_sum_clean
  refine ⟨c, hc, max K₀ 1, by positivity, q₁, e₀, max N_abs 100, ?_⟩
  intro q hq i hi hi0 hne N hN hqP β hβ
  have hNabs : N_abs ≤ N := le_trans (le_max_left _ _) hN
  have hN100 : 100 ≤ N := le_trans (le_max_right _ _) hN
  set E : ℝ := Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) with hE
  set M : ℝ := K₀ * ((N : ℝ) * E + Real.sqrt (N : ℝ) + 1) with hMdef
  have hEnn : 0 ≤ E := (Real.exp_pos _).le
  have hMnn : 0 ≤ M := by rw [hMdef]; positivity
  have hPSum : ∀ n : ℕ, n ≤ N →
      ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖ ≤ M := by
    intro n hn
    have h1 := hPS q hq i hi hi0 hne N hNabs hqP n hn
    rw [hMdef, hE]
    exact h1
  have hfull : (∑ n ∈ Finset.range (N + 1),
      chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))) = Tchi N q i β := by
    unfold Tchi
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hcop : Nat.Coprime n q
    · simp [hcop]
    · rw [chiValue_eq_zero_of_not_coprime q i n (by omega) hcop]
      simp
  rw [← hfull]
  have hfun : (fun n => chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ)))
      = fun n => (chiValue q i n * (vonMangoldt n : ℂ)) * e (β * (n : ℝ)) := by
    funext n
    ring
  rw [hfun]
  have habel := twisted_sum_bound N (fun n => chiValue q i n * (vonMangoldt n : ℂ)) β M
    (fun n hn => hPSum n hn) hMnn hβ
  have hK : K₀ ≤ max K₀ 1 := le_max_left _ _
  have hbase : 0 ≤ (N : ℝ) * E + Real.sqrt (N : ℝ) + 1 := by positivity
  have hfac : 0 ≤ 1 + 4 * Real.pi * (N : ℝ) * |β| := by positivity
  exact habel.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK hbase) hfac)

end Goldbach.CharBound
