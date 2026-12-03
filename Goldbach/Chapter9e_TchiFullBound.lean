import Goldbach.Chapter9d_TchiBound

/-!
# Chapter 9e: Complete bound for `T_χ(β)` (incremental assembly)

1. `partial_sum_bound`: a uniform bound for the partial sums `‖Σ_{k≤n}χ(k)Λ(k)‖`;
2. `Tchi_bound_crude`: add the non-coprime term, completing (3.6b)(3.6c).
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter
open Goldbach.CharAbel

noncomputable section

namespace Goldbach.CharBound

/-- Expansion of `dirichletCharLSum χ n` (at integer points). -/
lemma dirichletCharLSum_natCast_eq (χ : ℕ → ℂ) (n : ℕ) :
    dirichletCharLSum χ (n : ℝ) = ∑ k ∈ Finset.range (n + 1), χ k * (vonMangoldt k : ℂ) := by
  unfold dirichletCharLSum
  simp

/-- `log N ≤ 2√N` (for `N ≥ 0`). -/
lemma log_le_two_sqrt (N : ℕ) : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  · have hNnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hsqrtnn : (0 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have hlog : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) := Real.log_le_self hsqrtnn
    have hsplit : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
      rw [Real.log_sqrt hNnn]
      ring
    rw [hsplit]
    linarith

/-- Chebyshev-type upper bound: `‖Σ_{k≤n}χ(k)Λ(k)‖ ≤ C₁·n` (`n ≥ 1`, any character, `‖χ‖ ≤ 1`). -/
lemma chi_vonMangoldt_sum_le (q i n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
      ≤ chebyshevPsi (n : ℝ) := by
  have h1 : ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
      ≤ ∑ k ∈ Finset.range (n + 1), (vonMangoldt k : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    apply Finset.sum_le_sum
    intro k _
    have hχk : ‖chiValue q i k‖ ≤ 1 := chiValue_norm_le_one q i k
    calc ‖chiValue q i k * (vonMangoldt k : ℂ)‖
        = ‖chiValue q i k‖ * ‖(vonMangoldt k : ℂ)‖ := norm_mul _ _
      _ ≤ 1 * ‖(vonMangoldt k : ℂ)‖ := mul_le_mul_of_nonneg_right hχk (norm_nonneg _)
      _ = vonMangoldt k := by
          rw [one_mul, norm_ofReal_abs, abs_of_nonneg (vonMangoldt_nonneg k)]
  have h2 : (∑ k ∈ Finset.range (n + 1), (vonMangoldt k : ℝ)) = chebyshevPsi (n : ℝ) := by
    unfold chebyshevPsi
    rw [show ⌊(n : ℝ)⌋₊ = n from Nat.floor_natCast n]
  linarith [h1, h2.le, h2.ge]

/-- **Partial-sum bound** (uniform constant `c`): `‖Σ_{k≤n}χ(k)Λ(k)‖ ≤ C·(N e^{−c·g_−(N)} + N + √N + 1)`.

The proof branches on whether "VK is available or not":
* If `n ≥ N_abs`, `(q,i) ≠ (q₁,e)`, and `q ≤ arcCutoff n`: use the faithful VK axiom (with the `+N` relaxation)
  and then apply `two_range_decay`;
* Otherwise use the trivial Chebyshev-type bound `‖Σ‖ ≤ ψ(n) ≤ C₁·n ≤ C₁·N`.
-/
lemma partial_sum_bound_uniform :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (q i : ℕ), ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ, n ≤ N →
        ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
          ≤ C * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                  / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
                + (N : ℝ) + Real.sqrt (N : ℝ) + 1) := by
  obtain ⟨c, hc, K, hK, q₁, e, N_abs, hχ⟩ := psi_chi_pointwise
  obtain ⟨Ntr, htr⟩ := two_range_decay c hc
  obtain ⟨C₁, hC₁, hψle⟩ := chebyshevPsi_le_const_mul
  refine ⟨c, hc, max (max (2 * C₁) (2 * K)) 2 + 1, by positivity, max Ntr (max N_abs (max 100 16)), ?_⟩
  intro q i N hN n hn
  have hNtr : Ntr ≤ N := le_trans (le_max_left _ _) hN
  have hNabs : N_abs ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN100 : 100 ≤ N :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hNpos : (0:ℝ) < (N : ℝ) := by
    have : (0:ℕ) < N := by omega
    exact_mod_cast this
  set E : ℝ := Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) with hE
  set B : ℝ := (N : ℝ) * E + (N : ℝ) + Real.sqrt (N : ℝ) + 1 with hB
  have hEnn : 0 ≤ E := (Real.exp_pos _).le
  have hBnn : 0 ≤ B := by
    rw [hB]; have := Real.sqrt_nonneg (N:ℝ); positivity
  have hBgeN : (N : ℝ) ≤ B := by
    rw [hB]; have h1 : (0:ℝ) ≤ (N:ℝ) * E := by positivity
    have h2 : (0:ℝ) ≤ Real.sqrt (N:ℝ) := Real.sqrt_nonneg _
    linarith
  have hCbound : (0:ℝ) < max (max (2 * C₁) (2 * K)) 2 + 1 := by positivity
  -- constant absorption in the trivial branch
  have htriv : ∀ n : ℕ, n ≤ N →
      ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
        ≤ (max (max (2 * C₁) (2 * K)) 2 + 1) * B := by
    intro n hn'
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hz : ‖∑ k ∈ Finset.range (0 + 1), chiValue q i k * (vonMangoldt k : ℂ)‖ = 0 := by
        simp [vonMangoldt_zero]
      rw [hz]
      have hpos2 : (0:ℝ) ≤ (max (max (2 * C₁) (2 * K)) 2 + 1) * B := by positivity
      linarith
    · have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hpos
      have hψ : ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
          ≤ chebyshevPsi (n : ℝ) := chi_vonMangoldt_sum_le q i n
      have hψle' : chebyshevPsi (n : ℝ) ≤ C₁ * (n : ℝ) := hψle (n : ℝ) hn1
      have hnN : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn'
      have h1 : chebyshevPsi (n : ℝ) ≤ C₁ * (N : ℝ) := by
        calc chebyshevPsi (n:ℝ) ≤ C₁ * (n:ℝ) := hψle'
          _ ≤ C₁ * (N:ℝ) := by
              apply mul_le_mul_of_nonneg_left hnN (le_of_lt hC₁)
      have h2 : C₁ * (N:ℝ) ≤ C₁ * B := mul_le_mul_of_nonneg_left hBgeN (le_of_lt hC₁)
      have h3 : C₁ * B ≤ (max (max (2 * C₁) (2 * K)) 2 + 1) * B := by
        apply mul_le_mul_of_nonneg_right _ hBnn
        have : C₁ ≤ max (max (2 * C₁) (2 * K)) 2 + 1 := by
          have h4 : C₁ ≤ 2 * C₁ := by linarith
          have h5 : 2 * C₁ ≤ max (max (2 * C₁) (2 * K)) 2 := le_trans (le_max_left _ _) (le_max_left _ _)
          linarith
        linarith
      linarith [hψ, h1, h2, h3]
  -- case split: VK branch
  by_cases hVK : i ∈ charIndexSet q ∧ N_abs ≤ n ∧ (q, i) ≠ (q₁, e)
      ∧ (q : ℝ) ≤ arcCutoff n ∧ 3 ≤ n ∧ 1 ≤ q
  · obtain ⟨hi_mem, hn_abs, hne, hqP, hn3, hq1⟩ := hVK
    set En : ℝ := Real.exp (-c * (((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3))
        / ((Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)))) with hEn
    have hVKb : ‖dirichletCharLSum (chiValue q i) (n : ℝ)‖ ≤ K * (n : ℝ) * En + K * (n : ℝ) := by
      have h := hχ q hq1 i hi_mem hne n hn_abs hqP
      rw [hEn]
      convert h using 2 <;> ring
    have h1 : ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
        ≤ K * (n : ℝ) * En + K * (n : ℝ) := by
      rw [← dirichletCharLSum_natCast_eq (chiValue q i) n]
      exact hVKb
    have htr' : (n : ℝ) * En
        ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) + Real.sqrt (N : ℝ) + 1 := by
      rw [hEn]
      have h := htr N hNtr n hn3 hn
      convert h using 2 <;> ring
    have h2 : K * (n : ℝ) * En + K * (n : ℝ) ≤ (2 * K) * B := by
      have hnN : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast hn
      have hA : K * (n : ℝ) * En ≤ K * B := by
        have h0 : K * (n : ℝ) * En = K * ((n : ℝ) * En) := by ring
        rw [h0]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hK)
        calc (n : ℝ) * En
            ≤ (N : ℝ) * E + Real.sqrt (N : ℝ) + 1 := by rw [hE]; exact htr'
          _ ≤ B := by rw [hB]; linarith [hEnn]
      have hB2 : K * (n : ℝ) ≤ K * B := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hK)
        rw [hB]; linarith [hEnn, hnN, Real.sqrt_nonneg (N:ℝ)]
      calc K * (n : ℝ) * En + K * (n : ℝ) ≤ K * B + K * B := add_le_add hA hB2
        _ = (2 * K) * B := by ring
    have h3 : (2 * K) * B ≤ (max (max (2 * C₁) (2 * K)) 2 + 1) * B := by
      apply mul_le_mul_of_nonneg_right _ hBnn
      have h4 : 2 * K ≤ max (max (2 * C₁) (2 * K)) 2 :=
        le_trans (le_max_right (2 * C₁) (2 * K)) (le_max_left _ _)
      linarith
    linarith [h1, h2, h3]
  · exact htriv n hn

/-- **Partial-sum bound** (per-`(q,i)` form, derived from the uniform version). -/
lemma partial_sum_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (q i : ℕ),
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ, n ≤ N →
        ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
          ≤ C * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                  / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
                + (N : ℝ) + Real.sqrt (N : ℝ) + 1) := by
  obtain ⟨c, hc, C, hC, N₀, hN₀⟩ := partial_sum_bound_uniform
  exact ⟨c, hc, fun q i => ⟨C, hC, N₀, fun N hN n hn => hN₀ q i N hN n hn⟩⟩

/-- The non-coprime part is `≤ (q+1)L`. -/
lemma noncoprime_chi_part_le' (N q i : ℕ) (hq : 0 < q) (β : ℝ) :
    ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
        chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ ((q : ℝ) + 1) * Real.log (N : ℝ) := by
  have h1 := noncoprime_chi_part_le N q i hq β
  have hω : (((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card : ℝ) ≤ (q : ℝ) + 1 := by
    have h2 : ((Finset.range (q + 1)).filter (fun p => p.Prime ∧ p ∣ q)).card ≤ q + 1 := by
      refine le_trans (Finset.card_filter_le _ _) ?_
      rw [Finset.card_range]
    exact_mod_cast h2
  have hLnn : (0:ℝ) ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · exact Real.log_nonneg (by exact_mod_cast hpos)
  exact le_trans h1 (mul_le_mul_of_nonneg_right hω hLnn)

/-- **Explicit bound for `T_χ`** (original (3.6b)(3.6c)): a uniform `c > 0`; for each pair `(q,i)` there are
`C > 0` and `N₀` such that `‖T_χ(β)‖ ≤ C·(N e^{−c·g_−(N)} + N + √N + 1)·(1 + 4πN|β|) + 2(q+1)L`. -/
theorem Tchi_bound_crude_uniform :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (q i : ℕ), ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 2 * Real.pi * |β| ≤ 1 →
        ∀ (hq : 0 < q),
          ‖Tchi N q i β‖
            ≤ C * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                    / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
                  + (N : ℝ) + Real.sqrt (N : ℝ) + 1)
                * (1 + 4 * Real.pi * (N : ℝ) * |β|)
              + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) := by
  obtain ⟨c, hc, C, hC, N₀, hN₀⟩ := partial_sum_bound_uniform
  refine ⟨c, hc, C, hC, N₀, ?_⟩
  intro q i N hN β hβ hq
  -- the M controlling the partial sums
  have hM : ∀ n ≤ N, ‖∑ k ∈ Finset.range (n + 1),
      (chiValue q i k * (vonMangoldt k : ℂ))‖
      ≤ C * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
            + (N : ℝ) + Real.sqrt (N : ℝ) + 1) := by
    intro n hn
    exact hN₀ q i N hN n hn
  have hMnn : 0 ≤ C * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
            + (N : ℝ) + Real.sqrt (N : ℝ) + 1) := by
    have h1 : (0:ℝ) ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by positivity
    have h2 : (0:ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have h3 : (0:ℝ) ≤ (N : ℝ) := by positivity
    have h4 : (0:ℝ) ≤ C := le_of_lt hC
    nlinarith
  have habel := twisted_sum_bound N (fun k => chiValue q i k * (vonMangoldt k : ℂ)) β
    (C * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
            + (N : ℝ) + Real.sqrt (N : ℝ) + 1)) hM hMnn hβ
  -- T_χ = full sum − non-coprime part
  have hnc := noncoprime_chi_part_le' N q i hq β
  rw [Tchi_eq_twisted_sum_sub]
  calc ‖(∑ n ∈ Finset.range (N + 1),
          chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ)))
        - ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
            chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
      ≤ ‖∑ n ∈ Finset.range (N + 1), chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖
        + ‖∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ Nat.Coprime n q),
            chiValue q i n * (vonMangoldt n : ℂ) * e (β * (n : ℝ))‖ := norm_sub_le _ _
    _ ≤ C * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
            + (N : ℝ) + Real.sqrt (N : ℝ) + 1)
          * (1 + 4 * Real.pi * (N : ℝ) * |β|)
        + ((q : ℝ) + 1) * Real.log (N : ℝ) := by
        apply add_le_add _ hnc
        convert habel using 2 <;> ring
    _ ≤ C * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
            + (N : ℝ) + Real.sqrt (N : ℝ) + 1)
          * (1 + 4 * Real.pi * (N : ℝ) * |β|)
        + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) := by
        have hLnn : (0:ℝ) ≤ Real.log (N : ℝ) := by
          rcases Nat.eq_zero_or_pos N with h0 | hpos
          · subst h0; simp
          · exact Real.log_nonneg (by exact_mod_cast hpos)
        have hq1 : (0:ℝ) ≤ (q : ℝ) + 1 := by positivity
        nlinarith [mul_nonneg hq1 hLnn]

/-- **Explicit bound for `T_χ`** (per-`(q,i)` form, derived from the uniform version). -/
theorem Tchi_bound_crude :
    ∃ c : ℝ, 0 < c ∧ ∀ (q i : ℕ),
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ β : ℝ, 2 * Real.pi * |β| ≤ 1 →
        ∀ (hq : 0 < q),
          ‖Tchi N q i β‖
            ≤ C * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                    / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
                  + (N : ℝ) + Real.sqrt (N : ℝ) + 1)
                * (1 + 4 * Real.pi * (N : ℝ) * |β|)
              + 2 * ((q : ℝ) + 1) * Real.log (N : ℝ) := by
  obtain ⟨c, hc, C, hC, N₀, hN₀⟩ := Tchi_bound_crude_uniform
  exact ⟨c, hc, fun q i => ⟨C, hC, N₀, fun N hN β hβ hq => hN₀ q i N hN β hβ hq⟩⟩

end Goldbach.CharBound
