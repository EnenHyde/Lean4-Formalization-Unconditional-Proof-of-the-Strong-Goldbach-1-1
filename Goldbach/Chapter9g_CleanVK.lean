import Goldbach.Chapter9e_TchiFullBound

/-!
# Chapter 9g: Clean (decaying) VK partial-sum bounds

For Abel summation and `E_F` decay estimates. Obtained from the classical VK axiom (`Chapter9a`) and the Chebyshev upper bound:

* `eventually_subexp_le_decay`: the subexponential term `C₁·exp(C₀(log N)^{5/12})` is eventually absorbed by
  `N·exp(−c·g_−(N))`;
* (next step) `partial_sum_clean`: `‖ψ_χ(n)‖ ≤ K(N e^{−c g_−(N)} + √N + 1)` (`n ≤ N`).
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter
open Goldbach.CharAbel

set_option maxHeartbeats 3200000

noncomputable section

namespace Goldbach.CharBound

/-- `L^{5/12}/L ≤ 1/(4C₀)` holds eventually (`C₀ > 0`). -/
lemma eventually_rpow_5_12_div_le (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∀ᶠ L : ℝ in atTop, L ^ ((5 : ℝ) / 12) / L ≤ 1 / (4 * C₀) := by
  have hneg : Tendsto (fun L : ℝ => L ^ (-((7 : ℝ) / 12))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (y := (7 : ℝ) / 12) (by norm_num)
  have h1 : Tendsto (fun L : ℝ => L ^ ((5 : ℝ) / 12) / L) atTop (nhds 0) := by
    refine hneg.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with L (hL : 0 < L)
    have h := Real.rpow_sub hL (y := (5 : ℝ) / 12) (z := 1)
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    norm_num
  have hm : (0 : ℝ) < 1 / (4 * C₀) := by positivity
  exact h1.eventually (eventually_le_nhds hm)

/-- `g_−(L)/L ≤ 1/(4c)` holds eventually (`g_−(L) = (L/2)^{1/3}/(log L)^{1/3}`). -/
lemma eventually_gMinus_div_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      ((L / 2) ^ ((1 : ℝ) / 3) / (Real.log L) ^ ((1 : ℝ) / 3)) / L ≤ 1 / (4 * c) := by
  have hlog1 : ∀ᶠ L : ℝ in atTop, (1 : ℝ) ≤ Real.log L :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1)
  have hlog13 : ∀ᶠ L : ℝ in atTop, (1 : ℝ) ≤ (Real.log L) ^ ((1 : ℝ) / 3) := by
    filter_upwards [hlog1] with L hL
    exact Real.one_le_rpow hL (by norm_num)
  have hneg : Tendsto (fun L : ℝ => L ^ (-((2 : ℝ) / 3))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (y := (2 : ℝ) / 3) (by norm_num)
  have hm : (0 : ℝ) < 1 / (4 * c) := by positivity
  have hbound : ∀ᶠ L : ℝ in atTop,
      ((L / 2) ^ ((1 : ℝ) / 3) / (Real.log L) ^ ((1 : ℝ) / 3)) / L
        ≤ (1 / (2 : ℝ) ^ ((1 : ℝ) / 3)) * (L ^ (-((2 : ℝ) / 3))) := by
    filter_upwards [hlog1, hlog13, Filter.eventually_gt_atTop (0 : ℝ)] with L hlog1' h13 hLpos
    have hlogpos : 0 < Real.log L := lt_of_lt_of_le one_pos hlog1'
    have hlog13pos : 0 < (Real.log L) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlogpos _
    have hL2 : (L / 2) ^ ((1 : ℝ) / 3) = L ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.div_rpow (le_of_lt hLpos) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hL2]
    have hLdiv : L ^ ((1 : ℝ) / 3) / L = L ^ (-((2 : ℝ) / 3)) := by
      have h := Real.rpow_sub hLpos (y := (1 : ℝ) / 3) (z := 1)
      rw [Real.rpow_one] at h
      rw [← h]
      congr 1
      norm_num
    calc (L ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((1 : ℝ) / 3)) / (Real.log L) ^ ((1 : ℝ) / 3) / L
        = (1 / (2 : ℝ) ^ ((1 : ℝ) / 3)) * ((L ^ ((1 : ℝ) / 3) / L) / (Real.log L) ^ ((1 : ℝ) / 3)) := by
          ring
      _ = (1 / (2 : ℝ) ^ ((1 : ℝ) / 3)) * (L ^ (-((2 : ℝ) / 3)) / (Real.log L) ^ ((1 : ℝ) / 3)) := by
          rw [hLdiv]
      _ ≤ (1 / (2 : ℝ) ^ ((1 : ℝ) / 3)) * (L ^ (-((2 : ℝ) / 3)) / 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h13
      _ = (1 / (2 : ℝ) ^ ((1 : ℝ) / 3)) * (L ^ (-((2 : ℝ) / 3))) := by rw [div_one]
  have hlim : Tendsto (fun L : ℝ => (1 / (2 : ℝ) ^ ((1 : ℝ) / 3)) * (L ^ (-((2 : ℝ) / 3)))) atTop (nhds 0) := by
    have h := hneg.const_mul (1 / (2 : ℝ) ^ ((1 : ℝ) / 3))
    simpa [mul_zero] using h
  have hle : ∀ᶠ L : ℝ in atTop, (1 / (2 : ℝ) ^ ((1 : ℝ) / 3)) * (L ^ (-((2 : ℝ) / 3))) ≤ 1 / (4 * c) :=
    hlim.eventually (eventually_le_nhds hm)
  filter_upwards [hbound, hle] with L h1 h2
  linarith

/-- **Subexponential absorption**: `C₁·exp(C₀·(log N)^{5/12}) ≤ N·exp(−c·g_−(N))` holds eventually. -/
lemma eventually_subexp_le_decay (C₁ C₀ c : ℝ) (hC₁ : 0 < C₁) (hC₀ : 0 ≤ C₀) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      C₁ * Real.exp (C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 12))
        ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by
  have hA : ∀ᶠ L : ℝ in atTop, C₀ * L ^ ((5 : ℝ) / 12) ≤ L / 4 := by
    rcases eq_or_lt_of_le hC₀ with h0 | hpos
    · rw [← h0]
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
      simp only [zero_mul]
      linarith
    · have h1 := eventually_rpow_5_12_div_le C₀ hpos
      filter_upwards [h1, Filter.eventually_gt_atTop (0 : ℝ)] with L h1 hL
      have h2 : C₀ * (L ^ ((5 : ℝ) / 12) / L) ≤ C₀ * (1 / (4 * C₀)) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
      have h3 : C₀ * (1 / (4 * C₀)) = 1 / 4 := by field_simp
      rw [h3] at h2
      calc C₀ * L ^ ((5 : ℝ) / 12) = C₀ * (L ^ ((5 : ℝ) / 12) / L) * L := by
            field_simp
        _ ≤ (1 / 4) * L := mul_le_mul_of_nonneg_right h2 (le_of_lt hL)
        _ = L / 4 := by ring
  have hB : ∀ᶠ L : ℝ in atTop,
      c * ((L / 2) ^ ((1 : ℝ) / 3) / (Real.log L) ^ ((1 : ℝ) / 3)) ≤ L / 4 := by
    have h1 := eventually_gMinus_div_le c hc
    filter_upwards [h1, Filter.eventually_gt_atTop (0 : ℝ)] with L h1 hL
    have h2 : c * (((L / 2) ^ ((1 : ℝ) / 3) / (Real.log L) ^ ((1 : ℝ) / 3)) / L) ≤ c * (1 / (4 * c)) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
    have h3 : c * (1 / (4 * c)) = 1 / 4 := by field_simp
    rw [h3] at h2
    calc c * ((L / 2) ^ ((1 : ℝ) / 3) / (Real.log L) ^ ((1 : ℝ) / 3))
        = c * (((L / 2) ^ ((1 : ℝ) / 3) / (Real.log L) ^ ((1 : ℝ) / 3)) / L) * L := by
          field_simp
      _ ≤ (1 / 4) * L := mul_le_mul_of_nonneg_right h2 (le_of_lt hL)
      _ = L / 4 := by ring
  have hC : ∀ᶠ L : ℝ in atTop, Real.log C₁ ≤ L / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (2 * Real.log C₁)] with L hL
    linarith
  have hAll : ∀ᶠ L : ℝ in atTop,
      Real.log C₁ + C₀ * L ^ ((5 : ℝ) / 12)
        + c * ((L / 2) ^ ((1 : ℝ) / 3) / (Real.log L) ^ ((1 : ℝ) / 3)) ≤ L := by
    filter_upwards [hA, hB, hC] with L h1 h2 h3
    linarith
  have hLtend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hN : ∀ᶠ N : ℕ in atTop,
      Real.log C₁ + C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 12)
        + c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) ≤ Real.log (N : ℝ) :=
    hLtend.eventually hAll
  filter_upwards [hN, Filter.eventually_ge_atTop (2 : ℕ)] with N hN' hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set G : ℝ := c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) with hG
  calc C₁ * Real.exp (C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 12))
      = Real.exp (Real.log C₁) * Real.exp (C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 12)) := by
          rw [Real.exp_log hC₁]
    _ = Real.exp (Real.log C₁ + C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 12)) := by
          rw [Real.exp_add]
    _ ≤ Real.exp (Real.log (N : ℝ) - c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by
          apply Real.exp_le_exp.mpr
          linarith
    _ = Real.exp (Real.log (N : ℝ)) / Real.exp (c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by
          rw [Real.exp_sub]
    _ = Real.exp (Real.log (N : ℝ)) * Real.exp (-(c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))) := by
          rw [Real.exp_neg]
          field_simp
    _ = Real.exp (Real.log (N : ℝ)) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by
          rw [show -(c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
              = -c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)) from by ring]
    _ = (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by
          rw [Real.exp_log hNpos]


/-- Trivial upper bound: `‖Σ_{k≤n}χ(k)Λ(k)‖ ≤ ψ(n)`. -/
lemma chi_vonMangoldt_sum_le_psi (q i n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
      ≤ chebyshevPsi (n : ℝ) := by
  have hψ : chebyshevPsi (n : ℝ) = ∑ k ∈ Finset.range (n + 1), (vonMangoldt k : ℝ) := by
    unfold chebyshevPsi
    rw [Nat.floor_natCast]
  rw [hψ]
  refine le_trans (norm_sum_le _ _) ?_
  apply Finset.sum_le_sum
  intro k _
  have hχ : ‖chiValue q i k‖ ≤ 1 := chiValue_norm_le_one q i k
  calc ‖chiValue q i k * (vonMangoldt k : ℂ)‖
      = ‖chiValue q i k‖ * vonMangoldt k := by
        rw [norm_mul, norm_ofReal_abs, abs_of_nonneg (vonMangoldt_nonneg k)]
    _ ≤ 1 * vonMangoldt k := mul_le_mul_of_nonneg_right hχ (vonMangoldt_nonneg k)
    _ = vonMangoldt k := one_mul _

/-- **Clean VK partial-sum bound**: for non-principal, non-Siegel-exceptional `χ (mod q)` with `q ≤ arcCutoff N`,
for **all** `n ≤ N`:
`‖ψ_χ(n)‖ ≤ K·(N·e^{−c·g_−(N)} + √N + 1)`.

Proof: if `q ≤ exp(c(log n)^{3/5})` and `n` is sufficiently large → classical VK (at scale `n`) +
the exponent comparison + `two_range_decay`; otherwise from `q ≤ arcCutoff N` we get
`n < exp((log N)^{5/12}/c^{5/3})`, and use the trivial Chebyshev bound + `eventually_subexp_le_decay` to absorb. -/
theorem partial_sum_clean :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ q₁ e N_abs : ℕ,
      ∀ q : ℕ, 1 ≤ q → ∀ i : ℕ, i ∈ charIndexSet q → i ≠ principalCharLabel q →
        (q, i) ≠ (q₁, e) →
        ∀ N : ℕ, N_abs ≤ N → (q : ℝ) ≤ arcCutoff N → ∀ n : ℕ, n ≤ N →
          ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
            ≤ K * ((N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
                  / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3)))
                + Real.sqrt (N : ℝ) + 1) := by
  obtain ⟨c, hc, C, hC, q₁, e, hVK⟩ := Goldbach.VK.vinogradov_korobov_L_bound
  obtain ⟨Ntr, htr⟩ := two_range_decay c hc
  obtain ⟨C₁, hC₁, hψle⟩ := chebyshevPsi_le_const_mul
  obtain ⟨XB, hXB⟩ := Filter.eventually_atTop.mp classical_exp_ge_third
  -- constant (used in the small-n branch)
  let M₀ : ℕ := max (Nat.ceil XB) 3
  have hC₀nn : (0:ℝ) ≤ 1 / c ^ ((5:ℝ)/3) := by positivity
  have habs1 : ∀ᶠ N : ℕ in atTop,
      C₁ * Real.exp ((1 / c ^ ((5:ℝ)/3)) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 12))
        ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) :=
    eventually_subexp_le_decay C₁ (1 / c ^ ((5:ℝ)/3)) c hC₁ hC₀nn hc
  have habs2 : ∀ᶠ N : ℕ in atTop,
      C₁ * (M₀ : ℝ) ≤ (N : ℝ) * Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) := by
    simpa using eventually_subexp_le_decay (C₁ * (M₀ : ℝ)) 0 c (by positivity) (le_refl 0) hc
  have h3 : ∀ᶠ N : ℕ in atTop, (3 : ℕ) ≤ N := Filter.eventually_ge_atTop 3
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (habs1.and (habs2.and h3))
  let NB : ℕ := max (max (Nat.ceil XB) X₁) (max Ntr 3)
  refine ⟨c, hc, max (C + 1) (C₁ + 2) + 1, by positivity, q₁, e, NB + 1, ?_⟩
  intro q hq i hi hi0 hne N hN hqP n hn
  have hNBle : NB ≤ N := by omega
  have hNtr : Ntr ≤ N := by
    unfold NB at hNBle
    exact le_trans (le_max_left Ntr 3)
      (le_trans (le_max_right (max (Nat.ceil XB) X₁) (max Ntr 3)) hNBle)
  have hceilXB : Nat.ceil XB ≤ N := by
    unfold NB at hNBle
    exact le_trans (le_trans (le_max_left (Nat.ceil XB) X₁)
      (le_max_left _ _)) hNBle
  have hM₀N : M₀ ≤ N := by
    have h1 : Nat.ceil XB ≤ M₀ := le_max_left _ _
    omega
  obtain ⟨habs1N, habs2N, hN3'⟩ := hX₁ N (by
    have h2 : X₁ ≤ NB := by
      unfold NB
      exact le_trans (le_max_right (Nat.ceil XB) X₁) (le_max_left _ _)
    exact le_trans h2 hNBle)
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogNpos : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set E : ℝ := Real.exp (-c * (((Real.log (N : ℝ)) / 2) ^ ((1 : ℝ) / 3)
      / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 3))) with hE
  set B : ℝ := (N:ℝ) * E + Real.sqrt (N:ℝ) + 1 with hB
  have hEnn : 0 ≤ E := (Real.exp_pos _).le
  have hBnn : 0 ≤ B := by rw [hB]; have := Real.sqrt_nonneg (N:ℝ); positivity
  have hBge1 : (1:ℝ) ≤ B := by rw [hB]; nlinarith [hEnn, Real.sqrt_nonneg (N:ℝ), hNpos.le]
  set K : ℝ := max (C + 1) (C₁ + 2) + 1 with hK
  have hKpos : (0:ℝ) < K := by rw [hK]; positivity
  have hKge1 : (1:ℝ) ≤ K := by rw [hK]; linarith [le_max_left (C + 1) (C₁ + 2)]
  have hKgeC : C ≤ K := by
    rw [hK]
    have h1 : C ≤ C + 1 := by linarith
    have h2 : C + 1 ≤ max (C + 1) (C₁ + 2) + 1 := by linarith [le_max_left (C + 1) (C₁ + 2)]
    linarith
  by_cases hnM : n < M₀
  · -- small-n branch
    have hψle1 : ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
        ≤ C₁ * (n:ℝ) := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have hz : ‖∑ k ∈ Finset.range (0 + 1), chiValue q i k * (vonMangoldt k : ℂ)‖ = 0 := by
          simp [vonMangoldt_zero]
        rw [hz]; simp
      · have h := chi_vonMangoldt_sum_le_psi q i n
        have hnn : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hpos
        exact le_trans h (hψle (n:ℝ) hnn)
    have hnM' : (n:ℝ) ≤ (M₀:ℝ) := by exact_mod_cast (by omega : n ≤ M₀)
    have h1 : C₁ * (n:ℝ) ≤ C₁ * (M₀:ℝ) := mul_le_mul_of_nonneg_left hnM' (le_of_lt hC₁)
    have h2 : C₁ * (M₀:ℝ) ≤ (N:ℝ) * E := by rw [hE]; exact habs2N
    have h3 : (N:ℝ) * E ≤ K * B := by
      rw [hB]
      have h0 : (0:ℝ) ≤ (N:ℝ) * E + Real.sqrt (N:ℝ) + 1 := by positivity
      calc (N:ℝ) * E ≤ (N:ℝ) * E + Real.sqrt (N:ℝ) + 1 := by linarith [Real.sqrt_nonneg (N:ℝ)]
        _ ≤ K * ((N:ℝ) * E + Real.sqrt (N:ℝ) + 1) := by
            calc (N:ℝ) * E + Real.sqrt (N:ℝ) + 1
                = 1 * ((N:ℝ) * E + Real.sqrt (N:ℝ) + 1) := by ring
              _ ≤ K * ((N:ℝ) * E + Real.sqrt (N:ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right hKge1 h0
    linarith [hψle1, h1, h2, h3]
  · push_neg at hnM
    by_cases hVKq : (q:ℝ) ≤ Real.exp (c * (Real.log (n:ℝ)) ^ ((3:ℝ)/5))
    · -- VK branch
      have hceilXBn : Nat.ceil XB ≤ n := by
        have : Nat.ceil XB ≤ M₀ := le_max_left _ _
        omega
      have hn3 : 3 ≤ n := by
        have h2 : 3 ≤ M₀ := le_max_right _ _
        omega
      set En : ℝ := Real.exp (-c * ((Real.log (n:ℝ)) ^ ((1:ℝ)/3)
          / (Real.log (Real.log (n:ℝ))) ^ ((1:ℝ)/3))) with hEn
      set Ec : ℝ := Real.exp (-c * ((Real.log (n:ℝ)) ^ ((3:ℝ)/5)
          / (Real.log (Real.log (n:ℝ))) ^ ((1:ℝ)/5))) with hEc
      have hnR3 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn3
      have hVKb : ‖dirichletCharLSum (chiValue q i) (n:ℝ)‖ ≤ C * (n:ℝ) * Ec := by
        have h := hVK q hq i hi hi0 hne (n:ℝ) hnR3 hVKq
        simpa [hEc] using h
      have hXBle : XB ≤ (n:ℝ) := le_trans (Nat.le_ceil XB) (by exact_mod_cast hceilXBn)
      have hXBn := hXB (n:ℝ) hXBle
      have hdec : Ec ≤ En := by
        rw [hEc, hEn]
        apply Real.exp_le_exp.mpr
        nlinarith [hXBn, hc.le]
      have h1 : ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
          ≤ C * ((n:ℝ) * En) := by
        rw [← dirichletCharLSum_natCast_eq (chiValue q i) n]
        calc ‖dirichletCharLSum (chiValue q i) (n:ℝ)‖ ≤ C * (n:ℝ) * Ec := hVKb
          _ = C * ((n:ℝ) * Ec) := by ring
          _ ≤ C * ((n:ℝ) * En) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
              exact mul_le_mul_of_nonneg_left hdec (by positivity)
      have htr' : (n:ℝ) * En ≤ (N:ℝ) * E + Real.sqrt (N:ℝ) + 1 := by
        rw [hEn, hE]
        exact htr N hNtr n hn3 hn
      have h2 : C * ((n:ℝ) * En) ≤ K * B := by
        rw [hB]
        have h3 : C * ((n:ℝ) * En) ≤ C * ((N:ℝ) * E + Real.sqrt (N:ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
          exact htr'
        have h4 : C * ((N:ℝ) * E + Real.sqrt (N:ℝ) + 1)
            ≤ K * ((N:ℝ) * E + Real.sqrt (N:ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hKgeC (by positivity)
        linarith
      linarith [h1, h2]
    · -- bad region
      push_neg at hVKq
      have hψle1 : ‖∑ k ∈ Finset.range (n + 1), chiValue q i k * (vonMangoldt k : ℂ)‖
          ≤ C₁ * (n:ℝ) := by
        have h := chi_vonMangoldt_sum_le_psi q i n
        have hnn : (1:ℝ) ≤ (n:ℝ) := by
          have h1 : 1 ≤ M₀ := by
            have : 3 ≤ M₀ := le_max_right _ _
            omega
          exact_mod_cast (by omega : 1 ≤ n)
        exact le_trans h (hψle (n:ℝ) hnn)
      have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
      have hlogle : Real.log (Real.exp (c * (Real.log (n:ℝ)) ^ ((3:ℝ)/5)))
          ≤ Real.log (q:ℝ) := Real.log_le_log (Real.exp_pos _) (le_of_lt hVKq)
      rw [Real.log_exp] at hlogle
      have hlogq : Real.log (q:ℝ) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) := by
        have hqP : (q:ℝ) ≤ Real.exp ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := by
          calc (q:ℝ) ≤ arcCutoff N := hqP
            _ = Real.exp ((Real.log (N:ℝ)) ^ ((1:ℝ)/4)) := rfl
        have h := Real.log_le_log hqpos hqP
        rwa [Real.log_exp] at h
      have hstep : c * (Real.log (n:ℝ)) ^ ((3:ℝ)/5) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) :=
        le_trans hlogle hlogq
      have hn1 : 1 ≤ n := by
        have h1 : 1 ≤ M₀ := by
          have : 3 ≤ M₀ := le_max_right _ _
          omega
        omega
      have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlognpos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hpow : (Real.log (n:ℝ)) ^ ((3:ℝ)/5) ≤ (Real.log (N:ℝ)) ^ ((1:ℝ)/4) / c := by
        rw [le_div_iff₀ hc]
        linarith
      have hmono : ((Real.log (n:ℝ)) ^ ((3:ℝ)/5)) ^ ((5:ℝ)/3)
          ≤ ((Real.log (N:ℝ)) ^ ((1:ℝ)/4) / c) ^ ((5:ℝ)/3) :=
        Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      have hlogn_eq : ((Real.log (n:ℝ)) ^ ((3:ℝ)/5)) ^ ((5:ℝ)/3) = Real.log (n:ℝ) := by
        rw [← Real.rpow_mul (le_of_lt hlognpos)]
        norm_num
      have hright_eq : ((Real.log (N:ℝ)) ^ ((1:ℝ)/4) / c) ^ ((5:ℝ)/3)
          = (Real.log (N:ℝ)) ^ ((5:ℝ)/12) / c ^ ((5:ℝ)/3) := by
        rw [Real.div_rpow (by positivity) (le_of_lt hc)]
        rw [← Real.rpow_mul (le_of_lt hlogNpos)]
        norm_num
      have hlogn_le : Real.log (n:ℝ) ≤ (Real.log (N:ℝ)) ^ ((5:ℝ)/12) / c ^ ((5:ℝ)/3) := by
        rw [hlogn_eq, hright_eq] at hmono
        exact hmono
      have hnB : (n:ℝ) ≤ Real.exp ((1 / c ^ ((5:ℝ)/3)) * (Real.log (N:ℝ)) ^ ((5:ℝ)/12)) := by
        calc (n:ℝ) = Real.exp (Real.log (n:ℝ)) := (Real.exp_log hnpos).symm
          _ ≤ Real.exp ((Real.log (N:ℝ)) ^ ((5:ℝ)/12) / c ^ ((5:ℝ)/3)) :=
              Real.exp_le_exp.mpr hlogn_le
          _ = Real.exp ((1 / c ^ ((5:ℝ)/3)) * (Real.log (N:ℝ)) ^ ((5:ℝ)/12)) := by
              rw [show (Real.log (N:ℝ)) ^ ((5:ℝ)/12) / c ^ ((5:ℝ)/3)
                    = (1 / c ^ ((5:ℝ)/3)) * (Real.log (N:ℝ)) ^ ((5:ℝ)/12) from by ring]
      have hXabs : C₁ * (n:ℝ)
          ≤ C₁ * Real.exp ((1 / c ^ ((5:ℝ)/3)) * (Real.log (N:ℝ)) ^ ((5:ℝ)/12)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₁)
        exact hnB
      have hmain : C₁ * Real.exp ((1 / c ^ ((5:ℝ)/3)) * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 12))
          ≤ (N : ℝ) * E := by
        rw [hE]
        exact habs1N
      have hNB : C₁ * (n:ℝ) ≤ (N:ℝ) * E := le_trans hXabs hmain
      have hNe : (N:ℝ) * E ≤ K * B := by
        rw [hB]
        have h0 : (0:ℝ) ≤ (N:ℝ) * E + Real.sqrt (N:ℝ) + 1 := by positivity
        calc (N:ℝ) * E ≤ (N:ℝ) * E + Real.sqrt (N:ℝ) + 1 := by linarith [Real.sqrt_nonneg (N:ℝ)]
          _ ≤ K * ((N:ℝ) * E + Real.sqrt (N:ℝ) + 1) := by
              calc (N:ℝ) * E + Real.sqrt (N:ℝ) + 1
                  = 1 * ((N:ℝ) * E + Real.sqrt (N:ℝ) + 1) := by ring
                _ ≤ K * ((N:ℝ) * E + Real.sqrt (N:ℝ) + 1) :=
                    mul_le_mul_of_nonneg_right hKge1 h0
      linarith [hψle1, hNB, hNe]

end Goldbach.CharBound
