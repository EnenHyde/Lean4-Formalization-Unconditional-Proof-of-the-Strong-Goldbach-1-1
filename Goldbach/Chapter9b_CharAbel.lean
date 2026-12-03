import Goldbach.Chapter11b_ErrorBounds
import Goldbach.Literature
import Goldbach.Chapter9a_VKUniform

/-!
# Chapter 9b: Abel upper bounds for twisted character sums (Lean skeleton of the original Corollary 9.7)

Original Corollary 9.7 ((3.6b)(3.6c)): for non-principal characters `χ (mod q)` with `|β| ≤ Δ_q`,

$$|T_\chi(\beta)|\ll N(1+|\beta|N)\exp\Big(-c_4\frac{(\log N)^{1/3}}{(\log\log N)^{1/3}}\Big) .$$

Derivation route (from the original):
1. The VK axiom gives a pointwise upper bound for `ψ_χ(t) = Σ_{n≤t}χ(n)Λ(n)` (`vinogradov_korobov_L_bound`);
2. Abel summation: `|T_χ(β)| ≤ max|ψ_χ|·(1 + 2π|β|N)` (discrete form, equivalent to the integral form in the original);
3. `|β|N ≤ P = e^{L^{1/4}}`, with the exponent comparison `L^{1/4} < c_4 L^{1/3}(\log L)^{-1/3}`.

This file gives the **general forms** of steps 1 and 2:

* `vk_char_pointwise`: explicit pointwise form of the VK axiom (the constant may depend on `χ`, but `c` is uniform);
* `abel_identity`: discrete Abel identity (arbitrary sequences, arbitrary phases);
* `e_phase_diff_le` / `twisted_sum_bound`: `‖Σ aₙe(βn)‖ ≤ (max partial sum)·(1 + 4πN|β|)`.
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.CharAbel

/-- Expansion of `dirichletCharLSum` at integer points. -/
lemma dirichletCharLSum_natCast_eq (χ : ℕ → ℂ) (n : ℕ) :
    dirichletCharLSum χ (n : ℝ) = ∑ k ∈ Finset.range (n + 1), χ k * (vonMangoldt k : ℂ) := by
  unfold dirichletCharLSum
  rw [Nat.floor_natCast]

/-- Expansion of `chebyshevPsi` at integer points. -/
lemma chebyshevPsi_natCast_eq (n : ℕ) :
    chebyshevPsi (n : ℝ) = ∑ k ∈ Finset.range (n + 1), (vonMangoldt k : ℝ) := by
  unfold chebyshevPsi
  rw [Nat.floor_natCast]

/-- The classical VK exponent `(log x)^{3/5}/(log log x)^{1/5}` eventually dominates the
exponent `(log x)^{1/3}/(log log x)^{1/3}` of the original (3.6). -/
lemma classical_exp_ge_third :
    ∀ᶠ x : ℝ in atTop,
      (Real.log x) ^ ((1 : ℝ) / 3) / (Real.log (Real.log x)) ^ ((1 : ℝ) / 3)
        ≤ (Real.log x) ^ ((3 : ℝ) / 5) / (Real.log (Real.log x)) ^ ((1 : ℝ) / 5) := by
  have hL1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1)
  have hM1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ Real.log (Real.log x) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (Filter.eventually_ge_atTop 1)
  filter_upwards [hL1, hM1] with x hL hM
  have hLpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL
  have hMpos : 0 < Real.log (Real.log x) := lt_of_lt_of_le zero_lt_one hM
  have hL4 : (1 : ℝ) ≤ (Real.log x) ^ ((4 : ℝ) / 15) := Real.one_le_rpow hL (by norm_num)
  have hM2 : (1 : ℝ) ≤ (Real.log (Real.log x)) ^ ((2 : ℝ) / 15) :=
    Real.one_le_rpow hM (by norm_num)
  have hprod : (1 : ℝ) ≤ (Real.log x) ^ ((4 : ℝ) / 15) * (Real.log (Real.log x)) ^ ((2 : ℝ) / 15) := by
    nlinarith [hL4, hM2]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hLa : (Real.log x) ^ ((1 : ℝ) / 3) * (Real.log x) ^ ((4 : ℝ) / 15)
      = (Real.log x) ^ ((3 : ℝ) / 5) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hMa : (Real.log (Real.log x)) ^ ((1 : ℝ) / 5) * (Real.log (Real.log x)) ^ ((2 : ℝ) / 15)
      = (Real.log (Real.log x)) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hMpos]
    norm_num
  calc (Real.log x) ^ ((1 : ℝ) / 3) * (Real.log (Real.log x)) ^ ((1 : ℝ) / 5)
      = ((Real.log x) ^ ((1 : ℝ) / 3) * (Real.log (Real.log x)) ^ ((1 : ℝ) / 5)) * 1 := by ring
    _ ≤ ((Real.log x) ^ ((1 : ℝ) / 3) * (Real.log (Real.log x)) ^ ((1 : ℝ) / 5))
          * ((Real.log x) ^ ((4 : ℝ) / 15) * (Real.log (Real.log x)) ^ ((2 : ℝ) / 15)) := by
        apply mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ((Real.log x) ^ ((1 : ℝ) / 3) * (Real.log x) ^ ((4 : ℝ) / 15))
          * ((Real.log (Real.log x)) ^ ((1 : ℝ) / 5) * (Real.log (Real.log x)) ^ ((2 : ℝ) / 15)) := by
        ring
    _ = (Real.log x) ^ ((3 : ℝ) / 5) * (Real.log (Real.log x)) ^ ((1 : ℝ) / 3) := by
        rw [hLa, hMa]

/-- The modulus range of the classical VK contains ours, `q ≤ arcCutoff x = e^{(log x)^{1/4}}` (eventually). -/
lemma eventually_arcCutoff_le_exp_classical {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp ((Real.log x) ^ ((1 : ℝ) / 4)) ≤ Real.exp (c * (Real.log x) ^ ((3 : ℝ) / 5)) := by
  have hL1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 1)
  have h7 : Tendsto (fun x : ℝ => (Real.log x) ^ ((7 : ℝ) / 20)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (7 : ℝ) / 20)).comp Real.tendsto_log_atTop
  have h1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ c * (Real.log x) ^ ((7 : ℝ) / 20) := by
    filter_upwards [h7.eventually (Filter.eventually_ge_atTop (1 / c))] with x hx
    have h := mul_le_mul_of_nonneg_left hx (le_of_lt hc)
    rwa [one_div, mul_inv_cancel₀ hc.ne'] at h
  filter_upwards [h1, hL1] with x hx hL
  apply Real.exp_le_exp.mpr
  have hLpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hL
  have hpos : 0 < (Real.log x) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hLpos _
  have hadd : (Real.log x) ^ ((1 : ℝ) / 4) * (Real.log x) ^ ((7 : ℝ) / 20)
      = (Real.log x) ^ ((3 : ℝ) / 5) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  calc (Real.log x) ^ ((1 : ℝ) / 4)
      = (Real.log x) ^ ((1 : ℝ) / 4) * 1 := by ring
    _ ≤ (Real.log x) ^ ((1 : ℝ) / 4) * (c * (Real.log x) ^ ((7 : ℝ) / 20)) := by
        apply mul_le_mul_of_nonneg_left hx (le_of_lt hpos)
    _ = c * ((Real.log x) ^ ((1 : ℝ) / 4) * (Real.log x) ^ ((7 : ℝ) / 20)) := by ring
    _ = c * (Real.log x) ^ ((3 : ℝ) / 5) := by rw [hadd]

/-- **VK pointwise form** (combined form of the classical VK axiom and the PNT/Chebyshev principal-character bound).
For every `i ∈ charIndexSet q` (including the principal character; only the Siegel exception `(q₁,e)` is excluded),
`q ≤ arcCutoff n = e^{(log n)^{1/4}}`,`n ≥ N_abs`:
`‖ψ_{χᵢ}(n)‖ ≤ K·n·exp(−c (log n)^{1/3}/(log log n)^{1/3}) + K·n`. -/
theorem vk_char_pointwise :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ q₁ e N_abs : ℕ,
      ∀ q : ℕ, 1 ≤ q → ∀ i : ℕ, i ∈ charIndexSet q → (q, i) ≠ (q₁, e) →
        ∀ n : ℕ, N_abs ≤ n → (q : ℝ) ≤ arcCutoff n →
          ‖dirichletCharLSum (chiValue q i) (n : ℝ)‖
            ≤ K * (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
                  / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)))
              + K * (n : ℝ) := by
  obtain ⟨c, hc, C, hC, q₁, e, hVK⟩ := Goldbach.VK.vinogradov_korobov_L_bound
  obtain ⟨C₁, hC₁, hψle⟩ := chebyshevPsi_le_const_mul
  have hR := eventually_arcCutoff_le_exp_classical hc
  have h3 : ∀ᶠ x : ℝ in atTop, (3 : ℝ) ≤ x := Filter.eventually_ge_atTop 3
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (classical_exp_ge_third.and (hR.and h3))
  refine ⟨c, hc, max C C₁ + 1, by positivity, q₁, e, max (Nat.ceil X) 3 + 1, ?_⟩
  intro q hq i hi hne n hn hqle
  have hn_ceil : Nat.ceil X ≤ n := by omega
  have hnX : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast hn_ceil)
  obtain ⟨hBx, hRx, hx3⟩ := hX (n : ℝ) hnX
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := hx3
  have hqP : (q : ℝ) ≤ Real.exp (c * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 5)) := by
    calc (q : ℝ) ≤ arcCutoff n := hqle
      _ = Real.exp ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)) := rfl
      _ ≤ Real.exp (c * (Real.log (n : ℝ)) ^ ((3 : ℝ) / 5)) := hRx
  have hdec : Real.exp (-c * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 5)
        / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 5)))
      ≤ Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
        / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [hBx, hc.le]
  have hKn : (0 : ℝ) ≤ (max C C₁ + 1) * (n : ℝ) := by positivity
  by_cases hp : i = principalCharLabel q
  · subst hp
    have h1 : ‖dirichletCharLSum (chiValue q (principalCharLabel q)) (n : ℝ)‖ ≤ chebyshevPsi (n : ℝ) := by
      rw [dirichletCharLSum_natCast_eq, chebyshevPsi_natCast_eq]
      refine le_trans (norm_sum_le _ _) ?_
      apply Finset.sum_le_sum
      intro k _
      have hχ : ‖chiValue q (principalCharLabel q) k‖ ≤ 1 := chiValue_norm_le_one q _ k
      calc ‖chiValue q (principalCharLabel q) k * (vonMangoldt k : ℂ)‖
          = ‖chiValue q (principalCharLabel q) k‖ * vonMangoldt k := by
            rw [norm_mul, norm_ofReal_abs, abs_of_nonneg (vonMangoldt_nonneg k)]
        _ ≤ 1 * vonMangoldt k := mul_le_mul_of_nonneg_right hχ (vonMangoldt_nonneg k)
        _ = vonMangoldt k := one_mul _
    have h2 : chebyshevPsi (n : ℝ) ≤ C₁ * (n : ℝ) :=
      hψle (n : ℝ) (by exact_mod_cast (by omega : 1 ≤ n))
    have h3' : C₁ * (n : ℝ) ≤ (max C C₁ + 1) * (n : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [le_max_right C C₁]
    have h4 : (max C C₁ + 1) * (n : ℝ)
        ≤ (max C C₁ + 1) * (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3))) + (max C C₁ + 1) * (n : ℝ) := by
      have he : 0 < Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3))) := Real.exp_pos _
      nlinarith [hKn, he]
    linarith
  · have hV := hVK q hq i hi hp hne (n : ℝ) hn3 hqP
    have h1 : ‖dirichletCharLSum (chiValue q i) (n : ℝ)‖
        ≤ C * (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 5)
              / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 5))) := hV
    have h2 : C * (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((3 : ℝ) / 5)
            / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 5)))
        ≤ C * (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3))) := by
      apply mul_le_mul_of_nonneg_left hdec
      positivity
    have h3' : C * (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)))
        ≤ (max C C₁ + 1) * (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3))) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [le_max_left C C₁]
    have h4 : (max C C₁ + 1) * (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
            / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3)))
        ≤ (max C C₁ + 1) * (n : ℝ) * Real.exp (-c * ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 3)
              / (Real.log (Real.log (n : ℝ))) ^ ((1 : ℝ) / 3))) + (max C C₁ + 1) * (n : ℝ) := by
      linarith [hKn]
    linarith
/-- **Discrete Abel identity**: `Σ_{n≤N}aₙf(n) = A_N f(N) − Σ_{n<N}Aₙ(f(n+1)−f(n))`,
where `Aₙ = Σ_{k≤n}aₖ`. -/
lemma abel_identity (N : ℕ) (a : ℕ → ℂ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.range (N + 1), a n * f n)
      = (∑ n ∈ Finset.range (N + 1), a n) * f N
        - ∑ n ∈ Finset.range N,
            (∑ k ∈ Finset.range (n + 1), a k) * (f (n + 1) - f n) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      rw [Finset.sum_range_succ (fun n => (∑ k ∈ Finset.range (n + 1), a k) * (f (n + 1) - f n))]
      have hA1 : (∑ x ∈ Finset.range (N + 1 + 1), a x)
          = (∑ x ∈ Finset.range (N + 1), a x) + a (N + 1) := Finset.sum_range_succ _ _
      have hA0 : (∑ x ∈ Finset.range (N + 1), a x)
          = (∑ x ∈ Finset.range N, a x) + a N := Finset.sum_range_succ _ _
      rw [hA1, hA0]
      ring

/-- Phase-difference bound: `‖e(β(n+1)) − e(βn)‖ ≤ 4π|β|` (when `2π|β| ≤ 1`). -/
lemma e_phase_diff_le (β : ℝ) (n : ℕ) (hβ : 2 * Real.pi * |β| ≤ 1) :
    ‖e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ))‖ ≤ 4 * Real.pi * |β| := by
  have hstep : e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ))
      = e (β * (n : ℝ)) * (e β - 1) := by
    have h1 : β * ((n + 1 : ℕ) : ℝ) = β * (n : ℝ) + β * 1 := by push_cast; ring
    rw [h1, show β * 1 = β from by ring, ← e_add]
    ring
  rw [hstep, norm_mul, e_norm, one_mul]
  have := e_sub_one_bound β hβ
  calc ‖e β - 1‖ ≤ 2 * (2 * Real.pi * |β|) := this
    _ = 4 * Real.pi * |β| := by ring

/-- **Abel upper bound for twisted sums**: if all partial sums are bounded by `M`, then
`‖Σ_{n≤N}aₙe(βn)‖ ≤ M·(1 + 4πN|β|)`(`2π|β| ≤ 1`). -/
lemma twisted_sum_bound (N : ℕ) (a : ℕ → ℂ) (β : ℝ) (M : ℝ)
    (hM : ∀ n ≤ N, ‖∑ k ∈ Finset.range (n + 1), a k‖ ≤ M)
    (hMnn : 0 ≤ M) (hβ : 2 * Real.pi * |β| ≤ 1) :
    ‖∑ n ∈ Finset.range (N + 1), a n * e (β * (n : ℝ))‖
      ≤ M * (1 + 4 * Real.pi * (N : ℝ) * |β|) := by
  rw [abel_identity N a (fun n => e (β * (n : ℝ)))]
  have hN := hM N le_rfl
  have hterm : ∀ n ∈ Finset.range N,
      ‖(∑ k ∈ Finset.range (n + 1), a k) * (e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ)))‖
        ≤ M * (4 * Real.pi * |β|) := by
    intro n hn
    rw [norm_mul]
    have hnN : n ≤ N := by
      have := Finset.mem_range.mp hn; omega
    have h1 : ‖∑ k ∈ Finset.range (n + 1), a k‖ ≤ M := hM n hnN
    have h2 : ‖e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ))‖ ≤ 4 * Real.pi * |β| :=
      e_phase_diff_le β n hβ
    exact mul_le_mul h1 h2 (norm_nonneg _) hMnn
  have hsum : ‖∑ n ∈ Finset.range N,
      (∑ k ∈ Finset.range (n + 1), a k) * (e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ)))‖
      ≤ (N : ℝ) * (M * (4 * Real.pi * |β|)) := by
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖(∑ n ∈ Finset.range (N + 1), a n) * e (β * (N : ℝ))
        - ∑ n ∈ Finset.range N,
            (∑ k ∈ Finset.range (n + 1), a k) * (e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ)))‖
      ≤ ‖(∑ n ∈ Finset.range (N + 1), a n) * e (β * (N : ℝ))‖
        + ‖∑ n ∈ Finset.range N,
            (∑ k ∈ Finset.range (n + 1), a k) * (e (β * ((n + 1 : ℕ) : ℝ)) - e (β * (n : ℝ)))‖ :=
        norm_sub_le _ _
    _ ≤ M + (N : ℝ) * (M * (4 * Real.pi * |β|)) := by
        apply add_le_add _ hsum
        rw [norm_mul, e_norm, mul_one]
        exact hN
    _ = M * (1 + 4 * Real.pi * (N : ℝ) * |β|) := by ring

end Goldbach.CharAbel
