/-
Chapter 18b: Type-I (`§15.3`) mean-pole data and residue cancellation.

This file sits downstream of both `Chapter16c` (quantitative Step-2 asymptotics of `L₁(t)`) and
`Chapter18` (`E₁` moment asymptotics, the explicit pole models `tildeD31`, `Φ = residuePhi`, and the
κ-sum bounds).  It provides:

* the explicit Type-I mean-pole model `tildeD11` of §15.3 (simple pole at `s = 2` with residue
  `−1/L`, the logarithmic layer `log 1/(s−2)`, and the simple pole at `s = 1`);
* the residue identities at `s = 2` and `s = 1`;
* the **mean-pole cancellation** `residue_cancellation_11_at_two`: the `s = 2` residue `−1/L` against
  `Φ(2) ≪ N/P` contributes `o(N/L)` (the Type-I analogue of Chapter 18's `residue_cancellation_at_two`);
* the quantitative product form of Step 2, `exists_L1t_mul_E1t_asymptotic`, combining the `L₁`
  asymptotics of `Chapter16c` with the `E₁` moment expansion of Chapter 18.
-/
import Goldbach.Chapter18_PoleCancellation
import Goldbach.Chapter16c_TypeILaplace

open scoped BigOperators
open Filter

noncomputable section

/-! ## The `D̃_{1,1}` mean-pole model of `§15.3` -/

/-- Log layer of `D̃_{1,1}`: the Mellin image of the term `1/(t² log(1/t))`, namely `log(1/(s−2))`. -/
noncomputable def tildeD11Log (s : ℂ) : ℂ := Complex.log ((s - 2)⁻¹)

/-- `D̃_{1,1}(s)`: the Type-I mean-pole model of `§15.3` — a simple pole at `s = 2` with residue
`−1/L` (the mean `1/t` of `F₁` against the mean `−1/L` of `ρ`), and a simple pole at `s = 1`
(coefficient `c₃` of the paper). -/
noncomputable def tildeD11 (N : ℕ) (s : ℂ) : ℂ :=
  -((1 : ℂ) / (logN N : ℂ)) / (s - 2) + (constC3 : ℂ) / (s - 1)

/-- `D̃_{1,1}` is meromorphic everywhere. -/
lemma tildeD11_meromorphic (N : ℕ) (s : ℂ) : MeromorphicAt (tildeD11 N) s := by
  unfold tildeD11
  fun_prop

/-- Lemma 18.4a, Type-I form: `D̃_{1,1}` is meromorphic at `s = 2` and at `s = 1`. -/
theorem tildeD11_pole_data (N : ℕ) :
    MeromorphicAt (tildeD11 N) 2 ∧ MeromorphicAt (tildeD11 N) 1 :=
  ⟨tildeD11_meromorphic N 2, tildeD11_meromorphic N 1⟩

/-- Residue of `D̃_{1,1}` at `s = 2` is `−1/L` (`L = log N`). -/
lemma tildeD11_residue_at_two (N : ℕ) :
    Filter.Tendsto (fun s : ℂ => (s - 2) * tildeD11 N s) (nhdsWithin 2 {(2 : ℂ)}ᶜ)
      (nhds (-((1 : ℂ) / (logN N : ℂ)))) := by
  have hEq : (fun s : ℂ => (s - 2) * tildeD11 N s)
      =ᶠ[nhdsWithin 2 {(2 : ℂ)}ᶜ]
      fun s : ℂ => -((1 : ℂ) / (logN N : ℂ)) + (s - 2) * ((constC3 : ℂ) / (s - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs2 : s - 2 ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
    unfold tildeD11
    field_simp
  have hlim : Filter.Tendsto
      (fun s : ℂ => -((1 : ℂ) / (logN N : ℂ)) + (s - 2) * ((constC3 : ℂ) / (s - 1)))
      (nhdsWithin 2 {(2 : ℂ)}ᶜ) (nhds (-((1 : ℂ) / (logN N : ℂ)))) := by
    have hcont : ContinuousAt (fun s : ℂ => (s - 2) * ((constC3 : ℂ) / (s - 1))) 2 := by
      apply ContinuousAt.mul (by fun_prop)
      apply ContinuousAt.div continuousAt_const
      · fun_prop
      · norm_num
    have hwl : nhdsWithin (2:ℂ) {(2:ℂ)}ᶜ ≤ nhds (2:ℂ) := nhdsWithin_le_nhds
    have h0 : Filter.Tendsto (fun s : ℂ => (s - 2) * ((constC3 : ℂ) / (s - 1)))
        (nhdsWithin 2 {(2 : ℂ)}ᶜ) (nhds 0) := by
      have := hcont.tendsto.mono_left hwl
      simpa using this
    have hconst : Filter.Tendsto (fun _ : ℂ => -((1 : ℂ) / (logN N : ℂ)))
        (nhdsWithin 2 {(2 : ℂ)}ᶜ) (nhds (-((1 : ℂ) / (logN N : ℂ)))) := tendsto_const_nhds
    have hthis := hconst.add h0
    simpa using hthis
  exact hlim.congr' hEq.symm

/-- Residue of `D̃_{1,1}` at `s = 1` is `c₃` (`constC3`). -/
lemma tildeD11_residue_at_one (N : ℕ) :
    Filter.Tendsto (fun s : ℂ => (s - 1) * tildeD11 N s) (nhdsWithin 1 {(1 : ℂ)}ᶜ)
      (nhds (constC3 : ℂ)) := by
  have hEq : (fun s : ℂ => (s - 1) * tildeD11 N s)
      =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ]
      fun s : ℂ => (constC3 : ℂ) + (s - 1) * (-((1 : ℂ) / (logN N : ℂ)) / (s - 2)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
    unfold tildeD11
    field_simp
    ring
  have hlim : Filter.Tendsto
      (fun s : ℂ => (constC3 : ℂ) + (s - 1) * (-((1 : ℂ) / (logN N : ℂ)) / (s - 2)))
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (constC3 : ℂ)) := by
    have hcont : ContinuousAt (fun s : ℂ => (s - 1) * (-((1 : ℂ) / (logN N : ℂ)) / (s - 2))) 1 := by
      apply ContinuousAt.mul (by fun_prop)
      apply ContinuousAt.div continuousAt_const
      · fun_prop
      · norm_num
    have hwl : nhdsWithin (1:ℂ) {(1:ℂ)}ᶜ ≤ nhds (1:ℂ) := nhdsWithin_le_nhds
    have h0 : Filter.Tendsto (fun s : ℂ => (s - 1) * (-((1 : ℂ) / (logN N : ℂ)) / (s - 2)))
        (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 0) := by
      have := hcont.tendsto.mono_left hwl
      simpa using this
    have hconst : Filter.Tendsto (fun _ : ℂ => (constC3 : ℂ))
        (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (constC3 : ℂ)) := tendsto_const_nhds
    have hthis := hconst.add h0
    simpa using hthis
  exact hlim.congr' hEq.symm

/-- **Type-I mean-pole cancellation at `s = 2`.** The residue `−1/L` of `D̃_{1,1}` at `s = 2`
multiplied by `Φ(2)` (where `‖Φ(2)‖ ≤ 9N/P`, Lemma 18.7a) contributes only `o(N/L)` — the
quantitative cancellation of the mean pole of `§15.3` Step 3. -/
theorem residue_cancellation_11_at_two :
    Filter.Tendsto (fun N : ℕ =>
        ‖(-((1 : ℂ) / (logN N : ℂ))) * residuePhi N 2‖ / ((N : ℝ) / logN N))
      Filter.atTop (nhds 0) := by
  have hg : Filter.Tendsto (fun N : ℕ => 9 / paramP N) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_paramP_zero.const_mul 9
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [Goldbach.EvenMoment.eventually_paramP_pow4_le',
    eventually_gt_atTop 4, eventually_ge_atTop 3] with N hP4 hN4 hN3
  have hN1 : 1 ≤ N := by omega
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hden : (0:ℝ) < (N:ℝ) / logN N := by positivity
  have hcoef : ‖(-((1 : ℂ) / (logN N : ℂ)))‖ = 1 / logN N := by
    rw [norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
  have hPhi := residuePhi_two_norm_le N hN1 hP4 hN4
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden.le)]
  calc ‖(-((1 : ℂ) / (logN N : ℂ))) * residuePhi N 2‖ / ((N:ℝ) / logN N)
      = ‖(-((1 : ℂ) / (logN N : ℂ)))‖ * ‖residuePhi N 2‖ / ((N:ℝ) / logN N) := by
        rw [norm_mul]
    _ = (1 / logN N) * ‖residuePhi N 2‖ / ((N:ℝ) / logN N) := by rw [hcoef]
    _ ≤ (1 / logN N) * (9 * (N:ℝ) / paramP N) / ((N:ℝ) / logN N) := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_mul_of_nonneg_left hPhi (by positivity)
    _ = 9 / paramP N := by
        have hNposR : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hPpos : (0:ℝ) < paramP N := paramP_pos N
        field_simp

/-! ## Step 2 in product form: `F₁(t)E₁(t)` -/

/-- Explicit `E₁` Taylor remainder:
`‖E₁(t) − Σ_{j≤J}(−t)^j/j!·E₁(−j)‖ ≤ (1/J! + 1)·N^{J+2}·t^{J+1}` for `t > 0`, `N ≥ 2`. -/
lemma E1t_remainder_bound (N J : ℕ) (t : ℝ) (hN : 1 < N) (ht : 0 < t) :
    ‖E1t N t - (∑ j ∈ Finset.range (J + 1),
        (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))‖
      ≤ (1 / (Nat.factorial J : ℝ) + 1) * (N:ℝ) ^ (J + 2) * t ^ (J + 1) := by
  have hfac : (0:ℝ) < (Nat.factorial J : ℝ) := by positivity
  rw [E1t_sub_moments]
  calc ‖∑ n ∈ Finset.Icc 1 N, rhoWeight N n * (expNegRem J ((n : ℝ) * t) : ℂ)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖rhoWeight N n * (expNegRem J ((n : ℝ) * t) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, 1 * |expNegRem J ((n : ℝ) * t)| := by
        apply Finset.sum_le_sum
        intro n hn
        rw [norm_mul, norm_expNegRem_complex]
        have hn1 : (1:ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
        have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hw : ‖rhoWeight N n‖ ≤ 1 := by
          rw [rhoWeight_eq, Complex.norm_real, Real.norm_eq_abs]
          split_ifs with hp
          · exact abs_weight_le_one N n hn1 hnN hN
          · simp
        exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ((n:ℝ)*t)^(J+1) / (Nat.factorial J : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [one_mul]
        have hn1 : (0:ℝ) ≤ (n:ℝ) := by positivity
        exact expNegRem_abs_le J ((n:ℝ)*t) (mul_nonneg hn1 (le_of_lt ht))
    _ = t^(J+1) * (∑ n ∈ Finset.Icc 1 N, (n:ℝ)^(J+1) / (Nat.factorial J : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [mul_pow]
        ring
    _ ≤ t^(J+1) * ((1 / (Nat.factorial J : ℝ)) * (N:ℝ) ^ (J+2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h2 : (∑ n ∈ Finset.Icc 1 N, (n:ℝ)^(J+1) / (Nat.factorial J : ℝ))
            = (1 / (Nat.factorial J : ℝ)) * (∑ n ∈ Finset.Icc 1 N, (n:ℝ)^(J+1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          field_simp
        rw [h2]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (∑ n ∈ Finset.Icc 1 N, (n:ℝ)^(J+1))
            ≤ ∑ n ∈ Finset.Icc 1 N, (N:ℝ)^(J+1) := by
              apply Finset.sum_le_sum
              intro n hn
              have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
              have hcast : ((n:ℝ)) ^ (J+1) ≤ ((N:ℝ)) ^ (J+1) := by
                apply pow_le_pow_left₀ (by positivity)
                exact_mod_cast hnN
              exact hcast
          _ = (N:ℝ) * (N:ℝ)^(J+1) := by
              rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
              have hcard : (N + 1 - 1 : ℕ) = N := by omega
              rw [hcard]
          _ = (N:ℝ) ^ (J+2) := by ring
    _ = (1 / (Nat.factorial J : ℝ)) * (N:ℝ) ^ (J+2) * t^(J+1) := by ring
    _ ≤ (1 / (Nat.factorial J : ℝ) + 1) * (N:ℝ) ^ (J + 2) * t ^ (J + 1) := by
        have h3 : (0:ℝ) ≤ (N:ℝ) ^ (J+2) * t^(J+1) := by positivity
        nlinarith [h3, hfac.le]

/-! ## Product form of Step 2, with the explicit `1/J!` Taylor coefficient -/

/-- Error bound for the product `F₁(t)E₁(t)` (exact form, keeping the `1/J!` coefficient of the
`E₁` Taylor remainder). -/
lemma L1t_mul_E1t_error_bound (X₁ : ℝ) (J N : ℕ) (t : ℝ)
    (hEnv : |L1tR N t - 1 / (Real.exp t - 1)| ≤ L1tErrorEnv X₁ N t)
    (hN1 : 1 < N) (ht0 : 0 < t) (htle : t ≤ 1) :
    ‖L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))‖
      ≤ 2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hrem := E1t_remainder_bound N J t hN1 ht0
  set m : ℝ := 1 / (Real.exp t - 1) with hmdef
  set errL : ℝ := L1tR N t - m with herrL
  have hL1cast : L1t N t = ((m + errL : ℝ) : ℂ) := by
    rw [L1t_eq_ofReal_L1tR, herrL, hmdef]
    push_cast
    ring
  have he1 : ‖errL‖ ≤ L1tErrorEnv X₁ N t := by
    rw [Real.norm_eq_abs, herrL, hmdef]
    exact hEnv
  have hE1le : ‖E1t N t‖ ≤ 2 / t := by
    have h1 : ‖E1t N t‖ ≤ 1 / (1 - Real.exp (-t)) := E1t_norm_bound N t ht0 hN1
    have h2 : t / 2 ≤ 1 - Real.exp (-t) := one_sub_exp_neg_ge_half t ht0 htle
    have h3 : (0:ℝ) < 1 - Real.exp (-t) := by linarith
    have h4 : 1 / (1 - Real.exp (-t)) ≤ 2 / t := by
      rw [div_le_div_iff₀ h3 ht0]
      nlinarith
    linarith
  have hmle : (0:ℝ) ≤ m := by
    have h : 0 < Real.exp t - 1 := by
      have h' := Real.add_one_le_exp t
      linarith
    exact le_of_lt (one_div_pos.mpr h)
  have hm_bound : m ≤ 1 / t := by
    have h1 : t ≤ Real.exp t - 1 := by
      have h' := Real.add_one_le_exp t
      linarith
    rw [hmdef]
    exact div_le_div_of_nonneg_left (by norm_num) ht0 h1
  have hV1' : (1:ℝ) ≤ vaughanU N := by
    unfold vaughanU
    exact Real.one_le_sqrt.mpr (by simpa [paramP] using paramP_ge_one N)
  have hlogV1 : (0:ℝ) ≤ 1 + Real.log (vaughanU N) := by
    have h : (0:ℝ) ≤ Real.log (vaughanU N) := Real.log_nonneg hV1'
    linarith
  have hlogN1 : (0:ℝ) ≤ Real.log (N:ℝ) + 1 := by
    have h : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    linarith
  have hcoef_nn : (0:ℝ) ≤ (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1 := by
    have h : (0:ℝ) ≤ (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) :=
      mul_nonneg hlogN1 hlogV1
    linarith
  have heta_nn : (0:ℝ) ≤ eta1Quant N := by unfold eta1Quant; positivity
  have hEnvnn : 0 ≤ L1tErrorEnv X₁ N t := by
    unfold L1tErrorEnv
    have h10 : 0 ≤ Real.log (1 / t) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ ht0]
      linarith
    have h11 : 0 ≤ Real.exp (-((N:ℝ) * t)) := (Real.exp_pos _).le
    have h12 : 0 ≤ min (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
          * (t * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2))
        (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1) * (4 / t)) := by
      apply le_min
      · exact mul_nonneg hcoef_nn (mul_nonneg (le_of_lt ht0) (by positivity))
      · exact mul_nonneg hcoef_nn (by positivity)
    have h13 : 0 ≤ (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
        * Real.exp (-((N:ℝ) * t)) := by
      apply mul_nonneg _ h11
      apply add_nonneg
      · exact mul_nonneg heta_nn (by positivity)
      · apply mul_nonneg (by positivity)
        have hN1' : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have h15 : (0:ℝ) ≤ Real.log ((N:ℝ) + 2) := Real.log_nonneg (by linarith)
        linarith
    have h18 : 0 ≤ 2 * eta1Quant N / t :=
      div_nonneg (by linarith [heta_nn]) (le_of_lt ht0)
    have h19 : 0 ≤ 144 * vaughanU N * (1 + Real.log (1 / t)) := by
      have h17 : 0 ≤ vaughanU N := le_of_lt (vaughanU_pos N)
      have hh := mul_nonneg (by positivity : (0:ℝ) ≤ 144 * vaughanU N)
        (by linarith : (0:ℝ) ≤ 1 + Real.log (1 / t))
      linarith [hh]
    have h20 : 0 ≤ Real.exp (-((N:ℝ) * t)) / t := div_nonneg h11 (le_of_lt ht0)
    linarith
  have hdecomp : L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))
      = (errL : ℂ) * E1t N t
        + (m : ℂ) * (E1t N t - (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))) := by
    rw [hL1cast, hmdef]
    push_cast
    ring
  have h1 : ‖(errL : ℂ) * E1t N t‖ = ‖errL‖ * ‖E1t N t‖ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖(m : ℂ) * (E1t N t - (∑ j ∈ Finset.range (J + 1),
        (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))‖
      = ‖(m : ℂ)‖ * ‖E1t N t - (∑ j ∈ Finset.range (J + 1),
        (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))‖ := norm_mul _ _
  have hmnorm : ‖(m : ℂ)‖ = m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmle]
  have h3 : ‖(errL : ℂ) * E1t N t‖ ≤ L1tErrorEnv X₁ N t * (2 / t) := by
    rw [h1]
    exact mul_le_mul he1 hE1le (norm_nonneg _) hEnvnn
  have h4 : ‖(m : ℂ) * (E1t N t - (∑ j ∈ Finset.range (J + 1),
        (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))‖
      ≤ (1 / t) * ((1 / (Nat.factorial J : ℝ) + 1) * (N:ℝ) ^ (J + 2) * t ^ (J + 1)) := by
    rw [h2, hmnorm]
    exact mul_le_mul hm_bound hrem (norm_nonneg _) (by positivity)
  rw [hdecomp]
  calc ‖(errL : ℂ) * E1t N t
        + (m : ℂ) * (E1t N t - (∑ j ∈ Finset.range (J + 1),
            (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))‖
      ≤ ‖(errL : ℂ) * E1t N t‖
        + ‖(m : ℂ) * (E1t N t - (∑ j ∈ Finset.range (J + 1),
            (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))‖ := norm_add_le _ _
    _ ≤ L1tErrorEnv X₁ N t * (2 / t)
        + (1 / t) * ((1 / (Nat.factorial J : ℝ) + 1) * (N:ℝ) ^ (J + 2) * t ^ (J + 1)) := by
        linarith [h3, h4]
    _ = 2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t) := by
        field_simp

/-- **`§15.3` Step 2 in product form**, with the explicit `1/J!` Taylor coefficient: for every `J`
and every `t ∈ [1/N, 1]`,
`‖F₁(t)E₁(t) − (1/(e^t−1))·Σ_{j≤J}(−t)^j/j!·E₁(−j)‖ ≤ 2·env/t + (1/J!+1)·N^{J+2}t^J`. -/
theorem exists_L1t_mul_E1t_asymptotic (J : ℕ) :
    ∃ X₁ : ℝ, 1 ≤ X₁ ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ t : ℝ,
      1 / (N : ℝ) ≤ t → t ≤ 1 →
      ‖L1t N t * E1t N t
          - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
            * (∑ j ∈ Finset.range (J + 1),
                (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))‖
        ≤ 2 * (L1tErrorEnv X₁ N t / t)
          + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t) := by
  rcases exists_L1tR_abel_asymptotic with ⟨X₁, hX₁1, hEnv⟩
  refine ⟨X₁, hX₁1, ?_⟩
  filter_upwards [hEnv, eventually_ge_atTop 3] with N hEnvN hN3
  intro t htge htle
  have ht0 : 0 < t :=
    lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / (N:ℝ)) htge
  have hN1 : 1 < N := by omega
  exact L1t_mul_E1t_error_bound X₁ J N t (hEnvN t htge htle) hN1 ht0 htle

/-! ## Residue cancellation of the `s = 1` pole of `D̃_{1,1}` -/

/-- **Type-I residue cancellation at `s = 1`.** The residue `c₃` of `D̃_{1,1}` at `s = 1` multiplied
by `Φ(1)` (which tends to `0`, Lemma 18.7a) contributes `o(N/L)`. -/
theorem residue_cancellation_11_at_one :
    Filter.Tendsto (fun N : ℕ =>
        ‖(constC3 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / logN N))
      Filter.atTop (nhds 0) := by
  have hnum : Filter.Tendsto (fun N : ℕ => ‖(constC3 : ℂ) * residuePhi N 1‖)
      Filter.atTop (nhds 0) := by
    have h := (residuePhi_tendsto_zero.const_mul (constC3 : ℂ)).norm
    simpa using h
  refine squeeze_zero_norm' ?_ hnum
  filter_upwards [eventually_ge_atTop 3] with N hN3
  have hLpos : 0 < logN N := logN_pos N (by omega)
  have hden : (1:ℝ) ≤ (N:ℝ) / logN N := by
    rw [le_div_iff₀ hLpos]
    have h3 : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h4 : logN N ≤ (N:ℝ) := by
      unfold logN
      have h5 : Real.log (N:ℝ) ≤ (N:ℝ) - 1 := Real.log_le_sub_one_of_pos h3
      linarith
    linarith
  have hdenpos : (0:ℝ) < (N:ℝ) / logN N := by
    apply div_pos
    · exact_mod_cast (by omega : 0 < N)
    · exact hLpos
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hdenpos.le)]
  exact div_le_self (norm_nonneg _) hden

/-- **`§15.3` Step 3 (positive poles).** Both positive poles of `D̃_{1,1}` cancel quantitatively:
the total residue contribution at `s = 2` and `s = 1` is `o(N/L)`. -/
theorem residue_cancellation_11_positive_poles :
    Filter.Tendsto (fun N : ℕ =>
        (‖(-((1 : ℂ) / (logN N : ℂ))) * residuePhi N 2‖
          + ‖(constC3 : ℂ) * residuePhi N 1‖) / ((N : ℝ) / logN N))
      Filter.atTop (nhds 0) := by
  have h := residue_cancellation_11_at_two.add residue_cancellation_11_at_one
  simpa [add_div] using h
