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
open MeasureTheory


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

/-! ## Elementary Mellin-interval integrals for the Type-I difference term

For `a ∈ (0, 1]` these give the `N`-scalings (`a = 1/N`) of the integrals
`∫_a^1 t^{σ−2}`, `∫_a^1 t^{σ−3}`, and the monotone comparisons with `e^{−Nt}` and `log(1/t)`
that control the explicit envelope `L1tErrorEnv`. -/

/-- `∫_a^1 t^r dt ≤ 1/(r+1)` for `a > 0` and `r > −1`. -/
lemma integral_rpow_le_one_div (a r : ℝ) (ha : 0 < a) (hr : -1 < r) :
    ∫ t in a..1, t ^ r ≤ 1 / (r + 1) := by
  have hpos : (0:ℝ) < r + 1 := by linarith
  rw [integral_rpow (Or.inl hr)]
  have h1 : (1:ℝ) ^ (r + 1) = 1 := Real.one_rpow _
  rw [h1]
  have hap : 0 ≤ a ^ (r + 1) := Real.rpow_nonneg (le_of_lt ha) _
  rw [div_le_iff₀ hpos]
  have h : 1 / (r + 1) * (r + 1) = 1 := by field_simp
  linarith

/-- `∫_a^1 t^r dt ≤ a^(r+1)/(−(r+1))` for `0 < a ≤ 1` and `r < −1`
(in particular `∫_{1/N}^1 t^{σ−3} ≤ (1/N)^{σ−2}/(2−σ)` for `σ < 2`). -/
lemma integral_rpow_neg_le (a r : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hr : r < -1) :
    ∫ t in a..1, t ^ r ≤ a ^ (r + 1) / (-(r + 1)) := by
  have hne : r ≠ -1 := by linarith
  have hzero : (0:ℝ) ∉ Set.uIcc a 1 := by
    intro hmem
    rw [Set.uIcc_of_le ha1, Set.mem_Icc] at hmem
    linarith [hmem.1]
  rw [integral_rpow (Or.inr ⟨hne, hzero⟩)]
  have h1 : (1:ℝ) ^ (r + 1) = 1 := Real.one_rpow _
  rw [h1]
  set A : ℝ := a ^ (r + 1) with hAdef
  have hApos : 0 < A := Real.rpow_pos_of_pos ha _
  have hneg : r + 1 < 0 := by linarith
  have key : A / (-(r + 1)) = (1 - A) / (r + 1) - 1 / (r + 1) := by
    rw [hAdef]
    have h1' : r + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [key]
  have hpos : (0:ℝ) < -(r + 1) := by linarith
  have h3 : (1:ℝ) / (r + 1) = -(1 / (-(r + 1))) := by
    field_simp
  rw [h3]
  linarith [one_div_pos.mpr hpos]

/-- `∫_{1/N}^1 t^r e^{−Nt} dt ≤ ∫_{1/N}^1 t^r dt` for `N ≥ 1` and any real `r`. -/
lemma integral_rpow_mul_exp_neg_le (N : ℕ) (r : ℝ) (hN : 1 ≤ N) :
    ∫ t in (1/(N:ℝ))..1, t ^ r * Real.exp (-((N:ℝ) * t))
      ≤ ∫ t in (1/(N:ℝ))..1, t ^ r := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : (0:ℝ) < 1/(N:ℝ) := by positivity
  have ha1 : (1/(N:ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hN
  have hmem : ∀ x ∈ Set.uIcc (1/(N:ℝ)) 1, (0:ℝ) < x := by
    intro x hx
    rw [Set.uIcc_of_le ha1, Set.mem_Icc] at hx
    exact lt_of_lt_of_le ha hx.1
  have hcont1 : ContinuousOn (fun t : ℝ => t ^ r * Real.exp (-((N:ℝ) * t)))
      (Set.uIcc (1/(N:ℝ)) 1) := by
    apply ContinuousOn.mul
    · exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (ne_of_gt (hmem x hx)))
    · fun_prop
  have hcont2 : ContinuousOn (fun t : ℝ => t ^ r) (Set.uIcc (1/(N:ℝ)) 1) :=
    ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (ne_of_gt (hmem x hx)))
  refine intervalIntegral.integral_mono_on ha1 (hcont1.intervalIntegrable)
    (hcont2.intervalIntegrable) ?_
  intro x hx
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le ha hx.1
  have hrp : (0:ℝ) ≤ x ^ r := Real.rpow_nonneg hx0.le _
  have hexp : Real.exp (-((N:ℝ) * x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hN0 : (0:ℝ) ≤ (N:ℝ) := by positivity
    nlinarith [hx0, hN0]
  nlinarith [hrp, hexp]

/-- `∫_{1/N}^1 t^{σ−2}(1 + log(1/t)) dt ≤ (1 + log N)/(σ−1)` for `1 < σ`, `N ≥ 1`. -/
lemma integral_rpow_mul_log_le (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : 1 < σ) :
    ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) * (1 + Real.log (1 / t))
      ≤ (1 + Real.log (N:ℝ)) / (σ - 1) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : (0:ℝ) < 1/(N:ℝ) := by positivity
  have ha1 : (1/(N:ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hN
  have hmem : ∀ x ∈ Set.uIcc (1/(N:ℝ)) 1, (0:ℝ) < x := by
    intro x hx
    rw [Set.uIcc_of_le ha1, Set.mem_Icc] at hx
    exact lt_of_lt_of_le ha hx.1
  have hcont1 : ContinuousOn (fun t : ℝ => t ^ (σ - 2) * (1 + Real.log (1 / t)))
      (Set.uIcc (1/(N:ℝ)) 1) := by
    apply ContinuousOn.mul
    · exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (ne_of_gt (hmem x hx)))
    · apply ContinuousOn.add continuousOn_const
      apply ContinuousOn.log
      · apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro x hx
        exact ne_of_gt (hmem x hx)
      · intro x hx
        exact div_ne_zero one_ne_zero (ne_of_gt (hmem x hx))
  have hcont2 : ContinuousOn (fun t : ℝ => t ^ (σ - 2) * (1 + Real.log (N:ℝ)))
      (Set.uIcc (1/(N:ℝ)) 1) := by
    apply ContinuousOn.mul
    · exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (ne_of_gt (hmem x hx)))
    · fun_prop
  have hstep : ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) * (1 + Real.log (1 / t))
      ≤ ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) * (1 + Real.log (N:ℝ)) := by
    refine intervalIntegral.integral_mono_on ha1 (hcont1.intervalIntegrable)
      (hcont2.intervalIntegrable) ?_
    intro x hx
    have hx0 : (0:ℝ) < x := lt_of_lt_of_le ha hx.1
    have hxp : (0:ℝ) ≤ x ^ (σ - 2) := Real.rpow_nonneg hx0.le _
    have hlog : Real.log (1 / x) ≤ Real.log (N:ℝ) := by
      apply Real.log_le_log (div_pos one_pos hx0)
      rw [div_le_iff₀ hx0]
      have h1 : (1:ℝ) = (1/(N:ℝ)) * (N:ℝ) := by field_simp
      have h2 : (1/(N:ℝ)) * (N:ℝ) ≤ x * (N:ℝ) :=
        mul_le_mul_of_nonneg_right hx.1 hNpos.le
      linarith
    have hcoef : (1:ℝ) + Real.log (1 / x) ≤ 1 + Real.log (N:ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_left hcoef hxp
    linarith [hm]
  have hval : ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) * (1 + Real.log (N:ℝ))
      = (1 + Real.log (N:ℝ)) * ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) := by
    rw [show (fun t : ℝ => t ^ (σ - 2) * (1 + Real.log (N:ℝ)))
        = (fun t : ℝ => (1 + Real.log (N:ℝ)) * t ^ (σ - 2)) from by
          funext t; ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hval] at hstep
  have hmain : ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) ≤ 1 / (σ - 1) := by
    have h := integral_rpow_le_one_div (1/(N:ℝ)) (σ - 2) ha (by linarith)
    simpa [show σ - 2 + 1 = σ - 1 by ring] using h
  have hcoef : (0:ℝ) ≤ 1 + Real.log (N:ℝ) := by
    have h : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  calc ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) * (1 + Real.log (1 / t))
      ≤ (1 + Real.log (N:ℝ)) * ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) := hstep
    _ ≤ (1 + Real.log (N:ℝ)) * (1 / (σ - 1)) := by
        apply mul_le_mul_of_nonneg_left hmain hcoef
    _ = (1 + Real.log (N:ℝ)) / (σ - 1) := by ring

/-- `∫_{1/N}^1 t^{σ−3} dt ≤ (1/N)^{σ−2}/(2−σ)` for `σ < 2`, `N ≥ 1`. -/
lemma integral_rpow_sigma_sub_three_le (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : σ < 2) :
    ∫ t in (1/(N:ℝ))..1, t ^ (σ - 3) ≤ (1/(N:ℝ)) ^ (σ - 2) / (2 - σ) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : (0:ℝ) < 1/(N:ℝ) := by positivity
  have ha1 : (1/(N:ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hN
  have hr : σ - 3 < -1 := by linarith
  have := integral_rpow_neg_le (1/(N:ℝ)) (σ - 3) ha ha1 hr
  have hsimp : (σ - 3) + 1 = σ - 2 := by ring
  rw [hsimp] at this
  have hd : -(σ - 2) = 2 - σ := by ring
  rw [hd] at this
  exact this

/-- Pointwise majorant of `L1tErrorEnv`: replacing `min(C_E t n₀², C_E 4/t)` by its left branch. -/
lemma L1tErrorEnv_le_majorant (X₁ : ℝ) (N : ℕ) (t : ℝ) :
    L1tErrorEnv X₁ N t
      ≤ Real.exp (-((N:ℝ) * t)) / t
        + (2 * eta1Quant N / t + 144 * vaughanU N * (1 + Real.log (1 / t)))
        + (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
            * (t * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2))
        + (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
            * Real.exp (-((N:ℝ) * t)) := by
  unfold L1tErrorEnv
  have hmin : min (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
        * (t * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2))
      (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1) * (4 / t))
      ≤ ((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
          * (t * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2) := min_le_left _ _
  linarith [hmin]

/-- `∫_{1/N}^1 t^{σ−3} e^{−Nt} dt ≤ (1/N)^{σ−2}/(2−σ)` for `N ≥ 1` and `σ < 2`. -/
lemma integral_exp_env_le (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : σ < 2) :
    ∫ t in (1/(N:ℝ))..1, t ^ (σ - 3) * Real.exp (-((N:ℝ) * t))
      ≤ (1/(N:ℝ)) ^ (σ - 2) / (2 - σ) := by
  have hmul := integral_rpow_mul_exp_neg_le N (σ - 3) hN
  have hr := integral_rpow_sigma_sub_three_le N σ hN hσ
  have hmono : ∫ t in (1/(N:ℝ))..1, t ^ (σ - 3) * Real.exp (-((N:ℝ) * t))
      ≤ ∫ t in (1/(N:ℝ))..1, t ^ (σ - 3) := hmul
  linarith [hmono, hr]

/-- `∫_{1/N}^1 t^{σ−2} e^{−Nt} dt ≤ 1/(σ−1)` for `N ≥ 1` and `1 < σ`. -/
lemma integral_exp_env_sub_two_le (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : 1 < σ) :
    ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) * Real.exp (-((N:ℝ) * t))
      ≤ 1 / (σ - 1) := by
  have hmul := integral_rpow_mul_exp_neg_le N (σ - 2) hN
  have ha : (0:ℝ) < 1/(N:ℝ) := by
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hr : ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) ≤ 1 / (σ - 1) := by
    have h := integral_rpow_le_one_div (1/(N:ℝ)) (σ - 2) ha (by linarith)
    simpa [show σ - 2 + 1 = σ - 1 by ring] using h
  linarith [hmul, hr]

/-- `∫_{1/N}^1 t^σ dt ≤ 1/(σ+1)` for `N ≥ 1` and `σ > −1`. -/
lemma integral_rpow_sigma_le (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : -1 < σ) :
    ∫ t in (1/(N:ℝ))..1, t ^ σ ≤ 1 / (σ + 1) := by
  have ha : (0:ℝ) < 1/(N:ℝ) := by
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    positivity
  exact integral_rpow_le_one_div _ _ ha hσ

/-- `∫_{1/N}^1 t^{σ−1} · min(C_E t n₀², C_E 4/t²) dt ≤ C_E n₀²/(σ+1)`. -/
lemma integral_min_env_le (X₁ : ℝ) (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : -1 < σ) :
    ∫ t in (1/(N:ℝ))..1,
        t ^ (σ - 1) * min (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
            * (t * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2))
          (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1) * (4 / t))
      ≤ (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
            * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2) * (1 / (σ + 1)) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : (0:ℝ) < 1/(N:ℝ) := by positivity
  have ha1 : (1/(N:ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hN
  have hmem : ∀ x ∈ Set.uIcc (1/(N:ℝ)) 1, (0:ℝ) < x := by
    intro x hx
    rw [Set.uIcc_of_le ha1, Set.mem_Icc] at hx
    exact lt_of_lt_of_le ha hx.1
  set CE : ℝ := (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1 with hCE
  set n₀ : ℝ := (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2 with hn₀
  have hcont1 : ContinuousOn (fun t : ℝ =>
      t ^ (σ - 1) * min (CE * (t * n₀)) (CE * (4 / t))) (Set.uIcc (1/(N:ℝ)) 1) := by
    apply ContinuousOn.mul
    · exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (ne_of_gt (hmem x hx)))
    · apply ContinuousOn.inf
      · apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.mul (by fun_prop)
        exact continuousOn_const
      · apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro x hx
        exact ne_of_gt (hmem x hx)
  have hcont2 : ContinuousOn (fun t : ℝ => t ^ σ * (CE * n₀)) (Set.uIcc (1/(N:ℝ)) 1) := by
    apply ContinuousOn.mul
    · exact ContinuousOn.rpow_const (by fun_prop) (fun x hx => Or.inl (ne_of_gt (hmem x hx)))
    · fun_prop
  have hmono : ∫ t in (1/(N:ℝ))..1, t ^ (σ - 1) * min (CE * (t * n₀)) (CE * (4 / t))
      ≤ ∫ t in (1/(N:ℝ))..1, t ^ σ * (CE * n₀) := by
    refine intervalIntegral.integral_mono_on ha1 (hcont1.intervalIntegrable)
      (hcont2.intervalIntegrable) ?_
    intro x hx
    have hx0 : (0:ℝ) < x := lt_of_lt_of_le ha hx.1
    have hmin : min (CE * (x * n₀)) (CE * (4 / x)) ≤ CE * (x * n₀) := min_le_left _ _
    have hxp : (0:ℝ) ≤ x ^ (σ - 1) := Real.rpow_nonneg hx0.le _
    have hxσ : x ^ σ = x ^ (σ - 1) * x := by
      rw [show σ = (σ - 1) + 1 by ring, Real.rpow_add_one hx0.ne']
      ring
    rw [hxσ]
    nlinarith [hmin, hxp, hx0]
  have hval : ∫ t in (1/(N:ℝ))..1, t ^ σ * (CE * n₀)
      = (CE * n₀) * ∫ t in (1/(N:ℝ))..1, t ^ σ := by
    rw [show (fun t : ℝ => t ^ σ * (CE * n₀)) = (fun t : ℝ => (CE * n₀) * t ^ σ) from by
      funext t; ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hval] at hmono
  have hCE_nn : (0:ℝ) ≤ CE := by
    rw [hCE]
    have h1 : (0:ℝ) ≤ Real.log (N:ℝ) + 1 := by
      have h : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
      linarith
    have hV1 : (1:ℝ) ≤ vaughanU N := by
      unfold vaughanU
      exact Real.one_le_sqrt.mpr (by simpa [paramP] using paramP_ge_one N)
    have h2 : (0:ℝ) ≤ 1 + Real.log (vaughanU N) := by
      have h : (0:ℝ) ≤ Real.log (vaughanU N) := Real.log_nonneg hV1
      linarith
    nlinarith [mul_nonneg h1 h2]
  have hn₀_nn : (0:ℝ) ≤ n₀ := by
    rw [hn₀]; positivity
  have hfac_nn : (0:ℝ) ≤ CE * n₀ := mul_nonneg hCE_nn hn₀_nn
  have hmain := integral_rpow_sigma_le N σ hN hσ
  calc ∫ t in (1/(N:ℝ))..1, t ^ (σ - 1) * min (CE * (t * n₀)) (CE * (4 / t))
      ≤ (CE * n₀) * ∫ t in (1/(N:ℝ))..1, t ^ σ := hmono
    _ ≤ (CE * n₀) * (1 / (σ + 1)) := mul_le_mul_of_nonneg_left hmain hfac_nn

/-! ## Real-power identities and the pointwise Mellin majorant of `L1tErrorEnv` -/

/-- `t^(σ−1) * (X / t^2) = X * t^(σ−3)` for `t > 0`. -/
lemma rpow_mul_div_sq (σ t X : ℝ) (ht : 0 < t) :
    t ^ (σ - 1) * (X / t ^ 2) = X * t ^ (σ - 3) := by
  have h2 : (t:ℝ) ^ (2:ℕ) = t ^ (2:ℝ) := (Real.rpow_natCast t 2).symm
  have hdiv : t ^ (σ - 1) / t ^ 2 = t ^ (σ - 3) := by
    rw [h2, ← Real.rpow_sub ht (σ - 1) 2]
    congr 1
    ring
  have hstep : t ^ (σ - 1) * (X / t ^ 2) = X * (t ^ (σ - 1) / t ^ 2) := by
    field_simp
  rw [hstep, hdiv]

/-- `t^(σ−1) * (X / t) = X * t^(σ−2)` for `t > 0`. -/
lemma rpow_mul_div (σ t X : ℝ) (ht : 0 < t) :
    t ^ (σ - 1) * (X / t) = X * t ^ (σ - 2) := by
  have hdiv : t ^ (σ - 1) / t = t ^ (σ - 2) := by
    have h := Real.rpow_sub ht (σ - 1) 1
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have hstep : t ^ (σ - 1) * (X / t) = X * (t ^ (σ - 1) / t) := by
    field_simp
  rw [hstep, hdiv]

/-- `t^(σ−2) * t = t^(σ−1)` for `t > 0`. -/
lemma rpow_mul_self (σ t : ℝ) (ht : 0 < t) :
    t ^ (σ - 2) * t = t ^ (σ - 1) := by
  rw [show σ - 1 = (σ - 2) + 1 by ring, Real.rpow_add_one ht.ne']

/-- `t^a * t^b = t^(a+b)` for `t > 0`. -/
lemma rpow_mul_rpow (a b t : ℝ) (ht : 0 < t) :
    t ^ a * t ^ b = t ^ (a + b) := (Real.rpow_add ht a b).symm

/-- `t^(σ−1) * (X * t^(J+1) / t) = X * t^(σ+J−1)` for `t > 0`. -/
lemma rpow_mul_taylor (σ t X : ℝ) (J : ℕ) (ht : 0 < t) :
    t ^ (σ - 1) * (X * t ^ (J + 1) / t) = X * t ^ (σ + J - 1) := by
  have hJ : (t:ℝ) ^ (J + 1 : ℕ) = t ^ ((J:ℝ) + 1) := by
    rw [← Real.rpow_natCast t (J + 1)]
    congr 1
    push_cast
    ring
  have hdiv : t ^ (σ - 1) / t = t ^ (σ - 2) := by
    have h := Real.rpow_sub ht (σ - 1) 1
    rw [Real.rpow_one] at h
    rw [← h]
    congr 1
    ring
  have hcomm : t ^ (σ - 1) * (X * t ^ (J + 1) / t)
      = X * (t ^ (J + 1) * (t ^ (σ - 1) / t)) := by
    field_simp
  rw [hcomm, hdiv]
  have hsum : t ^ (J + 1) * t ^ (σ - 2) = t ^ ((J:ℝ) + 1 + (σ - 2)) := by
    rw [hJ, ← Real.rpow_add ht]
  rw [hsum]
  congr 1
  ring

/-- Pointwise Mellin majorant of the explicit Type-I error:
`t^{σ−1}·(2·L1tErrorEnv/t + c·N^{J+2}t^J)` is dominated by the six monomial pieces whose integrals are
bounded in r228–r229 (this is the pointwise half of the §15.3 Step-4 difference-term estimate). -/
lemma L1tErrorEnv_mellin_pointwise_majorant (X₁ : ℝ) (N J : ℕ) (σ t : ℝ) (ht0 : 0 < t) :
    t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t))
      ≤ 2 * (Real.exp (-((N:ℝ) * t)) * t ^ (σ - 3))
        + 4 * eta1Quant N * t ^ (σ - 3)
        + 288 * (vaughanU N * (1 + Real.log (1 / t)) * t ^ (σ - 2))
        + 2 * ((((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2) * t ^ (σ - 1))
        + 2 * ((eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
              * Real.exp (-((N:ℝ) * t)) * t ^ (σ - 2))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (σ + J - 1)) := by
  set η := eta1Quant N with hη
  set V := vaughanU N with hV
  set CE : ℝ := (Real.log (N:ℝ) + 1) * (1 + Real.log V) + 1 with hCE
  set hnn : ℝ := (((⌈X₁ * V⌉₊ : ℕ) : ℝ)) ^ 2 with hh
  set b : ℝ := η * (N:ℝ) + 12 * V * (1 + Real.log ((N:ℝ) + 2)) with hb
  set c : ℝ := 1 / (Nat.factorial J : ℝ) + 1 with hc
  have hM : L1tErrorEnv X₁ N t
      ≤ Real.exp (-((N:ℝ)*t))/t + (2*η/t + 144*V*(1 + Real.log (1/t))) + CE*(t*hnn)
        + b*Real.exp (-((N:ℝ)*t)) := by
    rw [hη, hV, hCE, hh, hb]
    exact L1tErrorEnv_le_majorant X₁ N t
  have hdiv : L1tErrorEnv X₁ N t / t
      ≤ (Real.exp (-((N:ℝ)*t))/t + (2*η/t + 144*V*(1 + Real.log (1/t))) + CE*(t*hnn)
        + b*Real.exp (-((N:ℝ)*t))) / t :=
    div_le_div_of_nonneg_right hM ht0.le
  have hM2 : (Real.exp (-((N:ℝ)*t))/t + (2*η/t + 144*V*(1 + Real.log (1/t))) + CE*(t*hnn)
        + b*Real.exp (-((N:ℝ)*t))) / t
      = Real.exp (-((N:ℝ)*t))/t^2 + (2*η/t^2 + 144*V*(1 + Real.log (1/t))/t) + CE*hnn
        + b*Real.exp (-((N:ℝ)*t))/t := by
    field_simp
  have hkey : 2 * (L1tErrorEnv X₁ N t / t) + c * ((N:ℝ)^(J+2) * t^(J+1) / t)
      ≤ 2 * (Real.exp (-((N:ℝ)*t))/t^2 + (2*η/t^2 + 144*V*(1 + Real.log (1/t))/t) + CE*hnn
            + b*Real.exp (-((N:ℝ)*t))/t)
        + c * ((N:ℝ)^(J+2) * t^(J+1) / t) := by
    have h2 : 2 * (L1tErrorEnv X₁ N t / t)
        ≤ 2 * (Real.exp (-((N:ℝ)*t))/t^2 + (2*η/t^2 + 144*V*(1 + Real.log (1/t))/t) + CE*hnn
            + b*Real.exp (-((N:ℝ)*t))/t) := by
      rw [← hM2]
      exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
    linarith [h2]
  have hmul := mul_le_mul_of_nonneg_left hkey (Real.rpow_pos_of_pos ht0 (σ - 1)).le
  have e1 : t ^ (σ - 1) * ((2 * Real.exp (-((N:ℝ)*t))) / t ^ 2)
      = (2 * Real.exp (-((N:ℝ)*t))) * t ^ (σ - 3) :=
    rpow_mul_div_sq σ t (2 * Real.exp (-((N:ℝ)*t))) ht0
  have e2 : t ^ (σ - 1) * ((4 * η) / t ^ 2) = (4 * η) * t ^ (σ - 3) :=
    rpow_mul_div_sq σ t (4 * η) ht0
  have e3 : t ^ (σ - 1) * ((288 * (V * (1 + Real.log (1/t)))) / t)
      = (288 * (V * (1 + Real.log (1/t)))) * t ^ (σ - 2) :=
    rpow_mul_div σ t (288 * (V * (1 + Real.log (1/t)))) ht0
  have e4 : t ^ (σ - 1) * (2 * (CE * hnn)) = (2 * (CE * hnn)) * t ^ (σ - 1) := by ring
  have e5 : t ^ (σ - 1) * ((2 * (b * Real.exp (-((N:ℝ)*t)))) / t)
      = (2 * (b * Real.exp (-((N:ℝ)*t)))) * t ^ (σ - 2) :=
    rpow_mul_div σ t (2 * (b * Real.exp (-((N:ℝ)*t)))) ht0
  have e6 : t ^ (σ - 1) * ((c * (N:ℝ)^(J+2)) * t ^ (J+1) / t)
      = (c * (N:ℝ)^(J+2)) * t ^ (σ + J - 1) :=
    rpow_mul_taylor σ t (c * (N:ℝ)^(J+2)) J ht0
  calc t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + c * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t))
      ≤ t ^ (σ - 1) * (2 * (Real.exp (-((N:ℝ)*t))/t^2
            + (2*η/t^2 + 144*V*(1 + Real.log (1/t))/t) + CE*hnn
            + b*Real.exp (-((N:ℝ)*t))/t)
          + c * ((N:ℝ)^(J+2) * t^(J+1) / t)) := hmul
    _ = t ^ (σ - 1) * ((2 * Real.exp (-((N:ℝ)*t))) / t ^ 2)
          + t ^ (σ - 1) * ((4 * η) / t ^ 2)
          + t ^ (σ - 1) * ((288 * (V * (1 + Real.log (1/t)))) / t)
          + t ^ (σ - 1) * (2 * (CE * hnn))
          + t ^ (σ - 1) * ((2 * (b * Real.exp (-((N:ℝ)*t)))) / t)
          + t ^ (σ - 1) * ((c * (N:ℝ)^(J+2)) * t ^ (J+1) / t) := by ring
    _ = (2 * Real.exp (-((N:ℝ)*t))) * t ^ (σ - 3)
          + (4 * η) * t ^ (σ - 3)
          + (288 * (V * (1 + Real.log (1/t)))) * t ^ (σ - 2)
          + (2 * (CE * hnn)) * t ^ (σ - 1)
          + (2 * (b * Real.exp (-((N:ℝ)*t)))) * t ^ (σ - 2)
          + (c * (N:ℝ)^(J+2)) * t ^ (σ + J - 1) := by
        rw [e1, e2, e3, e4, e5, e6]
    _ = 2 * (Real.exp (-((N:ℝ) * t)) * t ^ (σ - 3))
        + 4 * eta1Quant N * t ^ (σ - 3)
        + 288 * (vaughanU N * (1 + Real.log (1 / t)) * t ^ (σ - 2))
        + 2 * ((((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2) * t ^ (σ - 1))
        + 2 * ((eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
              * Real.exp (-((N:ℝ) * t)) * t ^ (σ - 2))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (σ + J - 1)) := by
        rw [hη, hV, hCE, hh, hb, hc]
        ring

/-! ## Continuity helpers on `Icc a 1` (`0 < a ≤ 1`) -/

lemma continuousOn_pos_of_mem_uIcc {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∀ x ∈ Set.uIcc a 1, (0:ℝ) < x := by
  intro x hx
  rw [Set.uIcc_of_le ha1, Set.mem_Icc] at hx
  exact lt_of_lt_of_le ha hx.1

lemma continuousOn_const_mul_rpow (c r a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ContinuousOn (fun t : ℝ => c * t ^ r) (Set.uIcc a 1) := by
  apply ContinuousOn.mul continuousOn_const
  exact ContinuousOn.rpow_const (by fun_prop)
    (fun x hx => Or.inl (ne_of_gt (continuousOn_pos_of_mem_uIcc ha ha1 x hx)))

lemma continuousOn_const_mul_exp_mul_rpow (c r a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ContinuousOn (fun t : ℝ => c * (Real.exp (-((N:ℝ) * t)) * t ^ r)) (Set.uIcc a 1) := by
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.mul (by fun_prop)
  exact ContinuousOn.rpow_const (by fun_prop)
    (fun x hx => Or.inl (ne_of_gt (continuousOn_pos_of_mem_uIcc ha ha1 x hx)))

lemma continuousOn_const_mul_log_mul_rpow (c r a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ContinuousOn (fun t : ℝ => c * ((1 + Real.log (1 / t)) * t ^ r)) (Set.uIcc a 1) := by
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.mul ?_ ?_
  · apply ContinuousOn.add continuousOn_const
    apply ContinuousOn.log
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      exact ne_of_gt (continuousOn_pos_of_mem_uIcc ha ha1 x hx)
    · intro x hx
      exact div_ne_zero one_ne_zero (ne_of_gt (continuousOn_pos_of_mem_uIcc ha ha1 x hx))
  · exact ContinuousOn.rpow_const (by fun_prop)
      (fun x hx => Or.inl (ne_of_gt (continuousOn_pos_of_mem_uIcc ha ha1 x hx)))

/-- The six-term monomial majorant of the Type-I Mellin error (right-hand side of r231). -/
noncomputable def L1tErrorMellinMajorant (X₁ : ℝ) (N J : ℕ) (σ t : ℝ) : ℝ :=
  2 * (Real.exp (-((N:ℝ) * t)) * t ^ (σ - 3))
    + 4 * eta1Quant N * t ^ (σ - 3)
    + 288 * (vaughanU N * (1 + Real.log (1 / t)) * t ^ (σ - 2))
    + 2 * ((((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
          * ((((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2)) * t ^ (σ - 1))
    + 2 * ((eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
          * Real.exp (-((N:ℝ) * t)) * t ^ (σ - 2))
    + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (σ + J - 1))

/-- Restatement of the r231 pointwise majorant in terms of `L1tErrorMellinMajorant`. -/
lemma L1tErrorEnv_mellin_pointwise_majorant' (X₁ : ℝ) (N J : ℕ) (σ t : ℝ) (ht0 : 0 < t) :
    t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t))
      ≤ L1tErrorMellinMajorant X₁ N J σ t := by
  unfold L1tErrorMellinMajorant
  exact L1tErrorEnv_mellin_pointwise_majorant X₁ N J σ t ht0

/-- `L1tErrorMellinMajorant` is continuous on `Icc (1/N) 1`. -/
lemma L1tErrorMellinMajorant_continuousOn (X₁ : ℝ) (N J : ℕ) (σ : ℝ)
    (hN : 1 ≤ N) : ContinuousOn (fun t : ℝ => L1tErrorMellinMajorant X₁ N J σ t)
      (Set.uIcc (1/(N:ℝ)) 1) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : (0:ℝ) < 1/(N:ℝ) := by positivity
  have ha1 : (1/(N:ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hN
  set η := eta1Quant N with hη
  set V := vaughanU N with hV
  set CE : ℝ := (Real.log (N:ℝ) + 1) * (1 + Real.log V) + 1 with hCE
  set hnn : ℝ := ((((⌈X₁ * V⌉₊ : ℕ) : ℝ))) ^ 2 with hh
  set b : ℝ := η * (N:ℝ) + 12 * V * (1 + Real.log ((N:ℝ) + 2)) with hb
  set c : ℝ := 1 / (Nat.factorial J : ℝ) + 1 with hc
  have hfun : (fun t : ℝ => L1tErrorMellinMajorant X₁ N J σ t)
      = fun t : ℝ => 2 * (Real.exp (-((N:ℝ) * t)) * t ^ (σ - 3))
          + 4 * η * t ^ (σ - 3)
          + 288 * (V * (1 + Real.log (1 / t)) * t ^ (σ - 2))
          + 2 * (CE * hnn) * t ^ (σ - 1)
          + 2 * (b * Real.exp (-((N:ℝ) * t))) * t ^ (σ - 2)
          + c * (N:ℝ) ^ (J + 2) * t ^ (σ + J - 1) := by
    funext t
    unfold L1tErrorMellinMajorant
    rw [hη, hV, hCE, hh, hb, hc]
    ring
  rw [hfun]
  have h1 : ContinuousOn (fun t : ℝ => 2 * (Real.exp (-((N:ℝ) * t)) * t ^ (σ - 3)))
      (Set.uIcc (1/(N:ℝ)) 1) :=
    continuousOn_const_mul_exp_mul_rpow 2 (σ - 3) (1/(N:ℝ)) N ha ha1
  have h2 : ContinuousOn (fun t : ℝ => 4 * η * t ^ (σ - 3))
      (Set.uIcc (1/(N:ℝ)) 1) :=
    continuousOn_const_mul_rpow (4 * η) (σ - 3) (1/(N:ℝ)) ha ha1
  have h3 : ContinuousOn (fun t : ℝ => 288 * (V * (1 + Real.log (1 / t)) * t ^ (σ - 2)))
      (Set.uIcc (1/(N:ℝ)) 1) := by
    have h := continuousOn_const_mul_log_mul_rpow (288 * V) (σ - 2) (1/(N:ℝ)) ha ha1
    refine h.congr ?_
    intro t _
    ring
  have h4 : ContinuousOn (fun t : ℝ => 2 * (CE * hnn) * t ^ (σ - 1))
      (Set.uIcc (1/(N:ℝ)) 1) :=
    continuousOn_const_mul_rpow (2 * (CE * hnn)) (σ - 1) (1/(N:ℝ)) ha ha1
  have h5 : ContinuousOn (fun t : ℝ => 2 * (b * Real.exp (-((N:ℝ) * t))) * t ^ (σ - 2))
      (Set.uIcc (1/(N:ℝ)) 1) := by
    have h := continuousOn_const_mul_exp_mul_rpow (2 * b) (σ - 2) (1/(N:ℝ)) N ha ha1
    refine h.congr ?_
    intro t _
    ring
  have h6 : ContinuousOn (fun t : ℝ => c * (N:ℝ) ^ (J + 2) * t ^ (σ + J - 1))
      (Set.uIcc (1/(N:ℝ)) 1) :=
    continuousOn_const_mul_rpow (c * ((N:ℝ) ^ (J + 2))) (σ + J - 1) (1/(N:ℝ)) ha ha1
  have hsum := ((((h1.add h2).add h3).add h4).add h5).add h6
  exact hsum.congr (fun t _ => by simp only [Pi.add_apply])

/-! ## Integral bounds for the monomial pieces of the Type-I Mellin majorant -/

/-- `∫_{1/N}^1 e^{−Nt}t^{σ−3} ≤ (1/N)^{σ−2}/(2−σ)`. -/
lemma integral_piece_exp3_le (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : σ < 2) :
    ∫ t in (1/(N:ℝ))..1, Real.exp (-((N:ℝ)*t)) * t ^ (σ - 3)
      ≤ (1/(N:ℝ)) ^ (σ - 2) / (2 - σ) := by
  have h := integral_exp_env_le N σ hN hσ
  rw [show (fun t : ℝ => Real.exp (-((N:ℝ)*t)) * t ^ (σ - 3))
      = (fun t : ℝ => t ^ (σ - 3) * Real.exp (-((N:ℝ)*t))) from by
    funext t; ring] at *
  exact h

/-- `∫_{1/N}^1 t^{σ−3} ≤ (1/N)^{σ−2}/(2−σ)`. -/
lemma integral_piece_rpow3_le (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : σ < 2) :
    ∫ t in (1/(N:ℝ))..1, t ^ (σ - 3) ≤ (1/(N:ℝ)) ^ (σ - 2) / (2 - σ) :=
  integral_rpow_sigma_sub_three_le N σ hN hσ

/-- For `C ≥ 0`: `∫_{1/N}^1 C·(1+log(1/t))·t^{σ−2} ≤ C·(1+log N)/(σ−1)`. -/
lemma integral_piece_log_le (C : ℝ) (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : 1 < σ) (hC : 0 ≤ C) :
    ∫ t in (1/(N:ℝ))..1, C * ((1 + Real.log (1/t)) * t ^ (σ - 2))
      ≤ C * ((1 + Real.log (N:ℝ)) / (σ - 1)) := by
  have h := integral_rpow_mul_log_le N σ hN hσ
  have hrew : ∫ t in (1/(N:ℝ))..1, C * ((1 + Real.log (1/t)) * t ^ (σ - 2))
      = C * ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) * (1 + Real.log (1/t)) := by
    rw [show (fun t : ℝ => C * ((1 + Real.log (1/t)) * t ^ (σ - 2)))
        = (fun t : ℝ => C * (t ^ (σ - 2) * (1 + Real.log (1/t)))) from by
      funext t; ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left h hC

/-- For `C ≥ 0`: `∫_{1/N}^1 C·t^{σ−1} ≤ C·(1/σ)`. -/
lemma integral_piece_rpow1_le (C : ℝ) (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : 1 < σ) (hC : 0 ≤ C) :
    ∫ t in (1/(N:ℝ))..1, C * t ^ (σ - 1) ≤ C * (1 / σ) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : (0:ℝ) < 1/(N:ℝ) := by positivity
  have h := integral_rpow_le_one_div (1/(N:ℝ)) (σ - 1) ha (by linarith)
  rw [show (1:ℝ) / (σ - 1 + 1) = 1 / σ from by congr 1; ring] at h
  have hrew : ∫ t in (1/(N:ℝ))..1, C * t ^ (σ - 1)
      = C * ∫ t in (1/(N:ℝ))..1, t ^ (σ - 1) := by
    rw [intervalIntegral.integral_const_mul]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left h hC

/-- For `C ≥ 0`: `∫_{1/N}^1 C·e^{−Nt}t^{σ−2} ≤ C·(1/(σ−1))`. -/
lemma integral_piece_exp2_le (C : ℝ) (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : 1 < σ) (hC : 0 ≤ C) :
    ∫ t in (1/(N:ℝ))..1, C * (Real.exp (-((N:ℝ)*t)) * t ^ (σ - 2))
      ≤ C * (1 / (σ - 1)) := by
  have h := integral_exp_env_sub_two_le N σ hN hσ
  have hrew : ∫ t in (1/(N:ℝ))..1, C * (Real.exp (-((N:ℝ)*t)) * t ^ (σ - 2))
      = C * ∫ t in (1/(N:ℝ))..1, t ^ (σ - 2) * Real.exp (-((N:ℝ)*t)) := by
    rw [show (fun t : ℝ => C * (Real.exp (-((N:ℝ)*t)) * t ^ (σ - 2)))
        = (fun t : ℝ => C * (t ^ (σ - 2) * Real.exp (-((N:ℝ)*t)))) from by
      funext t; ring]
    rw [intervalIntegral.integral_const_mul]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left h hC

/-- For `C ≥ 0`: `∫_{1/N}^1 C·t^{σ+J−1} ≤ C·(1/(σ+J))`. -/
lemma integral_piece_taylor_le (C : ℝ) (J N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : 0 < σ) (hC : 0 ≤ C) :
    ∫ t in (1/(N:ℝ))..1, C * t ^ (σ + (J:ℝ) - 1) ≤ C * (1 / (σ + (J:ℝ))) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : (0:ℝ) < 1/(N:ℝ) := by positivity
  have hr : -1 < σ + (J:ℝ) - 1 := by
    have hJ : (0:ℝ) ≤ (J:ℝ) := by positivity
    linarith
  have h := integral_rpow_le_one_div (1/(N:ℝ)) (σ + (J:ℝ) - 1) ha hr
  rw [show (1:ℝ) / (σ + (J:ℝ) - 1 + 1) = 1 / (σ + (J:ℝ)) from by
    congr 1; ring] at h
  have hrew : ∫ t in (1/(N:ℝ))..1, C * t ^ (σ + (J:ℝ) - 1)
      = C * ∫ t in (1/(N:ℝ))..1, t ^ (σ + (J:ℝ) - 1) := by
    rw [intervalIntegral.integral_const_mul]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left h hC

/-- `L1tErrorEnv` is continuous in `t` on `Icc a 1` (`0 < a ≤ 1`). -/
lemma L1tErrorEnv_continuousOn (X₁ : ℝ) (N : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ContinuousOn (fun t : ℝ => L1tErrorEnv X₁ N t) (Set.uIcc a 1) := by
  have hpos : ∀ x ∈ Set.uIcc a 1, (0:ℝ) < x := continuousOn_pos_of_mem_uIcc ha ha1
  have h1 : ContinuousOn (fun t : ℝ => Real.exp (-((N:ℝ)*t)) / t) (Set.uIcc a 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact ne_of_gt (hpos x hx)
  have h2 : ContinuousOn (fun t : ℝ =>
      2 * eta1Quant N / t + 144 * vaughanU N * (1 + Real.log (1/t))) (Set.uIcc a 1) := by
    apply ContinuousOn.add
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      exact ne_of_gt (hpos x hx)
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.add continuousOn_const
      apply ContinuousOn.log
      · apply ContinuousOn.div continuousOn_const (by fun_prop)
        intro x hx
        exact ne_of_gt (hpos x hx)
      · intro x hx
        exact div_ne_zero one_ne_zero (ne_of_gt (hpos x hx))
  have h3 : ContinuousOn (fun t : ℝ =>
      min (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
            * (t * ((((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ)) ^ 2)))
        (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1) * (4 / t)))
      (Set.uIcc a 1) := by
    apply ContinuousOn.inf
    · apply ContinuousOn.mul continuousOn_const
      exact continuousOn_id.mul continuousOn_const
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro x hx
      exact ne_of_gt (hpos x hx)
  have h4 : ContinuousOn (fun t : ℝ =>
      (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
        * Real.exp (-((N:ℝ)*t))) (Set.uIcc a 1) := by
    apply ContinuousOn.mul continuousOn_const
    fun_prop
  have hsum := ((h1.add h2).add h3).add h4
  refine hsum.congr ?_
  intro t _
  simp only [Pi.add_apply]
  unfold L1tErrorEnv
  ring

/-- Continuity of the explicit Type-I error integrand on `Icc a 1`. -/
lemma L1tErrorEnv_integrand_continuousOn (X₁ : ℝ) (J N : ℕ) (σ : ℝ) (a : ℝ)
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ContinuousOn (fun t : ℝ => t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t)))
      (Set.uIcc a 1) := by
  have hpos : ∀ x ∈ Set.uIcc a 1, (0:ℝ) < x := continuousOn_pos_of_mem_uIcc ha ha1
  have hL : ContinuousOn (fun t : ℝ => L1tErrorEnv X₁ N t) (Set.uIcc a 1) :=
    L1tErrorEnv_continuousOn X₁ N a ha ha1
  apply ContinuousOn.mul
  · exact ContinuousOn.rpow_const (by fun_prop)
      (fun x hx => Or.inl (ne_of_gt (hpos x hx)))
  · apply ContinuousOn.add
    · apply ContinuousOn.mul continuousOn_const
      exact hL.div (by fun_prop) (fun x hx => ne_of_gt (hpos x hx))
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.div
      · apply ContinuousOn.mul continuousOn_const
        exact (by fun_prop : ContinuousOn (fun t : ℝ => t ^ (J + 1)) (Set.uIcc a 1))
      · exact (by fun_prop : ContinuousOn (fun t : ℝ => t) (Set.uIcc a 1))
      · intro x hx
        exact ne_of_gt (hpos x hx)

/-- Piece 1: `∫_{1/N}^1 2·e^{−Nt}t^{σ−3} ≤ 2(1/N)^{σ−2}/(2−σ)`. -/
lemma integral_majorant_piece1_le (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : σ < 2) :
    ∫ t in (1/(N:ℝ))..1, 2 * (Real.exp (-((N:ℝ)*t)) * t ^ (σ - 3))
      ≤ 2 * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ)) := by
  have h := integral_piece_exp3_le N σ hN hσ
  have hconst : ∫ t in (1/(N:ℝ))..1, 2 * (Real.exp (-((N:ℝ)*t)) * t ^ (σ - 3))
      = 2 * ∫ t in (1/(N:ℝ))..1, (Real.exp (-((N:ℝ)*t)) * t ^ (σ - 3)) :=
    intervalIntegral.integral_const_mul 2 _
  rw [hconst]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Piece 2: `∫_{1/N}^1 4ηt^{σ−3} ≤ 4η(1/N)^{σ−2}/(2−σ)`. -/
lemma integral_majorant_piece2_le (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : σ < 2) :
    ∫ t in (1/(N:ℝ))..1, 4 * eta1Quant N * t ^ (σ - 3)
      ≤ 4 * eta1Quant N * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ)) := by
  have h := integral_piece_rpow3_le N σ hN hσ
  have hη : (0:ℝ) ≤ 4 * eta1Quant N := by
    have h1 : (0:ℝ) ≤ eta1Quant N := by unfold eta1Quant; positivity
    linarith
  have hconst : ∫ t in (1/(N:ℝ))..1, 4 * eta1Quant N * t ^ (σ - 3)
      = 4 * eta1Quant N * ∫ t in (1/(N:ℝ))..1, t ^ (σ - 3) :=
    intervalIntegral.integral_const_mul (4 * eta1Quant N) _
  rw [hconst]
  exact mul_le_mul_of_nonneg_left h hη

/-- Piece 3: `∫_{1/N}^1 288V(1+log(1/t))t^{σ−2} ≤ 288V(1+log N)/(σ−1)`. -/
lemma integral_majorant_piece3_le (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : 1 < σ) :
    ∫ t in (1/(N:ℝ))..1, 288 * (vaughanU N * (1 + Real.log (1/t)) * t ^ (σ - 2))
      ≤ 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (σ - 1))) := by
  have hV : (0:ℝ) ≤ vaughanU N := le_of_lt (vaughanU_pos N)
  have h := integral_rpow_mul_log_le N σ hN hσ
  have hform : (fun t : ℝ => 288 * (vaughanU N * (1 + Real.log (1/t)) * t ^ (σ - 2)))
      = (fun t : ℝ => 288 * (vaughanU N * (t ^ (σ - 2) * (1 + Real.log (1/t))))) := by
    funext t
    ring
  rw [hform, intervalIntegral.integral_const_mul]
  rw [show (fun t : ℝ => vaughanU N * (t ^ (σ - 2) * (1 + Real.log (1/t))))
      = (fun t : ℝ => vaughanU N * (t ^ (σ - 2) * (1 + Real.log (1/t)))) from rfl]
  have hstep : ∫ t in (1/(N:ℝ))..1, vaughanU N * (t ^ (σ - 2) * (1 + Real.log (1/t)))
      = vaughanU N * ∫ t in (1/(N:ℝ))..1, (t ^ (σ - 2) * (1 + Real.log (1/t))) :=
    intervalIntegral.integral_const_mul (vaughanU N) _
  rw [hstep]
  have hinner : vaughanU N * ∫ t in (1/(N:ℝ))..1, (t ^ (σ - 2) * (1 + Real.log (1/t)))
      ≤ vaughanU N * ((1 + Real.log (N:ℝ)) / (σ - 1)) :=
    mul_le_mul_of_nonneg_left h hV
  nlinarith [hinner, hV]

/-- Piece 4: `∫_{1/N}^1 2C_E n₀²t^{σ−1} ≤ 2C_E n₀²/σ`. -/
lemma integral_majorant_piece4_le (X₁ : ℝ) (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : 1 < σ) :
    ∫ t in (1/(N:ℝ))..1,
        2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
          * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * t ^ (σ - 1)
      ≤ 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
          * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / σ) := by
  have hCE : (0:ℝ) ≤ (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1 := by
    have h1 : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hV1 : (1:ℝ) ≤ vaughanU N := by
      unfold vaughanU
      exact Real.one_le_sqrt.mpr (by simpa [paramP] using paramP_ge_one N)
    have h2 : (0:ℝ) ≤ 1 + Real.log (vaughanU N) := by
      have h3 : (0:ℝ) ≤ Real.log (vaughanU N) := Real.log_nonneg hV1
      linarith
    have h4 : (0:ℝ) ≤ (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) :=
      mul_nonneg (by linarith) h2
    linarith
  have hnn : (0:ℝ) ≤ (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2) := by positivity
  have h1 : (0:ℝ) ≤ ((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
      * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2) := mul_nonneg hCE hnn
  have hC : (0:ℝ) ≤ 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
      * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) :=
    mul_nonneg (by norm_num) h1
  have h := integral_piece_rpow1_le
    (2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
      * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2))) N σ hN hσ hC
  have hform : (fun t : ℝ => 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
          * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * t ^ (σ - 1))
      = (fun t : ℝ => (2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
          * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2))) * t ^ (σ - 1)) := by
    funext t
    ring
  rw [hform]
  simpa [mul_assoc] using h

/-- Piece 5: `∫_{1/N}^1 2b·e^{−Nt}t^{σ−2} ≤ 2b/(σ−1)`. -/
lemma integral_majorant_piece5_le (N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : 1 < σ) :
    ∫ t in (1/(N:ℝ))..1,
        2 * ((eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
          * Real.exp (-((N:ℝ) * t)) * t ^ (σ - 2))
      ≤ 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
          * (1 / (σ - 1)) := by
  have hb : (0:ℝ) ≤ eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)) := by
    have h1 : (0:ℝ) ≤ eta1Quant N := by unfold eta1Quant; positivity
    have hV : (0:ℝ) ≤ vaughanU N := le_of_lt (vaughanU_pos N)
    have h2 : (0:ℝ) ≤ 1 + Real.log ((N:ℝ) + 2) := by
      have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      have h3 : (0:ℝ) ≤ Real.log ((N:ℝ) + 2) := Real.log_nonneg (by linarith)
      linarith
    have hNn : (0:ℝ) ≤ (N:ℝ) := by positivity
    have h4 : (0:ℝ) ≤ eta1Quant N * (N:ℝ) := mul_nonneg h1 hNn
    have h5 : (0:ℝ) ≤ 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)) := by positivity
    nlinarith [h4, h5]
  have hC : (0:ℝ) ≤ 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2))) := by
    linarith
  have h := integral_piece_exp2_le
    (2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2))))
    N σ hN hσ hC
  have hform : (fun t : ℝ =>
        2 * ((eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
          * Real.exp (-((N:ℝ) * t)) * t ^ (σ - 2)))
      = (fun t : ℝ =>
        (2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2))))
          * (Real.exp (-((N:ℝ) * t)) * t ^ (σ - 2))) := by
    funext t
    ring
  rw [hform]
  simpa [mul_assoc] using h

/-- Piece 6: `∫_{1/N}^1 c·N^{J+2}·t^{σ+J−1} ≤ c·N^{J+2}/(σ+J)`. -/
lemma integral_majorant_piece6_le (J N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (hσ : 0 < σ) :
    ∫ t in (1/(N:ℝ))..1,
        (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (σ + J - 1))
      ≤ (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (σ + J))) := by
  have hC : (0:ℝ) ≤ (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2)) := by
    have h1 : (0:ℝ) ≤ 1 / (Nat.factorial J : ℝ) := by positivity
    have h2 : (0:ℝ) ≤ (N:ℝ) ^ (J + 2) := by positivity
    nlinarith [h1, h2]
  have h := integral_piece_taylor_le
    ((1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2))) J N σ hN hσ hC
  have hform : (fun t : ℝ =>
        (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (σ + J - 1)))
      = (fun t : ℝ =>
        ((1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2))) * t ^ (σ + (J:ℝ) - 1)) := by
    funext t
    ring
  rw [hform]
  simpa [mul_assoc] using h

/-- **`§15.3` Step-4 difference-term Mellin bound**: the Mellin integral (weight `t^{σ−1}`) of the
explicit Type-I error over `t ∈ [1/N, 1]` is bounded by the six monomial classes of r228–r229/r233. -/
theorem L1tErrorEnv_mellin_integral_bound (X₁ : ℝ) (J N : ℕ) (σ : ℝ)
    (hN : 1 ≤ N) (hσ1 : 1 < σ) (hσ2 : σ < 2) :
    ∫ t in (1/(N:ℝ))..1, t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t))
      ≤ 2 * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ))
        + 4 * eta1Quant N * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ))
        + 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (σ - 1)))
        + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / σ)
        + 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
            * (1 / (σ - 1))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (σ + J))) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : (0:ℝ) < 1/(N:ℝ) := by positivity
  have ha1 : (1/(N:ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hN
  let F1 : ℝ → ℝ := fun t => 2 * (Real.exp (-((N:ℝ)*t)) * t ^ (σ - 3))
  let F2 : ℝ → ℝ := fun t => 4 * eta1Quant N * t ^ (σ - 3)
  let F3 : ℝ → ℝ := fun t => 288 * (vaughanU N * (1 + Real.log (1/t)) * t ^ (σ - 2))
  let F4 : ℝ → ℝ := fun t =>
    2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
      * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * t ^ (σ - 1)
  let F5 : ℝ → ℝ := fun t =>
    2 * ((eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
      * Real.exp (-((N:ℝ)*t)) * t ^ (σ - 2))
  let F6 : ℝ → ℝ := fun t =>
    (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (σ + J - 1))
  -- pointwise majorization and monotonicity of the interval integral
  have hpt : ∀ t ∈ Set.Icc (1/(N:ℝ)) 1,
      t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t))
      ≤ L1tErrorMellinMajorant X₁ N J σ t := by
    intro t ht
    exact L1tErrorEnv_mellin_pointwise_majorant' X₁ N J σ t (lt_of_lt_of_le ha ht.1)
  have hcontOrig : ContinuousOn (fun t : ℝ => t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t)))
      (Set.uIcc (1/(N:ℝ)) 1) :=
    L1tErrorEnv_integrand_continuousOn X₁ J N σ (1/(N:ℝ)) ha ha1
  have hmono : ∫ t in (1/(N:ℝ))..1, t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t))
      ≤ ∫ t in (1/(N:ℝ))..1, L1tErrorMellinMajorant X₁ N J σ t :=
    intervalIntegral.integral_mono_on ha1 hcontOrig.intervalIntegrable
      ((L1tErrorMellinMajorant_continuousOn X₁ N J σ hN).intervalIntegrable) hpt
  -- explicitness of the majorant as the right-associated sum of the six pieces
  have hform : (fun t : ℝ => L1tErrorMellinMajorant X₁ N J σ t)
      = (fun t : ℝ => F1 t + (F2 t + (F3 t + (F4 t + (F5 t + F6 t))))) := by
    funext t
    unfold L1tErrorMellinMajorant
    simp only [F1, F2, F3, F4, F5, F6]
    ring
  -- integrability of the six pieces
  have i1 : IntervalIntegrable F1 volume (1/(N:ℝ)) 1 :=
    (continuousOn_const_mul_exp_mul_rpow 2 (σ - 3) (1/(N:ℝ)) N ha ha1).intervalIntegrable
  have i2 : IntervalIntegrable F2 volume (1/(N:ℝ)) 1 :=
    (continuousOn_const_mul_rpow (4 * eta1Quant N) (σ - 3) (1/(N:ℝ)) ha ha1).intervalIntegrable
  have i3 : IntervalIntegrable F3 volume (1/(N:ℝ)) 1 := by
    have h := continuousOn_const_mul_log_mul_rpow (288 * vaughanU N) (σ - 2) (1/(N:ℝ)) ha ha1
    exact (h.congr (by intro t _; simp only [F3]; ring)).intervalIntegrable
  have i4 : IntervalIntegrable F4 volume (1/(N:ℝ)) 1 :=
    (continuousOn_const_mul_rpow
      (2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
        * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2))) (σ - 1) (1/(N:ℝ)) ha ha1).intervalIntegrable
  have i5 : IntervalIntegrable F5 volume (1/(N:ℝ)) 1 := by
    have h := continuousOn_const_mul_exp_mul_rpow
      (2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2))))
      (σ - 2) (1/(N:ℝ)) N ha ha1
    exact (h.congr (by intro t _; simp only [F5]; ring)).intervalIntegrable
  have i6 : IntervalIntegrable F6 volume (1/(N:ℝ)) 1 := by
    have h := continuousOn_const_mul_rpow
      ((1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2))) (σ + J - 1) (1/(N:ℝ)) ha ha1
    exact (h.congr (by intro t _; simp only [F6]; ring)).intervalIntegrable
  have i56 : IntervalIntegrable (fun t : ℝ => F5 t + F6 t) volume (1/(N:ℝ)) 1 := i5.add i6
  have i456 : IntervalIntegrable (fun t : ℝ => F4 t + (F5 t + F6 t)) volume (1/(N:ℝ)) 1 :=
    i4.add i56
  have i3456 : IntervalIntegrable (fun t : ℝ => F3 t + (F4 t + (F5 t + F6 t))) volume
      (1/(N:ℝ)) 1 := i3.add i456
  have i23456 : IntervalIntegrable (fun t : ℝ => F2 t + (F3 t + (F4 t + (F5 t + F6 t))))
      volume (1/(N:ℝ)) 1 := i2.add i3456
  -- bounds for the six pieces (r236)
  have b1 : ∫ t in (1/(N:ℝ))..1, F1 t
      ≤ 2 * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ)) :=
    integral_majorant_piece1_le N σ hN hσ2
  have b2 : ∫ t in (1/(N:ℝ))..1, F2 t
      ≤ 4 * eta1Quant N * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ)) :=
    integral_majorant_piece2_le N σ hN hσ2
  have b3 : ∫ t in (1/(N:ℝ))..1, F3 t
      ≤ 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (σ - 1))) :=
    integral_majorant_piece3_le N σ hN hσ1
  have b4 : ∫ t in (1/(N:ℝ))..1, F4 t
      ≤ 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / σ) :=
    integral_majorant_piece4_le X₁ N σ hN hσ1
  have b5 : ∫ t in (1/(N:ℝ))..1, F5 t
      ≤ 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
            * (1 / (σ - 1)) :=
    integral_majorant_piece5_le N σ hN hσ1
  have b6 : ∫ t in (1/(N:ℝ))..1, F6 t
      ≤ (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (σ + J))) :=
    integral_majorant_piece6_le J N σ hN (by linarith)
  -- split the integral of the majorant into the six pieces
  have hsplit : ∫ t in (1/(N:ℝ))..1, L1tErrorMellinMajorant X₁ N J σ t
      = (∫ t in (1/(N:ℝ))..1, F1 t) + ((∫ t in (1/(N:ℝ))..1, F2 t)
        + ((∫ t in (1/(N:ℝ))..1, F3 t) + ((∫ t in (1/(N:ℝ))..1, F4 t)
          + ((∫ t in (1/(N:ℝ))..1, F5 t) + (∫ t in (1/(N:ℝ))..1, F6 t))))) := by
    rw [hform]
    rw [intervalIntegral.integral_add i1 i23456]
    rw [intervalIntegral.integral_add i2 i3456]
    rw [intervalIntegral.integral_add i3 i456]
    rw [intervalIntegral.integral_add i4 i56]
    rw [intervalIntegral.integral_add i5 i6]
  -- combine
  have hcomb : (∫ t in (1/(N:ℝ))..1, F1 t) + ((∫ t in (1/(N:ℝ))..1, F2 t)
        + ((∫ t in (1/(N:ℝ))..1, F3 t) + ((∫ t in (1/(N:ℝ))..1, F4 t)
          + ((∫ t in (1/(N:ℝ))..1, F5 t) + (∫ t in (1/(N:ℝ))..1, F6 t)))))
      ≤ 2 * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ))
        + 4 * eta1Quant N * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ))
        + 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (σ - 1)))
        + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / σ)
        + 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
            * (1 / (σ - 1))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (σ + J))) := by
    nlinarith [b1, b2, b3, b4, b5, b6]
  calc ∫ t in (1/(N:ℝ))..1, t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t))
      ≤ ∫ t in (1/(N:ℝ))..1, L1tErrorMellinMajorant X₁ N J σ t := hmono
    _ = (∫ t in (1/(N:ℝ))..1, F1 t) + ((∫ t in (1/(N:ℝ))..1, F2 t)
        + ((∫ t in (1/(N:ℝ))..1, F3 t) + ((∫ t in (1/(N:ℝ))..1, F4 t)
          + ((∫ t in (1/(N:ℝ))..1, F5 t) + (∫ t in (1/(N:ℝ))..1, F6 t))))) := hsplit
    _ ≤ 2 * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ))
        + 4 * eta1Quant N * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ))
        + 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (σ - 1)))
        + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / σ)
        + 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
            * (1 / (σ - 1))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (σ + J))) := hcomb

set_option maxHeartbeats 1600000


/-- **Step-4 difference-term bound at `σ = 2 − δ`** (`0 < δ < 1`): the Mellin integral of the explicit
Type-I error with weight `t^{1−δ}` is bounded by `N^δ`-type coefficients. -/
theorem L1tErrorEnv_mellin_integral_bound_delta (X₁ : ℝ) (J N : ℕ) (δ : ℝ)
    (hN : 1 ≤ N) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ t in (1/(N:ℝ))..1, t ^ ((2 - δ) - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t))
      ≤ 2 * ((N:ℝ) ^ δ / δ)
        + 4 * eta1Quant N * ((N:ℝ) ^ δ / δ)
        + 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (1 - δ)))
        + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / (2 - δ))
        + 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
            * (1 / (1 - δ))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (2 - δ + J))) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hσ1 : 1 < 2 - δ := by linarith
  have hσ2 : 2 - δ < 2 := by linarith
  have h := L1tErrorEnv_mellin_integral_bound X₁ J N (2 - δ) hN hσ1 hσ2
  have hsub : 2 - (2 - δ) = δ := by ring
  have hone : (2 - δ) - 1 = 1 - δ := by ring
  have hJ : (2 - δ) + (J:ℝ) = 2 - δ + (J:ℝ) := by ring
  have hpow : (1/(N:ℝ)) ^ (-δ) = (N:ℝ) ^ δ := by
    rw [Real.rpow_neg (by positivity)]
    rw [Real.div_rpow one_pos.le hNpos.le, Real.one_rpow]
    simp
  rw [show (2 - δ) - 2 = -δ by ring, hpow] at h
  simpa [hsub, hone, hJ] using h

/-- **Simplified Step-4 difference-term bound**: for `0 < δ ≤ 1/2` the `σ = 2 − δ` bound collapses to
a compact coefficient form. -/
theorem L1tErrorEnv_mellin_integral_bound_delta_simple (X₁ : ℝ) (J N : ℕ) (δ : ℝ)
    (hN : 1 ≤ N) (hδ0 : 0 < δ) (hδh : δ ≤ 1/2) :
    ∫ t in (1/(N:ℝ))..1, t ^ ((2 - δ) - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t))
      ≤ (2 + 4 * eta1Quant N) * ((N:ℝ) ^ δ / δ)
        + 576 * (vaughanU N * (1 + Real.log (N:ℝ)))
        + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2))
        + 4 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2)) := by
  have hδ1 : δ < 1 := by linarith
  have h := L1tErrorEnv_mellin_integral_bound_delta X₁ J N δ hN hδ0 hδ1
  have h1 : (0:ℝ) < 1 - δ := by linarith
  have h2 : (0:ℝ) < 2 - δ := by linarith
  have h3 : (0:ℝ) < 2 - δ + (J:ℝ) := by
    have hJ : (0:ℝ) ≤ (J:ℝ) := by positivity
    linarith
  have hV : (0:ℝ) ≤ vaughanU N := le_of_lt (vaughanU_pos N)
  have hL : (0:ℝ) ≤ 1 + Real.log (N:ℝ) := by
    have h1' : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  -- pointwise coefficient comparisons
  have e1 : (1:ℝ) / (1 - δ) ≤ 2 := by
    rw [div_le_iff₀ h1]
    linarith
  have e2 : (1:ℝ) / (2 - δ) ≤ 1 := by
    rw [div_le_one h2]
    linarith
  have e3 : (1:ℝ) / (2 - δ + (J:ℝ)) ≤ 1 := by
    rw [div_le_one h3]
    linarith
  have hVlog : (0:ℝ) ≤ vaughanU N * (1 + Real.log (N:ℝ)) := mul_nonneg hV hL
  have hn₀ : (0:ℝ) ≤ (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2) := by positivity
  have hCE : (0:ℝ) ≤ (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1 := by
    have hV1 : (1:ℝ) ≤ vaughanU N := by
      unfold vaughanU
      exact Real.one_le_sqrt.mpr (by simpa [paramP] using paramP_ge_one N)
    have h2' : (0:ℝ) ≤ 1 + Real.log (vaughanU N) := by
      have h3' : (0:ℝ) ≤ Real.log (vaughanU N) := Real.log_nonneg hV1
      linarith
    have h4 : (0:ℝ) ≤ (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) :=
      mul_nonneg (by linarith) h2'
    linarith
  have hn₀' := mul_nonneg hCE hn₀
  have hb : (0:ℝ) ≤ eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)) := by
    have h1' : (0:ℝ) ≤ eta1Quant N := by unfold eta1Quant; positivity
    have h2' : (0:ℝ) ≤ 1 + Real.log ((N:ℝ) + 2) := by
      have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      have h3' : (0:ℝ) ≤ Real.log ((N:ℝ) + 2) := Real.log_nonneg (by linarith)
      linarith
    have hNn : (0:ℝ) ≤ (N:ℝ) := by positivity
    have h4 : (0:ℝ) ≤ eta1Quant N * (N:ℝ) := mul_nonneg h1' hNn
    have h5 : (0:ℝ) ≤ 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)) := by positivity
    linarith
  have hcN : (0:ℝ) ≤ (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2)) := by
    have h1 : (0:ℝ) ≤ 1 / (Nat.factorial J : ℝ) := by positivity
    have h2' : (0:ℝ) ≤ (N:ℝ) ^ (J + 2) := by positivity
    nlinarith [h1, h2']
  have hη : (0:ℝ) ≤ 2 + 4 * eta1Quant N := by
    have h1' : (0:ℝ) ≤ eta1Quant N := by unfold eta1Quant; positivity
    linarith
  -- term-by-term monotone bounds
  have t1 : 2 * ((N:ℝ) ^ δ / δ) + 4 * eta1Quant N * ((N:ℝ) ^ δ / δ)
      = (2 + 4 * eta1Quant N) * ((N:ℝ) ^ δ / δ) := by ring
  have t3 : 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (1 - δ)))
      ≤ 576 * (vaughanU N * (1 + Real.log (N:ℝ))) := by
    have hstep : vaughanU N * ((1 + Real.log (N:ℝ)) / (1 - δ))
        ≤ 2 * (vaughanU N * (1 + Real.log (N:ℝ))) := by
      calc vaughanU N * ((1 + Real.log (N:ℝ)) / (1 - δ))
          = (vaughanU N * (1 + Real.log (N:ℝ))) * (1 / (1 - δ)) := by ring
        _ ≤ (vaughanU N * (1 + Real.log (N:ℝ))) * 2 :=
            mul_le_mul_of_nonneg_left e1 hVlog
        _ = 2 * (vaughanU N * (1 + Real.log (N:ℝ))) := by ring
    nlinarith [hstep]
  have t4 : 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
        * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / (2 - δ))
      ≤ 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
        * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) := by
    have hH : (0:ℝ) ≤ 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
        * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) := by linarith [hn₀']
    have hstep := mul_le_mul_of_nonneg_left e2 hH
    linarith [hstep]
  have t5 : 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
        * (1 / (1 - δ))
      ≤ 4 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2))) := by
    have hB : (0:ℝ) ≤ 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N
        * (1 + Real.log ((N:ℝ) + 2))) := by linarith [hb]
    have hstep := mul_le_mul_of_nonneg_left e1 hB
    linarith [hstep]
  have t6 : (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (2 - δ + (J:ℝ))))
      ≤ (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2)) := by
    have hform : (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (2 - δ + (J:ℝ))))
        = ((1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2))) * (1 / (2 - δ + (J:ℝ))) := by
      ring
    rw [hform]
    have hstep := mul_le_mul_of_nonneg_left e3 hcN
    linarith [hstep]
  nlinarith [h, t1, t3, t4, t5, t6]

set_option maxHeartbeats 1600000


/-- **Step-4 difference-term bound with `δ = 1/(2 log N)`**: for `N ≥ 3` the explicit Type-I error
Mellin integral (weight `t^{1−δ}`) is bounded by an explicit `log N`-type coefficient. -/
theorem L1tErrorEnv_mellin_integral_bound_log (X₁ : ℝ) (J N : ℕ) (hN : 3 ≤ N) :
    ∫ t in (1/(N:ℝ))..1, t ^ ((2 - 1/(2*Real.log (N:ℝ))) - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t))
      ≤ (8 + 16 * eta1Quant N) * Real.log (N:ℝ)
        + 576 * (vaughanU N * (1 + Real.log (N:ℝ)))
        + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2))
        + 4 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2)) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_three]
  have hlogpos : (0:ℝ) < Real.log (N:ℝ) := by linarith
  set δ : ℝ := 1/(2*Real.log (N:ℝ)) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδh : δ ≤ 1/2 := by
    rw [hδ]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.log (N:ℝ))]
    nlinarith [hlog1]
  have h := L1tErrorEnv_mellin_integral_bound_delta_simple X₁ J N δ (by omega) hδ0 hδh
  -- `N^δ ≤ 2`  (since `δ = 1/(2 log N)` gives `N^δ = e^{1/2} ≤ 2`)
  have hlogk : Real.log (N:ℝ) * (1/(2*Real.log (N:ℝ))) = 1/2 := by
    field_simp
  have hpowN : (N:ℝ) ^ δ ≤ 2 := by
    rw [hδ, Real.rpow_def_of_pos hNpos, hlogk]
    calc Real.exp (1/2) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log (by norm_num)
  have hpowN' : (N:ℝ) ^ (1/(2*Real.log (N:ℝ))) ≤ 2 := by
    simpa [hδ] using hpowN
  -- `N^δ/δ ≤ 4 log N`
  have hδinv : (1/(2*Real.log (N:ℝ)))⁻¹ = 2*Real.log (N:ℝ) := by
    field_simp
  have h1 : (N:ℝ) ^ δ / δ ≤ 4 * Real.log (N:ℝ) := by
    rw [hδ, div_eq_mul_inv, hδinv]
    nlinarith [hpowN', hlogpos]
  have hR : (2 + 4 * eta1Quant N) * ((N:ℝ) ^ δ / δ)
      ≤ (8 + 16 * eta1Quant N) * Real.log (N:ℝ) := by
    have hη0 : (0:ℝ) ≤ 2 + 4 * eta1Quant N := by
      have hη : (0:ℝ) ≤ eta1Quant N := by unfold eta1Quant; positivity
      linarith
    have hstep := mul_le_mul_of_nonneg_left h1 hη0
    nlinarith [hstep]
  nlinarith [h, hR]

set_option maxHeartbeats 1600000


lemma continuous_L1t (N : ℕ) : Continuous (fun t : ℝ => L1t N t) := by
  unfold L1t
  refine continuous_finsetSum _ (fun n hn => ?_)
  have h1 : Continuous (fun t : ℝ => (((n : ℝ) : ℂ) * ((t : ℝ) : ℂ))) :=
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)
  have h2 : Continuous (fun t : ℝ => -(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ))) := h1.neg
  exact continuous_const.mul (Complex.continuous_exp.comp h2)

lemma continuous_E1t (N : ℕ) : Continuous (fun t : ℝ => E1t N t) := by
  unfold E1t
  refine continuous_finsetSum _ (fun n hn => ?_)
  have h1 : Continuous (fun t : ℝ => (((n : ℝ) : ℂ) * ((t : ℝ) : ℂ))) :=
    continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)
  have h2 : Continuous (fun t : ℝ => -(((n : ℝ) : ℂ) * ((t : ℝ) : ℂ))) := h1.neg
  exact continuous_const.mul (Complex.continuous_exp.comp h2)

/-- The Step-2 model factor `(1/(e^t−1))·Σ_j (−t)^j/j!·E₁^(j)` is continuous for `t > 0`. -/
lemma continuousOn_L1tE1t_model (J N : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    ContinuousOn (fun t : ℝ => (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
        * (∑ j ∈ Finset.range (J + 1),
            (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))
      (Set.uIcc a 1) := by
  have hden : ContinuousOn (fun t : ℝ => 1 / (Real.exp t - 1)) (Set.uIcc a 1) := by
    apply ContinuousOn.div continuousOn_const
    · exact (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp t - 1) (Set.uIcc a 1))
    · intro x hx
      have hxpos : 0 < x := continuousOn_pos_of_mem_uIcc ha ha1 x hx
      have h1 : Real.exp 0 < Real.exp x := Real.exp_lt_exp.mpr hxpos
      rw [Real.exp_zero] at h1
      linarith
  apply ContinuousOn.mul
  · exact Complex.continuous_ofReal.comp_continuousOn hden
  · exact (continuous_finsetSum _ (fun j hj => by fun_prop)).continuousOn

/-- **Mellin-integral error bound for the Step-2 approximation of `L₁(t)E₁(t)`.** For `Re s = σ ∈ (1,2)`,
the weighted `L¹` integral of the Step-2 product error is bounded by the r237 six-term coefficient. -/
theorem L1tE1t_error_integral_bound (X₁ : ℝ) (J N : ℕ) (σ : ℝ)
    (hEnv : ∀ t ∈ Set.Icc (1/(N:ℝ)) 1,
      |L1tR N t - 1 / (Real.exp t - 1)| ≤ L1tErrorEnv X₁ N t)
    (hN2 : 2 ≤ N) (hσ1 : 1 < σ) (hσ2 : σ < 2) :
    ∫ t in (1/(N:ℝ))..1, t ^ (σ - 1) * ‖L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))‖
      ≤ 2 * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ))
        + 4 * eta1Quant N * ((1/(N:ℝ)) ^ (σ - 2) / (2 - σ))
        + 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (σ - 1)))
        + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / σ)
        + 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
            * (1 / (σ - 1))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (σ + J))) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : (0:ℝ) < 1/(N:ℝ) := by positivity
  have ha1 : (1/(N:ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (by omega : 1 ≤ N)
  have hN1 : 1 < N := by omega
  -- continuity of the norm integrand
  have hcontErr : ContinuousOn (fun t : ℝ => L1t N t * E1t N t
      - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
        * (∑ j ∈ Finset.range (J + 1),
            (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))
      (Set.uIcc (1/(N:ℝ)) 1) :=
    ((continuous_L1t N).continuousOn.mul (continuous_E1t N).continuousOn).sub
      (continuousOn_L1tE1t_model J N (1/(N:ℝ)) ha ha1)
  have hcont1 : ContinuousOn (fun t : ℝ => t ^ (σ - 1) * ‖L1t N t * E1t N t
      - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
        * (∑ j ∈ Finset.range (J + 1),
            (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))‖)
      (Set.uIcc (1/(N:ℝ)) 1) := by
    apply ContinuousOn.mul
    · exact ContinuousOn.rpow_const (by fun_prop)
        (fun x hx => Or.inl (ne_of_gt (continuousOn_pos_of_mem_uIcc ha ha1 x hx)))
    · exact hcontErr.norm
  have hcont2 : ContinuousOn (fun t : ℝ => t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t)))
      (Set.uIcc (1/(N:ℝ)) 1) :=
    L1tErrorEnv_integrand_continuousOn X₁ J N σ (1/(N:ℝ)) ha ha1
  -- pointwise comparison
  have hpw : ∀ t ∈ Set.Icc (1/(N:ℝ)) 1,
      t ^ (σ - 1) * ‖L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))‖
      ≤ t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have htle : t ≤ 1 := ht.2
    have h := L1t_mul_E1t_error_bound X₁ J N t (hEnv t ht) hN1 ht0 htle
    exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ht0.le _)
  have hmono : ∫ t in (1/(N:ℝ))..1, t ^ (σ - 1) * ‖L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))‖
      ≤ ∫ t in (1/(N:ℝ))..1, t ^ (σ - 1) * (2 * (L1tErrorEnv X₁ N t / t)
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * t ^ (J + 1) / t)) :=
    intervalIntegral.integral_mono_on ha1
      (hcont1.intervalIntegrable (μ := volume))
      (hcont2.intervalIntegrable (μ := volume)) hpw
  have hb := L1tErrorEnv_mellin_integral_bound X₁ J N σ (by omega) hσ1 hσ2
  linarith [hmono, hb]

set_option maxHeartbeats 1600000


/-- **Complex Mellin form of the Step-2 error bound.** For `Re s ∈ (1,2)` and `N ≥ 2`, the Mellin
integral of the Step-2 product error is bounded by the r237 six-term coefficient. -/
theorem L1tE1t_mellin_error_integral_bound (X₁ : ℝ) (J N : ℕ) (s : ℂ)
    (hEnv : ∀ t ∈ Set.Icc (1/(N:ℝ)) 1,
      |L1tR N t - 1 / (Real.exp t - 1)| ≤ L1tErrorEnv X₁ N t)
    (hN2 : 2 ≤ N) (hσ1 : 1 < s.re) (hσ2 : s.re < 2) :
    ‖∫ t in (1/(N:ℝ))..1, (t : ℂ) ^ (s - 1) * (L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))‖
      ≤ 2 * ((1/(N:ℝ)) ^ (s.re - 2) / (2 - s.re))
        + 4 * eta1Quant N * ((1/(N:ℝ)) ^ (s.re - 2) / (2 - s.re))
        + 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (s.re - 1)))
        + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / s.re)
        + 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
            * (1 / (s.re - 1))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (s.re + J))) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : (0:ℝ) < 1/(N:ℝ) := by positivity
  have ha1 : (1/(N:ℝ)) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (by omega : 1 ≤ N)
  -- step 1: norm of the integral ≤ integral of the norm
  have h1 : ‖∫ t in (1/(N:ℝ))..1, (t : ℂ) ^ (s - 1) * (L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))‖
      ≤ ∫ t in (1/(N:ℝ))..1, ‖(t : ℂ) ^ (s - 1) * (L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))‖ :=
    intervalIntegral.norm_integral_le_integral_norm ha1
  -- step 2: pointwise `‖↑t^{s−1}·err‖ = t^{Re s −1}·‖err‖`
  have hpt : ∀ t ∈ Set.uIcc (1/(N:ℝ)) 1, ‖(t : ℂ) ^ (s - 1) * (L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))‖
      = t ^ (s.re - 1) * ‖L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))‖ := by
    intro t ht
    have ht0 : 0 < t := continuousOn_pos_of_mem_uIcc ha ha1 t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0 (s - 1)]
    have hre : (s - 1).re = s.re - 1 := by
      simp [Complex.sub_re]
    rw [hre]
  have heq : ∫ t in (1/(N:ℝ))..1, ‖(t : ℂ) ^ (s - 1) * (L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))‖
      = ∫ t in (1/(N:ℝ))..1, t ^ (s.re - 1) * ‖L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ))‖ :=
    intervalIntegral.integral_congr hpt
  have hb := L1tE1t_error_integral_bound X₁ J N s.re hEnv hN2 hσ1 hσ2
  linarith [h1, heq, hb]

/-- **Complex Mellin Step-2 error bound at `s.re = 2 − δ`** (`0 < δ < 1`). -/
theorem L1tE1t_mellin_error_integral_bound_delta (X₁ : ℝ) (J N : ℕ) (s : ℂ) (δ : ℝ)
    (hEnv : ∀ t ∈ Set.Icc (1/(N:ℝ)) 1,
      |L1tR N t - 1 / (Real.exp t - 1)| ≤ L1tErrorEnv X₁ N t)
    (hN2 : 2 ≤ N) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hsre : s.re = 2 - δ) :
    ‖∫ t in (1/(N:ℝ))..1, (t : ℂ) ^ (s - 1) * (L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))‖
      ≤ 2 * ((N:ℝ) ^ δ / δ)
        + 4 * eta1Quant N * ((N:ℝ) ^ δ / δ)
        + 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (1 - δ)))
        + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / (2 - δ))
        + 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
            * (1 / (1 - δ))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (2 - δ + J))) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hσ1 : 1 < s.re := by rw [hsre]; linarith
  have hσ2 : s.re < 2 := by rw [hsre]; linarith
  have h := L1tE1t_mellin_error_integral_bound X₁ J N s hEnv hN2 hσ1 hσ2
  have hsub : 2 - (2 - δ) = δ := by ring
  have hone : (2 - δ) - 1 = 1 - δ := by ring
  have hJ : (2 - δ) + (J:ℝ) = 2 - δ + (J:ℝ) := by ring
  have hpow : (1/(N:ℝ)) ^ (-δ) = (N:ℝ) ^ δ := by
    rw [Real.rpow_neg (by positivity)]
    rw [Real.div_rpow one_pos.le hNpos.le, Real.one_rpow]
    simp
  rw [hsre, show (2 - δ) - 2 = -δ by ring, hpow] at h
  simpa [hsub, hone, hJ] using h

set_option maxHeartbeats 1600000


/-- Coefficient comparison for the `σ = 2 − δ` Step-4 bound: the six `δ`-terms are dominated by the
`1/(1−δ) ≤ 2`, `1/(2−δ) ≤ 1` simplifications (for `0 < δ ≤ 1/2`). -/
lemma L1tErrorCoeff_delta_le_simple (X₁ : ℝ) (J N : ℕ) (δ : ℝ)
    (hN : 1 ≤ N) (hδ0 : 0 < δ) (hδh : δ ≤ 1/2) :
    2 * ((N:ℝ) ^ δ / δ)
      + 4 * eta1Quant N * ((N:ℝ) ^ δ / δ)
      + 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (1 - δ)))
      + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
            * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / (2 - δ))
      + 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
          * (1 / (1 - δ))
      + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (2 - δ + J)))
    ≤ (2 + 4 * eta1Quant N) * ((N:ℝ) ^ δ / δ)
      + 576 * (vaughanU N * (1 + Real.log (N:ℝ)))
      + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
            * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2))
      + 4 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
      + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2)) := by
  have h1 : (0:ℝ) < 1 - δ := by linarith
  have h2 : (0:ℝ) < 2 - δ := by linarith
  have h3 : (0:ℝ) < 2 - δ + (J:ℝ) := by
    have hJ : (0:ℝ) ≤ (J:ℝ) := by positivity
    linarith
  have hV : (0:ℝ) ≤ vaughanU N := le_of_lt (vaughanU_pos N)
  have hL : (0:ℝ) ≤ 1 + Real.log (N:ℝ) := by
    have h1' : (0:ℝ) ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  have e1 : (1:ℝ) / (1 - δ) ≤ 2 := by
    rw [div_le_iff₀ h1]
    linarith
  have e2 : (1:ℝ) / (2 - δ) ≤ 1 := by
    rw [div_le_one h2]
    linarith
  have e3 : (1:ℝ) / (2 - δ + (J:ℝ)) ≤ 1 := by
    rw [div_le_one h3]
    linarith
  have hVlog : (0:ℝ) ≤ vaughanU N * (1 + Real.log (N:ℝ)) := mul_nonneg hV hL
  have hn₀ : (0:ℝ) ≤ (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2) := by positivity
  have hCE : (0:ℝ) ≤ (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1 := by
    have hV1 : (1:ℝ) ≤ vaughanU N := by
      unfold vaughanU
      exact Real.one_le_sqrt.mpr (by simpa [paramP] using paramP_ge_one N)
    have h2' : (0:ℝ) ≤ 1 + Real.log (vaughanU N) := by
      have h3' : (0:ℝ) ≤ Real.log (vaughanU N) := Real.log_nonneg hV1
      linarith
    have h4 : (0:ℝ) ≤ (Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) :=
      mul_nonneg (by linarith) h2'
    linarith
  have hn₀' := mul_nonneg hCE hn₀
  have hb : (0:ℝ) ≤ eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)) := by
    have h1' : (0:ℝ) ≤ eta1Quant N := by unfold eta1Quant; positivity
    have h2' : (0:ℝ) ≤ 1 + Real.log ((N:ℝ) + 2) := by
      have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
      have h3' : (0:ℝ) ≤ Real.log ((N:ℝ) + 2) := Real.log_nonneg (by linarith)
      linarith
    have hNn : (0:ℝ) ≤ (N:ℝ) := by positivity
    have h4 : (0:ℝ) ≤ eta1Quant N * (N:ℝ) := mul_nonneg h1' hNn
    have h5 : (0:ℝ) ≤ 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)) := by positivity
    linarith
  have hcN : (0:ℝ) ≤ (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2)) := by
    have h1' : (0:ℝ) ≤ 1 / (Nat.factorial J : ℝ) := by positivity
    have h2' : (0:ℝ) ≤ (N:ℝ) ^ (J + 2) := by positivity
    nlinarith [h1', h2']
  have t1 : 2 * ((N:ℝ) ^ δ / δ) + 4 * eta1Quant N * ((N:ℝ) ^ δ / δ)
      = (2 + 4 * eta1Quant N) * ((N:ℝ) ^ δ / δ) := by ring
  have t3 : 288 * (vaughanU N * ((1 + Real.log (N:ℝ)) / (1 - δ)))
      ≤ 576 * (vaughanU N * (1 + Real.log (N:ℝ))) := by
    have hstep : vaughanU N * ((1 + Real.log (N:ℝ)) / (1 - δ))
        ≤ 2 * (vaughanU N * (1 + Real.log (N:ℝ))) := by
      calc vaughanU N * ((1 + Real.log (N:ℝ)) / (1 - δ))
          = (vaughanU N * (1 + Real.log (N:ℝ))) * (1 / (1 - δ)) := by ring
        _ ≤ (vaughanU N * (1 + Real.log (N:ℝ))) * 2 :=
            mul_le_mul_of_nonneg_left e1 hVlog
        _ = 2 * (vaughanU N * (1 + Real.log (N:ℝ))) := by ring
    nlinarith [hstep]
  have t4 : 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
        * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) * (1 / (2 - δ))
      ≤ 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
        * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) := by
    have hH : (0:ℝ) ≤ 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
        * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2)) := by linarith [hn₀']
    have hstep := mul_le_mul_of_nonneg_left e2 hH
    linarith [hstep]
  have t5 : 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
        * (1 / (1 - δ))
      ≤ 4 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2))) := by
    have hB : (0:ℝ) ≤ 2 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N
        * (1 + Real.log ((N:ℝ) + 2))) := by linarith [hb]
    have hstep := mul_le_mul_of_nonneg_left e1 hB
    linarith [hstep]
  have t6 : (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (2 - δ + (J:ℝ))))
      ≤ (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2)) := by
    have hform : (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2) * (1 / (2 - δ + (J:ℝ))))
        = ((1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2))) * (1 / (2 - δ + (J:ℝ))) := by
      ring
    rw [hform]
    have hstep := mul_le_mul_of_nonneg_left e3 hcN
    linarith [hstep]
  linarith [t1, t3, t4, t5, t6]

/-- Coefficient comparison for `δ = 1/(2 log N)`: `N^δ ≤ e^{1/2} ≤ 2` gives `N^δ/δ ≤ 4 log N`. -/
lemma L1tErrorCoeff_simple_le_log (X₁ : ℝ) (J N : ℕ) (δ : ℝ)
    (hN : 3 ≤ N) (hδeq : δ = 1/(2*Real.log (N:ℝ))) :
    (2 + 4 * eta1Quant N) * ((N:ℝ) ^ δ / δ)
      + 576 * (vaughanU N * (1 + Real.log (N:ℝ)))
      + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
            * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2))
      + 4 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
      + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2))
    ≤ (8 + 16 * eta1Quant N) * Real.log (N:ℝ)
      + 576 * (vaughanU N * (1 + Real.log (N:ℝ)))
      + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
            * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2))
      + 4 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
      + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2)) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_three]
  have hlogpos : (0:ℝ) < Real.log (N:ℝ) := by linarith
  have hlogk : Real.log (N:ℝ) * (1/(2*Real.log (N:ℝ))) = 1/2 := by
    field_simp
  have hpowN : (N:ℝ) ^ δ ≤ 2 := by
    rw [hδeq, Real.rpow_def_of_pos hNpos, hlogk]
    calc Real.exp (1/2) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log (by norm_num)
  have hδinv : δ⁻¹ = 2*Real.log (N:ℝ) := by
    rw [hδeq]
    field_simp
  have h1 : (N:ℝ) ^ δ / δ ≤ 4 * Real.log (N:ℝ) := by
    rw [div_eq_mul_inv, hδinv]
    nlinarith [hpowN, hlogpos]
  have hη0 : (0:ℝ) ≤ 2 + 4 * eta1Quant N := by
    have hη : (0:ℝ) ≤ eta1Quant N := by unfold eta1Quant; positivity
    linarith
  have hstep := mul_le_mul_of_nonneg_left h1 hη0
  nlinarith [hstep]
/-- **Complex Mellin Step-2 error bound in log-coefficient form** (`N ≥ 3`, `Re s = 2 − 1/(2 log N)`). -/
theorem L1tE1t_mellin_error_integral_bound_log (X₁ : ℝ) (J N : ℕ) (s : ℂ)
    (hEnv : ∀ t ∈ Set.Icc (1/(N:ℝ)) 1,
      |L1tR N t - 1 / (Real.exp t - 1)| ≤ L1tErrorEnv X₁ N t)
    (hN : 3 ≤ N) (hsre : s.re = 2 - 1/(2*Real.log (N:ℝ))) :
    ‖∫ t in (1/(N:ℝ))..1, (t : ℂ) ^ (s - 1) * (L1t N t * E1t N t
        - (((1 / (Real.exp t - 1) : ℝ)) : ℂ)
          * (∑ j ∈ Finset.range (J + 1),
              (-(t : ℂ)) ^ j / (Nat.factorial j : ℂ) * (E1moment N j : ℂ)))‖
      ≤ (8 + 16 * eta1Quant N) * Real.log (N:ℝ)
        + 576 * (vaughanU N * (1 + Real.log (N:ℝ)))
        + 2 * (((Real.log (N:ℝ) + 1) * (1 + Real.log (vaughanU N)) + 1)
              * (((⌈X₁ * vaughanU N⌉₊ : ℕ) : ℝ) ^ 2))
        + 4 * (eta1Quant N * (N:ℝ) + 12 * vaughanU N * (1 + Real.log ((N:ℝ) + 2)))
        + (1 / (Nat.factorial J : ℝ) + 1) * ((N:ℝ) ^ (J + 2)) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have h3 : (3:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    linarith [Real.exp_one_lt_three]
  have hlogpos : (0:ℝ) < Real.log (N:ℝ) := by linarith
  set δ : ℝ := 1/(2*Real.log (N:ℝ)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδh : δ ≤ 1/2 := by
    rw [hδ]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.log (N:ℝ))]
    nlinarith [hlog1]
  have hδ1 : δ < 1 := by linarith
  have hsre' : s.re = 2 - δ := hsre
  have hdelta := L1tE1t_mellin_error_integral_bound_delta X₁ J N s δ hEnv hN2 hδpos hδ1 hsre'
  have hc1 := L1tErrorCoeff_delta_le_simple X₁ J N δ hN1 hδpos hδh
  have hc2 := L1tErrorCoeff_simple_le_log X₁ J N δ hN hδ
  linarith [hdelta, hc1, hc2]
