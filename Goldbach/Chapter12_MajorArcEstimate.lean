import Goldbach.Definitions
import Goldbach.Chapter9_PNTSmoothApproximation
import Goldbach.Chapter10_SingularSeries
import Goldbach.Chapter14_Vaughan

/-!
# Chapter 12: Major-Arc Estimates (§12.1–12.4)

§12.1 Computation of C_𝔐 (Theorem 12.1, major arcs)
§12.2 Computation of V_𝔐 (Theorem 12.2, core, major arcs)
§12.3 Computation of I_𝔐 (Theorem 12.3, major arcs)
§12.4 Fejér truncation remainder (Lemma 12.5, Corollary 12.6)
-/

open scoped BigOperators
open Complex
open Classical

noncomputable section

/-! ## Algebraic input for Theorem 12.3: I_𝔐 = C_𝔐/L + V_𝔐 (Lemma 14.2 direction) -/

/-- `two_representations (minorArcs N)`: `V_𝔐 = I_𝔐 − C_𝔐/L`, rearranged to `I_𝔐 = C_𝔐/L + V_𝔐`. -/
lemma Imin_eq_Cmin_div_add_Vmin (N : ℕ) (hN : 1 < N) :
    Imin (minorArcs N) N = Cmin (minorArcs N) N / (logN N : ℂ) + Vmin (minorArcs N) N := by
  have h := two_representations (minorArcs N) N hN
  rw [h]
  ring

/-! ## Theorem 12.1 / 12.2 (core major-arc estimates, temporarily axioms) -/

open scoped BigOperators
open Complex Classical

noncomputable section

/-- Linear upper bound for the singular series (`N ≥ 2`): `∃ C > 0, ∀ N ≥ 2, |𝔖(N)| ≤ C·N`. -/
lemma singularSeries_le_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → |singularSeries N| ≤ C * (N:ℝ) := by
  refine ⟨2 * twinPrimeConst + 1, ?_, ?_⟩
  · have h1 : 0 ≤ twinPrimeConst := twin_prime_constant_nonneg
    have h2 : 0 < twinPrimeConst := twin_prime_constant_pos
    nlinarith
  intro N hN
  have hNpos : 0 < N := by omega
  have hTPC : 0 ≤ twinPrimeConst := twin_prime_constant_nonneg
  set S := (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N) with hS
  have hmem : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ∣ N := by
    intro p hp
    rw [hS] at hp
    exact (Finset.mem_filter.mp hp).2
  have hfac_nonneg : ∀ p ∈ S, (0:ℝ) ≤ ((p:ℝ) - 1) / ((p:ℝ) - 2) := by
    intro p hp
    obtain ⟨-, hp2, -⟩ := hmem p hp
    have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    exact div_nonneg (by linarith) (by linarith)
  have hfac_le : ∀ p ∈ S, ((p:ℝ) - 1) / ((p:ℝ) - 2) ≤ (p:ℝ) := by
    intro p hp
    obtain ⟨-, hp2, -⟩ := hmem p hp
    have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    rw [div_le_iff₀ (by linarith : (0:ℝ) < (p:ℝ) - 2)]
    nlinarith
  have hsub : S ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hprime, -, hdvd⟩ := hmem p hp
    rw [Nat.mem_primeFactors]
    exact ⟨hprime, hdvd, hNpos.ne'⟩
  have hprod_le : (∏ p ∈ S, (((p:ℝ) - 1) / ((p:ℝ) - 2))) ≤ (N:ℝ) := by
    have h1 : (∏ p ∈ S, (((p:ℝ) - 1) / ((p:ℝ) - 2))) ≤ ∏ p ∈ S, (p:ℝ) :=
      Finset.prod_le_prod hfac_nonneg hfac_le
    have h2 : (∏ p ∈ S, (p:ℝ)) ≤ ∏ p ∈ N.primeFactors, (p:ℝ) := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsub
      · intro p hp
        positivity
      · intro p hp _
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have h2 : 1 ≤ p := hprime.one_lt.le
        exact_mod_cast h2
    have h3 : (∏ p ∈ N.primeFactors, (p:ℝ)) ≤ (N:ℝ) := by
      have hcast : (∏ p ∈ N.primeFactors, (p:ℝ)) = ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast]
      have hdvd : (∏ p ∈ N.primeFactors, p) ∣ N := Nat.prod_primeFactors_dvd N
      have hle : (∏ p ∈ N.primeFactors, p) ≤ N := Nat.le_of_dvd hNpos hdvd
      exact_mod_cast hle
    linarith
  rw [singular_series_euler_product N, ← hS]
  have hann : (0:ℝ) ≤ 2 * twinPrimeConst * (∏ p ∈ S, (((p:ℝ) - 1) / ((p:ℝ) - 2)))
      * (if 2 ∣ N then (1:ℝ) else 0) := by
    have hif : (0:ℝ) ≤ (if 2 ∣ N then (1:ℝ) else 0) := by split_ifs <;> norm_num
    have := Finset.prod_nonneg hfac_nonneg
    positivity
  rw [abs_of_nonneg hann]
  have hifle : (if 2 ∣ N then (1:ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have hifnn : (0:ℝ) ≤ (if 2 ∣ N then (1:ℝ) else 0) := by split_ifs <;> norm_num
  have hprodnn : (0:ℝ) ≤ ∏ p ∈ S, (((p:ℝ) - 1) / ((p:ℝ) - 2)) := Finset.prod_nonneg hfac_nonneg
  have hstep : 2 * twinPrimeConst * (∏ p ∈ S, (((p:ℝ) - 1) / ((p:ℝ) - 2)))
        * (if 2 ∣ N then (1:ℝ) else 0) ≤ 2 * twinPrimeConst * (N:ℝ) * 1 := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    · exact hifle
    · exact hifnn
    · positivity
  have hfin : 2 * twinPrimeConst * (N:ℝ) * 1 ≤ (2 * twinPrimeConst + 1) * (N:ℝ) := by
    have hpos : (0:ℝ) ≤ (N:ℝ) := by positivity
    nlinarith
  linarith [hstep, hfin]


/-- **Original Theorem 12.2**: `V_𝔐 = (𝔖(N)N/L²)(1+o(1))` (axiom, to be proved). -/
axiom Vmin_major_arc :
    Filter.Tendsto (fun N : ℕ => (‖Vmin (minorArcs N) N - (singularSeries N * (N : ℝ) / (logN N)^2)‖ : ℝ) / ((N : ℝ) / (logN N)^2)) Filter.atTop (nhds 0)

noncomputable section

open Filter Asymptotics

/-- Lemma 1 (pure algebra): `Imin − 𝔖N/L = (Cmin − N𝔖)/L + (Vmin − 𝔖N/L²) + 𝔖N/L²`. -/
lemma Imin_sub_main_decomp (N : ℕ) (hN : 1 < N) :
    Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)
      = (Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)) / (logN N : ℂ)
        + (Vmin (minorArcs N) N - ((singularSeries N * (N:ℝ) / (logN N)^2 : ℝ) : ℂ))
        + ((singularSeries N : ℂ) * (N:ℂ) / (logN N : ℂ)^2) := by
  rw [Imin_eq_Cmin_div_add_Vmin N hN]
  push_cast
  field_simp
  ring

/-- Lemma 2: for even `N`, `𝔖(N) ≥ 2C₂`. -/
lemma singularSeries_ge_two_C2' (N : ℕ) (hN : Even N) :
    2 * twinPrimeConst ≤ singularSeries N := by
  have hge1 : (1:ℝ) ≤ ∏ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ p ∣ N),
      (((p:ℝ) - 1) / ((p:ℝ) - 2)) := by
    apply Finset.one_le_prod
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have h3 : (3:ℝ) ≤ (p:ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
    rw [le_div_iff₀ (by linarith : (0:ℝ) < (p:ℝ) - 2)]
    linarith
  have h2dvd : (2:ℕ) ∣ N := by rcases hN with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have hind : (if 2 ∣ N then (1:ℝ) else 0) = 1 := by rw [if_pos h2dvd]
  unfold singularSeries
  rw [hind]
  have hTPC : (0:ℝ) < twinPrimeConst := twin_prime_constant_pos
  nlinarith [hge1, hTPC]


end
