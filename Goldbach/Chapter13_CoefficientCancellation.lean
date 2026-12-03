import Goldbach.Definitions
import Goldbach.Chapter5_WeightedSubstitution
import Goldbach.Chapter6_MainTermIdentity
import Goldbach.Chapter7_MajorArcs
import Goldbach.Chapter10_SingularSeries
import Goldbach.Chapter12_MajorArcEstimate
import Goldbach.Chapter12m_FejerGcd
import Goldbach.Chapter14_Vaughan
import Goldbach.Chapter13a_MajorArcUtility

/-!
# Chapter 13: Coefficient Cancellation and Synthesis (§13.1–13.4)
-/

open scoped BigOperators
open Complex
open Classical
open Filter
open Asymptotics

noncomputable section

/-- `mainI = I_𝔐 + I_𝔪` (full-circle integral = major arcs + minor arcs). -/
lemma mainI_eq_Imin_add (N : ℕ) :
    mainI N = Imin (minorArcs N) N + Imin (majorArcs N) N := by
  -- mainI = ∫_{Icc 0 1} (F·S0·phase) = ∫_{Icc 0 1} (F·S0·e)
  have hmain : mainI N = ∫ x in Set.Icc (0 : ℝ) 1, F N x * S0 N x * e (-(N : ℝ) * x) := by
    unfold mainI
    have hphase : (fun α : ℝ => F N α * S0 N α * phase N α) = (fun α : ℝ => F N α * S0 N α * e (-(N : ℝ) * α)) := by
      funext α; simp [phase]
    rw [hphase]
    exact integral01_eq_setIntegral (fun α : ℝ => F N α * S0 N α * e (-(N : ℝ) * α))
  have hf : MeasureTheory.IntegrableOn (fun x : ℝ => F N x * S0 N x * e (-(N : ℝ) * x)) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
    exact (((continuous_F N).mul (continuous_S0 N)).mul (continuous_e_term (-(N : ℝ)))).integrableOn_Icc
  have hmaj : MeasurableSet (majorArcs N) := measurableSet_majorArcs N
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1, hx.2.1⟩
  have hminor : Imin (majorArcs N) N = (∫ x in Set.Icc (0 : ℝ) 1, F N x * S0 N x * e (-(N : ℝ) * x)) - (∫ x in majorArcs N, F N x * S0 N x * e (-(N : ℝ) * x)) := by
    unfold Imin minorArcIntegral
    simpa using (MeasureTheory.setIntegral_sdiff hmaj hf hsub)
  have hmajor : Imin (minorArcs N) N = ∫ x in majorArcs N, F N x * S0 N x * e (-(N : ℝ) * x) := by
    unfold Imin minorArcIntegral
    rw [Icc_diff_minorArcs_eq_majorArcs N]
  rw [hmain, hminor, hmajor]
  ring

/-- `C = C_𝔐 + C_𝔪` (full-circle integral = major arcs + minor arcs). -/
lemma C_eq_Cmin_add (N : ℕ) :
    C N = Cmin (minorArcs N) N + Cmin (majorArcs N) N := by
  have hmain : C N = ∫ x in Set.Icc (0 : ℝ) 1, F N x * F N x * e (-(N : ℝ) * x) := by
    unfold C
    have hphase : (fun α : ℝ => F N α * F N α * phase N α) = (fun α : ℝ => F N α * F N α * e (-(N : ℝ) * α)) := by
      funext α; simp [phase]
    rw [hphase]
    exact integral01_eq_setIntegral (fun α : ℝ => F N α * F N α * e (-(N : ℝ) * α))
  have hf : MeasureTheory.IntegrableOn (fun x : ℝ => F N x * F N x * e (-(N : ℝ) * x)) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
    exact (((continuous_F N).mul (continuous_F N)).mul (continuous_e_term (-(N : ℝ)))).integrableOn_Icc
  have hmaj : MeasurableSet (majorArcs N) := measurableSet_majorArcs N
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1, hx.2.1⟩
  have hminor : Cmin (majorArcs N) N = (∫ x in Set.Icc (0 : ℝ) 1, F N x * F N x * e (-(N : ℝ) * x)) - (∫ x in majorArcs N, F N x * F N x * e (-(N : ℝ) * x)) := by
    unfold Cmin minorArcIntegral
    simpa using (MeasureTheory.setIntegral_sdiff hmaj hf hsub)
  have hmajor : Cmin (minorArcs N) N = ∫ x in majorArcs N, F N x * F N x * e (-(N : ℝ) * x) := by
    unfold Cmin minorArcIntegral
    rw [Icc_diff_minorArcs_eq_majorArcs N]
  rw [hmain, hminor, hmajor]
  ring

/-! ## Theorem 13.1 (coefficient cancellation 2−1=1, major-arc asymptotics) -/

/-- Pointwise ε bound: `‖2I/L − C/L² − 𝔖N/L²‖ ≤ ε·(𝔖N/L²)` (for sufficiently large even `N`). -/
lemma coefficient_rel_bound_eventually (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      ‖2 * Imin (minorArcs N) N / (logN N : ℂ) - Cmin (minorArcs N) N / ((logN N : ℂ)^2)
        - ((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)‖
        ≤ eps * (singularSeries N * (N:ℝ) / (logN N)^2) := by
  have hTPC : (0:ℝ) < twinPrimeConst := twin_prime_constant_pos
  have h2C : (0:ℝ) < 2 * twinPrimeConst := by linarith
  have hI : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      ‖Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)‖
        ≤ eps / 4 * (singularSeries N * (N:ℝ) / logN N) :=
    Goldbach.MainTermSharp.Imin_rel_bound_eventually (eps / 4) (by positivity)
  have hC : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}),
      ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖ / (N:ℝ)
        ≤ eps * 2 * twinPrimeConst / 4 := by
    have hC0 : ∀ᶠ n : ℕ in Filter.atTop,
        ‖Cmin (minorArcs (2*n)) (2*n) - (((2*n:ℕ):ℝ) * singularSeries (2*n) : ℂ)‖ / ((2*n:ℕ):ℝ) ≤ eps * 2 * twinPrimeConst / 4 :=
      Goldbach.MainTermSharp.Goldbach.MainTermSharp.Cmin_even_o.eventually (eventually_le_nhds (by positivity : (0:ℝ) < eps * 2 * twinPrimeConst / 4))
    rw [Filter.eventually_inf_principal]
    rw [Filter.eventually_atTop] at hC0 ⊢
    obtain ⟨M, hM⟩ := hC0
    refine ⟨2*M, fun N hN hEven => ?_⟩
    obtain ⟨k, hk⟩ := hEven
    have hk2 : N = 2*k := by omega
    rw [hk2]
    have hEq : (↑(↑(2*k) * singularSeries (2*k)) : ℂ) = (↑↑(2*k) * ↑(singularSeries (2*k))) := by
      push_cast
      ring
    rw [hEq]
    exact hM k (by omega)
  have hbase : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}), 3 ≤ N ∧ Even N := by
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN hEv
    exact ⟨hN, hEv⟩
  filter_upwards [hI, hC, hbase] with N hIN hCN hb
  obtain ⟨h3N, hev⟩ := hb
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hLpos : 0 < logN N := Real.log_pos hN1
  have hS : 2 * twinPrimeConst ≤ singularSeries N := singularSeries_ge_two_C2' N hev
  have hSpos : 0 < singularSeries N := lt_of_lt_of_le (by linarith) hS
  have hCN' : ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖
      ≤ eps * 2 * twinPrimeConst / 4 * (N:ℝ) := by
    have h := hCN
    rw [div_le_iff₀ hNpos] at h
    exact h
  have hLne : (logN N : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
  have hdecomp : 2 * Imin (minorArcs N) N / (logN N : ℂ) - Cmin (minorArcs N) N / ((logN N : ℂ)^2)
        - ((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)
      = 2 * (Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)) / (logN N : ℂ)
        - (Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)) / ((logN N : ℂ)^2) := by
    push_cast
    field_simp [hLne]
    ring
  have htri : ‖2 * (Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)) / (logN N : ℂ)
        - (Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)) / ((logN N : ℂ)^2)‖
      ≤ 2 * ‖Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)‖ / logN N
        + ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖ / (logN N)^2 := by
    have h1 := norm_sub_le (2 * (Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)) / (logN N : ℂ))
      ((Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)) / ((logN N : ℂ)^2))
    have h2 : ‖2 * (Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)) / (logN N : ℂ)‖
        = 2 * ‖Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)‖ / logN N := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
      norm_num
    have h3 : ‖(Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)) / ((logN N : ℂ)^2)‖
        = ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖ / (logN N)^2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
    linarith [h1, h2, h3]
  have hden : ‖((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)‖
      = singularSeries N * (N:ℝ) / (logN N)^2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul]
    have h1 : |(N:ℝ)| = (N:ℝ) := abs_of_pos hNpos
    have h2 : |(logN N)^2| = (logN N)^2 := abs_of_pos (by positivity)
    have h3 : |singularSeries N| = singularSeries N := abs_of_pos hSpos
    rw [h1, h2, h3]
  have hn1 : 2 * ‖Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)‖ / logN N
      ≤ 2 * (eps / 4 * (singularSeries N * (N:ℝ) / logN N)) / logN N := by
    apply div_le_div_of_nonneg_right _ hLpos.le
    linarith [hIN]
  have hn1' : 2 * (eps / 4 * (singularSeries N * (N:ℝ) / logN N)) / logN N
      = eps / 2 * (singularSeries N * (N:ℝ) / (logN N)^2) := by
    field_simp [hLne]
    ring
  have hn2 : ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖ / (logN N)^2
      ≤ (eps * 2 * twinPrimeConst / 4 * (N:ℝ)) / (logN N)^2 :=
    div_le_div_of_nonneg_right hCN' (by positivity)
  have hn2' : (eps * 2 * twinPrimeConst / 4 * (N:ℝ)) / (logN N)^2
      ≤ eps / 2 * (singularSeries N * (N:ℝ) / (logN N)^2) := by
    have hcoe : eps * 2 * twinPrimeConst / 4 ≤ eps / 2 * singularSeries N := by
      nlinarith [hS, heps]
    calc (eps * 2 * twinPrimeConst / 4 * (N:ℝ)) / (logN N)^2
        = (eps * 2 * twinPrimeConst / 4) * ((N:ℝ) / (logN N)^2) := by ring
      _ ≤ (eps / 2 * singularSeries N) * ((N:ℝ) / (logN N)^2) :=
          mul_le_mul_of_nonneg_right hcoe (by positivity)
      _ = eps / 2 * (singularSeries N * (N:ℝ) / (logN N)^2) := by ring
  rw [hdecomp]
  calc ‖2 * (Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)) / (logN N : ℂ)
        - (Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)) / ((logN N : ℂ)^2)‖
      ≤ 2 * ‖Imin (minorArcs N) N - ((singularSeries N * (N : ℝ) / logN N : ℝ) : ℂ)‖ / logN N
          + ‖Cmin (minorArcs N) N - ((N:ℝ) * singularSeries N : ℝ)‖ / (logN N)^2 := htri
    _ ≤ 2 * (eps / 4 * (singularSeries N * (N:ℝ) / logN N)) / logN N
          + (eps * 2 * twinPrimeConst / 4 * (N:ℝ)) / (logN N)^2 := by linarith [hn1, hn2]
    _ = eps / 2 * (singularSeries N * (N:ℝ) / (logN N)^2)
          + (eps * 2 * twinPrimeConst / 4 * (N:ℝ)) / (logN N)^2 := by rw [hn1']
    _ ≤ eps / 2 * (singularSeries N * (N:ℝ) / (logN N)^2)
          + eps / 2 * (singularSeries N * (N:ℝ) / (logN N)^2) := by linarith [hn2']
    _ = eps * (singularSeries N * (N:ℝ) / (logN N)^2) := by ring

/-- Theorem 13.1 = original equation (13.1): `2I_𝔐/L − C_𝔐/L² = (𝔖(N)N/L²)(1+o(1))`. -/
theorem coefficient_cancellation :
    (fun N : ℕ => 2 * Imin (minorArcs N) N / (logN N : ℂ) - Cmin (minorArcs N) N / ((logN N : ℂ)^2)
        - ((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ))
      =o[Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}]
      (fun N : ℕ => ((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)) := by
  rw [isLittleO_iff]
  intro c hc
  have hbase : ∀ᶠ N : ℕ in (Filter.atTop ⊓ Filter.principal {N : ℕ | Even N}), 3 ≤ N ∧ Even N := by
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN hEv
    exact ⟨hN, hEv⟩
  filter_upwards [coefficient_rel_bound_eventually c hc, hbase] with N hbound hb
  obtain ⟨h3N, hev⟩ := hb
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hLpos : 0 < logN N := Real.log_pos hN1
  have hS : 2 * twinPrimeConst ≤ singularSeries N := singularSeries_ge_two_C2' N hev
  have hSpos : 0 < singularSeries N := lt_of_lt_of_le (by have := twin_prime_constant_pos; linarith) hS
  have hden : ‖((singularSeries N * (N : ℝ) / (logN N)^2 : ℝ) : ℂ)‖
      = singularSeries N * (N:ℝ) / (logN N)^2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul]
    have h1 : |(N:ℝ)| = (N:ℝ) := abs_of_pos hNpos
    have h2 : |(logN N)^2| = (logN N)^2 := abs_of_pos (by positivity)
    have h3 : |singularSeries N| = singularSeries N := abs_of_pos hSpos
    rw [h1, h2, h3]
  rw [hden]
  exact hbound

/-! ## Theorem 13.5 (major-arc conclusion, exact identity) -/

/-- Theorem 13.5 (exact form): `R(N) = [2I_𝔐/L − C_𝔐/L²] + 2V_𝔪/L + C_𝔪/L² + E₂`. -/
theorem major_arc_conclusion (N : ℕ) (hN : 1 < N) :
    (goldbachReps N : ℂ) = 2 * Imin (minorArcs N) N / (logN N : ℂ)
      - Cmin (minorArcs N) N / ((logN N : ℂ)^2)
      + 2 * Vmin (majorArcs N) N / (logN N : ℂ)
      + Cmin (majorArcs N) N / ((logN N : ℂ)^2) + E2int N := by
  rw [main_term_identity N hN]
  rw [mainI_eq_Imin_add N, C_eq_Cmin_add N]
  have hrel := two_representations (majorArcs N) N hN
  rw [show Imin (majorArcs N) N = Cmin (majorArcs N) N / (logN N : ℂ) + Vmin (majorArcs N) N from by
    rw [hrel]
    ring]
  ring

end
