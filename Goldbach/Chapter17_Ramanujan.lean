import Goldbach.Definitions
import Goldbach.Chapter7_MajorArcs
import Goldbach.Chapter10_SingularSeries
import Goldbach.Chapter14_Vaughan
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Chapter 17: The Ramanujan Expansion and Moments of κ

Objects of Chapter 17: the Ramanujan expansion of kappa(k) = ∫_m e(k alpha) dalpha
(Theorem 17.1), the pointwise bound (Corollary 17.2), the zero moments
(Theorem 17.3), the exact even-moment bound (Lemma 17.3a), the moment
expansions and bounds (Propositions 17.4-17.5), the smooth cancellation
(Lemma 17.6), and the k-domain proof of V_m = o(N/L) (Propositions
17.7-17.10, Theorem 17.11).
-/

open scoped BigOperators

noncomputable section

lemma kappa_zero (N : ℕ) : kappa N 0 = (MeasureTheory.volume (minorArcs N)).toReal := by
  unfold kappa
  have h : (fun α : ℝ => (e (((0 : ℤ) : ℝ) * α)).re) = fun _ => (1 : ℝ) := by
    funext α
    simp [e]
  rw [h]
  rw [MeasureTheory.integral_const]
  simp [MeasureTheory.Measure.real, MeasureTheory.Measure.restrict_apply]

/-- The divisor-count function `τ(n)` (used in Corollary 17.2). -/
def divisorCount (n : ℕ) : ℝ :=
  ((Finset.range (n + 1)).filter (fun d => d ∣ n)).card
/-- τ(n) ≤ n (n > 0; τ(0)=1 so n>0 is needed). -/
lemma divisorCount_le_self (n : ℕ) (hn : 0 < n) : divisorCount n ≤ (n : ℝ) := by
  unfold divisorCount
  have hsub : (Finset.range (n + 1)).filter (fun d => d ∣ n) ⊆ (Finset.range (n + 1)).erase 0 := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_filter.mp hx |>.1⟩
    intro hx0
    have hdvd : 0 ∣ n := by simpa [hx0] using (Finset.mem_filter.mp hx).2
    exact (Nat.ne_of_gt hn) (Nat.eq_zero_of_zero_dvd hdvd)
  have hcard : ((Finset.range (n + 1)).filter (fun d => d ∣ n)).card ≤ n := by
    exact le_trans (Finset.card_le_card hsub) (by
      rw [Finset.card_erase_of_mem (by simp : 0 ∈ Finset.range (n + 1))]
      rw [Finset.card_range]
      omega
    )
  exact_mod_cast hcard

/-- |c_q(m)| ≤ q·τ(q) (sharp Ramanujan sum bound, input of the kappa bound). -/
lemma ramanujanSum_abs_le (q m : ℕ) : |ramanujanSum q m| ≤ (q : ℝ) * divisorCount q := by
  by_cases hq : q = 0
  · subst q
    simp [ramanujanSum, moebius, divisorCount]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    unfold ramanujanSum
    calc
      |∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m), (d : ℝ) * moebius (q / d)|
        ≤ ∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m), |(d : ℝ) * moebius (q / d)| := by
          simpa using (norm_sum_le ((Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m)) (fun d => (d : ℝ) * moebius (q / d)))
      _ ≤ ∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m), (d : ℝ) := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          have hd' : 0 ≤ (d : ℝ) := by positivity
          rw [abs_mul, abs_of_nonneg hd']
          exact mul_le_of_le_one_right hd' (moebius_abs_le_one (q / d))
      _ ≤ (q : ℝ) * divisorCount q := by
          have hsub : ((Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m)) ⊆ (Finset.range (q + 1)).filter (fun d => d ∣ q) := by
            intro x hx
            rw [Finset.mem_filter]
            exact ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.1⟩
          have hcard : ((Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m)).card ≤ divisorCount q := by
            unfold divisorCount
            exact_mod_cast (Finset.card_le_card hsub)
          calc
            (∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m), (d : ℝ)) ≤ ∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m), (q : ℝ) := by
              refine Finset.sum_le_sum (fun d hd => ?_)
              have hdlt : d < q + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
              exact_mod_cast (Nat.le_of_lt_succ hdlt)
            _ = ((Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m)).card * (q : ℝ) := by simp
            _ ≤ divisorCount q * (q : ℝ) := by
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity : 0 ≤ (q : ℝ))
            _ = (q : ℝ) * divisorCount q := by ring

/-- τ(p) = 2 (prime). -/
lemma divisorCount_prime (p : ℕ) (hp : p.Prime) : divisorCount p = 2 := by
  unfold divisorCount
  have hfilter : (Finset.range (p + 1)).filter (fun d => d ∣ p) = {1, p} := by
    ext d
    by_cases hd : d ≤ p
    · simp [Finset.mem_filter, Finset.mem_range, hd, Nat.dvd_prime hp]
    · simp [Finset.mem_filter, Finset.mem_range, hd, Nat.dvd_prime hp]
      have hp2 : 2 ≤ p := hp.two_le
      omega
  rw [hfilter]
  have h1p : (1 : ℕ) ≠ p := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  exact_mod_cast (Finset.card_pair h1p)
/-- τ(2) = 2. -/
lemma divisorCount_two : divisorCount 2 = 2 := by
  exact divisorCount_prime 2 (by norm_num : (2 : ℕ).Prime)








/-- τ(n) = #(n.divisors) (bridge to Nat.divisors, n > 0). -/
lemma divisorCount_eq_card_divisors (n : ℕ) (hn : 0 < n) : divisorCount n = (n.divisors.card : ℝ) := by
  unfold divisorCount
  have hfilter : (Finset.range (n + 1)).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    rw [Nat.mem_divisors]
    constructor
    · intro h
      exact ⟨(Finset.mem_filter.mp h).2, ne_of_gt hn⟩
    · intro h
      rw [Finset.mem_filter]
      refine ⟨?_, h.1⟩
      rw [Finset.mem_range]
      have hle : d ≤ n := Nat.le_of_dvd hn h.1
      omega
  rw [hfilter]
/-- τ(p^k) = k+1 (prime power). -/
lemma divisorCount_prime_pow (p k : ℕ) (hp : p.Prime) : divisorCount (p ^ k) = (k + 1 : ℝ) := by
  rw [divisorCount_eq_card_divisors (p ^ k) (pow_pos hp.pos k)]
  rw [Nat.divisors_prime_pow hp k]
  rw [Finset.card_map]
  simp


/-- τ(0) = 1 (0∣0). -/
lemma divisorCount_zero : divisorCount 0 = 1 := by
  unfold divisorCount
  norm_num

/-- τ(1) = 1 (divisor-sum base). -/
lemma divisorCount_one : divisorCount 1 = 1 := by
  unfold divisorCount
  norm_num

/-- 0 < τ(n) (n > 0). -/
lemma divisorCount_pos (n : ℕ) (hn : 0 < n) : 0 < divisorCount n := by
  unfold divisorCount
  have h1 : 1 ∈ (Finset.range (n + 1)).filter (fun d => d ∣ n) := by
    simp [hn]
  have hcard : 0 < ((Finset.range (n + 1)).filter (fun d => d ∣ n)).card := by
    exact Finset.card_pos.mpr ⟨1, h1⟩
  exact_mod_cast hcard




/-- `R(k) = ∑_{n+p = N+k} Λ(n) · ρ_p` (weighted additive convolution, Proposition 17.7). -/
def RCount (N : ℕ) (k : ℤ) : ℝ :=
  ∑ n ∈ (Finset.range (N + 1)).filter (fun n =>
      vonMangoldt n ≠ 0 ∧ ((N : ℤ) + k).toNat - n ≤ N ∧ (((N : ℤ) + k).toNat - n).Prime),
    vonMangoldt n * weight N (((N : ℤ) + k).toNat - n)

/-- `R(k) ≥ 0` (weighted additive convolution of the nonnegative `Λ` and `ρ`). -/
lemma RCount_nonneg (N : ℕ) (k : ℤ) : 0 ≤ RCount N k := by
  unfold RCount
  apply Finset.sum_nonneg
  intro n hn
  rw [Finset.mem_filter, Finset.mem_range] at hn
  have hprime : (((N : ℤ) + k).toNat - n).Prime := hn.2.2.2
  have hle : ((N : ℤ) + k).toNat - n ≤ N := hn.2.2.1
  have hN2 : 1 < N := by
    have := Nat.Prime.two_le hprime
    omega
  exact mul_nonneg (vonMangoldt_nonneg n) (weight_nonneg N _ hN2 (Nat.Prime.pos hprime) hle)

/-- `R(k) = 0` when `N + k < 0` (the underlying sum over `n+p = N+k` is empty). -/
lemma RCount_eq_zero_of_neg (N : ℕ) (k : ℤ) (hk : (N : ℤ) + k < 0) : RCount N k = 0 := by
  unfold RCount
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_filter] at hn
  have h0 : ((N : ℤ) + k).toNat = 0 := Int.toNat_of_nonpos (le_of_lt hk)
  rw [h0] at hn
  obtain ⟨_, h2, h3, h4⟩ := hn
  simp only [Nat.zero_sub] at h4
  exact absurd h4 (by norm_num : ¬ Nat.Prime 0)

/-- `R(k) = 0` when `N + k > 2N` (the underlying sum over `n+p = N+k` is empty). -/
lemma RCount_eq_zero_of_gt (N : ℕ) (k : ℤ) (hk : 2 * (N : ℤ) < (N : ℤ) + k) : RCount N k = 0 := by
  unfold RCount
  apply Finset.sum_eq_zero
  intro n hn
  rw [Finset.mem_filter, Finset.mem_range] at hn
  have hnonneg : 0 ≤ (N : ℤ) + k := by omega
  have hM : (((N : ℤ) + k).toNat : ℤ) = (N : ℤ) + k := Int.toNat_of_nonneg hnonneg
  have hnN : n ≤ N := by omega
  have hpN : ((N : ℤ) + k).toNat - n ≤ N := hn.2.2.1
  have hnle : n ≤ ((N : ℤ) + k).toNat := by omega
  omega

/-- The symmetric partial sum sum_{|k| ≤ J} f k. -/
def symPartialSum (J : ℕ) (f : ℤ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range (J + 1), f (k : ℤ)) + (∑ k ∈ Finset.range J, f (-((k + 1 : ℕ) : ℤ)))

lemma symPartialSum_odd_eq_zero (J : ℕ) (f : ℤ → ℝ) (hodd : ∀ k : ℤ, f (-k) = -f k) :
    symPartialSum J f = 0 := by
  unfold symPartialSum
  have hf0 : f (0 : ℤ) = 0 := by
    have h : f (0 : ℤ) = -f (0 : ℤ) := by simpa [neg_zero] using hodd (0 : ℤ)
    nlinarith [h]
  have hsum : (∑ k ∈ Finset.range (J + 1), f (k : ℤ)) = (∑ k ∈ Finset.range J, f (((k + 1 : ℕ) : ℤ))) := by
    rw [Finset.sum_range_succ' (fun k : ℕ => f (k : ℤ)) J]
    rw [show f ((0 : ℕ) : ℤ) = 0 from by simpa using hf0, add_zero]
  have hneg : (∑ k ∈ Finset.range J, f (-((k + 1 : ℕ) : ℤ))) = -(∑ k ∈ Finset.range J, f (((k + 1 : ℕ) : ℤ))) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    exact hodd ((k + 1 : ℕ) : ℤ)
  rw [hsum, hneg]
  ring

lemma sum_range_sym (J : ℕ) (f : ℤ → ℝ) :
    (∑ k ∈ Finset.range (2 * J + 1), f ((k : ℤ) - (J : ℤ))) = symPartialSum J f := by
  unfold symPartialSum
  rw [show (2 * J + 1) = J + (J + 1) by omega]
  rw [Finset.sum_range_add (fun k : ℕ => f ((k : ℤ) - (J : ℤ))) J (J + 1)]
  have h1 : (∑ k ∈ Finset.range J, f ((k : ℤ) - (J : ℤ))) = (∑ k ∈ Finset.range J, f (-((k + 1 : ℕ) : ℤ))) := by
    rw [← Finset.sum_range_reflect (fun m : ℕ => f ((m : ℤ) - (J : ℤ))) J]
    apply Finset.sum_congr rfl
    intro m hm
    congr 1
    have hm' : m ≤ J - 1 := by have hmm := Finset.mem_range.mp hm; omega
    rw [Nat.cast_sub hm']
    have hJ1 : 1 ≤ J := by
      have hmm : m < J := Finset.mem_range.mp hm
      omega
    rw [Nat.cast_sub hJ1]
    rw [Nat.cast_one]
    rw [Nat.cast_add]
    ring_nf
  have h2 : (∑ k ∈ Finset.range (J + 1), f (((J + k : ℕ) : ℤ) - (J : ℤ))) = (∑ k ∈ Finset.range (J + 1), f (k : ℤ)) := by
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    rw [Nat.cast_add]
    ring_nf
  rw [h1, h2]
  rw [add_comm]

lemma dirichletKernel_im (J : ℕ) (α : ℝ) :
    (dirichletKernel J α).im = 0 := by
  unfold dirichletKernel
  rw [Complex.im_sum]
  simp_rw [e_im]
  simp_rw [← Int.cast_sub]
  rw [sum_range_sym J (fun m => Real.sin (2 * Real.pi * ((m : ℝ) * α)))]
  apply symPartialSum_odd_eq_zero
  intro k
  rw [Int.cast_neg]
  rw [show 2 * Real.pi * (-(k : ℝ) * α) = -(2 * Real.pi * ((k : ℝ) * α)) from by ring]
  rw [Real.sin_neg]

lemma symPartialSum_kappa_eq_dirichlet_integral (N : ℕ) (J : ℕ) :
    symPartialSum J (fun k => kappa N k) = ∫ α in minorArcs N, (dirichletKernel J α).re := by
  rw [← sum_range_sym J (fun k => kappa N k)]
  unfold kappa
  have hI : ∀ k ∈ Finset.range (2 * J + 1), MeasureTheory.Integrable (fun α : ℝ => (e (((k : ℤ) - (J : ℤ) : ℝ) * α)).re) (MeasureTheory.volume.restrict (minorArcs N)) := by
    intro k hk
    have hcont : Continuous fun α => (e (((k : ℤ) - (J : ℤ) : ℝ) * α)).re := by
      exact Complex.continuous_re.comp (e_differentiable.continuous.comp (continuous_const.mul continuous_id))
    have hIcc : MeasureTheory.IntegrableOn (fun α => (e (((k : ℤ) - (J : ℤ) : ℝ) * α)).re) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := hcont.integrableOn_Icc
    have hsub : minorArcs N ⊆ Set.Icc (0 : ℝ) 1 := by intro x hx; exact hx.1
    exact hIcc.mono hsub le_rfl
  simp_rw [Int.cast_sub]
  rw [← MeasureTheory.integral_finset_sum (Finset.range (2 * J + 1)) hI]
  simp_rw [← Complex.re_sum]
  unfold dirichletKernel
  rfl

lemma majorArcs_contains_right_neighborhood (N : ℕ) (hN : 0 < N) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Set.Icc (0 : ℝ) ε, x ∈ majorArcs N := by
  let ε : ℝ := min (1 / 2) (1 / arcScale N)
  refine ⟨ε, ?_, ?_⟩
  · have hscale : 0 < arcScale N := arcScale_pos N hN
    have h1 : 0 < 1 / arcScale N := one_div_pos.mpr hscale
    exact lt_min (by norm_num) h1
  · intro x hx
    unfold majorArcs
    constructor
    · exact hx.1
    constructor
    · linarith [le_trans hx.2 (min_le_left _ _)]
    refine ⟨1, by norm_num, ?_, 0, by norm_num, ?_, ?_⟩
    · simpa [paramP] using paramP_ge_one N
    · norm_num [Nat.Coprime]
    · have hx12 : x ≤ 1 / 2 := le_trans hx.2 (min_le_left _ _)
      have hxq : x ≤ 1 / arcScale N := le_trans hx.2 (min_le_right _ _)
      norm_num [distToInteger_eq_self x hx.1 hx12]
      rw [arcHalfWidth]
      norm_num
      simpa using hxq

lemma minorArcsIndicator_continuousAt_zero (N : ℕ) (hN : 0 < N) :
    ContinuousAt (minorArcsIndicator N) (0 : ℝ) := by
  have heventually : ∀ᶠ y in nhds (0 : ℝ), minorArcsIndicator N y = 0 := by
    rcases majorArcs_contains_right_neighborhood N hN with ⟨ε, hε, hεmem⟩
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, ?_⟩
    intro y hy
    by_cases hyneg : y < 0
    · unfold minorArcsIndicator
      have hnot : y ∉ minorArcs N := by
        intro h
        exact (not_lt_of_ge h.1.1) hyneg
      simp [hnot]
    · unfold minorArcsIndicator
      have hypos : 0 ≤ y := le_of_not_gt hyneg
      have hyε : y ≤ ε := by
        have hb : |y| < ε := by simpa [dist_eq_norm] using hy
        exact le_of_lt (abs_lt.mp hb).2
      have hymaj : y ∈ majorArcs N := hεmem y ⟨hypos, hyε⟩
      have hnot : y ∉ minorArcs N := by
        intro h
        exact h.2 hymaj
      simp [hnot]
  have hEq : (fun _ : ℝ => (0 : ℂ)) =ᶠ[nhds (0 : ℝ)] minorArcsIndicator N := by
    filter_upwards [heventually] with y hy
    exact hy.symm
  exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) (0 : ℝ)).congr hEq

lemma eVariationOn_const (c : ℂ) (s : Set ℝ) : eVariationOn (fun _ : ℝ => c) s = 0 := by
  rw [eVariationOn.eq_zero_iff]
  intro x hx y hy
  simp

/-- A constant function has bounded variation. -/
lemma BoundedVariationOn_const (c : ℂ) (s : Set ℝ) : BoundedVariationOn (fun _ : ℝ => c) s := by
  rw [BoundedVariationOn, eVariationOn_const c s]
  simp

lemma eVariationOn_indicator_self (a b : ℝ) (hab : a ≤ b) :
    eVariationOn (Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ))) (Set.Icc a b) = 0 := by
  rw [eVariationOn.eq_zero_iff]
  intro x hx y hy
  simp [Set.indicator_of_mem hx, Set.indicator_of_mem hy]

lemma eVariationOn_indicator_left_jump (a b c : ℝ) (hc : c < a) (hab : a ≤ b) :
    eVariationOn (Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ))) (Set.Icc c a) = 1 := by
  let f : ℝ → ℝ := Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ))
  have hmono : MonotoneOn f (Set.Icc c a) := by
    intro x hx y hy hxy
    dsimp [f]
    by_cases hyeq : y = a
    · subst y
      by_cases hxmem : x ∈ Set.Icc a b
      · simp [hxmem, hab]
      · simp [hxmem, hab]
    · have hy_not : y ∉ Set.Icc a b := by
        intro hyab
        exact hyeq (le_antisymm hy.2 hyab.1)
      have hx_not : x ∉ Set.Icc a b := by
        intro hxab
        have hylt : y < a := lt_of_le_of_ne hy.2 hyeq
        linarith [hxab.1, hxy, hylt]
      simp [hy_not, hx_not]
  simpa [f, hab, not_le_of_gt hc, Set.inter_self] using
    (MonotoneOn.eVariationOn_eq hmono (by simp [le_of_lt hc] : c ∈ Set.Icc c a) (by simp [le_of_lt hc] : a ∈ Set.Icc c a))

lemma eVariationOn_indicator_right_jump (a b d : ℝ) (hab : a ≤ b) (hd : b < d) :
    eVariationOn (Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ))) (Set.Icc b d) = 1 := by
  let φ : ℝ → ℝ := fun x => -x
  let f' : ℝ → ℝ := Set.indicator (Set.Icc (-b) (-a)) (fun _ => (1 : ℝ))
  have hφ : AntitoneOn φ (Set.Icc b d) := by
    intro x hx y hy hxy
    dsimp [φ]
    linarith
  have hcomp := eVariationOn.comp_eq_of_antitoneOn f' φ hφ
  have hfg : f' ∘ φ = Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) := by
    funext x
    dsimp [f', φ]
    by_cases hx : x ∈ Set.Icc a b
    · have hxneg : -x ∈ Set.Icc (-b) (-a) := by
        rw [Set.mem_Icc] at hx ⊢
        constructor <;> linarith [hx.1, hx.2]
      simp [hxneg, hx]
    · have hxneg : -x ∉ Set.Icc (-b) (-a) := by
        intro h
        apply hx
        rw [Set.mem_Icc] at h ⊢
        constructor <;> linarith [h.1, h.2]
      simp [hxneg, hx]
  have hpre : φ '' (Set.Icc b d) = Set.Icc (-d) (-b) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      dsimp [φ] at *
      constructor <;> linarith [hx.1, hx.2]
    · intro hy
      refine ⟨-y, ?_, ?_⟩
      · constructor <;> linarith [hy.1, hy.2]
      · dsimp [φ]; ring
  rw [← hfg, hcomp, hpre]
  exact eVariationOn_indicator_left_jump (-b) (-a) (-d) (by linarith : -d < -b) (by linarith : -b ≤ -a)

lemma eVariationOn_indicator_Icc_eq_two (a b c d : ℝ) (hc : c < a) (hab : a ≤ b) (hd : b < d) :
    eVariationOn (Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ))) (Set.Icc c d) = 2 := by
  let f : ℝ → ℝ := Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ))
  have h1 : eVariationOn f (Set.Icc c a) + eVariationOn f (Set.Icc a d) = eVariationOn f (Set.Icc c d) := by
    simpa [Set.Icc_inter_Icc, Set.inter_self, max_self, min_eq_right (le_trans hab (le_of_lt hd)), max_eq_right (le_of_lt hc), min_self] using
      (eVariationOn.Icc_add_Icc f (s := Set.Icc c d) (a := c) (b := a) (c := d) (le_of_lt hc) (by exact le_trans hab (le_of_lt hd)) (by exact ⟨le_of_lt hc, le_trans hab (le_of_lt hd)⟩ : a ∈ Set.Icc c d))
  have h2 : eVariationOn f (Set.Icc a b) + eVariationOn f (Set.Icc b d) = eVariationOn f (Set.Icc a d) := by
    simpa [Set.Icc_inter_Icc, Set.inter_self, max_eq_right (le_of_lt hc), min_eq_right (le_of_lt hd), max_eq_right (le_trans (le_of_lt hc) hab), min_self] using
      (eVariationOn.Icc_add_Icc f (s := Set.Icc c d) (a := a) (b := b) (c := d) hab (le_of_lt hd) (by exact ⟨le_trans (le_of_lt hc) hab, le_of_lt hd⟩))
  calc
    eVariationOn f (Set.Icc c d)
      = eVariationOn f (Set.Icc c a) + eVariationOn f (Set.Icc a d) := h1.symm
    _ = eVariationOn f (Set.Icc c a) + (eVariationOn f (Set.Icc a b) + eVariationOn f (Set.Icc b d)) := by rw [h2]
    _ = 2 := by
        rw [eVariationOn_indicator_left_jump a b c hc hab, eVariationOn_indicator_self a b hab, eVariationOn_indicator_right_jump a b d hab hd]
        norm_num

set_option maxHeartbeats 800000 in

lemma eVariationOn_add_le (f g : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (f + g) s ≤ eVariationOn f s + eVariationOn g s := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn (f + g) s]
  refine iSup_le (fun p => ?_)
  let u := p.2.1
  calc
    (∑ i ∈ Finset.range p.1, edist ((f + g) (u (i + 1))) ((f + g) (u i)))
      ≤ ∑ i ∈ Finset.range p.1, (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
        gcongr with i hi
        exact edist_add_add_le _ _ _ _
    _ = (∑ i ∈ Finset.range p.1, edist (f (u (i + 1))) (f (u i))) + (∑ i ∈ Finset.range p.1, edist (g (u (i + 1))) (g (u i))) := by
        rw [Finset.sum_add_distrib]
    _ ≤ eVariationOn f s + eVariationOn g s := by
        rw [eVariationOn.eVariationOn_eq_strictMonoOn f s, eVariationOn.eVariationOn_eq_strictMonoOn g s]
        exact add_le_add (le_iSup (fun q => ∑ i ∈ Finset.range q.1, edist (f (q.2.1 (i + 1))) (f (q.2.1 i))) p)
          (le_iSup (fun q => ∑ i ∈ Finset.range q.1, edist (g (q.2.1 (i + 1))) (g (q.2.1 i))) p)

lemma indicator_iUnion_le_sum {ι : Type*} (s : ι → Set ℝ) (t : Finset ι) (x : ℝ) :
    Set.indicator (⋃ i ∈ t, s i) (fun _ => (1 : ℝ)) x ≤ ∑ i ∈ t, Set.indicator (s i) (fun _ => (1 : ℝ)) x := by
  let g : ι → ℝ := fun j => Set.indicator (s j) (fun _ => (1 : ℝ)) x
  change Set.indicator (⋃ i ∈ t, s i) (fun _ => (1 : ℝ)) x ≤ ∑ i ∈ t, g i
  by_cases hx : x ∈ ⋃ i ∈ t, s i
  · rw [Set.indicator_of_mem hx]
    obtain ⟨i, hi, hxi⟩ : ∃ i : ι, i ∈ t ∧ x ∈ s i := by
      simpa [Set.mem_iUnion] using hx
    have hgi : g i = 1 := by simp [g, hxi]
    rw [← hgi]
    exact Finset.single_le_sum (s := t) (f := g) (fun j hj => by by_cases hxj : x ∈ s j <;> simp [g, hxj]) hi
  · simp [g, hx]
    exact Finset.sum_nonneg (fun j hj => by by_cases hxj : x ∈ s j <;> simp [g, hxj])

def constOne : ℝ → ℝ := fun _ => (1 : ℝ)
def arcOf (N : ℕ) (p : ℕ × ℕ) : Set ℝ := majorArc N p.1 p.2
noncomputable def arcIndexSet (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Nat.floor (paramP N) + 1)) ×ˢ (Finset.range (Nat.floor (paramP N) + 1))).filter
    (fun p => 1 ≤ p.1 ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1)



lemma eVariationOn_mono_of_edist_le {f g : ℝ → ℝ} (s : Set ℝ) (h : ∀ x y, edist (f x) (f y) ≤ edist (g x) (g y)) :
    eVariationOn f s ≤ eVariationOn g s := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn f s]
  refine iSup_le (fun p => ?_)
  let u := p.2.1
  calc
    (∑ i ∈ Finset.range p.1, edist (f (u (i + 1))) (f (u i)))
      ≤ ∑ i ∈ Finset.range p.1, edist (g (u (i + 1))) (g (u i)) := by
        gcongr with i hi
        exact h (u (i + 1)) (u i)
    _ ≤ eVariationOn g s := by
        rw [eVariationOn.eVariationOn_eq_strictMonoOn g s]
        exact le_iSup (fun q => ∑ i ∈ Finset.range q.1, edist (g (q.2.1 (i + 1))) (g (q.2.1 i))) p

/-- χ_𝔐 ≤ Σ indicator(arc) (pointwise). -/
lemma majorArcs_indicator_le_sum (N : ℕ) (x : ℝ) :
    Set.indicator (majorArcs N) constOne x ≤ ∑ p ∈ arcIndexSet N, Set.indicator (arcOf N p) constOne x := by
  by_cases hx : x ∈ majorArcs N
  · rw [Set.indicator_of_mem hx]
    rcases hx with ⟨hx0, hx1, q, hq1, hqP, a, haq, hcop, hdist⟩
    have hqfloor : q ≤ Nat.floor (paramP N) := Nat.le_floor hqP
    have hqa : (q, a) ∈ arcIndexSet N := by
      unfold arcIndexSet
      rw [Finset.mem_filter]
      constructor
      · rw [Finset.mem_product]
        constructor <;> rw [Finset.mem_range]
        · omega
        · omega
      · exact ⟨hq1, haq, hcop⟩
    have hmem : x ∈ arcOf N (q, a) := by
      rw [arcHalfWidth] at hdist
      unfold arcOf majorArc paramDelta paramQ
      exact ⟨hx0, hx1, hdist⟩
    have harc : Set.indicator (arcOf N (q, a)) constOne x = 1 := by
      rw [Set.indicator_of_mem hmem]
      rfl
    simp [constOne]
    rw [← harc]
    exact Finset.single_le_sum (s := arcIndexSet N) (f := fun p => Set.indicator (arcOf N p) constOne x) (fun p hp => by by_cases hxp : x ∈ arcOf N p <;> simp [constOne, hxp]) hqa
  · simp [constOne, hx]
    exact Finset.sum_nonneg (fun p hp => by by_cases hxp : x ∈ arcOf N p <;> simp [constOne, hxp])

lemma majorArcs_sum_eq_zero_of_not_mem (N : ℕ) (x : ℝ) (hx : x ∉ majorArcs N) :
    ∑ p ∈ arcIndexSet N, Set.indicator (arcOf N p) constOne x = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  have hfilter := (Finset.mem_filter.mp hp).2
  have hmem := (Finset.mem_filter.mp hp).1
  have hqfloor : p.1 ≤ Nat.floor (paramP N) := by
    have hqrange : p.1 ∈ Finset.range (Nat.floor (paramP N) + 1) := (Finset.mem_product.mp hmem).1
    have hqlt : p.1 < Nat.floor (paramP N) + 1 := Finset.mem_range.mp hqrange
    omega
  have hqP : (p.1 : ℝ) ≤ paramP N := le_trans (Nat.cast_le.mpr hqfloor) (Nat.floor_le (by unfold paramP arcCutoff; exact le_of_lt (Real.exp_pos _)))
  have hnot : x ∉ arcOf N p := by
    intro hxp
    exact hx (majorArc_subset_majorArcs N p.1 p.2 hfilter.1 hqP hfilter.2.1 hfilter.2.2 hxp)
  simp [arcOf] at hnot
  simp [arcOf, hnot]

/-- χ_𝔐 x = min (Σ indicator(arc) x) 1. -/
lemma majorArcs_indicator_eq_min (N : ℕ) (x : ℝ) :
    Set.indicator (majorArcs N) constOne x = min (∑ p ∈ arcIndexSet N, Set.indicator (arcOf N p) constOne x) 1 := by
  by_cases hx : x ∈ majorArcs N
  · rw [Set.indicator_of_mem hx]
    have hsum : 1 ≤ ∑ p ∈ arcIndexSet N, Set.indicator (arcOf N p) constOne x := by
      have hle := majorArcs_indicator_le_sum N x
      rwa [Set.indicator_of_mem hx, constOne] at hle
    rw [min_eq_right hsum]
    rfl
  · rw [show Set.indicator (majorArcs N) constOne x = 0 by simp [hx]]
    have hsum : ∑ p ∈ arcIndexSet N, Set.indicator (arcOf N p) constOne x = 0 := majorArcs_sum_eq_zero_of_not_mem N x hx
    rw [hsum]
    norm_num



lemma abs_min_sub_min_le_abs_sub (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  by_cases h1 : a ≤ c
  · by_cases h2 : b ≤ c
    · simp [min_eq_left h1, min_eq_left h2]
    · have h2' : c ≤ b := le_of_not_ge h2
      rw [min_eq_left h1, min_eq_right h2']
      have hac : |a - c| = c - a := by
        rw [abs_of_nonpos (show a - c ≤ 0 by linarith [h1]), neg_sub]
      have hab : |a - b| = b - a := by
        rw [abs_of_nonpos (show a - b ≤ 0 by linarith [h1, h2']), neg_sub]
      rw [hac, hab]
      linarith
  · have h1' : c ≤ a := le_of_not_ge h1
    by_cases h2 : b ≤ c
    · rw [min_eq_right h1', min_eq_left h2]
      have hcb : |c - b| = c - b := abs_of_nonneg (show 0 ≤ c - b by linarith [h2])
      have hab : |a - b| = a - b := abs_of_nonneg (show 0 ≤ a - b by linarith [h2, h1'])
      rw [hcb, hab]
      linarith
    · have h2' : c ≤ b := le_of_not_ge h2
      simp [min_eq_right h1', min_eq_right h2']

lemma min_lipschitz : LipschitzOnWith 1 (fun z : ℝ => min z 1) Set.univ := by
  intro x _ y _
  simpa [edist_dist, Real.dist_eq] using (ENNReal.ofReal_le_ofReal (abs_min_sub_min_le_abs_sub x y 1))

lemma distToInteger_le_abs_sub (y : ℝ) (n : ℤ) : distToInteger y ≤ |y - n| := by
  unfold distToInteger
  rw [min_le_iff]
  by_cases h : n ≤ ⌊y⌋
  · left
    have hfy : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
    have hny : (n : ℝ) ≤ y := le_trans (Int.cast_le.mpr h) hfy
    rw [abs_of_nonneg (sub_nonneg.mpr hny)]
    exact sub_le_sub_left (Int.cast_le.mpr h) y
  · right
    have hlt : ⌊y⌋ < n := lt_of_not_ge h
    have hyn' : y < (n : ℝ) := Int.floor_lt.mp hlt
    have hnceil : ⌈y⌉ ≤ n := Int.ceil_le.mpr (le_of_lt hyn')
    have hyn : y ≤ (n : ℝ) := le_of_lt hyn'
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyn)]
    exact sub_le_sub_right (Int.cast_le.mpr hnceil) y

lemma distToInteger_le_iff_exists (y : ℝ) (Δ : ℝ) :
    distToInteger y ≤ Δ ↔ ∃ n : ℤ, |y - n| ≤ Δ := by
  constructor
  · intro hy
    unfold distToInteger at hy
    rw [min_le_iff] at hy
    rcases hy with h1 | h2
    · refine ⟨⌊y⌋, ?_⟩
      have hfy : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
      rwa [abs_of_nonneg (sub_nonneg.mpr hfy)]
    · refine ⟨⌈y⌉, ?_⟩
      have hyc : y ≤ (⌈y⌉ : ℝ) := Int.le_ceil y
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyc)]
  · rintro ⟨n, hn⟩
    exact le_trans (distToInteger_le_abs_sub y n) hn

lemma majorArc_mem_exists_int (N q a : ℕ) (x : ℝ) (hx : x ∈ majorArc N q a) :
    ∃ n : ℤ, x ∈ Set.Icc ((a : ℝ)/q + n - paramDelta N q) ((a : ℝ)/q + n + paramDelta N q) := by
  rcases hx with ⟨hx0, hx1, hdist⟩
  have hex := (distToInteger_le_iff_exists (x - (a : ℝ)/q) (paramDelta N q)).mp hdist
  rcases hex with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [Set.mem_Icc]
  rw [abs_sub_le_iff] at hn
  exact ⟨by linarith [hn.2], by linarith [hn.1]⟩

noncomputable def majorArcIntIndex (N q : ℕ) : Finset ℤ :=
  Finset.Icc (Int.floor (-1 - paramDelta N q)) (Int.ceil (1 + paramDelta N q))

/-- majorArc N q a ⊆ finite union (a<q), ∃ form. -/
lemma majorArc_finite_cover_exists (N q a : ℕ) (haq : a < q) (x : ℝ) (hx : x ∈ majorArc N q a) :
    ∃ n ∈ majorArcIntIndex N q, x ∈ Set.Icc ((a : ℝ)/q + n - paramDelta N q) ((a : ℝ)/q + n + paramDelta N q) := by
  rcases hx with ⟨hx0, hx1, hdist⟩
  rcases (majorArc_mem_exists_int N q a x ⟨hx0, hx1, hdist⟩) with ⟨n, hxn⟩
  refine ⟨n, ?_, hxn⟩
  rw [majorArcIntIndex, Finset.mem_Icc]
  rcases hxn with ⟨hnl, hnu⟩
  have hqpos : 0 < (q : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le a) haq)
  have haq1 : (a : ℝ)/q ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.le_of_lt haq)) (Nat.cast_nonneg q)
  have haq0 : 0 ≤ (a : ℝ)/q := by positivity
  constructor
  · apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    have hle : -1 - paramDelta N q ≤ (n : ℝ) := by linarith [hnu, hx0, haq1]
    have hlt : (n : ℝ) < (n : ℝ) + 1 := lt_add_one (n : ℝ)
    have h : -1 - paramDelta N q < (n : ℝ) + 1 := lt_of_le_of_lt hle hlt
    simpa [Int.cast_add, Int.cast_one] using h
  · by_contra h
    have hlt : ⌈1 + paramDelta N q⌉ < n := lt_of_not_ge h
    have hle : ⌈1 + paramDelta N q⌉ ≤ n - 1 := by omega
    have hle' : 1 + paramDelta N q ≤ (n : ℝ) - 1 := by
      have := Int.ceil_le.mp hle
      simpa using this
    linarith [hnl, hx1, haq0, hle']

lemma monotoneOn_indicator_Ici (u : ℝ) :
    MonotoneOn (Set.indicator (Set.Ici u) (fun _ => (1 : ℝ))) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  by_cases hx' : x ∈ Set.Ici u
  · have hy' : y ∈ Set.Ici u := Set.mem_Ici.mpr (le_trans (Set.mem_Ici.mp hx') hxy)
    simp [Set.indicator_of_mem hx', Set.indicator_of_mem hy']
  · by_cases hy' : y ∈ Set.Ici u <;> simp [Set.indicator_of_mem, hx', hy']

/-- indicator(Ioi v) is monotone. -/
lemma monotoneOn_indicator_Ioi (v : ℝ) :
    MonotoneOn (Set.indicator (Set.Ioi v) (fun _ => (1 : ℝ))) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  by_cases hx' : x ∈ Set.Ioi v
  · have hy' : y ∈ Set.Ioi v := Set.mem_Ioi.mpr (lt_of_lt_of_le (Set.mem_Ioi.mp hx') hxy)
    simp [Set.indicator_of_mem hx', Set.indicator_of_mem hy']
  · by_cases hy' : y ∈ Set.Ioi v <;> simp [Set.indicator_of_mem, hx', hy']

/-- indicator(Icc u v) = indicator(Ici u) - indicator(Ioi v). -/
lemma indicator_Icc_eq_sub (u v : ℝ) (huv : u ≤ v) :
    Set.indicator (Set.Icc u v) (fun _ => (1 : ℝ)) = fun x => Set.indicator (Set.Ici u) (fun _ => (1 : ℝ)) x - Set.indicator (Set.Ioi v) (fun _ => (1 : ℝ)) x := by
  funext x
  by_cases hxu : u ≤ x <;> by_cases hxv : x ≤ v
  · simp [Set.indicator_of_mem, Set.mem_Icc.mpr ⟨hxu, hxv⟩, Set.mem_Ici.mpr hxu, not_lt.mpr hxv, Set.mem_Ioi]
  · have hxv' : v < x := lt_of_not_ge hxv
    simp [Set.indicator_of_mem, Set.mem_Icc, Set.mem_Ici.mpr hxu, Set.mem_Ioi.mpr hxv', hxv]
  · have hxu' : x < u := lt_of_not_ge hxu
    simp [Set.indicator_of_mem, Set.mem_Icc, Set.mem_Ici, Set.mem_Ioi, not_le.mpr hxu', not_lt.mpr (le_of_lt (lt_of_lt_of_le hxu' huv)), hxu]
  · have hxu' : x < u := lt_of_not_ge hxu
    have hxv' : v < x := lt_of_not_ge hxv
    linarith [le_of_lt hxu', le_of_lt hxv', huv]

lemma eVariationOn_neg (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x => -f x) s = eVariationOn f s := by
  simp [eVariationOn.eVariationOn_eq_strictMonoOn, edist_neg_neg]

/-- BV of indicator(Icc u v). -/
lemma boundedVariationOn_indicator_Icc (u v : ℝ) (huv : u ≤ v) :
    BoundedVariationOn (Set.indicator (Set.Icc u v) (fun _ => (1 : ℝ))) (Set.Icc 0 1) := by
  unfold BoundedVariationOn
  rw [indicator_Icc_eq_sub u v huv]
  have hf : BoundedVariationOn (Set.indicator (Set.Ici u) (fun _ => (1 : ℝ))) (Set.Icc 0 1) :=
    MonotoneOn.boundedVariationOn (C := 1) (monotoneOn_indicator_Ici u) (fun x hx => by by_cases h : x ∈ Set.Ici u <;> simp [h])
  have hg : BoundedVariationOn (Set.indicator (Set.Ioi v) (fun _ => (1 : ℝ))) (Set.Icc 0 1) :=
    MonotoneOn.boundedVariationOn (C := 1) (monotoneOn_indicator_Ioi v) (fun x hx => by by_cases h : x ∈ Set.Ioi v <;> simp [h])
  have hle : eVariationOn (fun x => Set.indicator (Set.Ici u) (fun _ => (1 : ℝ)) x - Set.indicator (Set.Ioi v) (fun _ => (1 : ℝ)) x) (Set.Icc 0 1) ≤
      eVariationOn (Set.indicator (Set.Ici u) (fun _ => (1 : ℝ))) (Set.Icc 0 1) + eVariationOn (Set.indicator (Set.Ioi v) (fun _ => (1 : ℝ))) (Set.Icc 0 1) := by
    calc
      eVariationOn (fun x => Set.indicator (Set.Ici u) (fun _ => (1 : ℝ)) x - Set.indicator (Set.Ioi v) (fun _ => (1 : ℝ)) x) (Set.Icc 0 1)
        = eVariationOn (fun x => Set.indicator (Set.Ici u) (fun _ => (1 : ℝ)) x + (-Set.indicator (Set.Ioi v) (fun _ => (1 : ℝ)) x)) (Set.Icc 0 1) := by simp [sub_eq_add_neg]
      _ ≤ eVariationOn (Set.indicator (Set.Ici u) (fun _ => (1 : ℝ))) (Set.Icc 0 1) + eVariationOn (fun x => -Set.indicator (Set.Ioi v) (fun _ => (1 : ℝ)) x) (Set.Icc 0 1) := eVariationOn_add_le _ _ _
      _ = eVariationOn (Set.indicator (Set.Ici u) (fun _ => (1 : ℝ))) (Set.Icc 0 1) + eVariationOn (Set.indicator (Set.Ioi v) (fun _ => (1 : ℝ))) (Set.Icc 0 1) := by rw [eVariationOn_neg]
  exact ne_of_lt (lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf, lt_top_iff_ne_top.mpr hg⟩))

lemma boundedVariationOn_add (f g : ℝ → ℝ) (hf : BoundedVariationOn f (Set.Icc 0 1)) (hg : BoundedVariationOn g (Set.Icc 0 1)) :
    BoundedVariationOn (f + g) (Set.Icc 0 1) := by
  unfold BoundedVariationOn at *
  exact ne_of_lt (lt_of_le_of_lt (eVariationOn_add_le f g (Set.Icc 0 1)) (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf, lt_top_iff_ne_top.mpr hg⟩))

/-- BV of a finite sum of indicators. -/
lemma boundedVariationOn_finset_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ → ℝ) :
    (∀ i ∈ t, BoundedVariationOn (f i) (Set.Icc 0 1)) → BoundedVariationOn (fun x => ∑ i ∈ t, f i x) (Set.Icc 0 1) := by
  classical
  intro h
  induction t using Finset.induction_on with
  | empty =>
    simp [BoundedVariationOn, eVariationOn.eVariationOn_eq_strictMonoOn]
  | insert a s has ih =>
    have hfa : BoundedVariationOn (f a) (Set.Icc 0 1) := h a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, BoundedVariationOn (f i) (Set.Icc 0 1) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ih' : BoundedVariationOn (fun x => ∑ i ∈ s, f i x) (Set.Icc 0 1) := ih hs
    have hsum : BoundedVariationOn (fun x => (f a x) + (∑ i ∈ s, f i x)) (Set.Icc 0 1) := boundedVariationOn_add (f a) (fun x => ∑ i ∈ s, f i x) hfa ih'
    simpa [Finset.sum_insert has, add_comm] using hsum

lemma indicator_majorArc_eq_min_on_Icc (N q a : ℕ) (haq : a < q) (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    Set.indicator (majorArc N q a) constOne x = min (∑ n ∈ majorArcIntIndex N q, Set.indicator (Set.Icc ((a : ℝ)/q + (n : ℝ) - paramDelta N q) ((a : ℝ)/q + (n : ℝ) + paramDelta N q)) constOne x) 1 := by
  by_cases hxm : x ∈ majorArc N q a
  · rw [Set.indicator_of_mem hxm]
    have hsum : 1 ≤ ∑ n ∈ majorArcIntIndex N q, Set.indicator (Set.Icc ((a : ℝ)/q + (n : ℝ) - paramDelta N q) ((a : ℝ)/q + (n : ℝ) + paramDelta N q)) constOne x := by
      rcases (majorArc_finite_cover_exists N q a haq x hxm) with ⟨n, hn, hxn⟩
      have hind : Set.indicator (Set.Icc ((a : ℝ)/q + (n : ℝ) - paramDelta N q) ((a : ℝ)/q + (n : ℝ) + paramDelta N q)) constOne x = 1 := by
        rw [Set.indicator_of_mem hxn]; rfl
      rw [← hind]
      exact Finset.single_le_sum (s := majorArcIntIndex N q) (f := fun n : ℤ => Set.indicator (Set.Icc ((a : ℝ)/q + (n : ℝ) - paramDelta N q) ((a : ℝ)/q + (n : ℝ) + paramDelta N q)) constOne x) (fun j hj => by by_cases hxj : x ∈ Set.Icc ((a:ℝ)/q + (j:ℝ) - paramDelta N q) ((a:ℝ)/q + (j:ℝ) + paramDelta N q) <;> simp [constOne, hxj]) hn
    rw [min_eq_right hsum]; rfl
  · rw [show Set.indicator (majorArc N q a) constOne x = 0 by simp [hxm]]
    have hsum : ∑ n ∈ majorArcIntIndex N q, Set.indicator (Set.Icc ((a : ℝ)/q + (n : ℝ) - paramDelta N q) ((a : ℝ)/q + (n : ℝ) + paramDelta N q)) constOne x = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hnot : x ∉ Set.Icc ((a : ℝ)/q + (n : ℝ) - paramDelta N q) ((a : ℝ)/q + (n : ℝ) + paramDelta N q) := by
        intro hxn
        have hmem : x ∈ majorArc N q a := by
          rcases hxn with ⟨hl, hu⟩
          have habs : |x - (a : ℝ)/q - n| ≤ paramDelta N q := by
            rw [abs_sub_le_iff]
            exact ⟨by linarith [hu], by linarith [hl]⟩
          have hdist : distToInteger (x - (a : ℝ)/q) ≤ paramDelta N q := le_trans (distToInteger_le_abs_sub (x - (a : ℝ)/q) n) habs
          unfold majorArc
          exact ⟨(Set.mem_Icc.mp hx).1, (Set.mem_Icc.mp hx).2, hdist⟩
        exact hxm hmem
      simp [hnot]
    rw [hsum]; norm_num

lemma boundedVariationOn_indicator_majorArc (N q a : ℕ) (haq : a < q) :
    BoundedVariationOn (Set.indicator (majorArc N q a) constOne) (Set.Icc 0 1) := by
  let Sf : ℝ → ℝ := fun x => ∑ n ∈ majorArcIntIndex N q, Set.indicator (Set.Icc ((a : ℝ)/q + (n : ℝ) - paramDelta N q) ((a : ℝ)/q + (n : ℝ) + paramDelta N q)) constOne x
  have hsum : BoundedVariationOn Sf (Set.Icc 0 1) := by
    apply boundedVariationOn_finset_sum
    intro n hn
    exact boundedVariationOn_indicator_Icc ((a : ℝ)/q + (n : ℝ) - paramDelta N q) ((a : ℝ)/q + (n : ℝ) + paramDelta N q) (by linarith [show 0 ≤ paramDelta N q by unfold paramDelta paramQ arcScale; exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg q) (div_nonneg (Nat.cast_nonneg N) (le_of_lt (Real.exp_pos _))))])
  have hle : eVariationOn (Set.indicator (majorArc N q a) constOne) (Set.Icc 0 1) ≤ eVariationOn Sf (Set.Icc 0 1) := by
    have heq : eVariationOn (Set.indicator (majorArc N q a) constOne) (Set.Icc 0 1) = eVariationOn (fun x => min (Sf x) 1) (Set.Icc 0 1) := by
      apply eVariationOn.congr
      intro x hx
      exact indicator_majorArc_eq_min_on_Icc N q a haq x hx
    rw [heq]
    have hlip := LipschitzOnWith.comp_eVariationOn_le (f := fun z : ℝ => min z 1) (C := 1) (t := Set.univ) min_lipschitz (g := Sf) (s := Set.Icc 0 1) (by intro x hx; simp)
    simpa [Function.comp_def] using hlip
  exact ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hsum))

lemma boundedVariationOn_majorArcsIndicator (N : ℕ) :
    BoundedVariationOn (Set.indicator (majorArcs N) constOne) (Set.Icc 0 1) := by
  let Sf : ℝ → ℝ := fun x => ∑ p ∈ arcIndexSet N, Set.indicator (arcOf N p) constOne x
  have hsum : BoundedVariationOn Sf (Set.Icc 0 1) := by
    apply boundedVariationOn_finset_sum
    intro p hp
    have hfilter := (Finset.mem_filter.mp hp).2
    exact boundedVariationOn_indicator_majorArc N p.1 p.2 hfilter.2.1
  have hle : eVariationOn (Set.indicator (majorArcs N) constOne) (Set.Icc 0 1) ≤ eVariationOn Sf (Set.Icc 0 1) := by
    have heq : eVariationOn (Set.indicator (majorArcs N) constOne) (Set.Icc 0 1) = eVariationOn (fun x => min (Sf x) 1) (Set.Icc 0 1) := by
      apply eVariationOn.congr
      intro x hx
      exact majorArcs_indicator_eq_min N x
    rw [heq]
    have hlip := LipschitzOnWith.comp_eVariationOn_le (f := fun z : ℝ => min z 1) (C := 1) (t := Set.univ) min_lipschitz (g := Sf) (s := Set.Icc 0 1) (by intro x hx; simp)
    simpa [Function.comp_def] using hlip
  exact ne_of_lt (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hsum))

lemma eVariationOn_add_const (g : ℝ → ℝ) (c : ℝ) (s : Set ℝ) :
    eVariationOn (fun x => g x + c) s = eVariationOn g s := by
  simp [eVariationOn.eVariationOn_eq_strictMonoOn, edist_add_right]

/-- indicator(minorArcs) = 1 − indicator(majorArcs) on [0,1]. -/
lemma indicator_minorArcs_eq (N : ℕ) :
    Set.EqOn (Set.indicator (minorArcs N) constOne) (fun x => 1 - Set.indicator (majorArcs N) constOne x) (Set.Icc 0 1) := by
  intro x hx
  by_cases hxm : x ∈ majorArcs N
  · have hnot : x ∉ minorArcs N := by
      intro h
      rw [minorArcs, Set.mem_diff] at h
      exact h.2 hxm
    simp [Set.indicator_of_mem hxm, hnot, constOne]
  · have hmin : x ∈ minorArcs N := by
      rw [minorArcs, Set.mem_diff]
      exact ⟨hx, hxm⟩
    simp [hxm, Set.indicator_of_mem hmin, constOne]

/-- BV of the minorArcs indicator. -/
lemma boundedVariationOn_minorArcsIndicator (N : ℕ) :
    BoundedVariationOn (Set.indicator (minorArcs N) constOne) (Set.Icc 0 1) := by
  have heq : eVariationOn (Set.indicator (minorArcs N) constOne) (Set.Icc 0 1) = eVariationOn (fun x => 1 - Set.indicator (majorArcs N) constOne x) (Set.Icc 0 1) := by
    apply eVariationOn.congr
    exact indicator_minorArcs_eq N
  have hneg : eVariationOn (fun x => 1 - Set.indicator (majorArcs N) constOne x) (Set.Icc 0 1) = eVariationOn (Set.indicator (majorArcs N) constOne) (Set.Icc 0 1) := by
    calc
      eVariationOn (fun x => 1 - Set.indicator (majorArcs N) constOne x) (Set.Icc 0 1)
        = eVariationOn (fun x => (-Set.indicator (majorArcs N) constOne x) + 1) (Set.Icc 0 1) := by congr; funext x; ring
      _ = eVariationOn (fun x => -Set.indicator (majorArcs N) constOne x) (Set.Icc 0 1) := eVariationOn_add_const (fun x => -Set.indicator (majorArcs N) constOne x) 1 (Set.Icc 0 1)
      _ = eVariationOn (Set.indicator (majorArcs N) constOne) (Set.Icc 0 1) := eVariationOn_neg _ _
  unfold BoundedVariationOn
  rw [heq, hneg]
  exact boundedVariationOn_majorArcsIndicator N

/-- eVariationOn (↑f) = eVariationOn f (ℂ embedding). -/
lemma eVariationOn_ofReal (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun α => (f α : ℂ)) s = eVariationOn f s := by
  simp [eVariationOn.eVariationOn_eq_strictMonoOn, edist_dist, Real.dist_eq, Complex.dist_eq, Complex.norm_real, ← Complex.ofReal_sub]


/-- ∫_{a}^{b} cos(cx) dx = (sin(cb) − sin(ca))/c (arc integral, input of the Ramanujan expansion). -/
lemma integral_cos_mul_const (c a b : ℝ) (hc : c ≠ 0) :
    ∫ x in a..b, Real.cos (c * x) = (Real.sin (c * b) - Real.sin (c * a)) / c := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y => Real.sin (c * y)) (c * Real.cos (c * x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => c * y) c x := by
      simpa using (HasDerivAt.const_mul c (hasDerivAt_id x))
    simpa [mul_comm] using HasDerivAt.sin h1
  have hint : IntervalIntegrable (fun x => c * Real.cos (c * x)) MeasureTheory.volume a b := by
    exact (by fun_prop : Continuous fun x => c * Real.cos (c * x)).intervalIntegrable a b
  have hFTC : ∫ x in a..b, c * Real.cos (c * x) = Real.sin (c * b) - Real.sin (c * a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hdiv : c * (∫ x in a..b, Real.cos (c * x)) = Real.sin (c * b) - Real.sin (c * a) := by
    rw [intervalIntegral.integral_const_mul c (fun x => Real.cos (c * x))] at hFTC
    simpa using hFTC
  exact eq_div_of_mul_eq hc (by simpa [mul_comm] using hdiv)

/-- sin(x+y) − sin(x−y) = 2 cos(x) sin(y) (arc integral simplification). -/
lemma sin_add_sub_sin (x y : ℝ) : Real.sin (x + y) - Real.sin (x - y) = 2 * Real.cos x * Real.sin y := by
  rw [Real.sin_add, Real.sin_sub]
  ring

/-- ∫_{x−Δ}^{x+Δ} cos(cα) dα = 2 cos(cx) sin(cΔ) / c (major-arc integral, core of the Ramanujan expansion). -/
lemma arc_integral_cos (c x Δ : ℝ) (hc : c ≠ 0) :
    ∫ α in (x - Δ)..(x + Δ), Real.cos (c * α) = 2 * Real.cos (c * x) * Real.sin (c * Δ) / c := by
  rw [integral_cos_mul_const c (x - Δ) (x + Δ) hc]
  have h : Real.sin (c * (x + Δ)) - Real.sin (c * (x - Δ)) = 2 * Real.cos (c * x) * Real.sin (c * Δ) := by
    rw [mul_add, mul_sub]
    exact sin_add_sub_sin (c * x) (c * Δ)
  rw [h]

/-- Real part of the Ramanujan sum: `Re(∑_{(a,q)=1} e(ka/q)) = c_q(k)` (the real part of the geometric Ramanujan sum equals the ℝ-valued Ramanujan sum, input of the Ramanujan expansion). -/
lemma ramanujanSumGeo_re_eq (q : ℕ) (k : ℤ) (hq : 0 < q) :
    (ramanujanSumGeo q k).re = ramanujanSum q (Int.natAbs k) := by
  rw [ramanujanSumGeo_moebius_z q k hq]
  rw [Complex.re_sum]
  simp_rw [Complex.mul_re]
  simp [Complex.ofReal_re, Complex.intCast_re, Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero, add_zero, zero_mul, apply_ite Complex.re]
  have hbij : (∑ x ∈ q.divisors, (if (q : ℤ) / (x : ℤ) ∣ k then ((q / x : ℕ) : ℝ) * (ArithmeticFunction.moebius x : ℝ) else 0))
      = ∑ e ∈ q.divisors, (if ((e : ℕ) : ℤ) ∣ k then (e : ℝ) * (ArithmeticFunction.moebius (q / e) : ℝ) else 0) := by
    refine (Finset.sum_bij (fun x hx => q / x) ?_ ?_ ?_ ?_)
    · intro x hx
      rw [Nat.mem_divisors]
      refine ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hx).1, hq.ne'⟩
    · intro x₁ hx₁ x₂ hx₂ h
      have hx₁d : x₁ ∣ q := (Nat.mem_divisors.mp hx₁).1
      have hx₂d : x₂ ∣ q := (Nat.mem_divisors.mp hx₂).1
      have h₁ : q / (q / x₁) = x₁ := Nat.div_div_self hx₁d hq.ne'
      have h₂ : q / (q / x₂) = x₂ := Nat.div_div_self hx₂d hq.ne'
      rw [← h₁, ← h₂, h]
    · intro e he
      refine ⟨q / e, ?_, Nat.div_div_self (Nat.mem_divisors.mp he).1 hq.ne'⟩
      rw [Nat.mem_divisors]
      refine ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1, hq.ne'⟩
    · intro x hx
      have hxvd : x ∣ q := (Nat.mem_divisors.mp hx).1
      rw [Int.natCast_div q x, Nat.div_div_self hxvd hq.ne']
  rw [hbij]
  calc
    (∑ e ∈ q.divisors, (if ((e : ℕ) : ℤ) ∣ k then (e : ℝ) * (ArithmeticFunction.moebius (q / e) : ℝ) else 0))
        = ∑ e ∈ q.divisors, (if e ∣ Int.natAbs k then (e : ℝ) * (ArithmeticFunction.moebius (q / e) : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro e he
          by_cases hk : ((e : ℕ) : ℤ) ∣ k
          · have hnat : e ∣ Int.natAbs k := by
              exact (Int.natAbs_dvd_natAbs).mpr ((Int.dvd_natAbs).mpr hk)
            simp [hk, hnat]
          · have hnat : ¬ e ∣ Int.natAbs k := by
              intro h
              apply hk
              exact (Int.dvd_natAbs).mp ((Int.natAbs_dvd_natAbs).mp h)
            simp [hk, hnat]
    _ = ∑ e ∈ q.divisors.filter (fun e => e ∣ Int.natAbs k), (e : ℝ) * (ArithmeticFunction.moebius (q / e) : ℝ) := by
          rw [Finset.sum_filter]
    _ = ramanujanSum q (Int.natAbs k) := by
          unfold ramanujanSum
          congr 1
          ext e
          constructor
          · intro h
            rw [Finset.mem_filter, Nat.mem_divisors] at h
            rcases h with ⟨⟨hdvd, _⟩, hnat⟩
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hq hdvd), ⟨hdvd, hnat⟩⟩
          · intro h
            rw [Finset.mem_filter, Finset.mem_range] at h
            rcases h with ⟨hlt, ⟨hdvd, hnat⟩⟩
            rw [Finset.mem_filter, Nat.mem_divisors]
            exact ⟨⟨hdvd, hq.ne'⟩, hnat⟩



/-- A single arc `M(q,a)` is measurable (`distToInteger` is Borel, `[0,1]` is closed). -/
lemma majorArc_measurable (N q a : ℕ) : MeasurableSet (majorArc N q a) := by
  unfold majorArc distToInteger
  measurability

/-- `cos(2πkα)` is integrable on a single arc `M(q,a)` (continuous function integrable on the compact `[0,1]`, arc is a subset). -/
lemma cos_integrableOn_majorArc (N q a : ℕ) (k : ℤ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (majorArc N q a) MeasureTheory.volume := by
  have hcont : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) := by fun_prop
  have hmajor_subset : majorArc N q a ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    unfold majorArc at hx
    exact ⟨hx.1, hx.2.1⟩
  exact (hcont.integrableOn_Icc).mono_set hmajor_subset

/-- `x ∈ 𝔐 ⟺ ∃ q,a` (single-arc decomposition, major arcs = union of single arcs). -/
lemma mem_majorArcs_iff (N : ℕ) (x : ℝ) :
    x ∈ majorArcs N ↔ ∃ q : ℕ, ∃ a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ arcCutoff N ∧ a < q ∧ Nat.Coprime a q ∧ x ∈ majorArc N q a := by
  simp [majorArcs, majorArc, paramDelta, paramQ, arcScale, arcHalfWidth]
  aesop

/-- 1-periodicity of `cos(2πkα)` (`k ∈ ℤ`), input of the arc-integral winding cancellation. -/
lemma cos_two_pi_int_mul (k : ℤ) (x : ℝ) :
    Real.cos (2 * Real.pi * (k : ℝ) * (x + 1)) = Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  rw [mul_add, mul_one]
  convert Real.cos_add_int_mul_two_pi (2 * Real.pi * (k : ℝ) * x) k using 1
  ring

/-- `distToInteger x ≤ Δ ⟺ |x−⌊x⌋| ≤ Δ ∨ |x−⌈x⌉| ≤ Δ` (interval characterization of the arc-integral winding). -/
lemma distToInteger_le_iff (x : ℝ) (Δ : ℝ) :
    distToInteger x ≤ Δ ↔ |x - (Int.floor x : ℝ)| ≤ Δ ∨ |x - (Int.ceil x : ℝ)| ≤ Δ := by
  rw [distToInteger, min_le_iff]
  constructor
  · intro h
    rcases h with h | h
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
      exact h
    · right
      rw [abs_of_nonpos (sub_nonpos.mpr (Int.le_ceil x))]
      rw [neg_sub]
      exact h
  · intro h
    rcases h with h | h
    · left
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))] at h
      exact h
    · right
      rw [abs_of_nonpos (sub_nonpos.mpr (Int.le_ceil x))] at h
      rw [neg_sub] at h
      exact h

/-- `distToInteger y = min (fract y) (1 − fract y)` (distance to the nearest integer = distance of the fractional part to {0,1}, winding characterization). -/
lemma distToInteger_eq_min_fract (y : ℝ) :
    distToInteger y = min (Int.fract y) (1 - Int.fract y) := by
  rw [distToInteger, Int.fract]
  by_cases hy : ∃ n : ℤ, y = (n : ℝ)
  · rcases hy with ⟨n, rfl⟩
    simp [Int.floor_intCast, Int.ceil_intCast]
  · have hfloor_lt : (Int.floor y : ℝ) < y := by
      refine lt_of_le_of_ne (Int.floor_le y) ?_
      intro h
      apply hy
      exact ⟨Int.floor y, h.symm⟩
    have hceil_int : Int.ceil y = Int.floor y + 1 := by
      rw [Int.ceil_eq_iff]
      constructor
      · simpa using hfloor_lt
      · exact le_of_lt (by exact_mod_cast (Int.lt_floor_add_one y))
    rw [hceil_int]
    congr 1
    norm_num [Int.cast_add]
    rw [Int.fract]
    ring

lemma distToInteger_add_one (x : ℝ) : distToInteger (x + 1) = distToInteger x := by
  rw [distToInteger_eq_min_fract (x + 1), distToInteger_eq_min_fract x]
  rw [Int.fract_periodic ℝ x]

lemma distToInteger_add_int (x : ℝ) (m : ℤ) : distToInteger (x + (m : ℝ)) = distToInteger x := by
  rw [distToInteger_eq_min_fract (x + (m : ℝ)), distToInteger_eq_min_fract x]
  have h : Int.fract (x + (m : ℝ)) = Int.fract x := by
    simpa [mul_one] using (Int.fract_periodic.int_mul m) x
  rw [h]

lemma distToInteger_eq_min_sub (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    distToInteger x = min x (1 - x) := by
  rw [distToInteger_eq_min_fract x]
  by_cases hx1' : x < 1
  · have hfract : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx0, hx1'⟩
    rw [hfract]
  · have hx_eq : x = 1 := le_antisymm hx1 (le_of_not_gt hx1')
    subst hx_eq
    norm_num [Int.fract]

/-- distToInteger x ≤ Δ ↔ x ≤ Δ ∨ 1−x ≤ Δ(0 ≤ x ≤ 1). -/
lemma distToInteger_le_iff_of_unit (x Δ : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    distToInteger x ≤ Δ ↔ x ≤ Δ ∨ 1 - x ≤ Δ := by
  rw [distToInteger_eq_min_sub x hx0 hx1]
  exact min_le_iff

/-- Three-segment characterization: `distToInteger y ≤ Δ ⟺ |y|≤Δ ∨ |y+1|≤Δ ∨ |y−1|≤Δ` (`−1<y<1`, winding input). -/
lemma distToInteger_le_iff_three (y : ℝ) (Δ : ℝ) (hy : -1 < y ∧ y < 1) :
    distToInteger y ≤ Δ ↔ |y| ≤ Δ ∨ |y + 1| ≤ Δ ∨ |y - 1| ≤ Δ := by
  rw [distToInteger_eq_min_fract, min_le_iff]
  by_cases hyneg : y < 0
  · have hfloor : Int.floor y = -1 := by
      exact Int.floor_eq_iff.2 ⟨by simpa using (le_of_lt hy.1 : (-1 : ℝ) ≤ y), by simpa using (hyneg : y < 0)⟩
    simp [Int.fract, hfloor]
    constructor
    · intro h
      rcases h with h | h
      · right; left; rw [abs_of_nonneg (by linarith)]; linarith
      · left; rw [abs_of_nonpos (by linarith : y ≤ 0)]; linarith
    · intro h
      rcases h with h | h | h
      · rw [abs_of_nonpos (by linarith : y ≤ 0)] at h; right; linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ y + 1)] at h; left; linarith
      · rw [abs_of_nonpos (by linarith : y - 1 ≤ 0)] at h; left; linarith
  · have hfloor : Int.floor y = 0 := by
      exact Int.floor_eq_iff.2 ⟨by simpa using (le_of_not_gt hyneg : (0 : ℝ) ≤ y), by simpa using (hy.2 : y < 1)⟩
    simp [Int.fract, hfloor]
    constructor
    · intro h
      rcases h with h | h
      · left; rw [abs_of_nonneg (by linarith)]; linarith
      · right; right; rw [abs_of_nonpos (by linarith : y - 1 ≤ 0)]; linarith
    · intro h
      rcases h with h | h | h
      · rw [abs_of_nonneg (by linarith : 0 ≤ y)] at h; left; linarith
      · rw [abs_of_nonneg (by linarith : 0 ≤ y + 1)] at h; left; linarith
      · rw [abs_of_nonpos (by linarith : y - 1 ≤ 0)] at h; right; linarith

lemma majorArc_eq_Icc_nowrap (N q a : ℕ) (hΔ : 0 ≤ paramDelta N q) (hcΔ : paramDelta N q < (a : ℝ) / (q : ℝ)) (hc1Δ : (a : ℝ) / (q : ℝ) + paramDelta N q < 1) :
    majorArc N q a = Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) ((a : ℝ) / (q : ℝ) + paramDelta N q) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx0, hx1, hdist⟩
    have hy : -1 < x - (a : ℝ) / (q : ℝ) ∧ x - (a : ℝ) / (q : ℝ) < 1 := by
      constructor
      · nlinarith [hc1Δ, hx0]
      · nlinarith [hcΔ, hx1]
    rcases (distToInteger_le_iff_three (x - (a : ℝ) / (q : ℝ)) (paramDelta N q) hy).mp hdist with h | h | h
    · rcases (abs_le.mp h) with ⟨hlo, hhi⟩
      exact ⟨by nlinarith [hlo], by nlinarith [hhi]⟩
    · exfalso
      rcases (abs_le.mp h) with ⟨hlo, hhi⟩
      nlinarith [hhi, hc1Δ, hx0]
    · exfalso
      rcases (abs_le.mp h) with ⟨hlo, hhi⟩
      nlinarith [hlo, hcΔ, hx1]
  · intro hx
    rcases hx with ⟨hxlo, hxhi⟩
    constructor
    · exact le_of_lt (lt_of_lt_of_le (by nlinarith [hcΔ] : 0 < (a : ℝ) / (q : ℝ) - paramDelta N q) hxlo)
    · constructor
      · exact le_of_lt (lt_of_le_of_lt hxhi hc1Δ)
      · have hy : -1 < x - (a : ℝ) / (q : ℝ) ∧ x - (a : ℝ) / (q : ℝ) < 1 := by
          constructor
          · nlinarith [hc1Δ, hxlo]
          · nlinarith [hcΔ, hxhi]
        exact (distToInteger_le_iff_three (x - (a : ℝ) / (q : ℝ)) (paramDelta N q) hy).mpr (Or.inl (abs_le.mpr ⟨by simpa using (sub_le_sub_right hxlo ((a : ℝ) / (q : ℝ))), by simpa using (sub_le_sub_right hxhi ((a : ℝ) / (q : ℝ)))⟩))

lemma majorArc_eq_zero (N q : ℕ) (hΔ1 : paramDelta N q ≤ 1 / 2) :
    majorArc N q 0 = Set.Icc 0 (paramDelta N q) ∪ Set.Icc (1 - paramDelta N q) 1 := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx0, hx1, hdist⟩
    have hdist' : distToInteger x ≤ paramDelta N q := by simpa [zero_div, sub_zero] using hdist
    rcases (distToInteger_le_iff_of_unit x (paramDelta N q) hx0 hx1).mp hdist' with h | h
    · left; exact ⟨hx0, h⟩
    · right; exact ⟨by nlinarith [h], hx1⟩
  · intro hx
    rcases hx with h | h
    · rcases h with ⟨hx0, hxhi⟩
      have hx1 : x ≤ 1 := by nlinarith [hxhi, hΔ1]
      exact ⟨hx0, hx1, by simpa [zero_div, sub_zero] using (distToInteger_le_iff_of_unit x (paramDelta N q) hx0 hx1).mpr (Or.inl hxhi)⟩
    · rcases h with ⟨hxlo, hx1⟩
      have hx0 : 0 ≤ x := by nlinarith [hxlo, hΔ1]
      exact ⟨hx0, hx1, by simpa [zero_div, sub_zero] using (distToInteger_le_iff_of_unit x (paramDelta N q) hx0 hx1).mpr (Or.inr (by nlinarith [hxlo]))⟩





/-- `∫_{a+1}^{b+1} cos(2πkx) = ∫_a^b cos(2πkx)` (1-periodicity + translation change of variable, input of the arc-integral winding cancellation). -/
lemma integral_cos_translate (k : ℤ) (a b : ℝ) :
    ∫ x in (a + 1)..(b + 1), Real.cos (2 * Real.pi * (k : ℝ) * x) = ∫ x in a..b, Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  rw [← intervalIntegral.integral_comp_add_right]
  simp [cos_two_pi_int_mul k]

lemma cos_integral_majorArc_zero (N q : ℕ) (k : ℤ) (hΔ : 0 < paramDelta N q) (hΔ1 : paramDelta N q < 1 / 2) :
    ∫ x in majorArc N q 0, Real.cos (2 * Real.pi * (k : ℝ) * x)
      = ∫ x in Set.Icc (-paramDelta N q) (paramDelta N q), Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  rw [majorArc_eq_zero N q (le_of_lt hΔ1)]
  have hdisj : Disjoint (Set.Icc 0 (paramDelta N q)) (Set.Icc (1 - paramDelta N q) 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    rcases hx0 with ⟨_, hx0hi⟩
    rcases hx1 with ⟨hx1lo, _⟩
    nlinarith [hx0hi, hx1lo, hΔ1]
  have hmeas : MeasurableSet (Set.Icc (1 - paramDelta N q) 1) := isClosed_Icc.measurableSet
  have hf : MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (Set.Icc 0 (paramDelta N q)) MeasureTheory.volume :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).integrableOn_Icc
  have hf2 : MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (Set.Icc (1 - paramDelta N q) 1) MeasureTheory.volume :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).integrableOn_Icc
  rw [MeasureTheory.setIntegral_union hdisj hmeas hf hf2]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hΔ] : 0 ≤ paramDelta N q)]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hΔ1] : 1 - paramDelta N q ≤ (1 : ℝ))]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hΔ] : -paramDelta N q ≤ paramDelta N q)]
  have hfold : ∫ x in (1 - paramDelta N q)..(1 : ℝ), Real.cos (2 * Real.pi * (k : ℝ) * x) = ∫ x in (-paramDelta N q)..0, Real.cos (2 * Real.pi * (k : ℝ) * x) := by
    rw [show (1 - paramDelta N q) = (-paramDelta N q + 1) by ring]
    simpa using (integral_cos_translate k (-paramDelta N q) 0)
  rw [hfold]
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) MeasureTheory.volume a b := by
    intro a b
    exact (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).intervalIntegrable a b
  rw [add_comm]
  rw [intervalIntegral.integral_add_adjacent_intervals (hI (-paramDelta N q) 0) (hI 0 (paramDelta N q))]

lemma majorArc_eq_Icc_leftwrap (N q a : ℕ) (hc0 : 0 < (a : ℝ) / (q : ℝ)) (hcΔ : (a : ℝ) / (q : ℝ) < paramDelta N q) (hc1Δ : (a : ℝ) / (q : ℝ) + paramDelta N q < 1) :
    majorArc N q a = Set.Icc 0 ((a : ℝ) / (q : ℝ) + paramDelta N q) ∪ Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q + 1) 1 := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx0, hx1, hdist⟩
    have hy : -1 < x - (a : ℝ) / (q : ℝ) ∧ x - (a : ℝ) / (q : ℝ) < 1 := by
      constructor
      · nlinarith [hcΔ, hx0]
      · nlinarith [hc0, hx1]
    rcases (distToInteger_le_iff_three (x - (a : ℝ) / (q : ℝ)) (paramDelta N q) hy).mp hdist with h | h | h
    · rcases (abs_le.mp h) with ⟨_, hhi⟩
      left; exact ⟨hx0, by nlinarith [hhi]⟩
    · exfalso
      rcases (abs_le.mp h) with ⟨_, hhi⟩
      nlinarith [hhi, hc1Δ, hx0]
    · rcases (abs_le.mp h) with ⟨hlo, _⟩
      right; exact ⟨by nlinarith [hlo], hx1⟩
  · intro hx
    rcases hx with h | h
    · rcases h with ⟨hx0, hxhi⟩
      constructor
      · exact hx0
      · constructor
        · nlinarith [hxhi, hc1Δ]
        · have hy : -1 < x - (a : ℝ) / (q : ℝ) ∧ x - (a : ℝ) / (q : ℝ) < 1 := by
            constructor
            · nlinarith [hcΔ, hx0]
            · nlinarith [hc0, hxhi, hc1Δ]
          exact (distToInteger_le_iff_three (x - (a : ℝ) / (q : ℝ)) (paramDelta N q) hy).mpr (Or.inl (abs_le.mpr ⟨by nlinarith [hcΔ, hx0], by nlinarith [hxhi]⟩))
    · rcases h with ⟨hxlo, hx1⟩
      constructor
      · nlinarith [hxlo, hcΔ]
      · constructor
        · exact hx1
        · have hy : -1 < x - (a : ℝ) / (q : ℝ) ∧ x - (a : ℝ) / (q : ℝ) < 1 := by
            constructor
            · nlinarith [hcΔ, hxlo]
            · nlinarith [hc0, hx1]
          exact (distToInteger_le_iff_three (x - (a : ℝ) / (q : ℝ)) (paramDelta N q) hy).mpr (Or.inr (Or.inr (abs_le.mpr ⟨by nlinarith [hxlo], by nlinarith [hx1, hc0]⟩)))

lemma cos_integral_majorArc_leftwrap (N q a : ℕ) (k : ℤ) (hc0 : 0 < (a : ℝ) / (q : ℝ)) (hcΔ : (a : ℝ) / (q : ℝ) < paramDelta N q) (hc1Δ : (a : ℝ) / (q : ℝ) + paramDelta N q < 1) (hΔ1 : paramDelta N q < 1 / 2) :
    ∫ x in majorArc N q a, Real.cos (2 * Real.pi * (k : ℝ) * x)
      = ∫ x in Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) ((a : ℝ) / (q : ℝ) + paramDelta N q), Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  rw [majorArc_eq_Icc_leftwrap N q a hc0 hcΔ hc1Δ]
  have hdisj : Disjoint (Set.Icc 0 ((a : ℝ) / (q : ℝ) + paramDelta N q)) (Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q + 1) 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    rcases hx0 with ⟨_, hx0hi⟩
    rcases hx1 with ⟨hx1lo, _⟩
    nlinarith [hx0hi, hx1lo, hΔ1]
  have hmeas : MeasurableSet (Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q + 1) 1) := isClosed_Icc.measurableSet
  have hf : MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (Set.Icc 0 ((a : ℝ) / (q : ℝ) + paramDelta N q)) MeasureTheory.volume :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).integrableOn_Icc
  have hf2 : MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q + 1) 1) MeasureTheory.volume :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).integrableOn_Icc
  rw [MeasureTheory.setIntegral_union hdisj hmeas hf hf2]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hcΔ] : 0 ≤ (a : ℝ) / (q : ℝ) + paramDelta N q)]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hcΔ] : (a : ℝ) / (q : ℝ) - paramDelta N q + 1 ≤ (1 : ℝ))]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hcΔ] : (a : ℝ) / (q : ℝ) - paramDelta N q ≤ (a : ℝ) / (q : ℝ) + paramDelta N q)]
  have hfold : ∫ x in ((a : ℝ) / (q : ℝ) - paramDelta N q + 1)..(1 : ℝ), Real.cos (2 * Real.pi * (k : ℝ) * x) = ∫ x in ((a : ℝ) / (q : ℝ) - paramDelta N q)..0, Real.cos (2 * Real.pi * (k : ℝ) * x) := by
    rw [show ((a : ℝ) / (q : ℝ) - paramDelta N q + 1) = (((a : ℝ) / (q : ℝ) - paramDelta N q) + 1) by ring]
    simpa using (integral_cos_translate k ((a : ℝ) / (q : ℝ) - paramDelta N q) 0)
  rw [hfold]
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) MeasureTheory.volume a b := by
    intro a b
    exact (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).intervalIntegrable a b
  rw [add_comm]
  rw [intervalIntegral.integral_add_adjacent_intervals (hI ((a : ℝ) / (q : ℝ) - paramDelta N q) 0) (hI 0 ((a : ℝ) / (q : ℝ) + paramDelta N q))]

lemma majorArc_eq_Icc_rightwrap (N q a : ℕ) (hc1 : (a : ℝ) / (q : ℝ) < 1) (hcΔ : 1 - paramDelta N q < (a : ℝ) / (q : ℝ)) (hΔ1 : paramDelta N q < 1 / 2) :
    majorArc N q a = Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) 1 ∪ Set.Icc 0 ((a : ℝ) / (q : ℝ) + paramDelta N q - 1) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx0, hx1, hdist⟩
    have hy : -1 < x - (a : ℝ) / (q : ℝ) ∧ x - (a : ℝ) / (q : ℝ) < 1 := by
      constructor
      · nlinarith [hc1, hx0]
      · nlinarith [hcΔ, hx1, hΔ1]
    rcases (distToInteger_le_iff_three (x - (a : ℝ) / (q : ℝ)) (paramDelta N q) hy).mp hdist with h | h | h
    · rcases (abs_le.mp h) with ⟨hlo, _⟩
      left; exact ⟨by nlinarith [hlo], hx1⟩
    · rcases (abs_le.mp h) with ⟨_, hhi⟩
      right; exact ⟨hx0, by nlinarith [hhi]⟩
    · exfalso
      rcases (abs_le.mp h) with ⟨hlo, _⟩
      nlinarith [hlo, hcΔ, hx1, hΔ1]
  · intro hx
    rcases hx with h | h
    · rcases h with ⟨hxlo, hx1⟩
      constructor
      · nlinarith [hxlo, hcΔ]
      · constructor
        · exact hx1
        · have hy : -1 < x - (a : ℝ) / (q : ℝ) ∧ x - (a : ℝ) / (q : ℝ) < 1 := by
            constructor
            · nlinarith [hc1, hxlo]
            · nlinarith [hcΔ, hx1, hΔ1]
          exact (distToInteger_le_iff_three (x - (a : ℝ) / (q : ℝ)) (paramDelta N q) hy).mpr (Or.inl (abs_le.mpr ⟨by nlinarith [hxlo], by nlinarith [hx1, hcΔ]⟩))
    · rcases h with ⟨hx0, hxhi⟩
      constructor
      · exact hx0
      · constructor
        · nlinarith [hxhi, hcΔ]
        · have hy : -1 < x - (a : ℝ) / (q : ℝ) ∧ x - (a : ℝ) / (q : ℝ) < 1 := by
            constructor
            · nlinarith [hc1, hx0]
            · nlinarith [hcΔ, hxhi, hΔ1]
          exact (distToInteger_le_iff_three (x - (a : ℝ) / (q : ℝ)) (paramDelta N q) hy).mpr (Or.inr (Or.inl (abs_le.mpr ⟨by nlinarith [hx0, hc1], by nlinarith [hxhi]⟩)))

lemma majorArc_eq_Icc_boundary (N q a : ℕ) (hΔ : 0 < paramDelta N q) (hΔ1 : paramDelta N q < 1 / 2) (hmid : (a : ℝ) / (q : ℝ) = paramDelta N q) :
    majorArc N q a = Set.Icc 0 (2 * paramDelta N q) ∪ {1} := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx0, hx1, hdist⟩
    have hdist' : distToInteger (x - paramDelta N q) ≤ paramDelta N q := by simpa [hmid] using hdist
    have hy : -1 < x - paramDelta N q ∧ x - paramDelta N q < 1 := by
      constructor
      · nlinarith [hx0, hΔ1]
      · nlinarith [hx1, hΔ]
    rcases (distToInteger_le_iff_three (x - paramDelta N q) (paramDelta N q) hy).mp hdist' with h | h | h
    · rcases (abs_le.mp h) with ⟨hlo, hhi⟩
      left; exact ⟨by nlinarith [hlo], by nlinarith [hhi]⟩
    · exfalso; rcases (abs_le.mp h) with ⟨_, hhi⟩; nlinarith [hhi, hΔ1, hx0]
    · rcases (abs_le.mp h) with ⟨hlo, _⟩
      right; simp; nlinarith [hlo, hx1]
  · intro hx
    rcases hx with h | h
    · rcases h with ⟨hx0, hxhi⟩
      constructor
      · exact hx0
      · constructor
        · nlinarith [hxhi, hΔ1]
        · have hy : -1 < x - paramDelta N q ∧ x - paramDelta N q < 1 := by
            constructor
            · nlinarith [hx0, hΔ1]
            · nlinarith [hxhi, hΔ]
          have h1 : |x - paramDelta N q| ≤ paramDelta N q := abs_le.mpr ⟨by nlinarith [hx0, hΔ], by nlinarith [hxhi]⟩
          exact (by simpa [hmid] using ((distToInteger_le_iff_three (x - paramDelta N q) (paramDelta N q) hy).mpr (Or.inl h1)))
    · subst h
      constructor
      · norm_num
      · constructor
        · norm_num
        · have hy : -1 < (1 : ℝ) - paramDelta N q ∧ (1 : ℝ) - paramDelta N q < 1 := by
            constructor
            · nlinarith [hΔ1]
            · nlinarith [hΔ]
          have h1 : |(1 : ℝ) - paramDelta N q - 1| ≤ paramDelta N q := by
            rw [show (1 : ℝ) - paramDelta N q - 1 = -paramDelta N q by ring]
            rw [abs_of_nonpos (by nlinarith [hΔ] : -paramDelta N q ≤ 0)]
            nlinarith [hΔ]
          exact (by simpa [hmid] using ((distToInteger_le_iff_three ((1 : ℝ) - paramDelta N q) (paramDelta N q) hy).mpr (Or.inr (Or.inr h1))))

lemma cos_integral_majorArc_boundary (N q a : ℕ) (k : ℤ) (hΔ : 0 < paramDelta N q) (hΔ1 : paramDelta N q < 1 / 2) (hmid : (a : ℝ) / (q : ℝ) = paramDelta N q) :
    ∫ x in majorArc N q a, Real.cos (2 * Real.pi * (k : ℝ) * x)
      = ∫ x in Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) ((a : ℝ) / (q : ℝ) + paramDelta N q), Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  rw [majorArc_eq_Icc_boundary N q a hΔ hΔ1 hmid]
  have hdisj : Disjoint (Set.Icc 0 (2 * paramDelta N q)) ({1} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro x hx hx1
    rcases hx with ⟨_, hxhi⟩
    subst hx1
    nlinarith [hxhi, hΔ1]
  have hf : MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (Set.Icc 0 (2 * paramDelta N q)) MeasureTheory.volume :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).integrableOn_Icc
  have hf2 : MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) ({1} : Set ℝ) MeasureTheory.volume := by
    exact (MeasureTheory.integrableOn_singleton_iff (f := fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (x := 1)).mpr (Or.inr (by simp))
  rw [MeasureTheory.setIntegral_union hdisj isClosed_singleton.measurableSet hf hf2]
  have hsingleton : ∫ x in ({1} : Set ℝ), Real.cos (2 * Real.pi * (k : ℝ) * x) = 0 := by
    rw [MeasureTheory.integral_singleton]
    have hreal : MeasureTheory.volume.real ({1} : Set ℝ) = 0 := by
      simp [MeasureTheory.Measure.real, MeasureTheory.NullSingletonClass.measure_singleton]
    rw [hreal]
    simp
  rw [hsingleton, add_zero]
  rw [hmid]
  ring_nf

lemma majorArc_eq_Icc_rightboundary (N q a : ℕ) (hΔ : 0 < paramDelta N q) (hΔ1 : paramDelta N q < 1 / 2) (hmid : (a : ℝ) / (q : ℝ) = 1 - paramDelta N q) :
    majorArc N q a = Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) 1 ∪ {0} := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx0, hx1, hdist⟩
    have hdist' : distToInteger (x - (1 - paramDelta N q)) ≤ paramDelta N q := by simpa [hmid] using hdist
    have hy : -1 < x - (1 - paramDelta N q) ∧ x - (1 - paramDelta N q) < 1 := by
      constructor
      · nlinarith [hx0, hΔ1]
      · nlinarith [hx1, hΔ]
    rcases (distToInteger_le_iff_three (x - (1 - paramDelta N q)) (paramDelta N q) hy).mp hdist' with h | h | h
    · rcases (abs_le.mp h) with ⟨hlo, hhi⟩
      left; exact ⟨by nlinarith [hlo, hmid], hx1⟩
    · rcases (abs_le.mp h) with ⟨_, hhi⟩
      right; simp; nlinarith [hhi, hx0, hΔ1]
    · exfalso; rcases (abs_le.mp h) with ⟨hlo, _⟩; nlinarith [hlo, hx1, hΔ1]
  · intro hx
    rcases hx with h | h
    · rcases h with ⟨hxlo, hx1⟩
      constructor
      · nlinarith [hxlo, hmid, hΔ1]
      · constructor
        · exact hx1
        · have hy : -1 < x - (1 - paramDelta N q) ∧ x - (1 - paramDelta N q) < 1 := by
            constructor
            · nlinarith [hxlo, hmid, hΔ1]
            · nlinarith [hx1, hΔ]
          have h1 : |x - (1 - paramDelta N q)| ≤ paramDelta N q := abs_le.mpr ⟨by nlinarith [hxlo, hmid], by nlinarith [hx1, hΔ]⟩
          exact (by simpa [hmid] using ((distToInteger_le_iff_three (x - (1 - paramDelta N q)) (paramDelta N q) hy).mpr (Or.inl h1)))
    · subst h
      constructor
      · norm_num
      · constructor
        · norm_num
        · have hy : -1 < (0 : ℝ) - (1 - paramDelta N q) ∧ (0 : ℝ) - (1 - paramDelta N q) < 1 := by
            constructor
            · nlinarith [hΔ1]
            · nlinarith [hΔ]
          have h1 : |(0 : ℝ) - (1 - paramDelta N q) + 1| ≤ paramDelta N q := by
            rw [show (0 : ℝ) - (1 - paramDelta N q) + 1 = paramDelta N q by ring]
            rw [abs_of_nonneg (by nlinarith [hΔ])]
          exact (by simpa [hmid] using ((distToInteger_le_iff_three ((0 : ℝ) - (1 - paramDelta N q)) (paramDelta N q) hy).mpr (Or.inr (Or.inl h1))))

lemma cos_integral_majorArc_rightboundary (N q a : ℕ) (k : ℤ) (hΔ : 0 < paramDelta N q) (hΔ1 : paramDelta N q < 1 / 2) (hmid : (a : ℝ) / (q : ℝ) = 1 - paramDelta N q) :
    ∫ x in majorArc N q a, Real.cos (2 * Real.pi * (k : ℝ) * x)
      = ∫ x in Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) ((a : ℝ) / (q : ℝ) + paramDelta N q), Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  rw [majorArc_eq_Icc_rightboundary N q a hΔ hΔ1 hmid]
  have hdisj : Disjoint (Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) 1) ({0} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro x hx hx0
    rcases hx with ⟨hxlo, _⟩
    subst hx0
    nlinarith [hxlo, hmid, hΔ1]
  have hf : MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) 1) MeasureTheory.volume :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).integrableOn_Icc
  have hf2 : MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) ({0} : Set ℝ) MeasureTheory.volume := by
    exact (MeasureTheory.integrableOn_singleton_iff (f := fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (x := 0)).mpr (Or.inr (by simp))
  rw [MeasureTheory.setIntegral_union hdisj isClosed_singleton.measurableSet hf hf2]
  have hsingleton : ∫ x in ({0} : Set ℝ), Real.cos (2 * Real.pi * (k : ℝ) * x) = 0 := by
    rw [MeasureTheory.integral_singleton]
    have hreal : MeasureTheory.volume.real ({0} : Set ℝ) = 0 := by
      simp [MeasureTheory.Measure.real, MeasureTheory.NullSingletonClass.measure_singleton]
    rw [hreal]
    simp
  rw [hsingleton, add_zero]
  rw [hmid]
  ring_nf

lemma cos_integral_majorArc_rightwrap (N q a : ℕ) (k : ℤ) (hc1 : (a : ℝ) / (q : ℝ) < 1) (hcΔ : 1 - paramDelta N q < (a : ℝ) / (q : ℝ)) (hΔ1 : paramDelta N q < 1 / 2) :
    ∫ x in majorArc N q a, Real.cos (2 * Real.pi * (k : ℝ) * x)
      = ∫ x in Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) ((a : ℝ) / (q : ℝ) + paramDelta N q), Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  rw [majorArc_eq_Icc_rightwrap N q a hc1 hcΔ hΔ1]
  have hdisj : Disjoint (Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) 1) (Set.Icc 0 ((a : ℝ) / (q : ℝ) + paramDelta N q - 1)) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    rcases hx0 with ⟨hx0lo, _⟩
    rcases hx1 with ⟨_, hx1hi⟩
    nlinarith [hx0lo, hx1hi, hΔ1]
  have hmeas : MeasurableSet (Set.Icc 0 ((a : ℝ) / (q : ℝ) + paramDelta N q - 1)) := isClosed_Icc.measurableSet
  have hf : MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) 1) MeasureTheory.volume :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).integrableOn_Icc
  have hf2 : MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (Set.Icc 0 ((a : ℝ) / (q : ℝ) + paramDelta N q - 1)) MeasureTheory.volume :=
    (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).integrableOn_Icc
  rw [MeasureTheory.setIntegral_union hdisj hmeas hf hf2]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hc1] : (a : ℝ) / (q : ℝ) - paramDelta N q ≤ (1 : ℝ))]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hcΔ] : 0 ≤ (a : ℝ) / (q : ℝ) + paramDelta N q - 1)]
  rw [← intervalIntegral.integral_of_le (by nlinarith [hcΔ] : (a : ℝ) / (q : ℝ) - paramDelta N q ≤ (a : ℝ) / (q : ℝ) + paramDelta N q)]
  have hfold : ∫ x in 0..((a : ℝ) / (q : ℝ) + paramDelta N q - 1), Real.cos (2 * Real.pi * (k : ℝ) * x) = ∫ x in 1..((a : ℝ) / (q : ℝ) + paramDelta N q), Real.cos (2 * Real.pi * (k : ℝ) * x) := by
    simpa using ((integral_cos_translate k 0 ((a : ℝ) / (q : ℝ) + paramDelta N q - 1)).symm)
  rw [hfold]
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) MeasureTheory.volume a b := by
    intro a b
    exact (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).intervalIntegrable a b
  rw [intervalIntegral.integral_add_adjacent_intervals (hI ((a : ℝ) / (q : ℝ) - paramDelta N q) 1) (hI 1 ((a : ℝ) / (q : ℝ) + paramDelta N q))]

lemma majorArc_cos_integral_eq (N q a : ℕ) (k : ℤ) (hNpos : 0 < N) (hq : 0 < q) (ha : a < q) (hN3 : 3 ≤ N) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ∫ α in majorArc N q a, Real.cos (2 * Real.pi * (k : ℝ) * α)
      = ∫ α in Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) ((a : ℝ) / (q : ℝ) + paramDelta N q), Real.cos (2 * Real.pi * (k : ℝ) * α) := by
  have hΔ : 0 < paramDelta N q := paramDelta_pos N q hNpos hq
  have hΔ1 : paramDelta N q < 1 / 2 := paramDelta_lt_half N q hq hN3 hN
  have haq1 : (a : ℝ) / (q : ℝ) < 1 := by rw [div_lt_one (by exact_mod_cast hq : 0 < (q : ℝ))]; exact_mod_cast ha
  by_cases ha0 : a = 0
  · subst ha0
    simpa [zero_div, sub_zero, add_zero] using (cos_integral_majorArc_zero N q k hΔ hΔ1)
  · have haq0 : 0 < (a : ℝ) / (q : ℝ) := div_pos (by exact_mod_cast (Nat.pos_of_ne_zero ha0)) (by exact_mod_cast hq)
    by_cases hleft : (a : ℝ) / (q : ℝ) < paramDelta N q
    · have hc1Δ : (a : ℝ) / (q : ℝ) + paramDelta N q < 1 := by nlinarith [hleft, hΔ1]
      exact cos_integral_majorArc_leftwrap N q a k haq0 hleft hc1Δ hΔ1
    · by_cases hmid1 : (a : ℝ) / (q : ℝ) = paramDelta N q
      · exact cos_integral_majorArc_boundary N q a k hΔ hΔ1 hmid1
      · have hcΔ : paramDelta N q < (a : ℝ) / (q : ℝ) := lt_of_le_of_ne (not_lt.mp hleft) (Ne.symm hmid1)
        by_cases hright : (a : ℝ) / (q : ℝ) + paramDelta N q < 1
        · rw [majorArc_eq_Icc_nowrap N q a (le_of_lt hΔ) hcΔ hright]
        · by_cases hmid2 : (a : ℝ) / (q : ℝ) + paramDelta N q = 1
          · have hmid2' : (a : ℝ) / (q : ℝ) = 1 - paramDelta N q := by linarith [hmid2]
            exact cos_integral_majorArc_rightboundary N q a k hΔ hΔ1 hmid2'
          · have hge : 1 ≤ (a : ℝ) / (q : ℝ) + paramDelta N q := le_of_not_gt hright
            have hne : (a : ℝ) / (q : ℝ) + paramDelta N q ≠ 1 := by intro h; exact hmid2 h
            have hgt : 1 < (a : ℝ) / (q : ℝ) + paramDelta N q := lt_of_le_of_ne hge (Ne.symm hne)
            have hcΔr : 1 - paramDelta N q < (a : ℝ) / (q : ℝ) := by nlinarith [hgt]
            exact cos_integral_majorArc_rightwrap N q a k haq1 hcΔr hΔ1



/-- `∫_0^1 cos(2πkα) = 0` (`k≠0`, `sin(2πk)=0`), input of minor arcs = negative major arcs. -/
lemma integral_cos_unit (k : ℤ) (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * x) = 0 := by
  have hc : 2 * Real.pi * (k : ℝ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (by exact_mod_cast hk)
  rw [integral_cos_mul_const (2 * Real.pi * (k : ℝ)) 0 1 hc]
  have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (k : ℝ) = (2 * k : ℤ) * Real.pi from by
      norm_num [Int.cast_mul, mul_assoc, mul_comm, mul_left_comm]]
    exact Real.sin_int_mul_pi (2 * k)
  simp [hsin]

/-- Real part of the Ramanujan sum (sum form): `∑_{(a,q)=1} cos(2πka/q) = c_q(k)`. -/
lemma sum_cos_eq_ramanujanSum (q : ℕ) (k : ℤ) (hq : 0 < q) :
    (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      Real.cos (2 * Real.pi * (k : ℝ) * (a : ℝ) / (q : ℝ)))
      = ramanujanSum q (Int.natAbs k) := by
  rw [← ramanujanSumGeo_re_eq q k hq]
  rw [ramanujanSumGeo]
  rw [Complex.re_sum]
  simp [e_re, mul_assoc, mul_comm, mul_left_comm, div_eq_mul_inv]

/-- `∑_{q,a} cos(2πka/q)·sin(2πkΔ)/(πk) = (1/(πk))·∑_q c_q(k)·sin(2πkP/(qN))` (Ramanujan sum + Δ=P/(qN)). -/
lemma sum_arc_cos_eq (N : ℕ) (k : ℤ) :
    (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Real.cos (2 * Real.pi * (k : ℝ) * (a : ℝ) / (q : ℝ))) *
        Real.sin (2 * Real.pi * (k : ℝ) * paramDelta N q) / (Real.pi * (k : ℝ)))
      = (1 / (Real.pi * (k : ℝ))) *
        (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ramanujanSum q (Int.natAbs k) * Real.sin (2 * Real.pi * (k : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [sum_cos_eq_ramanujanSum q k (by exact (Finset.mem_filter.mp hq).2)]
  rw [show 2 * Real.pi * (k : ℝ) * paramDelta N q = 2 * Real.pi * (k : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)) from by
    rw [paramDelta, paramQ, paramP, arcScale]
    field_simp]
  ring

/-- `majorArcs N` is measurable (countable union of `⋃_{q,a} majorArc`). -/
lemma majorArcs_measurable (N : ℕ) : MeasurableSet (majorArcs N) := by
  rw [show majorArcs N = Set.iUnion (fun p : ℕ × ℕ => (if 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ arcCutoff N ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 then majorArc N p.1 p.2 else ∅)) from by
    ext x
    rw [mem_majorArcs_iff N x]
    constructor
    · intro h
      rcases h with ⟨q, a, hq, hqP, ha, hcop, hmaj⟩
      rw [Set.mem_iUnion]
      exact ⟨(q, a), by rw [if_pos (by tauto)]; exact hmaj⟩
    · intro h
      rw [Set.mem_iUnion] at h
      rcases h with ⟨p, hp⟩
      rcases p with ⟨q, a⟩
      by_cases hcond : 1 ≤ q ∧ (q : ℝ) ≤ arcCutoff N ∧ a < q ∧ Nat.Coprime a q
      · rw [if_pos hcond] at hp
        exact ⟨q, a, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, hp⟩
      · rw [if_neg hcond] at hp
        cases hp]
  exact MeasurableSet.iUnion (fun p : ℕ × ℕ => by
    by_cases h : 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ arcCutoff N ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1
    · rw [if_pos h]
      exact majorArc_measurable N p.1 p.2
    · rw [if_neg h]
      exact MeasurableSet.empty)

/-- `∫_{minorArcs} cos = −∫_{majorArcs} cos` (SET decomposition, `∫_{[0,1]}=0`). -/
lemma integral_minorArcs_eq_neg_majorArcs (N : ℕ) (k : ℤ) (hk : k ≠ 0) :
    ∫ α in minorArcs N, Real.cos (2 * Real.pi * (k : ℝ) * α) = -∫ α in majorArcs N, Real.cos (2 * Real.pi * (k : ℝ) * α) := by
  rw [minorArcs]
  change ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N, Real.cos (2 * Real.pi * (k : ℝ) * α) = -∫ α in majorArcs N, Real.cos (2 * Real.pi * (k : ℝ) * α)
  have hmaj : MeasurableSet (majorArcs N) := by
    exact majorArcs_measurable N
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume := by
    exact (by fun_prop : Continuous (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))).integrableOn_Icc
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    unfold majorArcs at hx
    exact ⟨hx.1, hx.2.1⟩
  rw [MeasureTheory.setIntegral_sdiff hmaj hint hsub]
  have h01 : ∫ α in Set.Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * (k : ℝ) * α) = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_cos_unit k hk
  rw [h01]
  simp

/-- Winding: ∫_{M(q,a)} cos(2πkα) = cos(2πka/q)·sin(2πkΔ)/(πk) ([0,1] boundary cancels via 1-periodicity, implied by the paper's arc-by-arc integration line 2111). -/
theorem majorArc_integral_cos (N q a : ℕ) (k : ℤ) (hk : k ≠ 0) (hNpos : 0 < N) (hq : 0 < q) (ha : a < q) (hN3 : 3 ≤ N) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ∫ α in majorArc N q a, Real.cos (2 * Real.pi * (k : ℝ) * α) =
      Real.cos (2 * Real.pi * (k : ℝ) * (a : ℝ) / (q : ℝ)) *
        Real.sin (2 * Real.pi * (k : ℝ) * paramDelta N q) / (Real.pi * (k : ℝ)) := by
  -- winding: ∫_{majorArc} cos = ∫_{[a/q−Δ, a/q+Δ]} cos (periodic folding)
  have hwrap : ∫ α in majorArc N q a, Real.cos (2 * Real.pi * (k : ℝ) * α) =
      ∫ α in Set.Icc ((a : ℝ) / (q : ℝ) - paramDelta N q) ((a : ℝ) / (q : ℝ) + paramDelta N q), Real.cos (2 * Real.pi * (k : ℝ) * α) := by
    exact majorArc_cos_integral_eq N q a k hNpos hq ha hN3 hN
  rw [hwrap]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hΔ : 0 ≤ paramDelta N q := by
    unfold paramDelta paramQ arcScale arcCutoff
    positivity
  rw [← intervalIntegral.integral_of_le (by linarith [hΔ] : (a : ℝ) / (q : ℝ) - paramDelta N q ≤ (a : ℝ) / (q : ℝ) + paramDelta N q)]
  rw [arc_integral_cos (2 * Real.pi * (k : ℝ)) ((a : ℝ) / (q : ℝ)) (paramDelta N q) (by
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hk))]
  field_simp

/-- Major-arc decomposition: ∫_{majorArcs} cos = ∑_{q,a} ∫_{majorArc} cos (integral_biUnion_finset + major_arcs_mutually_disjoint). -/
lemma majorArcs_integral_eq_sum (N : ℕ) (k : ℤ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ∫ α in majorArcs N, Real.cos (2 * Real.pi * (k : ℝ) * α) =
      ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          ∫ α in majorArc N q a, Real.cos (2 * Real.pi * (k : ℝ) * α) := by
  let Q := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)
  let A := fun q => (Finset.range q).filter (fun a => Nat.Coprime a q)
  let t : Finset (ℕ × ℕ) := Q.biUnion (fun q => (A q).map ⟨fun a => (q, a), by intro a b h; exact congrArg Prod.snd h⟩)
  let s : ℕ × ℕ → Set ℝ := fun p => majorArc N p.1 p.2
  have hs : ∀ p ∈ t, MeasurableSet (s p) := by
    intro p hp
    exact majorArc_measurable N p.1 p.2
  have h's : Set.Pairwise (↑t) (fun p p' => Disjoint (s p) (s p')) := by
    intro p hp p' hp' hne
    unfold t at hp hp'
    rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hp⟩
    rcases Finset.mem_map.mp hp with ⟨a, ha, hp_eq⟩
    rcases Finset.mem_biUnion.mp hp' with ⟨q', hq', hp'⟩
    rcases Finset.mem_map.mp hp' with ⟨a', ha', hp'_eq⟩
    have hp_eq' : p = (q, a) := hp_eq.symm
    have hp'_eq' : p' = (q', a') := hp'_eq.symm
    subst p
    subst p'
    dsimp [Q] at hq hq'
    dsimp [A] at ha ha'
    have hP_nonneg : 0 ≤ paramP N := by unfold paramP arcCutoff; positivity
    have hqP : (q : ℝ) ≤ paramP N := by
      have hqle : q ≤ Nat.floor (paramP N) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
      exact le_trans (by exact_mod_cast hqle) (Nat.floor_le hP_nonneg)
    have hq'P : (q' : ℝ) ≤ paramP N := by
      have hqle : q' ≤ Nat.floor (paramP N) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq').1)
      exact le_trans (by exact_mod_cast hqle) (Nat.floor_le hP_nonneg)
    unfold s
    exact major_arcs_mutually_disjoint N hN q q' a a' hqP hq'P
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp ha').1)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp ha').2
      hne
  have hf : ∀ p ∈ t, MeasureTheory.IntegrableOn (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x)) (s p) MeasureTheory.volume := by
    intro p hp
    exact cos_integrableOn_majorArc N p.1 p.2 k
  rw [show majorArcs N = ⋃ p ∈ t, s p from by
    ext x
    rw [mem_majorArcs_iff N x]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨q, a, hq1, hqP, haq, hcop, hx⟩
      refine ⟨(q, a), ?_, hx⟩
      unfold t
      rw [Finset.mem_biUnion]
      refine ⟨q, ?_, ?_⟩
      · unfold Q
        simp [Nat.lt_succ_iff]
        have hP_nonneg : 0 ≤ paramP N := by unfold paramP arcCutoff; positivity
        exact ⟨(Nat.le_floor_iff hP_nonneg).mpr hqP, Nat.lt_of_succ_le hq1⟩
      · rw [Finset.mem_map]
        refine ⟨a, ?_, rfl⟩
        unfold A
        simp
        exact ⟨haq, hcop⟩
    · rintro ⟨p, hp, hx⟩
      unfold t at hp
      rcases Finset.mem_biUnion.mp hp with ⟨q, hq, hp⟩
      rcases Finset.mem_map.mp hp with ⟨a, ha, hp_eq⟩
      subst hp_eq
      dsimp [Q] at hq; dsimp [A] at ha
      refine ⟨q, a, ?_, ?_, ?_, ?_, hx⟩
      · exact Nat.succ_le_of_lt (Finset.mem_filter.mp hq).2
      · have hqle : q ≤ Nat.floor (paramP N) := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
        have hP_nonneg : 0 ≤ paramP N := by unfold paramP arcCutoff; positivity
        exact le_trans (by exact_mod_cast hqle) (Nat.floor_le hP_nonneg)
      · exact Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp ha).2]
  rw [MeasureTheory.integral_biUnion_finset t hs h's hf]
  dsimp [s]
  unfold t
  have hdisj : (Q : Set ℕ).PairwiseDisjoint (fun q => (A q).map ⟨fun a => (q, a), by intro a b h; simpa using h⟩) := by
    intro q hq q' hq' hne
    change Disjoint ((A q).map ⟨fun a => (q, a), by intro a b h; simpa using h⟩) ((A q').map ⟨fun a => (q', a), by intro a b h; simpa using h⟩)
    rw [Finset.disjoint_left]
    intro p hp hp'
    rw [Finset.mem_map] at hp hp'
    rcases hp with ⟨a, ha, hp_eq⟩
    rcases hp' with ⟨a', ha', hp'_eq⟩
    change (q, a) = p at hp_eq
    change (q', a') = p at hp'_eq
    exact hne (by
      have hpair : (q, a) = (q', a') := hp_eq.trans hp'_eq.symm
      exact congrArg (fun p : ℕ × ℕ => p.1) hpair)
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  rfl

/-- Theorem 17.1 (Ramanujan expansion): for k ≠ 0, kappa(k) = -(1/(pi k)) sum_{q≤P} c_q(k) sin(2 pi k P/(q N)); kappa(0) = |m|. -/
theorem kappa_ramanujan_expansion (N : ℕ) (k : ℤ) (hk : k ≠ 0) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    kappa N k = -(1 / (Real.pi * (k : ℝ))) *
      (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        ramanujanSum q (Int.natAbs k) * Real.sin (2 * Real.pi * (k : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))) := by
  calc
    kappa N k = ∫ α in minorArcs N, Real.cos (2 * Real.pi * (k : ℝ) * α) := by
      simp [kappa, e_re, mul_assoc]
    _ = -∫ α in majorArcs N, Real.cos (2 * Real.pi * (k : ℝ) * α) := by
      exact integral_minorArcs_eq_neg_majorArcs N k hk
    _ = -∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            Real.cos (2 * Real.pi * (k : ℝ) * (a : ℝ) / (q : ℝ))) *
          Real.sin (2 * Real.pi * (k : ℝ) * paramDelta N q) / (Real.pi * (k : ℝ)) := by
      rw [majorArcs_integral_eq_sum N k hN]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro q hq
      rw [mul_div_assoc]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      have hNpos : 0 < N := hNpos_of_hN N hN
      have hq_pos : 0 < q := (Finset.mem_filter.mp hq).2
      have haq : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hN3 : 3 ≤ N := hN3_of_hN N hN
      rw [majorArc_integral_cos N q a k hk hNpos hq_pos haq hN3 hN]
      rw [mul_div_assoc]
    _ = -(1 / (Real.pi * (k : ℝ))) *
        (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ramanujanSum q (Int.natAbs k) * Real.sin (2 * Real.pi * (k : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))) := by
      simpa [neg_mul] using congrArg Neg.neg (sum_arc_cos_eq N k)

/-- Corollary 17.2 (pointwise bound): |kappa(k)| ≤ P tau(k)/(pi |k|) for k ≠ 0. -/
lemma sum_gcd_le (P m : ℕ) (hm : 0 < m) :
    (∑ q ∈ (Finset.range (P + 1)).filter (fun q => 0 < q), (Nat.gcd q m : ℝ)) ≤ (P : ℝ) * divisorCount m := by
  let s := (Finset.range (P + 1)).filter (fun q => 0 < q)
  have hgcd : ∀ q : ℕ, (Nat.gcd q m : ℝ) = ∑ d ∈ m.divisors, (if d ∣ q then (Nat.totient d : ℝ) else 0) := by
    intro q
    rw [← Nat.sum_totient (Nat.gcd q m)]
    rw [Nat.cast_sum]
    rw [show (Nat.gcd q m).divisors = m.divisors.filter (fun d => d ∣ q) from by
      ext d
      simp [Nat.mem_divisors, Nat.dvd_gcd_iff, ne_of_gt hm, Nat.gcd_ne_zero_right (ne_of_gt hm)]
      exact and_comm]
    rw [Finset.sum_filter]
  calc
    ∑ q ∈ s, (Nat.gcd q m : ℝ)
      = ∑ q ∈ s, ∑ d ∈ m.divisors, (if d ∣ q then (Nat.totient d : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro q hq
        exact hgcd q
    _ = ∑ d ∈ m.divisors, ∑ q ∈ s, (if d ∣ q then (Nat.totient d : ℝ) else 0) := by
        rw [Finset.sum_comm]
    _ = ∑ d ∈ m.divisors, (Nat.totient d : ℝ) * (s.filter (fun q => d ∣ q)).card := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [mul_comm]
    _ ≤ ∑ d ∈ m.divisors, (Nat.totient d : ℝ) * ((P : ℝ) / (d : ℝ)) := by
        apply Finset.sum_le_sum
        intro d hd
        apply mul_le_mul_of_nonneg_left
        · have hcard : (s.filter (fun q => d ∣ q)).card = P / d := by
            rw [← Nat.card_multiples P d]
            apply Finset.card_bij (fun q (hq : q ∈ s.filter (fun q => d ∣ q)) => q - 1)
            · intro q hq
              simp [s, Finset.mem_filter, Finset.mem_range] at hq
              have hqpos : 0 < q := hq.1.2
              have hqle : q ≤ P := hq.1.1
              simp [Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, by
                rw [show q - 1 + 1 = q from by simpa [Nat.succ_eq_add_one] using (Nat.succ_pred_eq_of_pos hqpos)]
                exact hq.2⟩
            · intro q₁ hq₁ q₂ hq₂ h
              have h₁ : 0 < q₁ := by simp [s, Finset.mem_filter, Finset.mem_range] at hq₁; exact hq₁.1.2
              have h₂ : 0 < q₂ := by simp [s, Finset.mem_filter, Finset.mem_range] at hq₂; exact hq₂.1.2
              calc
                q₁ = (q₁ - 1).succ := (Nat.succ_pred_eq_of_pos h₁).symm
                _ = (q₂ - 1).succ := congrArg Nat.succ h
                _ = q₂ := Nat.succ_pred_eq_of_pos h₂
            · intro e he
              simp [Finset.mem_filter, Finset.mem_range] at he
              refine ⟨e + 1, ?_, ?_⟩
              · simp [s, Finset.mem_filter, Finset.mem_range, he.1, he.2]
              · exact Nat.succ_sub_one e
          rw [hcard]
          exact Nat.cast_div_le (α := ℝ) (m := P) (n := d)
        · exact Nat.cast_nonneg _
    _ ≤ (P : ℝ) * divisorCount m := by
        rw [divisorCount]
        rw [show {d ∈ Finset.range (m + 1) | d ∣ m} = m.divisors from by
          ext d
          rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
          constructor
          · intro h
            exact ⟨h.2, hm.ne'⟩
          · intro h
            exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm h.1), h.1⟩]
        rw [show (P : ℝ) * m.divisors.card = m.divisors.card • (P : ℝ) from by rw [nsmul_eq_mul, mul_comm]]
        apply Finset.sum_le_card_nsmul
        intro d hd
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm
        have hle : ↑(Nat.totient d) ≤ (↑d : ℝ) := by exact_mod_cast (Nat.totient_le (n := d))
        have hnonneg : 0 ≤ (↑P : ℝ) / (↑d : ℝ) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_right hle hnonneg)
          (by field_simp; exact le_rfl)

/-- φ(ab) ≤ b·φ(a) (submultiplicativity of Euler φ, input of the Hölder bound). -/
lemma totient_mul_le (a b : ℕ) : (a * b).totient ≤ b * a.totient := by
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · have ha : 0 < a := Nat.pos_of_ne_zero ha0
    rw [Nat.totient_eq_card_coprime, Nat.totient_eq_card_coprime]
    calc
      {k ∈ Finset.range (a * b) | (a * b).Coprime k}.card ≤ {k ∈ Finset.range (a * b) | a.Coprime k}.card := by
        apply Finset.card_le_card
        intro k hk
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨hk.1, ?_⟩
        have hgcd : Nat.gcd (a * b) k = 1 := Nat.Coprime.gcd_eq_one hk.2
        have h₁ : Nat.gcd a k ∣ a * b := dvd_trans (Nat.gcd_dvd_left a k) (dvd_mul_right a b)
        have h₂ : Nat.gcd a k ∣ k := Nat.gcd_dvd_right a k
        have hdvd : Nat.gcd a k ∣ Nat.gcd (a * b) k := Nat.dvd_gcd h₁ h₂
        rw [hgcd] at hdvd
        exact Nat.eq_one_of_dvd_one hdvd
      _ ≤ b * {k ∈ Finset.range a | a.Coprime k}.card := by
        let u := (Finset.range a).filter (fun r => a.Coprime r)
        have hbij : {k ∈ Finset.range (a * b) | a.Coprime k}.card = ((Finset.range b) ×ˢ u).card := by
          refine Finset.card_nbij (fun k => (k / a, k % a)) ?_ ?_ ?_
          · intro k hk
            refine Finset.mem_product.mpr ⟨?_, ?_⟩
            · rw [Finset.mem_range]
              have hklt : k < a * b := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
              exact Nat.div_lt_of_lt_mul (m := k) (n := a) (k := b) hklt
            · rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨Nat.mod_lt k ha, ?_⟩
              have hcp : a.Coprime k := (Finset.mem_filter.mp hk).2
              exact Nat.coprime_iff_gcd_eq_one.mpr (by
                calc
                  a.gcd (k % a) = (k % a).gcd a := Nat.gcd_comm a (k % a)
                  _ = a.gcd k := (Nat.gcd_rec a k).symm
                  _ = 1 := (Nat.coprime_iff_gcd_eq_one.mp hcp))
          · intro k₁ hk₁ k₂ hk₂ h
            have hd : k₁ / a = k₂ / a := congrArg Prod.fst h
            have hm : k₁ % a = k₂ % a := congrArg Prod.snd h
            rw [← Nat.div_add_mod k₁ a, ← Nat.div_add_mod k₂ a, hd, hm]
          · intro p hp
            rcases p with ⟨j, r⟩
            have hpj : j < b := Finset.mem_range.mp (Finset.mem_product.mp hp).1
            have hpr : r ∈ u := (Finset.mem_product.mp hp).2
            have hrlt : r < a := Finset.mem_range.mp (Finset.mem_filter.mp hpr).1
            have hcp : a.Coprime r := (Finset.mem_filter.mp hpr).2
            refine ⟨a * j + r, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
              refine ⟨?_, ?_⟩
              · have hj1 : j + 1 ≤ b := Nat.succ_le_of_lt hpj
                have hja : a * (j + 1) ≤ a * b := Nat.mul_le_mul_left a hj1
                nlinarith [hrlt, hja]
              · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
                rw [add_comm]
                rw [Nat.add_mul_mod_self_left r a j, Nat.mod_eq_of_lt hrlt]
                simpa [Nat.gcd_comm] using (Nat.coprime_iff_gcd_eq_one.mp hcp)
            · ext
              · dsimp
                rw [add_comm]
                rw [Nat.add_mul_div_left r j ha, Nat.div_eq_of_lt hrlt]
                simp
              · dsimp
                rw [add_comm]
                rw [Nat.add_mul_mod_self_left r a j, Nat.mod_eq_of_lt hrlt]
        rw [hbij, Finset.card_product]
        simp [u]

/-- φ(q) ≤ gcd(q,m)·φ(q/gcd(q,m)) (Euler φ ratio bound, input of the Hölder bound). -/
lemma eulerPhi_gcd_le (q m : ℕ) (hq : 0 < q) :
    eulerPhi q ≤ (Nat.gcd q m : ℝ) * eulerPhi (q / Nat.gcd q m) := by
  have h : (q / Nat.gcd q m) * Nat.gcd q m = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q m)
  have hle : q.totient ≤ (Nat.gcd q m) * (q / Nat.gcd q m).totient := by
    simpa [h] using (totient_mul_le (q / Nat.gcd q m) (Nat.gcd q m))
  unfold eulerPhi
  exact_mod_cast hle

/-- c_q(1) = μ(q) (first part of Lemma 3.14(iii)). -/
lemma ramanujanSum_one_eq_moebius (q : ℕ) (hq : 0 < q) : ramanujanSum q 1 = moebius q := by
  unfold ramanujanSum
  have hfilter : (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ 1) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨_, hd1⟩⟩
      exact Nat.eq_one_of_dvd_one hd1
    · rintro rfl
      exact ⟨by omega, ⟨Nat.one_dvd q, Nat.one_dvd 1⟩⟩
  rw [hfilter]
  simp [Nat.div_one]

/-- q₁q₂/(d₁d₂) = (q₁/d₁)(q₂/d₂) (d₁|q₁, d₂|q₂, multiplicative change-of-variable input). -/
lemma div_mul_div_mul (q₁ q₂ d₁ d₂ : ℕ) (h₁ : d₁ ∣ q₁) (h₂ : d₂ ∣ q₂) (h₁pos : 0 < d₁) (h₂pos : 0 < d₂) :
    q₁ * q₂ / (d₁ * d₂) = (q₁ / d₁) * (q₂ / d₂) := by
  rw [show q₁ * q₂ = (d₁ * d₂) * ((q₁ / d₁) * (q₂ / d₂)) from by
    rw [show (d₁ * d₂) * ((q₁ / d₁) * (q₂ / d₂)) = (d₁ * (q₁ / d₁)) * (d₂ * (q₂ / d₂)) from by ring]
    rw [show d₁ * (q₁ / d₁) = q₁ from by rw [Nat.mul_comm, Nat.div_mul_cancel h₁]]
    rw [show d₂ * (q₂ / d₂) = q₂ from by rw [Nat.mul_comm, Nat.div_mul_cancel h₂]]]
  rw [Nat.mul_div_right ((q₁ / d₁) * (q₂ / d₂)) (by positivity)]

/-- Multiplicativity of c_q in q: c_{q₁q₂}(m) = c_{q₁}(m)·c_{q₂}(m) (CRT, Appendix E.1). -/
lemma ramanujanSum_mul (q₁ q₂ m : ℕ) (h : q₁.Coprime q₂) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    ramanujanSum (q₁ * q₂) m = ramanujanSum q₁ m * ramanujanSum q₂ m := by
  unfold ramanujanSum
  let s₁ := (Finset.range (q₁ + 1)).filter (fun d₁ => d₁ ∣ q₁ ∧ d₁ ∣ m)
  let s₂ := (Finset.range (q₂ + 1)).filter (fun d₂ => d₂ ∣ q₂ ∧ d₂ ∣ m)
  have hbij : (∑ d ∈ (Finset.range (q₁ * q₂ + 1)).filter (fun d => d ∣ q₁ * q₂ ∧ d ∣ m), (d : ℝ) * moebius (q₁ * q₂ / d))
      = ∑ p ∈ s₁ ×ˢ s₂, (p.1 : ℝ) * (p.2 : ℝ) * moebius (q₁ / p.1) * moebius (q₂ / p.2) := by
    refine (Finset.sum_bij (fun p hp => p.1 * p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_product] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have h₁lt : p.1 < q₁ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp.1).1
        have h₂lt : p.2 < q₂ + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp.2).1
        have hle₁ : p.1 ≤ q₁ := Nat.le_of_lt_succ h₁lt
        have hle₂ : p.2 ≤ q₂ := Nat.le_of_lt_succ h₂lt
        have hle : p.1 * p.2 ≤ q₁ * q₂ := Nat.mul_le_mul hle₁ hle₂
        omega
      · constructor
        · exact Nat.mul_dvd_mul (Finset.mem_filter.mp hp.1).2.1 (Finset.mem_filter.mp hp.2).2.1
        · have hd₁ : p.1 ∣ m := (Finset.mem_filter.mp hp.1).2.2
          have hd₂ : p.2 ∣ m := (Finset.mem_filter.mp hp.2).2.2
          have hc : p.1.Coprime p.2 := (h.coprime_dvd_left (Finset.mem_filter.mp hp.1).2.1).coprime_dvd_right (Finset.mem_filter.mp hp.2).2.1
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc hd₁ hd₂
    · intro p₁ hp₁ p₂ hp₂ heq
      have hd₁ : p₁.1 ∣ q₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2.1
      have hd₁' : p₂.1 ∣ q₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2.1
      have hd₂' : p₂.2 ∣ q₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2.1
      have hd₂ : p₁.2 ∣ q₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2.1
      have hc : p₁.1.Coprime p₂.2 := (h.coprime_dvd_left hd₁).coprime_dvd_right hd₂'
      have hle₁ : p₁.1 ∣ p₂.1 := by
        refine Nat.Coprime.dvd_of_dvd_mul_right hc ?_
        rw [← heq]
        exact dvd_mul_right p₁.1 p₁.2
      have hc' : p₂.1.Coprime p₁.2 := (h.coprime_dvd_left hd₁').coprime_dvd_right hd₂
      have hle₁' : p₂.1 ∣ p₁.1 := by
        refine Nat.Coprime.dvd_of_dvd_mul_right hc' ?_
        rw [heq]
        exact dvd_mul_right p₂.1 p₂.2
      have heq₁ : p₁.1 = p₂.1 := Nat.dvd_antisymm hle₁ hle₁'
      have hpos₁ : 0 < p₁.1 := Nat.pos_of_ne_zero (by
        intro hz
        have hd₁z : 0 ∣ q₁ := by simpa [hz] using hd₁
        have hzq : q₁ = 0 := Nat.eq_zero_of_zero_dvd hd₁z
        omega)
      have heq₂ : p₁.2 = p₂.2 := by
        have hmul : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [heq, heq₁]
        exact Nat.mul_left_cancel hpos₁ hmul
      ext
      · exact heq₁
      · exact heq₂
    · intro d hd
      rw [Finset.mem_filter] at hd
      rcases (Nat.dvd_mul.mp hd.2.1) with ⟨d₁, d₂, hq₁d, hq₂d, rfl⟩
      refine ⟨(d₁, d₂), ?_, rfl⟩
      rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · have hle : d₁ ≤ q₁ := Nat.le_of_dvd hq₁ hq₁d
          omega
        · exact ⟨hq₁d, dvd_of_mul_right_dvd hd.2.2⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · have hle : d₂ ≤ q₂ := Nat.le_of_dvd hq₂ hq₂d
          omega
        · exact ⟨hq₂d, dvd_of_mul_left_dvd hd.2.2⟩
    · intro p hp
      have hd₁ : p.1 ∣ q₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2.1
      have hd₂ : p.2 ∣ q₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2.1
      have hpos₁ : 0 < p.1 := Nat.pos_of_ne_zero (by
        intro hz
        have hd₁z : 0 ∣ q₁ := by simpa [hz] using hd₁
        have hzq : q₁ = 0 := Nat.eq_zero_of_zero_dvd hd₁z
        omega)
      have hpos₂ : 0 < p.2 := Nat.pos_of_ne_zero (by
        intro hz
        have hd₂z : 0 ∣ q₂ := by simpa [hz] using hd₂
        have hzq : q₂ = 0 := Nat.eq_zero_of_zero_dvd hd₂z
        omega)
      have hq₁div : q₁ / p.1 ∣ q₁ := Nat.div_dvd_of_dvd hd₁
      have hq₂div : q₂ / p.2 ∣ q₂ := Nat.div_dvd_of_dvd hd₂
      have hcop : (q₁ / p.1).Coprime (q₂ / p.2) := (h.coprime_dvd_left hq₁div).coprime_dvd_right hq₂div
      rw [div_mul_div_mul q₁ q₂ p.1 p.2 hd₁ hd₂ hpos₁ hpos₂]
      rw [Nat.cast_mul]
      rw [moebius_mul (q₁ / p.1) (q₂ / p.2) hcop]
      ring
  rw [hbij]
  rw [Finset.sum_product]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro d₁ hd₁
  apply Finset.sum_congr rfl
  intro d₂ hd₂
  ring

/-- |c_{p^k}(m)| ≤ gcd(p^k,m) (prime-power Hölder bound, prime-power case of Lemma 3.14(iii)). -/
lemma ramanujanSum_prime_pow_abs_le (p k m : ℕ) (hp : p.Prime) (hk : 0 < k) :
    |ramanujanSum (p ^ k) m| ≤ (Nat.gcd (p ^ k) m : ℝ) := by
  rw [ramanujanSum_prime_pow p k m hp hk]
  have hpos_pow : 0 < (p ^ (k - 1) : ℝ) := by
    exact_mod_cast (pow_pos hp.pos (k - 1))
  by_cases hpk : p ^ k ∣ m
  · have hpk1 : p ^ (k - 1) ∣ m := dvd_trans (Nat.pow_dvd_pow p (by omega : k - 1 ≤ k)) hpk
    have hg : Nat.gcd (p ^ k) m = p ^ k := Nat.gcd_eq_left hpk
    rw [hg]
    simp [hpk, hpk1]
    rw [abs_of_nonneg (by
      have hle : (p ^ (k - 1) : ℝ) ≤ (p ^ k : ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_right hp.pos (by omega : k - 1 ≤ k))
      nlinarith)]
    exact sub_le_self (p ^ k : ℝ) (le_of_lt hpos_pow)
  · by_cases hpk1 : p ^ (k - 1) ∣ m
    · have hgdiv : p ^ (k - 1) ∣ Nat.gcd (p ^ k) m := Nat.dvd_gcd (Nat.pow_dvd_pow p (by omega : k - 1 ≤ k)) hpk1
      have hgpos : 0 < Nat.gcd (p ^ k) m := Nat.gcd_pos_of_pos_left m (pow_pos hp.pos k)
      have hgge : p ^ (k - 1) ≤ Nat.gcd (p ^ k) m := Nat.le_of_dvd hgpos hgdiv
      simp [hpk, hpk1]
      exact_mod_cast hgge
    · simp [hpk, hpk1]

/-- ramanujanSum 1 m = 1 (empty-product case, induction base of Lemma 3.14(iii)). -/
lemma ramanujanSum_one_m_eq_one (m : ℕ) : ramanujanSum 1 m = 1 := by
  unfold ramanujanSum
  have hfilter : (Finset.range 2).filter (fun d => d ∣ 1 ∧ d ∣ m) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨hd1, _⟩⟩
      exact Nat.eq_one_of_dvd_one hd1
    · rintro rfl
      exact ⟨by omega, ⟨Nat.one_dvd 1, Nat.one_dvd m⟩⟩
  rw [hfilter]
  simp [moebius_one]

/-- Multiplicativity of c_q in q (Finset.prod induction, coprime factors). -/
lemma ramanujanSum_prod (s : Finset ℕ) (f : ℕ → ℕ) (m : ℕ)
    (hcop : ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' → (f p).Coprime (f p'))
    (hpos : ∀ p ∈ s, 0 < f p) :
    ramanujanSum (∏ p ∈ s, f p) m = ∏ p ∈ s, ramanujanSum (f p) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ramanujanSum_one_m_eq_one]
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hcop_prod : (f p).Coprime (∏ p' ∈ s, f p') := by
      apply Nat.Coprime.prod_right
      intro p' hp'
      exact hcop p (Finset.mem_insert_self p s) p' (Finset.mem_insert_of_mem hp') (by intro h; subst h; exact hp hp')
    have hpos_prod : 0 < ∏ p' ∈ s, f p' := by
      exact Finset.prod_pos (fun p' hp' => hpos p' (Finset.mem_insert_of_mem hp'))
    rw [ramanujanSum_mul (f p) (∏ p' ∈ s, f p') m hcop_prod (hpos p (Finset.mem_insert_self p s)) hpos_prod]
    rw [ih (fun p' hp' p'' hp'' hne => hcop p' (Finset.mem_insert_of_mem hp') p'' (Finset.mem_insert_of_mem hp'') hne)
        (fun p' hp' => hpos p' (Finset.mem_insert_of_mem hp'))]

/-- Multiplicativity of gcd for coprime products (Finset.prod induction). -/
lemma gcd_prod_coprime (s : Finset ℕ) (f : ℕ → ℕ) (m : ℕ)
    (hcop : ∀ p ∈ s, ∀ p' ∈ s, p ≠ p' → (f p).Coprime (f p')) :
    Nat.gcd (∏ p ∈ s, f p) m = ∏ p ∈ s, Nat.gcd (f p) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hcop_prod : (f p).Coprime (∏ p' ∈ s, f p') := by
      apply Nat.Coprime.prod_right
      intro p' hp'
      exact hcop p (Finset.mem_insert_self p s) p' (Finset.mem_insert_of_mem hp') (by intro h; subst h; exact hp hp')
    calc
      (f p * ∏ p' ∈ s, f p').gcd m = m.gcd (f p * ∏ p' ∈ s, f p') := Nat.gcd_comm _ _
      _ = m.gcd (f p) * m.gcd (∏ p' ∈ s, f p') := Nat.Coprime.gcd_mul m hcop_prod
      _ = (f p).gcd m * (∏ p' ∈ s, f p').gcd m := by rw [Nat.gcd_comm m (f p), Nat.gcd_comm m (∏ p' ∈ s, f p')]
      _ = (f p).gcd m * ∏ p' ∈ s, (f p').gcd m := by rw [ih (fun p' hp' p'' hp'' hne => hcop p' (Finset.mem_insert_of_mem hp') p'' (Finset.mem_insert_of_mem hp'') hne)]

/-- |c_q(m)| ≤ gcd(q,m) (Hölder formula, Lemma 3.14(iii)). -/
lemma ramanujanSum_abs_le_gcd (q m : ℕ) : |ramanujanSum q m| ≤ (Nat.gcd q m : ℝ) := by
  by_cases hq : q = 0
  · subst hq
    simp [ramanujanSum, moebius]
  · have hfact : q = ∏ p ∈ q.primeFactors, p ^ q.factorization p := Nat.prod_primeFactors_pow_factorization hq
    rw [hfact]
    have hcop : ∀ p ∈ q.primeFactors, ∀ p' ∈ q.primeFactors, p ≠ p' → (p ^ q.factorization p).Coprime (p' ^ q.factorization p') := by
      intro p hp p' hp' hne
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp'p : p'.Prime := Nat.prime_of_mem_primeFactors hp'
      exact ((Nat.coprime_primes hpp hp'p).mpr hne).pow _ _
    have hpos : ∀ p ∈ q.primeFactors, 0 < p ^ q.factorization p := by
      intro p hp
      exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hc : ramanujanSum (∏ p ∈ q.primeFactors, p ^ q.factorization p) m
        = ∏ p ∈ q.primeFactors, ramanujanSum (p ^ q.factorization p) m := by
      exact ramanujanSum_prod q.primeFactors (fun p => p ^ q.factorization p) m hcop hpos
    rw [hc]
    rw [Finset.abs_prod]
    have hle : q.primeFactors.prod (fun p => |ramanujanSum (p ^ q.factorization p) m|)
        ≤ q.primeFactors.prod (fun p => (Nat.gcd (p ^ q.factorization p) m : ℝ)) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact abs_nonneg _
      · intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have ha : 0 < q.factorization p := by
          have hmem : p ∈ q.factorization.support := by rwa [Nat.support_factorization]
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        exact ramanujanSum_prime_pow_abs_le p (q.factorization p) m hpp ha
    refine le_trans hle ?_
    have hgcd : q.primeFactors.prod (fun p => (Nat.gcd (p ^ q.factorization p) m : ℝ)) = (Nat.gcd q m : ℝ) := by
      rw [← Nat.cast_prod]
      rw [← gcd_prod_coprime q.primeFactors (fun p => p ^ q.factorization p) m hcop]
      rw [← Nat.prod_primeFactors_pow_factorization hq]
    rw [hgcd]
    rw [← hfact]

theorem kappa_pointwise_bound (N : ℕ) (k : ℤ) (hk : k ≠ 0) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    |kappa N k| ≤ (paramP N * divisorCount (Int.natAbs k)) / (Real.pi * |(k : ℝ)|) := by
  rw [kappa_ramanujan_expansion N k hk hN]
  have hnonneg : 0 ≤ 1 / (Real.pi * |(k : ℝ)|) := by
    exact div_nonneg (by norm_num) (le_of_lt (mul_pos Real.pi_pos (abs_pos.mpr (by exact_mod_cast hk))))
  calc
    |-(1 / (Real.pi * (k : ℝ))) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), ramanujanSum q (Int.natAbs k) * Real.sin (2 * Real.pi * (k : ℝ) * paramP N / ((q : ℝ) * (N : ℝ))))|
      = (1 / (Real.pi * |(k : ℝ)|)) * |∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), ramanujanSum q (Int.natAbs k) * Real.sin (2 * Real.pi * (k : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))| := by
        have hπk : |Real.pi * (k : ℝ)| = Real.pi * |(k : ℝ)| := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
        have hden : |1 / (Real.pi * (k : ℝ))| = 1 / (Real.pi * |(k : ℝ)|) := by
          rw [abs_div, abs_one, hπk]
        rw [abs_mul, abs_neg, hden]
    _ ≤ (1 / (Real.pi * |(k : ℝ)|)) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), |ramanujanSum q (Int.natAbs k)| * |Real.sin (2 * Real.pi * (k : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))|) := by
        apply mul_le_mul_of_nonneg_left
        · simpa using (norm_sum_le (s := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)) (f := fun q : ℕ => (ramanujanSum q (Int.natAbs k) * Real.sin (2 * Real.pi * (k : ℝ) * paramP N / ((q : ℝ) * (N : ℝ))) : ℝ)))
        · exact hnonneg
    _ ≤ (1 / (Real.pi * |(k : ℝ)|)) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), |ramanujanSum q (Int.natAbs k)|) := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.sum_le_sum (fun q hq => by
            have hle : |Real.sin (2 * Real.pi * (k : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))| ≤ 1 := Real.abs_sin_le_one _
            exact mul_le_of_le_one_right (abs_nonneg _) hle)
        · exact hnonneg
    _ ≤ (1 / (Real.pi * |(k : ℝ)|)) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (Nat.gcd q (Int.natAbs k) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.sum_le_sum (fun q hq => ramanujanSum_abs_le_gcd q (Int.natAbs k))
        · exact hnonneg
    _ ≤ (paramP N * divisorCount (Int.natAbs k)) / (Real.pi * |(k : ℝ)|) := by
        have hmg : 0 < Int.natAbs k := Int.natAbs_pos.mpr hk
        have hsum := sum_gcd_le (Nat.floor (paramP N)) (Int.natAbs k) hmg
        calc
          (1 / (Real.pi * |(k : ℝ)|)) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (Nat.gcd q (Int.natAbs k) : ℝ))
            = (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (Nat.gcd q (Int.natAbs k) : ℝ)) * (1 / (Real.pi * |(k : ℝ)|)) := by rw [mul_comm]
          _ ≤ ((Nat.floor (paramP N) : ℝ) * divisorCount (Int.natAbs k)) * (1 / (Real.pi * |(k : ℝ)|)) := by
              apply mul_le_mul_of_nonneg_right hsum hnonneg
          _ ≤ (paramP N * divisorCount (Int.natAbs k)) * (1 / (Real.pi * |(k : ℝ)|)) := by
              apply mul_le_mul_of_nonneg_right
              · have hP : 0 ≤ paramP N := by
                  unfold paramP arcCutoff
                  exact le_of_lt (Real.exp_pos _)
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.floor_le hP)) (Nat.cast_nonneg _)
              · exact hnonneg
          _ = (paramP N * divisorCount (Int.natAbs k)) / (Real.pi * |(k : ℝ)|) := by
              ring

/-- `#{m ∈ range(M+1) : 0 < m} = M`. -/
lemma card_range_filter_pos (M : ℕ) :
    ((Finset.range (M + 1)).filter (fun m => 0 < m)).card = M := by
  rw [show (Finset.range (M + 1)).filter (fun m => 0 < m) = (Finset.range M).map ⟨Nat.succ, Nat.succ_injective⟩ from by
    ext m
    simp [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    constructor
    · intro hm
      exact ⟨m - 1, by omega, by omega⟩
    · intro hx
      rcases hx with ⟨x, hx, hxeq⟩
      subst hxeq
      omega]
  simp

/-- Divisor summatory (first moment): `∑_{n≤N} τ(n) ≤ N(1 + log(N+1))`. -/
lemma sum_tau_le (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (n.divisors.card : ℝ)) ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
  have hswap : (∑ n ∈ Finset.range (N + 1), (n.divisors.card : ℝ)) =
      (∑ d ∈ (Finset.range (N + 1)).filter (fun d => 0 < d), ((N / d : ℕ) : ℝ)) := by
    calc
      (∑ n ∈ Finset.range (N + 1), (n.divisors.card : ℝ))
          = ∑ n ∈ Finset.range (N + 1), ∑ d ∈ n.divisors, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro n hn
            simp
      _ = ∑ d ∈ (Finset.range (N + 1)).filter (fun d => 0 < d),
            ∑ m ∈ (Finset.range (N / d + 1)).filter (fun m => 0 < m), (1 : ℝ) := by
            rw [sum_divisors_swap N (fun _ _ => (1 : ℝ))]
      _ = ∑ d ∈ (Finset.range (N + 1)).filter (fun d => 0 < d), ((N / d : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast (card_range_filter_pos (N / d))
  calc
    (∑ n ∈ Finset.range (N + 1), (n.divisors.card : ℝ))
        = ∑ d ∈ (Finset.range (N + 1)).filter (fun d => 0 < d), ((N / d : ℕ) : ℝ) := hswap
    _ ≤ ∑ e ∈ Finset.range N, (N : ℝ) / ((e + 1 : ℕ) : ℝ) := by
        rw [sum_filter_pos_eq N (fun d => ((N / d : ℕ) : ℝ))]
        apply Finset.sum_le_sum
        intro e he
        exact Nat.cast_div_le
    _ = (N : ℝ) * ∑ e ∈ Finset.range N, (1 : ℝ) / ((e + 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        ring
    _ ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left
        · have hsubset : Finset.range N ⊆ Finset.range (N + 1) := by
            intro x hx
            simp [Finset.mem_range] at hx ⊢
            omega
          have hle : (∑ e ∈ Finset.range N, (1 : ℝ) / ((e + 1 : ℕ) : ℝ)) ≤
              (∑ e ∈ Finset.range (N + 1), (1 : ℝ) / ((e + 1 : ℕ) : ℝ)) := by
            exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro x hx hx'; positivity)
          exact le_trans hle (harmonic_le N)
        · positivity

/-- `∑_{a≤N, g|a} f a = ∑_{a'≤N/g} f(g·a')`. -/
lemma sum_dvd_eq {M : Type*} [AddCommMonoid M] (N g : ℕ) (hg : 0 < g) (f : ℕ → M) :
    (∑ a ∈ (Finset.range (N + 1)).filter (fun a => g ∣ a), f a) =
      ∑ a' ∈ Finset.range (N / g + 1), f (g * a') := by
  refine Finset.sum_bij (fun a _ => a / g) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ ha.1))
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_filter] at ha₁ ha₂
    have ha₁' : a₁ = g * (a₁ / g) := (Nat.mul_div_cancel' ha₁.2).symm
    have ha₂' : a₂ = g * (a₂ / g) := (Nat.mul_div_cancel' ha₂.2).symm
    rw [ha₁', ha₂', h]
  · intro a' ha'
    simp only [Finset.mem_range] at ha'
    refine ⟨g * a', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (le_trans (Nat.mul_le_mul_left g (Nat.le_of_lt_succ ha')) (Nat.mul_div_le N g)),
        ⟨a', rfl⟩⟩
    · exact Nat.mul_left_cancel hg (Nat.mul_div_cancel' (Nat.dvd_mul_right g a'))
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    rw [Nat.mul_div_cancel' ha.2]

/-- `τ(j)/j = ∑_{d|j} 1/j` (for j > 0). -/
lemma card_divisors_div (j : ℕ) (hj : 0 < j) :
    (j.divisors.card : ℝ) / (j : ℝ) = ∑ d ∈ j.divisors, (1 : ℝ) / (j : ℝ) := by
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- `∑_{j=1}^{M} τ(j)/j ≤ (1+log(M+1))²`. -/
lemma sum_tau_div_le (M : ℕ) :
    (∑ j ∈ (Finset.range (M + 1)).filter (fun j => 0 < j), (j.divisors.card : ℝ) / (j : ℝ)) ≤
      (1 + Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 := by
  let H : ℝ := 1 + Real.log ((M + 1 : ℕ) : ℝ)
  have hHnonneg : 0 ≤ H := by
    dsimp [H]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) from by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le M)))]
  calc
    (∑ j ∈ (Finset.range (M + 1)).filter (fun j => 0 < j), (j.divisors.card : ℝ) / (j : ℝ))
        = ∑ j ∈ (Finset.range (M + 1)), ∑ d ∈ j.divisors, (1 : ℝ) / (j : ℝ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hj0 : 0 < j
            · rw [if_pos hj0]
              rw [card_divisors_div j hj0]
            · rw [if_neg hj0]
              have hjeq : j = 0 := Nat.eq_zero_of_not_pos hj0
              subst hjeq
              simp
    _ = ∑ j ∈ (Finset.range (M + 1)), ∑ d ∈ j.divisors, (1 : ℝ) / ((d * (j / d) : ℕ) : ℝ) := by
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro d hd
            have hdvd : d ∣ j := Nat.dvd_of_mem_divisors hd
            rw [show (j : ℝ) = ((d * (j / d) : ℕ) : ℝ) from by
              rw [Nat.mul_div_cancel' hdvd]]
    _ = ∑ d ∈ (Finset.range (M + 1)).filter (fun d => 0 < d), ∑ m ∈ (Finset.range (M / d + 1)).filter (fun m => 0 < m), (1 : ℝ) / ((d * m : ℕ) : ℝ) := by
            exact sum_divisors_swap M (fun d m => (1 : ℝ) / ((d * m : ℕ) : ℝ))
    _ ≤ ∑ d ∈ (Finset.range (M + 1)).filter (fun d => 0 < d), (1 / (d : ℝ)) * H := by
            apply Finset.sum_le_sum
            intro d hd
            have hd0 : 0 < d := (Finset.mem_filter.mp hd).2
            have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd0
            have hd' : (d : ℝ) ≠ 0 := ne_of_gt hdpos
            calc
              (∑ m ∈ (Finset.range (M / d + 1)).filter (fun m => 0 < m), (1 : ℝ) / ((d * m : ℕ) : ℝ))
                  = (1 / (d : ℝ)) * (∑ m ∈ (Finset.range (M / d + 1)).filter (fun m => 0 < m), (1 : ℝ) / (m : ℝ)) := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro m hm
                      have hm0 : 0 < m := (Finset.mem_filter.mp hm).2
                      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm0)
                      rw [Nat.cast_mul]
                      field_simp [hd', hm']
              _ ≤ (1 / (d : ℝ)) * H := by
                      apply mul_le_mul_of_nonneg_left
                      · rw [sum_filter_pos_eq (M / d) (fun m => (1 : ℝ) / (m : ℝ))]
                        have hle : (∑ e ∈ Finset.range (M / d), (1 : ℝ) / ((e + 1 : ℕ) : ℝ)) ≤
                            (∑ e ∈ Finset.range (M + 1), (1 : ℝ) / ((e + 1 : ℕ) : ℝ)) := by
                          apply Finset.sum_le_sum_of_subset_of_nonneg
                          · intro e he
                            simp [Finset.mem_range] at he ⊢
                            have hdiv : M / d ≤ M := Nat.div_le_self M d
                            omega
                          · intro e he hnot
                            positivity
                        simpa [H] using le_trans hle (harmonic_le M)
                      · positivity
    _ = H * (∑ d ∈ (Finset.range (M + 1)).filter (fun d => 0 < d), (1 : ℝ) / (d : ℝ)) := by
            rw [Finset.mul_sum]
            simp [mul_comm]
    _ ≤ H * H := by
            apply mul_le_mul_of_nonneg_left
            · rw [sum_filter_pos_eq M (fun d => (1 : ℝ) / (d : ℝ))]
              have hsub : (∑ e ∈ Finset.range M, (1 : ℝ) / ((e + 1 : ℕ) : ℝ)) ≤
                  (∑ k ∈ Finset.range (M + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro e he
                  simp [Finset.mem_range] at he ⊢
                  omega
                · intro e he hnot
                  positivity
              simpa [H] using le_trans hsub (harmonic_le M)
            · exact hHnonneg
    _ = (1 + Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 := by
            dsimp [H]
            ring

/-- Divisor swap on the interval `N/2 < n ≤ N`.  The cofactor `m = n/d`
runs through `1 ≤ m ≤ N/d`, with the additional condition `N/2 < d*m`. -/
lemma sum_divisors_swap_Ioc {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → ℕ → M) :
    (∑ n ∈ Finset.Ioc (N / 2) N, ∑ d ∈ n.divisors, f d (n / d)) =
      ∑ d ∈ Finset.Icc 1 N,
        ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => N / 2 < d * m), f d m := by
  classical
  rw [Finset.sum_sigma' (Finset.Ioc (N / 2) N) (fun n => n.divisors)
    (fun n d => f d (n / d))]
  rw [Finset.sum_sigma' (Finset.Icc 1 N)
    (fun d => (Finset.Icc 1 (N / d)).filter (fun m => N / 2 < d * m))
    (fun d m => f d m)]
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    rcases hx with ⟨⟨hnlo, hnhi⟩, hd⟩
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hnpos : 0 < n := by omega
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hnpos
    have hdlen : d ≤ n := Nat.le_of_dvd hnpos hdvd
    have hmpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hdpos
    refine ⟨⟨hdpos, hdlen.trans hnhi⟩, ⟨⟨hmpos, ?_⟩, ?_⟩⟩
    · exact Nat.div_le_div_right hnhi
    · simpa [Nat.mul_div_cancel' hdvd] using hnlo
  · rintro ⟨n, d⟩ hx ⟨n', d'⟩ hy hxy
    simp only [Finset.mem_sigma, Finset.mem_Ioc] at hx hy
    rcases (Sigma.mk.inj_iff.mp hxy) with ⟨hd, hnd⟩
    have hd' : d = d' := hd
    subst d'
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hx.2
    have hdvd' : d ∣ n' := Nat.dvd_of_mem_divisors hy.2
    refine Sigma.ext ?_ ?_
    · have hnd' : n / d = n' / d := eq_of_heq hnd
      calc
        n = (n / d) * d := (Nat.div_mul_cancel hdvd).symm
        _ = (n' / d) * d := by rw [hnd']
        _ = n' := Nat.div_mul_cancel hdvd'
    · exact HEq.rfl
  · rintro ⟨d, m⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hy
    rcases hy with ⟨⟨hdpos, hdhi⟩, ⟨hmpos, hmhi⟩, hmlo⟩
    have hprodpos : 0 < d * m := Nat.mul_pos hdpos hmpos
    have hprodhi : d * m ≤ N := by
      calc
        d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hmhi
        _ ≤ N := Nat.mul_div_le N d
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Ioc]
      refine ⟨⟨hmlo, hprodhi⟩, ?_⟩
      rw [Nat.mem_divisors]
      exact ⟨⟨m, by rw [Nat.mul_comm]⟩, Nat.ne_of_gt hprodpos⟩
    · simp only [Sigma.mk.inj_iff]
      refine ⟨trivial, heq_of_eq ?_⟩
      exact Nat.mul_div_right m hdpos
  · rintro ⟨n, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_Ioc] at hx
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hx.2
    rfl

/-- The hyperbola bound on the upper half interval:
`∑_{N/2<n≤N} τ(n)/n ≤ 2·(1+log N)`. -/
lemma sum_tau_div_Ioc_le (N : ℕ) :
    (∑ n ∈ Finset.Ioc (N / 2) N, (n.divisors.card : ℝ) / (n : ℝ)) ≤
      2 * (1 + Real.log (N : ℝ)) := by
  by_cases hN : N = 0
  · subst N
    simp
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hterm : ∀ n ∈ Finset.Ioc (N / 2) N,
      (n.divisors.card : ℝ) / (n : ℝ) = ∑ d ∈ n.divisors, (1 : ℝ) / (n : ℝ) := by
    intro n hn
    simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  calc
    (∑ n ∈ Finset.Ioc (N / 2) N, (n.divisors.card : ℝ) / (n : ℝ))
        = ∑ n ∈ Finset.Ioc (N / 2) N, ∑ d ∈ n.divisors, (1 : ℝ) / (n : ℝ) := by
          exact Finset.sum_congr rfl hterm
    _ = ∑ n ∈ Finset.Ioc (N / 2) N, ∑ d ∈ n.divisors,
          (1 : ℝ) / ((d * (n / d) : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl
          intro n hn
          apply Finset.sum_congr rfl
          intro d hd
          have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
          rw [Nat.mul_div_cancel' hdvd]
    _ = ∑ d ∈ Finset.Icc 1 N,
          ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => N / 2 < d * m),
            (1 : ℝ) / ((d * m : ℕ) : ℝ) :=
          sum_divisors_swap_Ioc N (fun d m => (1 : ℝ) / ((d * m : ℕ) : ℝ))
    _ ≤ ∑ d ∈ Finset.Icc 1 N, (2 : ℝ) / (d : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
          calc
            (∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => N / 2 < d * m),
                (1 : ℝ) / ((d * m : ℕ) : ℝ))
                ≤ ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => N / 2 < d * m),
                    (2 : ℝ) / (N : ℝ) := by
                      apply Finset.sum_le_sum
                      intro m hm
                      have hmlo : N / 2 < d * m := (Finset.mem_filter.mp hm).2
                      have hprodR : (N : ℝ) < 2 * ((d * m : ℕ) : ℝ) := by
                        exact_mod_cast (show N < 2 * (d * m) by omega)
                      have hmpos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
                      have hprodpos : 0 < ((d * m : ℕ) : ℝ) := by
                        exact_mod_cast Nat.mul_pos hdpos hmpos
                      apply (div_le_div_iff₀ hprodpos hNposR).2
                      nlinarith
            _ ≤ ∑ m ∈ Finset.Icc 1 (N / d), (2 : ℝ) / (N : ℝ) := by
                  exact Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.filter_subset _ _)
                    (by intro m hm hnot; positivity)
            _ = ((N / d : ℕ) : ℝ) * ((2 : ℝ) / (N : ℝ)) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((N : ℝ) / (d : ℝ)) * ((2 : ℝ) / (N : ℝ)) := by
                  apply mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
            _ = (2 : ℝ) / (d : ℝ) := by
                  field_simp [ne_of_gt hNposR, ne_of_gt (by exact_mod_cast hdpos : (0 : ℝ) < (d : ℝ))]
    _ = 2 * (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          ring
    _ ≤ 2 * (1 + Real.log (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          have hharm : (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ)) = (harmonic N : ℝ) := by
            rw [harmonic_eq_sum_Icc]
            simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Rat.cast_one, one_div]
          rw [hharm]
          exact harmonic_le_one_add_log N

/-- One-sided `κ` tail bound on `N/2 < n ≤ N`. -/
theorem kappa_Ioc_tail_bound (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ n ∈ Finset.Ioc ((N : ℤ) / 2) (N : ℤ), |kappa N (n : ℤ)|) ≤
      (2 / Real.pi) * paramP N * (1 + Real.log (N : ℝ)) := by
  classical
  have hsum_nat :
      (∑ n ∈ Finset.Ioc ((N : ℤ) / 2) (N : ℤ), |kappa N (n : ℤ)|) =
        ∑ n ∈ Finset.Ioc (N / 2) N, |kappa N (n : ℤ)| := by
    refine Finset.sum_bij (fun n _ => n.toNat) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Ioc] at hn ⊢
      have hnnonneg : 0 ≤ n := by
        have hbase : (0 : ℤ) ≤ (N : ℤ) / 2 := Int.ediv_nonneg (by positivity) (by norm_num)
        omega
      have hto : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnnonneg
      constructor
      · have hnlo : (N : ℤ) < 2 * (n.toNat : ℤ) := by omega
        have hnloNat : N < 2 * n.toNat := by exact_mod_cast hnlo
        omega
      · have hnhi : (n.toNat : ℤ) ≤ (N : ℤ) := by omega
        exact_mod_cast hnhi
    · intro n hn m hm hnm
      have hnnonneg : 0 ≤ n := by
        rw [Finset.mem_Ioc] at hn
        have hbase : (0 : ℤ) ≤ (N : ℤ) / 2 := Int.ediv_nonneg (by positivity) (by norm_num)
        omega
      have hmnonneg : 0 ≤ m := by
        rw [Finset.mem_Ioc] at hm
        have hbase : (0 : ℤ) ≤ (N : ℤ) / 2 := Int.ediv_nonneg (by positivity) (by norm_num)
        omega
      have hnto : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnnonneg
      have hmto : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hmnonneg
      omega
    · intro n hn
      rw [Finset.mem_Ioc] at hn
      have hnpos : 0 < n := by omega
      refine ⟨(n : ℤ), ?_, ?_⟩
      · rw [Finset.mem_Ioc]
        constructor
        · exact_mod_cast hn.1
        · exact_mod_cast hn.2
      · simp [Int.toNat_natCast]
    · intro n hn
      rw [Finset.mem_Ioc] at hn
      have hnnonneg : 0 ≤ n := by
        have hbase : (0 : ℤ) ≤ (N : ℤ) / 2 := Int.ediv_nonneg (by positivity) (by norm_num)
        omega
      simp [Int.toNat_of_nonneg hnnonneg]
  rw [hsum_nat]
  have hpt : ∀ n ∈ Finset.Ioc (N / 2) N,
      |kappa N (n : ℤ)| ≤ (paramP N * divisorCount n) / (Real.pi * (n : ℝ)) := by
    intro n hn
    have hnpos : 0 < n := by
      rw [Finset.mem_Ioc] at hn
      omega
    have h := kappa_pointwise_bound N (n : ℤ) (by exact_mod_cast (Nat.ne_of_gt hnpos)) hN
    have hnat : Int.natAbs (n : ℤ) = n := by simp
    have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by
      rw [show ((n : ℤ) : ℝ) = (n : ℝ) by norm_num]
      exact abs_of_nonneg (by positivity)
    simpa [hnat, habs] using h
  calc
    (∑ n ∈ Finset.Ioc (N / 2) N, |kappa N (n : ℤ)|)
        ≤ ∑ n ∈ Finset.Ioc (N / 2) N,
            (paramP N * divisorCount n) / (Real.pi * (n : ℝ)) :=
          Finset.sum_le_sum hpt
    _ = (paramP N / Real.pi) *
          (∑ n ∈ Finset.Ioc (N / 2) N, divisorCount n / (n : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          rw [divisorCount_eq_card_divisors n (by
            rw [Finset.mem_Ioc] at hn
            omega)]
          field_simp [Real.pi_ne_zero, show (n : ℝ) ≠ 0 by
            rw [Finset.mem_Ioc] at hn
            exact_mod_cast (Nat.ne_of_gt (by omega : 0 < n))]
    _ ≤ (paramP N / Real.pi) *
          (2 * (1 + Real.log (N : ℝ))) := by
          have hdiv : (∑ n ∈ Finset.Ioc (N / 2) N, divisorCount n / (n : ℝ)) =
              (∑ n ∈ Finset.Ioc (N / 2) N, (n.divisors.card : ℝ) / (n : ℝ)) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [divisorCount_eq_card_divisors n (by
              rw [Finset.mem_Ioc] at hn
              omega)]
          rw [hdiv]
          apply mul_le_mul_of_nonneg_left (sum_tau_div_Ioc_le N)
          exact div_nonneg (le_of_lt (by unfold paramP arcCutoff; exact Real.exp_pos _))
            (le_of_lt Real.pi_pos)
    _ = (2 / Real.pi) * paramP N * (1 + Real.log (N : ℝ)) := by ring

/-- Eventually `2·P² ≤ N` (from `arcCutoff_sq_div_tendsto`). -/
lemma paramP_sq_le_eventually :
    ∀ᶠ N : ℕ in Filter.atTop, 2 * paramP N * paramP N ≤ (N : ℝ) := by
  have hlt : ∀ᶠ n : ℕ in Filter.atTop, (arcCutoff n) ^ 2 / (n : ℝ) < (1 : ℝ) / 2 :=
    arcCutoff_sq_div_tendsto.eventually (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hlt, Filter.eventually_gt_atTop 0] with N hN hNpos
  unfold paramP
  have hNpos' : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hN2 : 2 * (arcCutoff N) ^ 2 < (N : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hN hNpos'
    field_simp [ne_of_gt hNpos'] at hmul
    nlinarith
  nlinarith

/-- `|κ(0)| = vol(𝔪) ≤ 1`. -/
lemma kappa_zero_le_one (M : ℕ) : |kappa M 0| ≤ 1 := by
  rw [kappa_zero]
  have hnonneg : 0 ≤ (MeasureTheory.volume (minorArcs M)).toReal := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hnonneg]
  have hsub : minorArcs M ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1.1, hx.1.2⟩
  have hmono : MeasureTheory.volume (minorArcs M) ≤ MeasureTheory.volume (Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.measure_mono hsub
  calc
    (MeasureTheory.volume (minorArcs M)).toReal ≤ (MeasureTheory.volume (Set.Icc (0 : ℝ) 1)).toReal :=
      ENNReal.toReal_mono (by simp) hmono
    _ = 1 := by
        rw [Real.volume_Icc]
        simp

/-- For an even f, `symPartialSum J f = f 0 + 2·∑_{j=1}^{J} f j`. -/
lemma symPartialSum_even (J : ℕ) (f : ℤ → ℝ) (heven : ∀ k : ℤ, f (-k) = f k) :
    symPartialSum J f = f 0 + 2 * ∑ j ∈ Finset.range J, f ((j + 1 : ℕ) : ℤ) := by
  unfold symPartialSum
  rw [Finset.sum_range_succ']
  rw [Finset.sum_congr rfl (fun k hk => heven ((k + 1 : ℕ) : ℤ))]
  ring

/-- κ is even: κ(-k) = κ(k) (e(-kα).re = e(kα).re = cos). -/
lemma kappa_even (N : ℕ) (k : ℤ) : kappa N (-k) = kappa N k := by
  unfold kappa
  congr 1 with α
  rw [e_re, e_re]
  rw [Int.cast_neg]
  rw [show 2 * Real.pi * (-(k : ℝ) * α) = -(2 * Real.pi * ((k : ℝ) * α)) from by ring]
  rw [Real.cos_neg]

/-- Pointwise L1 bound: `∑_{|k|≤M} |κ(k)| ≤ 1 + P·(2/π)·(1+log(M+1))²`. -/
lemma sum_kappa_le (M : ℕ) (hM : 2 * paramP M * paramP M ≤ (M : ℝ)) :
    (∑ k ∈ Finset.range (2 * M + 1), |kappa M ((k : ℤ) - (M : ℤ))|) ≤
      1 + paramP M * (2 / Real.pi) * (1 + Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 := by
  have heven : ∀ k : ℤ, |kappa M (-k)| = |kappa M k| := by
    intro k; rw [kappa_even M k]
  rw [sum_range_sym M (fun k => |kappa M k|), symPartialSum_even M (fun k => |kappa M k|) heven]
  have hpt : ∀ j : ℕ, |kappa M ((j + 1 : ℕ) : ℤ)| ≤ (paramP M * divisorCount (j + 1)) / (Real.pi * ((j + 1 : ℕ) : ℝ)) := by
    intro j
    have h := kappa_pointwise_bound M ((j + 1 : ℕ) : ℤ) (by exact_mod_cast (Nat.succ_ne_zero j)) hM
    have h1 : Int.natAbs ((j + 1 : ℕ) : ℤ) = j + 1 := by omega
    have h2 : |(((j + 1 : ℕ) : ℤ) : ℝ)| = ((j + 1 : ℕ) : ℝ) := by
      rw [show (((j + 1 : ℕ) : ℤ) : ℝ) = ((j + 1 : ℕ) : ℝ) from by norm_num]
      rw [abs_of_nonneg (by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ))]
    exact le_trans h (by rw [h1, h2])
  calc
    |kappa M 0| + 2 * (∑ j ∈ Finset.range M, |kappa M ((j + 1 : ℕ) : ℤ)|)
        ≤ 1 + 2 * (∑ j ∈ Finset.range M, (paramP M * divisorCount (j + 1)) / (Real.pi * ((j + 1 : ℕ) : ℝ))) := by
            have hsum : (∑ j ∈ Finset.range M, |kappa M ((j + 1 : ℕ) : ℤ)|) ≤
                (∑ j ∈ Finset.range M, (paramP M * divisorCount (j + 1)) / (Real.pi * ((j + 1 : ℕ) : ℝ))) :=
              Finset.sum_le_sum (fun j hj => hpt j)
            have h2 : 2 * (∑ j ∈ Finset.range M, |kappa M ((j + 1 : ℕ) : ℤ)|) ≤
                2 * (∑ j ∈ Finset.range M, (paramP M * divisorCount (j + 1)) / (Real.pi * ((j + 1 : ℕ) : ℝ))) := by
              nlinarith [hsum]
            nlinarith [kappa_zero_le_one M, h2]
    _ = 1 + paramP M * (2 / Real.pi) * (∑ d ∈ (Finset.range (M + 1)).filter (fun d => 0 < d), (d.divisors.card : ℝ) / (d : ℝ)) := by
            rw [show (∑ j ∈ Finset.range M, (paramP M * divisorCount (j + 1)) / (Real.pi * ((j + 1 : ℕ) : ℝ))) =
                (paramP M / Real.pi) * (∑ j ∈ Finset.range M, ((j + 1 : ℕ).divisors.card : ℝ) / ((j + 1 : ℕ) : ℝ)) from by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j hj
              have hd : divisorCount (j + 1) = ((j + 1 : ℕ).divisors.card : ℝ) :=
                divisorCount_eq_card_divisors (j + 1) (by omega)
              rw [hd]
              field_simp [show ((j + 1 : ℕ) : ℝ) ≠ 0 from by positivity, Real.pi_ne_zero]]
            rw [sum_filter_pos_eq M (fun d => (d.divisors.card : ℝ) / (d : ℝ))]
            ring
    _ ≤ 1 + paramP M * (2 / Real.pi) * (1 + Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 := by
            gcongr
            · exact mul_nonneg (le_of_lt (by unfold paramP arcCutoff; exact Real.exp_pos _)) (div_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (le_of_lt Real.pi_pos))
            · exact sum_tau_div_le M

theorem kappa_l1_bound (N : ℕ) :
    BigO (fun x : ℝ => ∑ k ∈ Finset.range (2 * (Nat.floor x) + 1), |kappa (Nat.floor x) ((k : ℤ) - (Nat.floor x : ℤ))|)
         (fun x : ℝ => paramP (Nat.floor x) * (Real.log x) ^ 2) := by
  rcases (Filter.eventually_atTop.mp paramP_sq_le_eventually) with ⟨N₀, hN₀⟩
  let x₀ : ℝ := max (3 : ℝ) (N₀ : ℝ)
  refine ⟨10, x₀, by norm_num, ?_⟩
  intro x hx
  let M := Nat.floor x
  have hM3 : 3 ≤ M := by exact_mod_cast (Nat.le_floor (le_trans (by dsimp [x₀]; exact le_max_left _ _) hx))
  have hMN₀ : N₀ ≤ M := by exact_mod_cast (Nat.le_floor (le_trans (by dsimp [x₀]; exact le_max_right _ _) hx))
  have hP : 2 * paramP M * paramP M ≤ (M : ℝ) := hN₀ M hMN₀
  have hsum := sum_kappa_le M hP
  have hPge1 : 1 ≤ paramP M := paramP_ge_one M
  have hx3 : (3 : ℝ) ≤ x := le_trans (by dsimp [x₀]; exact le_max_left _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) hx3
  have hlogx1 : 1 ≤ Real.log x := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx3
    have hlog3 : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    linarith
  have hMle2x : ((M + 1 : ℕ) : ℝ) ≤ 2 * x := by
    have hMle : (M : ℝ) ≤ x := Nat.floor_le (le_of_lt hxpos)
    have h1le : (1 : ℝ) ≤ x := le_trans (by norm_num : (1 : ℝ) ≤ 3) hx3
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith [hMle, h1le]
  have hlogM : Real.log ((M + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by
    have hpos : 0 < ((M + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_log hpos hMle2x
    have hlog2 : Real.log (2 * x) = Real.log 2 + Real.log x := by
      exact Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : x ≠ 0)
    have hlog2le : Real.log 2 ≤ Real.log x := by
      have hlog2lt1 : Real.log 2 < 1 := by nlinarith [Real.log_two_lt_d9]
      linarith [hlog2lt1, hlogx1]
    calc
      Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log (2 * x) := hlog
      _ = Real.log 2 + Real.log x := hlog2
      _ ≤ 2 * Real.log x := by nlinarith [hlog2le]
  have hfnonneg : 0 ≤ (∑ k ∈ Finset.range (2 * M + 1), |kappa M ((k : ℤ) - (M : ℤ))|) :=
    Finset.sum_nonneg (fun k hk => abs_nonneg _)
  have hgnonneg : 0 ≤ paramP M * (Real.log x) ^ 2 := by positivity
  rw [abs_of_nonneg hfnonneg, abs_of_nonneg hgnonneg]
  calc
    (∑ k ∈ Finset.range (2 * M + 1), |kappa M ((k : ℤ) - (M : ℤ))|)
        ≤ 1 + paramP M * (2 / Real.pi) * (1 + Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 := hsum
    _ ≤ paramP M * (Real.log x) ^ 2 + paramP M * (2 / Real.pi) * (3 * Real.log x) ^ 2 := by
            have hnonneg : 0 ≤ paramP M * (2 / Real.pi) := mul_nonneg (le_of_lt (by unfold paramP arcCutoff; exact Real.exp_pos _)) (div_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (le_of_lt Real.pi_pos))
            have h13 : 1 + Real.log ((M + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
              nlinarith [hlogM, hlogx1]
            have hsq : (1 + Real.log ((M + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * Real.log x) ^ 2 := by
              exact sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ 1 + Real.log ((M + 1 : ℕ) : ℝ)), abs_of_nonneg (by positivity : 0 ≤ 3 * Real.log x)]; exact h13)
            nlinarith [hPge1, hlogx1, hsq, hnonneg, (by positivity : 0 ≤ (Real.log x) ^ 2)]
    _ = paramP M * (Real.log x) ^ 2 + paramP M * (18 / Real.pi) * (Real.log x) ^ 2 := by ring
    _ ≤ 10 * (paramP M * (Real.log x) ^ 2) := by
            have hPpos : 0 ≤ paramP M := le_of_lt (by unfold paramP arcCutoff; exact Real.exp_pos _)
            have hlogsq : 0 ≤ (Real.log x) ^ 2 := by positivity
            have hpi : (18 : ℝ) / Real.pi ≤ 9 := by
              rw [div_le_iff₀ Real.pi_pos]
              nlinarith [Real.pi_gt_three]
            have h1 : 1 + (18 : ℝ) / Real.pi ≤ 10 := by nlinarith [hpi]
            have hPlog : 0 ≤ paramP M * (Real.log x) ^ 2 := mul_nonneg hPpos hlogsq
            calc
              paramP M * (Real.log x) ^ 2 + paramP M * (18 / Real.pi) * (Real.log x) ^ 2
                  = (1 + (18 : ℝ) / Real.pi) * (paramP M * (Real.log x) ^ 2) := by ring
              _ ≤ 10 * (paramP M * (Real.log x) ^ 2) := mul_le_mul_of_nonneg_right h1 hPlog


/-- s.indicator(↑f) = ↑(s.indicator f). -/
lemma indicator_ofReal (s : Set ℝ) (f : ℝ → ℝ) :
    Set.indicator s (fun x => (f x : ℂ)) = fun α => ((Set.indicator s f) α : ℂ) := by
  let g : ℝ → ℝ := Set.indicator s f
  change Set.indicator s (fun x => (f x : ℂ)) = fun α => (g α : ℂ)
  funext α
  by_cases hα : α ∈ s <;> simp [g, hα]

/-- ∫_s ↑f = ↑(∫_s f). -/
lemma setIntegral_ofReal (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ α in s, (f α : ℂ) = Complex.ofReal (∫ α in s, f α) := by
  let g : ℝ → ℝ := Set.indicator s f
  calc
    ∫ α in s, (f α : ℂ) = ∫ α, Set.indicator s (fun x => (f x : ℂ)) α := by
      rw [← MeasureTheory.integral_indicator (f := fun x => (f x : ℂ)) hs]
    _ = ∫ α, (g α : ℂ) := by
      rw [indicator_ofReal s f]
    _ = Complex.ofReal (∫ α, g α) := by
      exact integral_ofReal (𝕜 := ℂ) (f := g)
    _ = Complex.ofReal (∫ α in s, f α) := by
      rw [MeasureTheory.integral_indicator (f := f) hs]

/-- ∫_s f = (∫_s ↑f).re. -/
lemma setIntegral_ofReal_re (s : Set ℝ) (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ α in s, f α = (∫ α in s, (f α : ℂ)).re := by
  rw [setIntegral_ofReal s hs f]
  rw [Complex.ofReal_re]

/-- ℂ version of minorArcs BV. -/
lemma boundedVariationOn_minorArcsIndicator_complex (N : ℕ) :
    BoundedVariationOn (minorArcsIndicator N) (Set.Icc 0 1) := by
  have h : minorArcsIndicator N = fun α => (((minorArcs N).indicator constOne) α : ℂ) := by
    funext α
    unfold minorArcsIndicator
    by_cases hα : α ∈ minorArcs N <;> simp [constOne, hα]
  rw [h]
  unfold BoundedVariationOn
  rw [eVariationOn_ofReal ((minorArcs N).indicator constOne) (Set.Icc 0 1)]
  exact boundedVariationOn_minorArcsIndicator N

/-- Bridge: ∫_𝔪 (D_J).re = (realIntegral(D_J·χ_𝔪)).re. -/
lemma integral_minorArcs_eq_realIntegral_re (N J : ℕ) :
    ∫ α in minorArcs N, (dirichletKernel J α).re = (realIntegral (fun α => dirichletKernel J α * minorArcsIndicator N α)).re := by
  rw [realIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hind : (fun α => dirichletKernel J α * minorArcsIndicator N α) = (minorArcs N).indicator (dirichletKernel J) := by
    funext α
    by_cases hα : α ∈ minorArcs N <;> simp [minorArcsIndicator, hα]
  rw [hind]
  have hms : MeasurableSet (minorArcs N) := by unfold minorArcs; exact measurableSet_Icc.diff (majorArcs_measurable N)
  rw [MeasureTheory.setIntegral_indicator hms]
  have hinter : Set.Ioc (0 : ℝ) 1 ∩ minorArcs N = minorArcs N := by
    ext x; constructor
    · intro h; exact h.2
    · intro hx
      refine ⟨?_, hx⟩
      rw [Set.mem_Ioc]
      rw [minorArcs, Set.mem_diff] at hx
      exact ⟨lt_of_le_of_ne hx.1.1 (by intro h0; exact hx.2 (by simpa [h0] using (zero_mem_majorArcs N))), hx.1.2⟩
  rw [hinter]
  have hD : ∫ α in minorArcs N, dirichletKernel J α = ∫ α in minorArcs N, ↑(dirichletKernel J α).re := by
    exact MeasureTheory.setIntegral_congr_ae hms (by
      filter_upwards
      intro α hα
      show dirichletKernel J α = ↑(dirichletKernel J α).re
      exact Complex.ext (by rfl) (by simp [dirichletKernel_im J α]))
  have hmain : ∫ α in minorArcs N, dirichletKernel J α = Complex.ofReal (∫ α in minorArcs N, (dirichletKernel J α).re) := by
    exact hD.trans (setIntegral_ofReal (minorArcs N) hms (fun α => (dirichletKernel J α).re))
  rw [hmain]
  rw [Complex.ofReal_re]

/-- Theorem 17.3(ii) (odd moments vanish exactly): for odd j, sum_{|k|≤J} k^j kappa(k) = 0. -/
theorem kappa_odd_moment_zero (N : ℕ) (j : ℕ) (J : ℕ) (hj : Odd j) :
    symPartialSum J (fun k => (k : ℝ) ^ j * kappa N k) = 0 := by
  unfold symPartialSum
  let f : ℤ → ℝ := fun k => (k : ℝ) ^ j * kappa N k
  have hjpos : 0 < j := by
    rcases hj with ⟨m, rfl⟩
    omega
  have hf0 : f 0 = 0 := by
    dsimp [f]
    rw [Int.cast_zero]
    have hpow : (0 : ℝ) ^ j = 0 := zero_pow (by omega : j ≠ 0)
    rw [hpow]
    ring
  have hodd : ∀ k : ℤ, f (-k) = -f k := by
    intro k
    dsimp [f]
    rw [kappa_even N k]
    have hneg : ((-k : ℤ) : ℝ) ^ j = -((k : ℤ) : ℝ) ^ j := by
      rw [show ((-k : ℤ) : ℝ) = -((k : ℤ) : ℝ) from by exact_mod_cast (Int.cast_neg k)]
      rw [Odd.neg_pow hj]
    rw [hneg]
    ring
  calc
    (∑ k ∈ Finset.range (J + 1), f (k : ℤ)) + (∑ k ∈ Finset.range J, f (-((k + 1 : ℕ) : ℤ)))
      = f 0 + (∑ k ∈ Finset.range J, f ((k + 1 : ℕ) : ℤ)) + (∑ k ∈ Finset.range J, f (-((k + 1 : ℕ) : ℤ))) := by
        rw [Finset.sum_range_succ']
        ring
    _ = f 0 + (∑ k ∈ Finset.range J, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ)))) := by
        rw [Finset.sum_add_distrib]
        ring
    _ = f 0 := by
        have hsum : ∑ k ∈ Finset.range J, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))) = 0 := by
          rw [Finset.sum_eq_zero]
          intro k hk
          rw [hodd ((k + 1 : ℕ) : ℤ)]
          ring
        rw [hsum]
        ring
    _ = 0 := hf0

/-- The moment vanishes for odd j (κ is even, k^j is odd). -/
lemma kappa_moment_odd_eq_zero (N : ℕ) (j : ℕ) (hj : Odd j) :
    symPartialSum N (fun k => (k : ℝ) ^ j * kappa N k) = 0 := by
  apply symPartialSum_odd_eq_zero
  intro k
  rw [Int.cast_neg]
  rw [neg_pow, Odd.neg_one_pow hj]
  rw [kappa_even N k]
  ring

/-- `∑_{k=0}^{N-1} g(k+1) = ∑_{n=1}^{N} g(n)`. -/
lemma sum_range_succ_eq_filter_pos (N : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, g (k + 1)) = ∑ n ∈ (Finset.range (N + 1)).filter (fun n => 0 < n), g n := by
  refine Finset.sum_nbij' (fun k => k + 1) (fun n => n - 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, by omega⟩
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_range]
    omega
  · intro k hk
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    omega
  · intro k hk
    rfl

/-- For `f` with `f(-k) = (-1)^j f k` and `f 0 = 0`, `symPartialSum N f = (1 + (-1)^j) ∑_{k=1}^{N} f k`. -/
lemma symPartialSum_congr_pow (N j : ℕ) (f : ℤ → ℝ) (hf0 : f (0 : ℤ) = 0)
    (hfneg : ∀ k : ℤ, f (-k) = (-1 : ℝ) ^ j * f k) :
    symPartialSum N f = (1 + (-1 : ℝ) ^ j) * (∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℤ)) := by
  unfold symPartialSum
  rw [Finset.sum_range_succ' (fun k : ℕ => f (k : ℤ)) N]
  have hf0' : f ((0 : ℕ) : ℤ) = 0 := by simpa using hf0
  rw [hf0']
  rw [add_zero]
  rw [← Finset.sum_add_distrib]
  have hsum : (∑ k ∈ Finset.range N, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ)))) =
      (1 + (-1 : ℝ) ^ j) * (∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℤ)) := by
    calc
      (∑ k ∈ Finset.range N, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))))
          = ∑ k ∈ Finset.range N, (f ((k + 1 : ℕ) : ℤ) + (-1 : ℝ) ^ j * f ((k + 1 : ℕ) : ℤ)) := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [hfneg ((k + 1 : ℕ) : ℤ)]
          _ = ∑ k ∈ Finset.range N, ((1 + (-1 : ℝ) ^ j) * f ((k + 1 : ℕ) : ℤ)) := by
              apply Finset.sum_congr rfl
              intro k hk
              ring
          _ = (1 + (-1 : ℝ) ^ j) * (∑ k ∈ Finset.range N, f ((k + 1 : ℕ) : ℤ)) := by
              rw [Finset.mul_sum]
  rw [hsum]

/-- Reindex `∑_{q=1}^{P} ∑_{d | q, d | n} F q d = ∑_{d | n} ∑_{m=1}^{P/d} F (d·m) d` (for `n > 0`). -/
lemma sum_divisors_pair_reindex (P n : ℕ) (hn : 0 < n) (F : ℕ → ℕ → ℝ) :
    (∑ q ∈ (Finset.range (P + 1)).filter (fun q => 0 < q),
        ∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ n), F q d)
    = ∑ d ∈ (Finset.range (P + 1)).filter (fun d => d ∣ n),
        ∑ m ∈ (Finset.range (P / d + 1)).filter (fun m => 0 < m), F (d * m) d := by
  rw [Finset.sum_sigma']
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x : (Σ _ : ℕ, ℕ) => ⟨x.2, x.1 / x.2⟩)
      (fun x : (Σ _ : ℕ, ℕ) => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨q, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx ⊢
    rcases hx with ⟨hq, hd⟩
    rcases hq with ⟨hqlt, hqpos⟩
    rcases hd with ⟨hdlt, hdq, hdn⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    have hdqle : d ≤ q := Nat.le_of_dvd hqpos hdq
    have hqleP : q ≤ P := Nat.le_of_lt_succ hqlt
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · omega
    · exact hdn
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right hqleP)
    · exact Nat.div_pos hdqle hdpos
  · rintro ⟨d, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx ⊢
    rcases hx with ⟨hd, hm⟩
    rcases hd with ⟨hdlt, hdn⟩
    rcases hm with ⟨hmlt, hmpos⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    have hmle : m ≤ P / d := Nat.le_of_lt_succ hmlt
    have hdmle : d * m ≤ P := by
      exact Nat.le_trans (Nat.mul_le_mul_left d hmle) (Nat.mul_div_le P d)
    have hdmpos : 0 < d * m := Nat.mul_pos hdpos hmpos
    refine ⟨⟨?_, hdmpos⟩, ?_, ?_, hdn⟩
    · omega
    · exact Nat.lt_succ_of_le (by simpa using Nat.mul_le_mul_left d (Nat.succ_le_iff.mpr hmpos))
    · exact dvd_mul_right d m
  · rintro ⟨q, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hq, hd⟩
    rcases hq with ⟨hqlt, hqpos⟩
    rcases hd with ⟨hdlt, hdq, hdn⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    simp [Nat.mul_div_cancel' hdq]
  · rintro ⟨d, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hd, hm⟩
    rcases hd with ⟨hdlt, hdn⟩
    rcases hm with ⟨hmlt, hmpos⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    simp [Nat.mul_div_right m hdpos]
  · rintro ⟨q, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hq, hd⟩
    rcases hq with ⟨hqlt, hqpos⟩
    rcases hd with ⟨hdlt, hdq, hdn⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    simp [Nat.mul_div_cancel' hdq]

/-- Reindex `∑_{n=1}^{N} ∑_{d|n, d≤P} G n d = ∑_{d=1}^{P} ∑_{ℓ=1}^{N/d} G (d·ℓ) d`. -/
lemma sum_divisor_reindex (N P : ℕ) (G : ℕ → ℕ → ℝ) :
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 0 < n),
        ∑ d ∈ (Finset.range (P + 1)).filter (fun d => d ∣ n), G n d)
    = ∑ d ∈ (Finset.range (P + 1)).filter (fun d => 0 < d),
        ∑ ℓ ∈ (Finset.range (N / d + 1)).filter (fun ℓ => 0 < ℓ), G (d * ℓ) d := by
  rw [Finset.sum_sigma']
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x : (Σ _ : ℕ, ℕ) => ⟨x.2, x.1 / x.2⟩)
      (fun x : (Σ _ : ℕ, ℕ) => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx ⊢
    rcases hx with ⟨hn, hd⟩
    rcases hn with ⟨hnlt, hnpos⟩
    rcases hd with ⟨hdlt, hdn⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hnpos
    have hdle : d ≤ n := Nat.le_of_dvd hnpos hdn
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact hdlt
    · exact hdpos
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hnlt))
    · exact Nat.div_pos hdle hdpos
  · rintro ⟨d, ℓ⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx ⊢
    rcases hx with ⟨hd, hℓ⟩
    rcases hd with ⟨hdlt, hdpos⟩
    rcases hℓ with ⟨hℓlt, hℓpos⟩
    have hℓle : ℓ ≤ N / d := Nat.le_of_lt_succ hℓlt
    have hdle : d * ℓ ≤ N := by
      exact Nat.le_trans (Nat.mul_le_mul_left d hℓle) (Nat.mul_div_le N d)
    have hdlpos : 0 < d * ℓ := Nat.mul_pos hdpos hℓpos
    refine ⟨⟨?_, hdlpos⟩, ?_, ?_⟩
    · omega
    · exact hdlt
    · exact dvd_mul_right d ℓ
  · rintro ⟨n, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hn, hd⟩
    rcases hn with ⟨hnlt, hnpos⟩
    rcases hd with ⟨hdlt, hdn⟩
    simp [Nat.mul_div_cancel' hdn]
  · rintro ⟨d, ℓ⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hd, hℓ⟩
    rcases hd with ⟨hdlt, hdpos⟩
    rcases hℓ with ⟨hℓlt, hℓpos⟩
    simp [Nat.mul_div_right ℓ hdpos]
  · rintro ⟨n, d⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hn, hd⟩
    rcases hn with ⟨hnlt, hnpos⟩
    rcases hd with ⟨hdlt, hdn⟩
    simp [Nat.mul_div_cancel' hdn]

/-- One-sided Ramanujan moment identity (for `j ≥ 1` and `2·P² ≤ N`):
  `∑_{n=1}^{N} n^j κ(n) = -(1/π) ∑_{d≤P} d^j ∑_{m≤P/d} μ(m) ∑_{ℓ≤N/d} ℓ^{j-1} sin(2πℓP/(mN))`. -/
lemma sum_pow_kappa_eq_ramanujan (N : ℕ) (j : ℕ) (hj : 0 < j)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 0 < n), (n : ℝ) ^ j * kappa N (n : ℤ))
      = -(1 / Real.pi) * (∑ d ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun d => 0 < d),
          (d : ℝ) ^ j * (∑ m ∈ (Finset.range (Nat.floor (paramP N / (d : ℝ)) + 1)).filter (fun m => 0 < m),
            moebius m * (∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
              (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))))) := by
  have hNpos : 0 < N := hNpos_of_hN N hN
  calc
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 0 < n), (n : ℝ) ^ j * kappa N (n : ℤ))
        = ∑ n ∈ (Finset.range (N + 1)).filter (fun n => 0 < n),
            (-(1 / Real.pi) * (n : ℝ) ^ (j - 1) *
              (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
                ramanujanSum q n * Real.sin (2 * Real.pi * (n : ℝ) * paramP N / ((q : ℝ) * (N : ℝ))))) := by
            apply Finset.sum_congr rfl
            intro n hn
            have hnpos : 0 < n := (Finset.mem_filter.mp hn).2
            have hk : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
            have hnnz : (n : ℝ) ≠ 0 := by positivity
            rw [kappa_ramanujan_expansion N (n : ℤ) hk hN]
            rw [show (((n : ℤ) : ℝ)) = (n : ℝ) from by norm_num]
            rw [show Int.natAbs (n : ℤ) = n from by omega]
            have hpowsub : (n : ℝ) ^ j = (n : ℝ) ^ (j - 1) * (n : ℝ) := by
              conv_lhs => rw [show j = (j - 1) + 1 from (Nat.sub_add_cancel (by omega : 1 ≤ j)).symm, pow_succ]
            rw [hpowsub]
            have hden : Real.pi * (n : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero hnnz
            field_simp [hden]
            congr 1
            apply Finset.sum_congr rfl
            intro x hx
            ring
        _ = -(1 / Real.pi) * (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 0 < n),
              (n : ℝ) ^ (j - 1) *
                (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
                  ramanujanSum q n * Real.sin (2 * Real.pi * (n : ℝ) * paramP N / ((q : ℝ) * (N : ℝ))))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n hn
            ring
        _ = -(1 / Real.pi) * (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 0 < n),
              ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
                ∑ d ∈ (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ n),
                  (n : ℝ) ^ (j - 1) * (d : ℝ) * moebius (q / d) *
                    Real.sin (2 * Real.pi * (n : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))) := by
            apply congrArg (fun x : ℝ => -(1 / Real.pi) * x)
            apply Finset.sum_congr rfl
            intro n hn
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q hq
            rw [ramanujanSum]
            rw [Finset.sum_mul]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d hd
            ring
        _ = -(1 / Real.pi) * (∑ n ∈ (Finset.range (N + 1)).filter (fun n => 0 < n),
              ∑ d ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun d => d ∣ n),
                ∑ m ∈ (Finset.range (Nat.floor (paramP N) / d + 1)).filter (fun m => 0 < m),
                  (n : ℝ) ^ (j - 1) * (d : ℝ) * moebius m *
                    Real.sin (2 * Real.pi * (n : ℝ) * paramP N / ((d : ℝ) * (m : ℝ) * (N : ℝ)))) := by
            apply congrArg (fun x : ℝ => -(1 / Real.pi) * x)
            apply Finset.sum_congr rfl
            intro n hn
            have hnpos : 0 < n := (Finset.mem_filter.mp hn).2
            rw [sum_divisors_pair_reindex (Nat.floor (paramP N)) n hnpos]
            apply Finset.sum_congr rfl
            intro d hd
            apply Finset.sum_congr rfl
            intro m hm
            have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Finset.mem_filter.mp hd).2 hnpos
            have hdmdiv : (d * m) / d = m := Nat.mul_div_right m hdpos
            rw [hdmdiv]
            rw [Nat.cast_mul]
        _ = -(1 / Real.pi) * (∑ d ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun d => 0 < d),
              ∑ ell ∈ (Finset.range (N / d + 1)).filter (fun ell => 0 < ell),
                ∑ m ∈ (Finset.range (Nat.floor (paramP N) / d + 1)).filter (fun m => 0 < m),
                  (d : ℝ) ^ j * (ell : ℝ) ^ (j - 1) * moebius m *
                    Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))) := by
            apply congrArg (fun x : ℝ => -(1 / Real.pi) * x)
            rw [sum_divisor_reindex N (Nat.floor (paramP N))]
            apply Finset.sum_congr rfl
            intro d hd
            apply Finset.sum_congr rfl
            intro ell hell
            apply Finset.sum_congr rfl
            intro m hm
            have hdpos : 0 < d := (Finset.mem_filter.mp hd).2
            have hellpos : 0 < ell := (Finset.mem_filter.mp hell).2
            rw [Nat.cast_mul]
            rw [mul_pow]
            rw [show j = (j - 1) + 1 from by omega, pow_succ]
            rw [show (2 * Real.pi * ((d : ℝ) * (ell : ℝ)) * paramP N / ((d : ℝ) * (m : ℝ) * (N : ℝ)))
                = 2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)) from by
              field_simp [show (d : ℝ) ≠ 0 from by positivity]]
            rw [show ((j - 1) + 1) - 1 = j - 1 from by omega]
            ring
        _ = -(1 / Real.pi) * (∑ d ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun d => 0 < d),
              (d : ℝ) ^ j * (∑ m ∈ (Finset.range (Nat.floor (paramP N) / d + 1)).filter (fun m => 0 < m),
                moebius m * (∑ ell ∈ (Finset.range (N / d + 1)).filter (fun ell => 0 < ell),
                  (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))))) := by
            apply congrArg (fun x : ℝ => -(1 / Real.pi) * x)
            apply Finset.sum_congr rfl
            intro d hd
            rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro m hm
            rw [← mul_assoc]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ell hell
            ring
        _ = -(1 / Real.pi) * (∑ d ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun d => 0 < d),
              (d : ℝ) ^ j * (∑ m ∈ (Finset.range (Nat.floor (paramP N) / d + 1)).filter (fun m => 0 < m),
                moebius m * (∑ ell ∈ Finset.range (N / d + 1),
                  (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))))) := by
            apply congrArg (fun x : ℝ => -(1 / Real.pi) * x)
            apply Finset.sum_congr rfl
            intro d hd
            apply congrArg (fun x => (d : ℝ) ^ j * x)
            apply Finset.sum_congr rfl
            intro m hm
            apply congrArg (fun x => moebius m * x)
            rw [Finset.sum_range_succ' (fun ell : ℕ => (ell : ℝ) ^ (j - 1) *
                Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))) (N / d)]
            rw [show ((0 : ℕ) : ℝ) ^ (j - 1) *
                Real.sin (2 * Real.pi * ((0 : ℕ) : ℝ) * paramP N / ((m : ℝ) * (N : ℝ))) = 0 from by
              simp]
            rw [add_zero]
            rw [sum_range_succ_eq_filter_pos (N / d) (fun ell : ℕ => (ell : ℝ) ^ (j - 1) *
                Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ))))]
        _ = -(1 / Real.pi) * (∑ d ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun d => 0 < d),
              (d : ℝ) ^ j * (∑ m ∈ (Finset.range (Nat.floor (paramP N / (d : ℝ)) + 1)).filter (fun m => 0 < m),
                moebius m * (∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
                  (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))))) := by
            apply congrArg (fun x : ℝ => -(1 / Real.pi) * x)
            apply Finset.sum_congr rfl
            intro d hd
            apply congrArg (fun x => (d : ℝ) ^ j * x)
            have hfloor : Nat.floor (paramP N / (d : ℝ)) = Nat.floor (paramP N) / d :=
              Nat.floor_div_natCast (paramP N) d
            rw [← hfloor]
            apply Finset.sum_congr rfl
            intro m hm
            apply congrArg (fun x => moebius m * x)
            have hfloorN : Nat.floor ((N : ℝ) / (d : ℝ)) = N / d :=
              Nat.floor_div_eq_div N d
            rw [← hfloorN]

/-- Proposition 17.4 (Ramanujan expansion of the moments): for `j ≥ 1` and `2·P² ≤ N`,
  `sum_{|k|≤N} k^j κ(k) = -(1/π)(1 + (-1)^j) ∑_{d≤P} d^j ∑_{m≤P/d} μ(m) ∑_{ℓ≤N/d} ℓ^{j-1} sin(2πℓP/(mN))`.
  The factor `(1 + (-1)^j)` is `0` for odd `j` (evenness of κ) and `2` for even `j`. -/
theorem kappa_moment_ramanujan_expansion (N : ℕ) (j : ℕ) (hj : 0 < j)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    symPartialSum N (fun k => (k : ℝ) ^ j * kappa N k) =
      -(1 / Real.pi) * (1 + (-1 : ℝ) ^ j) *
        ∑ d ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun d => 0 < d),
          (d : ℝ) ^ j * (∑ m ∈ (Finset.range (Nat.floor (paramP N / (d : ℝ)) + 1)).filter (fun m => 0 < m),
            moebius m * (∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
              (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ))))) := by
  have hsym : symPartialSum N (fun k => (k : ℝ) ^ j * kappa N k) =
      (1 + (-1 : ℝ) ^ j) * (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ j * kappa N ((k + 1 : ℕ) : ℤ)) := by
    refine symPartialSum_congr_pow N j (fun k => (k : ℝ) ^ j * kappa N k) ?_ ?_
    · change ((0 : ℤ) : ℝ) ^ j * kappa N (0 : ℤ) = 0
      rw [Int.cast_zero]
      have hpow : (0 : ℝ) ^ j = 0 := zero_pow (by omega : j ≠ 0)
      rw [hpow]
      ring
    · intro k
      change ((-k : ℤ) : ℝ) ^ j * kappa N (-k) = (-1 : ℝ) ^ j * (((k : ℤ) : ℝ) ^ j * kappa N k)
      rw [kappa_even N k]
      rw [show ((-k : ℤ) : ℝ) = -((k : ℤ) : ℝ) from by exact_mod_cast (Int.cast_neg k)]
      rw [neg_pow]
      ring
  rw [hsym]
  rw [sum_range_succ_eq_filter_pos N (fun n => (n : ℝ) ^ j * kappa N (n : ℤ))]
  rw [sum_pow_kappa_eq_ramanujan N j hj hN]
  ring

/-- The range `1 ≤ d ≤ ⌊P⌋` of Ramanujan denominators. -/
noncomputable def ramanujanD (N : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (paramP N) + 1)).filter (fun d => 0 < d)

/-- The Ramanujan moment sum (the triple sum in Proposition 17.4). -/
noncomputable def ramanujanMomentSum (N j : ℕ) : ℝ :=
  ∑ d ∈ ramanujanD N,
    (d : ℝ) ^ j * (∑ m ∈ (Finset.range (Nat.floor (paramP N / (d : ℝ)) + 1)).filter (fun m => 0 < m),
      moebius m * (∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
        (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))))

/-- `1 ≤ log(paramP N)` from `2P² ≤ N`. -/


lemma log_paramP_ge_one_of_hN (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    1 ≤ Real.log (paramP N) := by
  have hN3 : 3 ≤ N := hN3_of_hN N hN
  have hlog3 : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hlogN : Real.log 3 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num : 0 < (3 : ℝ)) (by exact_mod_cast hN3 : (3 : ℝ) ≤ (N : ℝ))
  have hlogP : Real.log (paramP N) = (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
    dsimp [paramP, arcCutoff]
    rw [Real.log_exp]
  have hrpow : 1 ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
    have hle : (Real.log 3) ^ (1 / 4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith [Real.log_three_gt_d9] : 0 ≤ Real.log 3) hlogN (by norm_num : 0 ≤ (1 / 4 : ℝ))
    have hone : 1 ≤ (Real.log 3) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [Real.log_three_gt_d9] : 1 ≤ Real.log 3) (by norm_num : 0 ≤ (1 / 4 : ℝ))
    exact le_trans hone hle
  rw [hlogP]
  exact hrpow

/-- `∑_{ℓ≤L} ℓ^{j-1} |sin θ| ≤ A^j` for `2 ≤ j`, `L ≤ A`, `0 ≤ A`. -/
lemma sum_pow_mul_abs_sin_le (L j : ℕ) (A : ℝ) (θ : ℕ → ℝ)
    (hj : 2 ≤ j) (hA : 0 ≤ A) (hL : (L : ℝ) ≤ A) :
    (∑ ell ∈ Finset.range (L + 1), (ell : ℝ) ^ (j - 1) * |Real.sin (θ ell)|) ≤ A ^ j := by
  have hpow_nonneg : ∀ ell : ℕ, 0 ≤ (ell : ℝ) ^ (j - 1) := by
    intro ell; positivity
  calc
    (∑ ell ∈ Finset.range (L + 1), (ell : ℝ) ^ (j - 1) * |Real.sin (θ ell)|)
        = (∑ ell ∈ Finset.range L, ((ell + 1 : ℕ) : ℝ) ^ (j - 1) * |Real.sin (θ (ell + 1))|) +
            ((0 : ℕ) : ℝ) ^ (j - 1) * |Real.sin (θ 0)| := by
            rw [Finset.sum_range_succ']
        _ = ∑ ell ∈ Finset.range L, ((ell + 1 : ℕ) : ℝ) ^ (j - 1) * |Real.sin (θ (ell + 1))| := by
            have h0 : ((0 : ℕ) : ℝ) ^ (j - 1) * |Real.sin (θ 0)| = 0 := by
              have hpow : ((0 : ℕ) : ℝ) ^ (j - 1) = 0 := by
                rw [show ((0 : ℕ) : ℝ) = (0 : ℝ) by norm_num]
                exact zero_pow (by omega : j - 1 ≠ 0)
              rw [hpow, zero_mul]
            rw [h0, add_zero]
        _ ≤ ∑ ell ∈ Finset.range L, ((ell + 1 : ℕ) : ℝ) ^ (j - 1) := by
            refine Finset.sum_le_sum (fun ell _ => ?_)
            exact mul_le_of_le_one_right (hpow_nonneg (ell + 1)) (Real.abs_sin_le_one (θ (ell + 1)))
        _ ≤ ∑ ell ∈ Finset.range L, A ^ (j - 1) := by
            refine Finset.sum_le_sum (fun ell hell => ?_)
            have hle : ((ell + 1 : ℕ) : ℝ) ≤ A := by
              have hell' : ell < L := Finset.mem_range.mp hell
              have h1 : ((ell + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
                exact_mod_cast (by omega : ell + 1 ≤ L)
              exact le_trans h1 hL
            exact pow_le_pow_left₀ (by positivity : 0 ≤ ((ell + 1 : ℕ) : ℝ)) hle (j - 1)
        _ = (L : ℝ) * A ^ (j - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        _ ≤ A * A ^ (j - 1) := by
            exact mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ A ^ (j - 1))
        _ = A ^ j := by
            rw [mul_comm, ← pow_succ, show (j - 1) + 1 = j by omega]

/-- The innermost Ramanujan sum is `≤ (N/d)^j`. -/
lemma ramanujanEllSum_abs_le (N d j m : ℕ) (hj : 2 ≤ j) :
    |∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
      (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))| ≤ ((N : ℝ) / (d : ℝ)) ^ j := by
  have hnonneg : 0 ≤ (N : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg d)
  calc
    |∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
      (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))|
        ≤ ∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
            |(ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))| := by
            exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
            (ell : ℝ) ^ (j - 1) * |Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))| := by
            apply Finset.sum_congr rfl
            intro ell hell
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ell : ℝ) ^ (j - 1))]
    _ ≤ ((N : ℝ) / (d : ℝ)) ^ j := by
            exact sum_pow_mul_abs_sin_le (Nat.floor ((N : ℝ) / (d : ℝ))) j ((N : ℝ) / (d : ℝ))
              (fun ell => 2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ))) hj hnonneg (Nat.floor_le hnonneg)

/-- The middle sum over `m` is `≤ (P/d)·(N/d)^j`. -/
lemma ramanujanMomentSum_middle_abs_le (N d j : ℕ) (hd : 0 < d) (hj : 2 ≤ j) :
    |∑ m ∈ (Finset.range (Nat.floor (paramP N / (d : ℝ)) + 1)).filter (fun m => 0 < m),
      moebius m * (∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
        (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ))))| ≤
      (paramP N / (d : ℝ)) * ((N : ℝ) / (d : ℝ)) ^ j := by
  let M : Finset ℕ := (Finset.range (Nat.floor (paramP N / (d : ℝ)) + 1)).filter (fun m => 0 < m)
  have hinner : ∀ m : ℕ, |∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
      (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))| ≤
      ((N : ℝ) / (d : ℝ)) ^ j := by
    intro m
    exact ramanujanEllSum_abs_le N d j m hj
  have hcard : (M.card : ℝ) ≤ paramP N / (d : ℝ) := by
    have hcard' : M.card = Nat.floor (paramP N / (d : ℝ)) := by
      dsimp [M]
      rw [card_range_filter_pos]
    rw [hcard']
    exact Nat.floor_le (div_nonneg (le_of_lt (paramP_pos N)) (Nat.cast_nonneg d))
  calc
    |∑ m ∈ M, moebius m * (∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
        (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ))))|
        ≤ ∑ m ∈ M, |moebius m * (∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
            (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ))))| := by
            exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m ∈ M, |moebius m| * |∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
            (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))| := by
            apply Finset.sum_congr rfl
            intro m hm
            rw [abs_mul]
    _ ≤ ∑ m ∈ M, 1 * |∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
            (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))| := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            exact mul_le_mul_of_nonneg_right (moebius_abs_le_one m) (abs_nonneg _)
    _ = ∑ m ∈ M, |∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
            (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))| := by
            apply Finset.sum_congr rfl
            intro m hm
            simp
    _ ≤ ∑ m ∈ M, ((N : ℝ) / (d : ℝ)) ^ j := by
            exact Finset.sum_le_sum (fun m hm => hinner m)
    _ = (M.card : ℝ) * ((N : ℝ) / (d : ℝ)) ^ j := by
            rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (paramP N / (d : ℝ)) * ((N : ℝ) / (d : ℝ)) ^ j := by
            exact mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ ((N : ℝ) / (d : ℝ)) ^ j)

/-- The full Ramanujan moment sum is `≤ P·N^j·∑_{d≤P} 1/d`. -/
lemma ramanujanMomentSum_abs_le (N j : ℕ) (hj : 2 ≤ j) :
    |ramanujanMomentSum N j| ≤ paramP N * (N : ℝ) ^ j * (∑ d ∈ ramanujanD N, (1 : ℝ) / (d : ℝ)) := by
  calc
    |ramanujanMomentSum N j|
        ≤ ∑ d ∈ ramanujanD N, |(d : ℝ) ^ j * (∑ m ∈ (Finset.range (Nat.floor (paramP N / (d : ℝ)) + 1)).filter (fun m => 0 < m),
            moebius m * (∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
              (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ)))))| := by
            unfold ramanujanMomentSum
            exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ d ∈ ramanujanD N, (d : ℝ) ^ j * |∑ m ∈ (Finset.range (Nat.floor (paramP N / (d : ℝ)) + 1)).filter (fun m => 0 < m),
            moebius m * (∑ ell ∈ Finset.range (Nat.floor ((N : ℝ) / (d : ℝ)) + 1),
              (ell : ℝ) ^ (j - 1) * Real.sin (2 * Real.pi * (ell : ℝ) * paramP N / ((m : ℝ) * (N : ℝ))))| := by
            apply Finset.sum_congr rfl
            intro d hd
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) ^ j)]
    _ ≤ ∑ d ∈ ramanujanD N, (d : ℝ) ^ j * ((paramP N / (d : ℝ)) * ((N : ℝ) / (d : ℝ)) ^ j) := by
            apply Finset.sum_le_sum
            intro d hd
            have hdpos : 0 < d := (Finset.mem_filter.mp hd).2
            exact mul_le_mul_of_nonneg_left (ramanujanMomentSum_middle_abs_le N d j hdpos hj) (by positivity : 0 ≤ (d : ℝ) ^ j)
    _ = ∑ d ∈ ramanujanD N, (paramP N * (N : ℝ) ^ j) / (d : ℝ) := by
            apply Finset.sum_congr rfl
            intro d hd
            have hdpos : 0 < d := (Finset.mem_filter.mp hd).2
            have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hdpos)
            have h1 : (d : ℝ) * ((N : ℝ) / (d : ℝ)) = (N : ℝ) := mul_div_cancel₀ (N : ℝ) hdne
            have h2 : (d : ℝ) ^ j * ((N : ℝ) / (d : ℝ)) ^ j = (N : ℝ) ^ j := by
              rw [← mul_pow, h1]
            calc
              (d : ℝ) ^ j * ((paramP N / (d : ℝ)) * ((N : ℝ) / (d : ℝ)) ^ j)
                  = (paramP N / (d : ℝ)) * ((d : ℝ) ^ j * ((N : ℝ) / (d : ℝ)) ^ j) := by ring
              _ = (paramP N / (d : ℝ)) * (N : ℝ) ^ j := by rw [h2]
              _ = (paramP N * (N : ℝ) ^ j) / (d : ℝ) := by rw [div_mul_eq_mul_div]
    _ = paramP N * (N : ℝ) ^ j * (∑ d ∈ ramanujanD N, (1 : ℝ) / (d : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d hd
            rw [div_eq_mul_one_div]

/-- `∑_{d=1}^{⌊P⌋} 1/d ≤ 1 + log P`. -/
lemma sum_inv_pos_le_log (N : ℕ) :
    (∑ d ∈ ramanujanD N, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (paramP N) := by
  have hfloor_ge1 : 1 ≤ Nat.floor (paramP N) := by
    have h := Nat.floor_pos.mpr (paramP_ge_one N)
    omega
  have hharm : (∑ e ∈ Finset.range (Nat.floor (paramP N)), (1 : ℝ) / ((e + 1 : ℕ) : ℝ)) ≤
      1 + Real.log ((Nat.floor (paramP N) : ℕ) : ℝ) := by
    have hh := harmonic_le (Nat.floor (paramP N) - 1)
    simpa [show (Nat.floor (paramP N) - 1) + 1 = Nat.floor (paramP N) by omega] using hh
  have hlog_floor_le : Real.log ((Nat.floor (paramP N) : ℕ) : ℝ) ≤ Real.log (paramP N) := by
    apply Real.log_le_log
    · exact_mod_cast (Nat.floor_pos.mpr (paramP_ge_one N))
    · exact Nat.floor_le (le_of_lt (paramP_pos N))
  calc
    (∑ d ∈ ramanujanD N, (1 : ℝ) / (d : ℝ))
        = ∑ e ∈ Finset.range (Nat.floor (paramP N)), (1 : ℝ) / ((e + 1 : ℕ) : ℝ) := by
            simpa [ramanujanD] using (sum_filter_pos_eq (Nat.floor (paramP N)) (fun d => (1 : ℝ) / (d : ℝ)))
    _ ≤ 1 + Real.log ((Nat.floor (paramP N) : ℕ) : ℝ) := hharm
    _ ≤ 1 + Real.log (paramP N) := by linarith [hlog_floor_le]

/-- `(1/π)(1+log P) ≤ log P` when `1 ≤ log P`. -/
lemma inv_pi_mul_one_add_log_le_log (P : ℝ) (h : 1 ≤ Real.log P) :
    (1 / Real.pi) * (1 + Real.log P) ≤ Real.log P := by
  have hlog_nonneg : 0 ≤ Real.log P := le_trans (by norm_num) h
  have hpi2 : (1 : ℝ) / Real.pi * 2 ≤ 1 := by
    rw [show (1 : ℝ) / Real.pi * 2 = (2 : ℝ) / Real.pi by ring]
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  calc
    (1 / Real.pi) * (1 + Real.log P)
        ≤ (1 / Real.pi) * (2 * Real.log P) := by
            exact mul_le_mul_of_nonneg_left (by nlinarith [h] : (1 + Real.log P) ≤ 2 * Real.log P) (by positivity : 0 ≤ (1 : ℝ) / Real.pi)
    _ ≤ Real.log P := by
            have hmul : ((1 / Real.pi) * 2) * Real.log P ≤ 1 * Real.log P :=
              mul_le_mul_of_nonneg_right hpi2 hlog_nonneg
            simpa [mul_assoc] using hmul

/-- Proposition 17.5 (bound for the moments): for `j ≥ 1` and `2P² ≤ N`,
  `|sum_k k^j kappa(k)| ≤ (1 + (-1)^j) N^j P log P`. -/
theorem kappa_moment_bound (N : ℕ) (j : ℕ) (hj : 0 < j)
    (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    |symPartialSum N (fun k => (k : ℝ) ^ j * kappa N k)| ≤ (1 + (-1 : ℝ) ^ j) * (N : ℝ) ^ j * paramP N * Real.log (paramP N) := by
  by_cases hodd : Odd j
  · rw [kappa_moment_odd_eq_zero N j hodd]
    rw [Odd.neg_one_pow hodd]
    norm_num
  · have heven : Even j := Nat.not_odd_iff_even.mp hodd
    have hfac : (1 + (-1 : ℝ) ^ j) = 2 := by
      rw [Even.neg_one_pow heven]
      norm_num
    have hj2 : 2 ≤ j := by
      have hj_ne_one : j ≠ 1 := by
        intro h; subst h
        exact hodd ⟨0, by norm_num⟩
      omega
    have hS := ramanujanMomentSum_abs_le N j hj2
    have hharm := sum_inv_pos_le_log N
    have hlog := log_paramP_ge_one_of_hN N hN
    have hpi_log := inv_pi_mul_one_add_log_le_log (paramP N) hlog
    have habs : |-(1 / Real.pi) * (1 + (-1 : ℝ) ^ j) * ramanujanMomentSum N j| =
        (1 / Real.pi) * (1 + (-1 : ℝ) ^ j) * |ramanujanMomentSum N j| := by
      have hnonneg : 0 ≤ 1 + (-1 : ℝ) ^ j := by rw [hfac]; norm_num
      have hpi_nonneg : 0 ≤ (1 : ℝ) / Real.pi := by positivity
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hpi_nonneg, abs_of_nonneg hnonneg]
    calc
      |symPartialSum N (fun k => (k : ℝ) ^ j * kappa N k)|
          = |-(1 / Real.pi) * (1 + (-1 : ℝ) ^ j) * ramanujanMomentSum N j| := by
              rw [kappa_moment_ramanujan_expansion N j hj hN]
              rfl
          _ = (1 / Real.pi) * (1 + (-1 : ℝ) ^ j) * |ramanujanMomentSum N j| := habs
          _ ≤ (1 / Real.pi) * (1 + (-1 : ℝ) ^ j) * (paramP N * (N : ℝ) ^ j * (∑ d ∈ ramanujanD N, (1 : ℝ) / (d : ℝ))) := by
              have hnonneg : 0 ≤ (1 / Real.pi) * (1 + (-1 : ℝ) ^ j) := by
                exact mul_nonneg (by positivity) (by rw [hfac]; norm_num)
              exact mul_le_mul_of_nonneg_left hS hnonneg
          _ ≤ (1 / Real.pi) * (1 + (-1 : ℝ) ^ j) * (paramP N * (N : ℝ) ^ j * (1 + Real.log (paramP N))) := by
              have hPN : 0 ≤ paramP N * (N : ℝ) ^ j :=
                mul_nonneg (le_of_lt (paramP_pos N)) (pow_nonneg (Nat.cast_nonneg N) j)
              have hsum_le : paramP N * (N : ℝ) ^ j * (∑ d ∈ ramanujanD N, (1 : ℝ) / (d : ℝ)) ≤
                  paramP N * (N : ℝ) ^ j * (1 + Real.log (paramP N)) := by
                exact mul_le_mul_of_nonneg_left hharm hPN
              have hcoeff : 0 ≤ (1 / Real.pi) * (1 + (-1 : ℝ) ^ j) := by
                exact mul_nonneg (by positivity) (by rw [hfac]; norm_num)
              exact mul_le_mul_of_nonneg_left hsum_le hcoeff
          _ ≤ (1 + (-1 : ℝ) ^ j) * (N : ℝ) ^ j * paramP N * Real.log (paramP N) := by
              have hnonneg : 0 ≤ (1 + (-1 : ℝ) ^ j) * (N : ℝ) ^ j * paramP N := by
                exact mul_nonneg (mul_nonneg (by rw [hfac]; norm_num) (by positivity)) (le_of_lt (paramP_pos N))
              calc
                (1 / Real.pi) * (1 + (-1 : ℝ) ^ j) * (paramP N * (N : ℝ) ^ j * (1 + Real.log (paramP N)))
                    = ((1 + (-1 : ℝ) ^ j) * (N : ℝ) ^ j * paramP N) * ((1 / Real.pi) * (1 + Real.log (paramP N))) := by ring_nf
                _ ≤ ((1 + (-1 : ℝ) ^ j) * (N : ℝ) ^ j * paramP N) * Real.log (paramP N) := by
                    exact mul_le_mul_of_nonneg_left hpi_log hnonneg
                _ = (1 + (-1 : ℝ) ^ j) * (N : ℝ) ^ j * paramP N * Real.log (paramP N) := by ring_nf

/-- `‖1 - e x‖ = 2|sin(πx)|`. -/
lemma abs_one_sub_e (x : ℝ) : ‖1 - e x‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [e]
  rw [show (2 * Real.pi * Complex.I * x) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I from by push_cast; ring]
  rw [Complex.exp_mul_I]
  have hsq : ‖1 - ((Real.cos (2 * Real.pi * x) : ℂ) + Complex.I * (Real.sin (2 * Real.pi * x) : ℂ))‖ ^ 2 = (2 * |Real.sin (Real.pi * x)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hnorm : Complex.normSq (1 - ((Real.cos (2 * Real.pi * x) : ℂ) + Complex.I * (Real.sin (2 * Real.pi * x) : ℂ))) = (1 - Real.cos (2 * Real.pi * x)) ^ 2 + Real.sin (2 * Real.pi * x) ^ 2 := by
      rw [Complex.normSq_apply]
      rw [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
      rw [Complex.mul_re, Complex.mul_im]
      rw [Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hnorm]
    have h1 : (1 - Real.cos (2 * Real.pi * x)) ^ 2 + Real.sin (2 * Real.pi * x) ^ 2 = 4 * Real.sin (Real.pi * x) ^ 2 := by
      rw [show Real.cos (2 * Real.pi * x) = Real.cos (2 * (Real.pi * x)) from by congr 1; ring]
      rw [show Real.sin (2 * Real.pi * x) = Real.sin (2 * (Real.pi * x)) from by congr 1; ring]
      rw [Real.cos_two_mul, Real.sin_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
    rw [h1]
    rw [show (2 * |Real.sin (Real.pi * x)|) ^ 2 = 4 * Real.sin (Real.pi * x) ^ 2 from by
      rw [show (2 * |Real.sin (Real.pi * x)|) ^ 2 = 4 * |Real.sin (Real.pi * x)| ^ 2 from by ring]
      rw [sq_abs]]
  have hmain : ‖1 - ((Real.cos (2 * Real.pi * x) : ℂ) + Complex.I * (Real.sin (2 * Real.pi * x) : ℂ))‖ = 2 * |Real.sin (Real.pi * x)| := by
    simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (abs_nonneg (Real.sin (Real.pi * x))))] using
      (sq_eq_sq_iff_abs_eq_abs ‖1 - ((Real.cos (2 * Real.pi * x) : ℂ) + Complex.I * (Real.sin (2 * Real.pi * x) : ℂ))‖ (2 * |Real.sin (Real.pi * x)|)).mp hsq
  simpa [e, Complex.exp_mul_I, show (2 * Real.pi * Complex.I * x) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I from by push_cast; ring, mul_comm] using hmain

/-- `|D_J(α)| ≤ 1/|sin(πα)|` (for `e α ≠ 1`). -/
lemma dirichletKernel_abs_le (J : ℕ) (α : ℝ) (hα : e α ≠ 1) :
    ‖dirichletKernel J α‖ ≤ 1 / |Real.sin (Real.pi * α)| := by
  rw [dirichletKernel_geom J α hα]
  rw [norm_div, norm_mul]
  rw [norm_e_eq_one]
  rw [show ‖e (((2 * J + 1 : ℕ) : ℝ) * α) - 1‖ = ‖1 - e (((2 * J + 1 : ℕ) : ℝ) * α)‖ from by rw [norm_sub_rev]]
  rw [show ‖e α - 1‖ = ‖1 - e α‖ from by rw [norm_sub_rev]]
  rw [abs_one_sub_e (((2 * J + 1 : ℕ) : ℝ) * α), abs_one_sub_e α]
  have hden : 0 < |Real.sin (Real.pi * α)| := by
    have hsin : Real.sin (Real.pi * α) ≠ 0 := by
      intro hs
      rw [Real.sin_eq_zero_iff] at hs
      rcases hs with ⟨n, hn⟩
      have hα' : e α = 1 := by
        rw [e]
        rw [show (2 * Real.pi * Complex.I * α) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I from by push_cast; ring]
        rw [show 2 * Real.pi * α = (n : ℝ) * (2 * Real.pi) from by nlinarith [hn]]
        simpa [Complex.ofReal_mul, mul_assoc, Int.cast, push_cast] using Complex.exp_int_mul_two_pi_mul_I n
      exact hα hα'
    exact abs_pos.mpr hsin
  have hsinle : |Real.sin (Real.pi * ((2 * J + 1 : ℕ) : ℝ) * α)| ≤ 1 := Real.abs_sin_le_one _
  field_simp [hden.ne']
  nlinarith [hsinle]

/-- `|sin(πx)| = |sin(π·fract x)|`. -/
lemma abs_sin_pi_eq_abs_sin_pi_fract (x : ℝ) :
    |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * Int.fract x)| := by
  have hx : x = Int.fract x + (Int.floor x : ℝ) := by
    rw [Int.fract]
    ring
  calc
    |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * (Int.fract x + (Int.floor x : ℝ)))| := by
      conv_lhs => rw [hx]
    _ = |Real.sin (Real.pi * Int.fract x)| := by
      rw [mul_add, Real.sin_add]
      rw [show Real.pi * (Int.floor x : ℝ) = (Int.floor x : ℝ) * Real.pi from by ring]
      rw [Real.sin_int_mul_pi, Real.cos_int_mul_pi]
      rw [mul_zero, add_zero]
      rw [abs_mul]
      rw [show |((-1 : ℝ) ^ Int.floor x)| = 1 from by norm_num]
      ring

/-- `2·dist(x,ℤ) ≤ |sin(πx)|`. -/
lemma abs_sin_ge_two_mul_distToInteger (x : ℝ) :
    2 * distToInteger x ≤ |Real.sin (Real.pi * x)| := by
  rw [distToInteger_eq_min_fract x, abs_sin_pi_eq_abs_sin_pi_fract x]
  by_cases hhalf : Int.fract x ≤ 1 / 2
  · rw [min_eq_left (by linarith [hhalf] : Int.fract x ≤ 1 - Int.fract x)]
    have hf : 0 ≤ Int.fract x := Int.fract_nonneg x
    have hπ : Real.pi * Int.fract x ≤ Real.pi / 2 := by
      nlinarith [hhalf, Real.pi_pos]
    have hsin := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hf) hπ
    -- 2/π·(π·fract) ≤ sin(π·fract), i.e. 2·fract ≤ sin(π·fract)
    have hle : 2 * Int.fract x ≤ Real.sin (Real.pi * Int.fract x) := by
      field_simp [Real.pi_ne_zero] at hsin
      nlinarith [hsin]
    have hnonneg : 0 ≤ Real.sin (Real.pi * Int.fract x) := by
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hf) (by nlinarith [hhalf, Real.pi_pos])
    rw [abs_of_nonneg hnonneg]
    exact hle
  · rw [min_eq_right (by linarith [hhalf] : 1 - Int.fract x ≤ Int.fract x)]
    have hf1 : Int.fract x ≤ 1 := (Int.fract_lt_one x).le
    have hge : 0 ≤ 1 - Int.fract x := sub_nonneg.mpr hf1
    have hhalf' : 1 - Int.fract x ≤ 1 / 2 := by linarith [hhalf]
    have hπ : Real.pi * (1 - Int.fract x) ≤ Real.pi / 2 := by
      nlinarith [hhalf', Real.pi_pos]
    have hsin := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hge) hπ
    have hle : 2 * (1 - Int.fract x) ≤ Real.sin (Real.pi * (1 - Int.fract x)) := by
      field_simp [Real.pi_ne_zero] at hsin
      nlinarith [hsin]
    have hsin_eq : |Real.sin (Real.pi * Int.fract x)| = |Real.sin (Real.pi * (1 - Int.fract x))| := by
      rw [show Real.pi * (1 - Int.fract x) = Real.pi - Real.pi * Int.fract x from by ring]
      rw [Real.sin_pi_sub]
    have hnonneg : 0 ≤ Real.sin (Real.pi * (1 - Int.fract x)) := by
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hge) (by nlinarith [hhalf', Real.pi_pos])
    rw [hsin_eq]
    rw [abs_of_nonneg hnonneg]
    exact hle

/-- `α ∈ 𝔪 ⟹ 1/Q ≤ α ≤ 1 - 1/Q` (integer isolation + dist ≤ α, 1-α). -/
lemma minorArcs_subset_Icc (N : ℕ) :
    minorArcs N ⊆ Set.Icc (1 / paramQ N) (1 - 1 / paramQ N) := by
  intro α hα
  rcases hα with ⟨hα01, hα_not_major⟩
  have hα0 : 0 ≤ α := hα01.1
  have hα1 : α ≤ 1 := hα01.2
  have hdist := integer_isolation N α ⟨hα01, hα_not_major⟩
  have hdmin := distToInteger_eq_min_sub α hα0 hα1
  rw [hdmin] at hdist
  have h1 : 1 / paramQ N ≤ α := by
    have hle : min α (1 - α) ≤ α := min_le_left _ _
    linarith [hdist, hle]
  have h2 : α ≤ 1 - 1 / paramQ N := by
    have hle : min α (1 - α) ≤ 1 - α := min_le_right _ _
    linarith [hdist, hle]
  exact ⟨h1, h2⟩

/-- `∫_{1/Q}^{1/2} 1/min(x,1-x) = log(Q/2)`. -/
lemma integral_inv_left_half (Q : ℝ) (hQ : 2 < Q) :
    ∫ x in (1 / Q)..(1 / 2), (min x (1 - x))⁻¹ = Real.log (Q / 2) := by
  have h1Qpos : 0 < 1 / Q := by positivity
  have hmin : ∀ x ∈ Set.uIcc (1 / Q) (1 / 2), (min x (1 - x))⁻¹ = x⁻¹ := by
    intro x hx
    have hx1 : x ≤ 1 / 2 := by
      rcases (Set.mem_uIcc.mp hx) with h | h
      · exact (Set.mem_Icc.mp h).2
      · have hle : (1 : ℝ) / Q ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith : 0 < Q) (by norm_num : 0 < (2 : ℝ))]
          linarith [hQ]
        have h2 : x ≤ 1 / Q := (Set.mem_Icc.mp h).2
        exact le_trans h2 hle
    have hxle : x ≤ 1 - x := by linarith
    rw [min_eq_left hxle]
  rw [intervalIntegral.integral_congr hmin]
  rw [integral_inv_of_pos h1Qpos (by norm_num : 0 < (1 / 2 : ℝ))]
  rw [show Real.log (1 / 2 / (1 / Q)) = Real.log (Q / 2) from by
    congr 1
    field_simp [ne_of_gt h1Qpos]]

/-- `∫_{1/2}^{1-1/Q} 1/min(x,1-x) = log(Q/2)`. -/
lemma integral_inv_right_half (Q : ℝ) (hQ : 2 < Q) :
    ∫ x in (1 / 2)..(1 - 1 / Q), (min x (1 - x))⁻¹ = Real.log (Q / 2) := by
  have h1Qpos : 0 < 1 / Q := by positivity
  have hQle : (1 : ℝ) / Q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith : 0 < Q) (by norm_num : 0 < (2 : ℝ))]
    linarith [hQ]
  have hmin : ∀ x ∈ Set.uIcc (1 / 2) (1 - 1 / Q), (min x (1 - x))⁻¹ = (1 - x)⁻¹ := by
    intro x hx
    have hx1 : 1 / 2 ≤ x := by
      rcases (Set.mem_uIcc.mp hx) with h | h
      · exact (Set.mem_Icc.mp h).1
      · have hle : (1 : ℝ) / 2 ≤ 1 - 1 / Q := by linarith [hQle]
        have h2 : 1 - 1 / Q ≤ x := (Set.mem_Icc.mp h).1
        exact le_trans hle h2
    have hxle : 1 - x ≤ x := by linarith
    rw [min_eq_right hxle]
  rw [intervalIntegral.integral_congr hmin]
  rw [intervalIntegral.integral_comp_sub_left (fun x => x⁻¹) 1]
  rw [show 1 - (1 - 1 / Q) = 1 / Q from by ring]
  rw [show 1 - (1 / 2 : ℝ) = 1 / 2 from by ring]
  rw [integral_inv_of_pos h1Qpos (by norm_num : 0 < (1 / 2 : ℝ))]
  rw [show Real.log (1 / 2 / (1 / Q)) = Real.log (Q / 2) from by
    congr 1
    field_simp [ne_of_gt h1Qpos]]

/-- `0 ≤ distToInteger α`. -/
lemma distToInteger_nonneg (α : ℝ) : 0 ≤ distToInteger α := by
  unfold distToInteger
  exact le_min (sub_nonneg.mpr (Int.floor_le α)) (sub_nonneg.mpr (Int.le_ceil α))

/-- `∫_𝔪 1/distToInteger ≤ 2·log(Q/2)` (Q > 2). -/
lemma integral_minorArcs_inv_distToInteger_le (N : ℕ) (hQ2 : 2 < paramQ N) :
    ∫ α in minorArcs N, (distToInteger α)⁻¹ ≤ 2 * Real.log (paramQ N / 2) := by
  let Q := paramQ N
  have hQpos : 0 < Q := by dsimp [Q, paramQ, arcScale]; positivity
  have hsub := minorArcs_subset_Icc N
  have h1Qle : (1 : ℝ) / Q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith : 0 < Q) (by norm_num : 0 < (2 : ℝ))]
    linarith [hQ2]
  have hhalfQ : (1 : ℝ) / 2 ≤ 1 - 1 / Q := by linarith [h1Qle]
  have h1Qpos : 0 < 1 / Q := by positivity
  have hmeas : MeasurableSet (minorArcs N) := by unfold minorArcs; exact measurableSet_Icc.diff (majorArcs_measurable N)
  -- ∫_𝔪 1/dist = ∫_𝔪 1/min(α,1-α) (dist = min on [0,1])
  have hdist_min : ∫ α in minorArcs N, (distToInteger α)⁻¹ = ∫ α in minorArcs N, (min α (1 - α))⁻¹ := by
    refine MeasureTheory.setIntegral_congr_fun hmeas ?_
    intro α hα
    rcases hα with ⟨hα01, _⟩
    change (distToInteger α)⁻¹ = (min α (1 - α))⁻¹
    rw [distToInteger_eq_min_sub α hα01.1 hα01.2]
  rw [hdist_min]
  -- ∫_𝔪 1/min ≤ ∫_{Icc(1/Q,1-1/Q)} 1/min
  have hcont : ContinuousOn (fun α => (min α (1 - α))⁻¹) (Set.Icc (1 / Q) (1 - 1 / Q)) := by
    have hmin_ne : ∀ α ∈ Set.Icc (1 / Q) (1 - 1 / Q), min α (1 - α) ≠ 0 := by
      intro α hα
      have hα0 : 0 < α := lt_of_lt_of_le h1Qpos hα.1
      have hα1 : α < 1 := lt_of_le_of_lt hα.2 (by linarith [h1Qpos] : 1 - 1 / Q < 1)
      have hmin_pos : 0 < min α (1 - α) := lt_min hα0 (sub_pos.mpr hα1)
      exact ne_of_gt hmin_pos
    exact (continuous_id.min (continuous_const.sub continuous_id)).continuousOn.inv₀ hmin_ne
  have hmono : ∫ α in minorArcs N, (min α (1 - α))⁻¹ ≤ ∫ α in Set.Icc (1 / Q) (1 - 1 / Q), (min α (1 - α))⁻¹ := by
    refine MeasureTheory.setIntegral_mono_set (hcont.integrableOn_Icc) ?_ ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with α hα
      exact inv_nonneg.mpr (le_min (le_of_lt (lt_of_lt_of_le h1Qpos hα.1)) (sub_nonneg.mpr (le_trans hα.2 (by linarith : 1 - 1 / Q ≤ 1))))
    · exact MeasureTheory.ae_of_all _ (fun α hα => hsub hα)
  -- ∫_{Icc} 1/min = ∫ (1/Q)..(1-1/Q) 1/min = 2·log(Q/2)
  have hIcc : ∫ α in Set.Icc (1 / Q) (1 - 1 / Q), (min α (1 - α))⁻¹ = 2 * Real.log (Q / 2) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (h1Qle.trans hhalfQ)]
    have hint1 : IntervalIntegrable (fun α => (min α (1 - α))⁻¹) MeasureTheory.volume (1 / Q) (1 / 2) := by
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le h1Qle).mpr (hcont.integrableOn_Icc.mono_set (Set.Icc_subset_Icc_right hhalfQ))
    have hint2 : IntervalIntegrable (fun α => (min α (1 - α))⁻¹) MeasureTheory.volume (1 / 2) (1 - 1 / Q) := by
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hhalfQ).mpr (hcont.integrableOn_Icc.mono_set (Set.Icc_subset_Icc_left h1Qle))
    calc
      ∫ α in (1 / Q)..(1 - 1 / Q), (min α (1 - α))⁻¹
          = (∫ α in (1 / Q)..(1 / 2), (min α (1 - α))⁻¹) + (∫ α in (1 / 2)..(1 - 1 / Q), (min α (1 - α))⁻¹) := by
            symm
            exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      _ = Real.log (Q / 2) + Real.log (Q / 2) := by
            rw [integral_inv_left_half Q hQ2, integral_inv_right_half Q hQ2]
      _ = 2 * Real.log (Q / 2) := by ring
  have hle : ∫ α in minorArcs N, (min α (1 - α))⁻¹ ≤ 2 * Real.log (Q / 2) := by
    simpa using hmono.trans hIcc.le
  simpa [Q] using hle

/-- `distToInteger n = 0` (integer). -/
lemma distToInteger_intCast (n : ℤ) : distToInteger (n : ℝ) = 0 := by
  unfold distToInteger
  rw [Int.floor_intCast, Int.ceil_intCast]
  simp

/-- `α ∈ 𝔪 ⟹ e α ≠ 1`. -/
lemma e_ne_one_of_mem_minorArcs (N : ℕ) (α : ℝ) (hα : α ∈ minorArcs N) (hN : 0 < N) : e α ≠ 1 := by
  intro he
  have hdist := integer_isolation N α hα
  have hQpos : 0 < paramQ N := by dsimp [paramQ]; exact arcScale_pos N hN
  have hdistpos : 0 < distToInteger α := lt_of_lt_of_le (one_div_pos.mpr hQpos) hdist
  rw [e] at he
  rw [show (2 * Real.pi * Complex.I * α) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I from by push_cast; ring] at he
  rw [Complex.exp_eq_one_iff] at he
  rcases he with ⟨n, hn⟩
  have hα : α = (n : ℝ) := by
    have hαc : (α : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 from by
        have h2 : (2 : ℝ) ≠ 0 := by exact_mod_cast (by norm_num : (2 : ℕ) ≠ 0)
        exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h2) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      simpa [mul_comm, mul_assoc, mul_left_comm] using hn
    exact Complex.ofReal_injective hαc
  rw [hα] at hdistpos
  rw [distToInteger_intCast n] at hdistpos
  linarith

/-- f continuous on [0,1] → IntegrableOn f (minorArcs N). -/
lemma integrableOn_minorArcs_of_continuousOn {N : ℕ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.IntegrableOn f (minorArcs N) := by
  exact hf.integrableOn_Icc.mono_set (by intro α hα; exact hα.1)

/-- f continuous on [1/Q,1-1/Q] → IntegrableOn f (minorArcs N) (Q > 2). -/
lemma integrableOn_minorArcs_of_continuousOn_Icc {N : ℕ} {f : ℝ → ℝ} (hQ2 : 2 < paramQ N)
    (hf : ContinuousOn f (Set.Icc (1 / paramQ N) (1 - 1 / paramQ N))) :
    MeasureTheory.IntegrableOn f (minorArcs N) := by
  exact hf.integrableOn_Icc.mono_set (minorArcs_subset_Icc N)

/-- dirichletKernel N α is continuous. -/
lemma dirichletKernel_continuous (N : ℕ) : Continuous (fun α => dirichletKernel N α) := by
  unfold dirichletKernel
  exact continuous_finset_sum (Finset.range (2 * N + 1)) (fun k hk =>
    e_differentiable.continuous.comp (continuous_const.mul continuous_id))

section

open MeasureTheory Filter
open scoped FourierTransform Topology

/-- On a measurable set where the reciprocal denominator is integrable, the
Dirichlet-kernel integral is the difference of two Fourier transforms at
frequencies tending to opposite infinities. -/
private theorem localization_dirichlet_integral {s : Set ℝ}
    (hs : MeasurableSet s)
    (hi : IntegrableOn (fun x => (e x - 1)⁻¹) s)
    (hn : ∀ x ∈ s, e x ≠ 1) :
    Tendsto (fun J : ℕ => ∫ x in s, dirichletKernel J x) atTop (𝓝 0) := by
  let h : ℝ → ℂ := fun x => (e x - 1)⁻¹
  let f : ℝ → ℂ := s.indicator h
  have hf (w : ℝ) : 𝓕 f w = ∫ x in s, e (-w * x) * h x := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ s
    · simp only [f, Set.indicator_of_mem hx, smul_eq_mul]
      unfold e
      congr 2
      push_cast
      ring
    · simp [f, hx]
  have hiw (w : ℝ) : IntegrableOn (fun x => e (w * x) * h x) s := by
    refine hi.bdd_mul (c := 1) (e_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun x => (norm_e_eq_one _).le)
  have ht : Tendsto (fun J : ℕ => (J : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hplus : Tendsto (fun J : ℕ => -((J : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ 1 ht)
  have h₁ := (Real.zero_at_infty_fourier f).comp (hplus.mono_right atBot_le_cocompact)
  have h₂ := (Real.zero_at_infty_fourier f).comp (ht.mono_right atTop_le_cocompact)
  have hlim := h₁.sub h₂
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards with J
  change 𝓕 f (-((J : ℝ) + 1)) - 𝓕 f (J : ℝ) = _
  rw [hf, hf, neg_neg, ← integral_sub (hiw _) (hiw _)]
  apply setIntegral_congr_fun hs
  intro x hx
  rw [dirichletKernel_geom J x (hn x hx), mul_sub, mul_one, e_add]
  have heq : -(J : ℝ) * x + ((2 * J + 1 : ℕ) : ℝ) * x = ((J : ℝ) + 1) * x := by
    push_cast
    ring
  rw [heq]
  simp only [h, div_eq_mul_inv, sub_mul]

/-- The symmetric sums of the minor-arc coefficients tend to zero.
For fixed positive N the arcs lie strictly inside (0,1), so division by
the denominator of the geometric sum preserves integrability. -/
theorem kappa_zero_moment_regularized (N : ℕ) (hN : 0 < N) :
    Filter.Tendsto (fun J : ℕ => symPartialSum J (fun k => kappa N k))
      Filter.atTop (nhds 0) := by
  have hQ : 0 < paramQ N := arcScale_pos N hN
  have hδ : 0 < 1 / paramQ N := one_div_pos.mpr hQ
  have hden : ∀ x ∈ Set.Icc (1 / paramQ N) (1 - 1 / paramQ N),
      e x - 1 ≠ 0 := by
    intro x hx
    have hx₀ : 0 < x := lt_of_lt_of_le hδ hx.1
    have hx₁ : x < 1 := lt_of_le_of_lt hx.2 (by linarith)
    have hsin : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx₀)
        (by simpa using mul_lt_mul_of_pos_left hx₁ Real.pi_pos)
    apply norm_pos_iff.mp
    rw [norm_sub_rev, abs_one_sub_e]
    exact mul_pos (by norm_num) (abs_pos.mpr hsin.ne')
  have hcont : ContinuousOn (fun x => (e x - 1)⁻¹)
      (Set.Icc (1 / paramQ N) (1 - 1 / paramQ N)) :=
    (e_differentiable.continuous.sub continuous_const).continuousOn.inv₀ hden
  have hi : MeasureTheory.IntegrableOn (fun x => (e x - 1)⁻¹) (minorArcs N) :=
    hcont.integrableOn_Icc.mono_set (minorArcs_subset_Icc N)
  have hs : MeasurableSet (minorArcs N) :=
    measurableSet_Icc.diff (majorArcs_measurable N)
  have hlim := localization_dirichlet_integral hs hi
    (fun x hx => e_ne_one_of_mem_minorArcs N x hx hN)
  have hre : Filter.Tendsto (fun J : ℕ => (∫ x in minorArcs N, dirichletKernel J x).re)
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Filter.Tendsto.comp Complex.continuous_re.continuousAt hlim)
  refine hre.congr' (Filter.Eventually.of_forall ?_)
  intro J
  have hint : MeasureTheory.IntegrableOn (dirichletKernel J) (minorArcs N) :=
    ((dirichletKernel_continuous J).continuousOn.integrableOn_Icc :
      MeasureTheory.IntegrableOn (dirichletKernel J) (Set.Icc (0 : ℝ) 1)).mono_set
        Set.sdiff_subset
  exact (integral_re hint).symm.trans (symPartialSum_kappa_eq_dirichlet_integral N J).symm

end

/-- `|z.re| ≤ ‖z‖`. -/
lemma Complex_abs_re_le_abs (z : ℂ) : |z.re| ≤ ‖z‖ := by
  nlinarith [Complex.re_sq_le_normSq z, Complex.normSq_eq_norm_sq z, sq_abs (z.re), sq_nonneg (z.re), norm_nonneg z]

/-- |∑_{|k|≤J} κ(k)| ≤ 2·log(Q/2) (Q > 2). -/
lemma kappa_symPartialSum_le_log_general (N J : ℕ) (hQ2 : 2 < paramQ N) (hN : 0 < N) :
    |symPartialSum J (fun k => kappa N k)| ≤ 2 * Real.log (paramQ N / 2) := by
  rw [symPartialSum_kappa_eq_dirichlet_integral N J]
  have hmeas : MeasurableSet (minorArcs N) := by unfold minorArcs; exact measurableSet_Icc.diff (majorArcs_measurable N)
  have hcont : Continuous (fun α => dirichletKernel J α) := dirichletKernel_continuous J
  have hQpos : 0 < paramQ N := by dsimp [paramQ]; exact arcScale_pos N hN
  have h1Qpos : 0 < (1 : ℝ) / paramQ N := one_div_pos.mpr hQpos
  have hfi_re : MeasureTheory.IntegrableOn (fun α => (dirichletKernel J α).re) (minorArcs N) := by
    apply integrableOn_minorArcs_of_continuousOn
    exact (Complex.continuous_re.comp hcont).continuousOn
  have hfi_absre : MeasureTheory.IntegrableOn (fun α => |(dirichletKernel J α).re|) (minorArcs N) := by
    apply integrableOn_minorArcs_of_continuousOn
    exact ((Complex.continuous_re.comp hcont).abs).continuousOn
  have hfi_norm : MeasureTheory.IntegrableOn (fun α => ‖dirichletKernel J α‖) (minorArcs N) := by
    apply integrableOn_minorArcs_of_continuousOn
    exact (hcont.norm).continuousOn
  have hdist_cont : Continuous (fun α : ℝ => min α ((1 : ℝ) - α)) :=
    continuous_id.min (continuous_const.sub continuous_id)
  have hsin_ne : ∀ α ∈ Set.Icc ((1 : ℝ) / paramQ N) (1 - (1 : ℝ) / paramQ N), |Real.sin (Real.pi * α)| ≠ 0 := by
    intro α hα
    have hdist_ge : (1 : ℝ) / paramQ N ≤ distToInteger α := by
      rw [distToInteger_eq_min_sub α (le_trans h1Qpos.le hα.1) (le_trans hα.2 (by linarith : 1 - (1 : ℝ) / paramQ N ≤ 1))]
      exact le_min hα.1 (by linarith [hα.2] : (1 : ℝ) / paramQ N ≤ 1 - α)
    have hsin_pos : 0 < |Real.sin (Real.pi * α)| := lt_of_lt_of_le (mul_pos (by norm_num : 0 < (2 : ℝ)) (lt_of_lt_of_le h1Qpos hdist_ge)) (abs_sin_ge_two_mul_distToInteger α)
    exact ne_of_gt hsin_pos
  have hsin_cont : ContinuousOn (fun α => (|Real.sin (Real.pi * α)|)⁻¹) (Set.Icc ((1 : ℝ) / paramQ N) (1 - (1 : ℝ) / paramQ N)) := by
    exact (continuous_abs.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn.inv₀ hsin_ne
  have hfi_sin : MeasureTheory.IntegrableOn (fun α => (|Real.sin (Real.pi * α)|)⁻¹) (minorArcs N) := by
    apply integrableOn_minorArcs_of_continuousOn_Icc hQ2
    exact hsin_cont
  have hdist2_cont : ContinuousOn (fun α => (2 * min α (1 - α))⁻¹) (Set.Icc ((1 : ℝ) / paramQ N) (1 - (1 : ℝ) / paramQ N)) := by
    have hne : ∀ α ∈ Set.Icc ((1 : ℝ) / paramQ N) (1 - (1 : ℝ) / paramQ N), 2 * min α (1 - α) ≠ 0 := by
      intro α hα
      have hmin_pos : 0 < min α (1 - α) := lt_min (lt_of_lt_of_le h1Qpos hα.1) (sub_pos.mpr (lt_of_le_of_lt hα.2 (by linarith : 1 - (1 : ℝ) / paramQ N < 1)))
      exact ne_of_gt (mul_pos (by norm_num : 0 < (2 : ℝ)) hmin_pos)
    have hcont2 : Continuous (fun α => (2 : ℝ) * min α (1 - α)) := hdist_cont.const_mul (2 : ℝ)
    exact hcont2.continuousOn.inv₀ hne
  have hfi_dist : MeasureTheory.IntegrableOn (fun α => (2 * distToInteger α)⁻¹) (minorArcs N) := by
    apply integrableOn_minorArcs_of_continuousOn_Icc hQ2
    exact hdist2_cont.congr (fun α hα => by
      rw [distToInteger_eq_min_sub α (le_trans h1Qpos.le hα.1) (le_trans hα.2 (by linarith : 1 - (1 : ℝ) / paramQ N ≤ 1))])
  have hdistinv_cont : ContinuousOn (fun α => (min α (1 - α))⁻¹) (Set.Icc ((1 : ℝ) / paramQ N) (1 - (1 : ℝ) / paramQ N)) := by
    have hne : ∀ α ∈ Set.Icc ((1 : ℝ) / paramQ N) (1 - (1 : ℝ) / paramQ N), min α (1 - α) ≠ 0 := by
      intro α hα
      have hmin_pos : 0 < min α (1 - α) := lt_min (lt_of_lt_of_le h1Qpos hα.1) (sub_pos.mpr (lt_of_le_of_lt hα.2 (by linarith : 1 - (1 : ℝ) / paramQ N < 1)))
      exact ne_of_gt hmin_pos
    exact hdist_cont.continuousOn.inv₀ hne
  have hfi_distinv : MeasureTheory.IntegrableOn (fun α => (distToInteger α)⁻¹) (minorArcs N) := by
    apply integrableOn_minorArcs_of_continuousOn_Icc hQ2
    exact hdistinv_cont.congr (fun α hα => by
      rw [distToInteger_eq_min_sub α (le_trans h1Qpos.le hα.1) (le_trans hα.2 (by linarith : 1 - (1 : ℝ) / paramQ N ≤ 1))])
  have h1 : |∫ α in minorArcs N, (dirichletKernel J α).re| ≤ ∫ α in minorArcs N, |(dirichletKernel J α).re| := by
    simpa using MeasureTheory.norm_integral_le_integral_norm (fun α => (dirichletKernel J α).re)
  have h2 : ∫ α in minorArcs N, |(dirichletKernel J α).re| ≤ ∫ α in minorArcs N, ‖dirichletKernel J α‖ := by
    exact MeasureTheory.setIntegral_mono_on (s := minorArcs N) hfi_absre hfi_norm hmeas (fun α _ => Complex_abs_re_le_abs _)
  have h3 : ∫ α in minorArcs N, ‖dirichletKernel J α‖ ≤ ∫ α in minorArcs N, (|Real.sin (Real.pi * α)|)⁻¹ := by
    exact MeasureTheory.setIntegral_mono_on (s := minorArcs N) hfi_norm hfi_sin hmeas (fun α hα => by
      simpa [one_div] using dirichletKernel_abs_le J α (e_ne_one_of_mem_minorArcs N α hα hN))
  have h4 : ∫ α in minorArcs N, (|Real.sin (Real.pi * α)|)⁻¹ ≤ ∫ α in minorArcs N, (2 * distToInteger α)⁻¹ := by
    exact MeasureTheory.setIntegral_mono_on (s := minorArcs N) hfi_sin hfi_dist hmeas (fun α hα => by
      have hdist := integer_isolation N α hα
      have hdistpos : 0 < distToInteger α := lt_of_lt_of_le (one_div_pos.mpr hQpos) hdist
      have hsin_pos : 0 < |Real.sin (Real.pi * α)| := lt_of_lt_of_le (mul_pos (by norm_num : 0 < (2 : ℝ)) hdistpos) (abs_sin_ge_two_mul_distToInteger α)
      exact (inv_le_inv₀ hsin_pos (mul_pos (by norm_num : 0 < (2 : ℝ)) hdistpos)).mpr (abs_sin_ge_two_mul_distToInteger α))
  have h5 : ∫ α in minorArcs N, (2 * distToInteger α)⁻¹ ≤ ∫ α in minorArcs N, (distToInteger α)⁻¹ := by
    exact MeasureTheory.setIntegral_mono_on (s := minorArcs N) hfi_dist hfi_distinv hmeas (fun α hα => by
      have hdist := integer_isolation N α hα
      have hdistpos : 0 < distToInteger α := lt_of_lt_of_le (one_div_pos.mpr hQpos) hdist
      exact (inv_le_inv₀ (mul_pos (by norm_num : 0 < (2 : ℝ)) hdistpos) hdistpos).mpr (by nlinarith : distToInteger α ≤ 2 * distToInteger α))
  have h6 : ∫ α in minorArcs N, (distToInteger α)⁻¹ ≤ 2 * Real.log (paramQ N / 2) := integral_minorArcs_inv_distToInteger_le N hQ2
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

theorem kappa_smooth_cancellation (N : ℕ) (hN : 0 < N) :
    BigO (fun x : ℝ => |symPartialSum (Nat.floor x) (fun k => kappa N k)|)
         (fun x : ℝ => paramP N * (Real.log (N : ℝ)) ^ 2) := by
  by_cases hQ2 : 2 < paramQ N
  · have hQpos : 0 < paramQ N := by dsimp [paramQ]; exact arcScale_pos N hN
    have hQleN : paramQ N ≤ (N : ℝ) := by
      dsimp [paramQ, arcScale]
      exact div_le_self (Nat.cast_nonneg N) (paramP_ge_one N)
    have hN3 : 3 ≤ N := by
      have h2ltN : (2 : ℝ) < (N : ℝ) := lt_of_lt_of_le hQ2 hQleN
      have h2ltNnat : 2 < N := by exact_mod_cast h2ltN
      omega
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show (1 : ℕ) < N by omega) : (1 : ℝ) < (N : ℝ))
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := le_of_lt hlogN_pos
    have h23 : (2 : ℝ) / 3 ≤ Real.log 3 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (3 : ℝ))
      rw [show 1 - (3 : ℝ)⁻¹ = (2 : ℝ) / 3 by norm_num] at h
      exact h
    have hlog3_le : Real.log 3 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : 0 < (3 : ℝ)) (by exact_mod_cast hN3 : (3 : ℝ) ≤ (N : ℝ))
    have hlog1 : Real.log (paramQ N / 2) ≤ Real.log (paramQ N) :=
      Real.log_le_log (by positivity : 0 < paramQ N / 2) (div_le_self hQpos.le (by norm_num : (1 : ℝ) ≤ 2))
    have hlog2 : Real.log (paramQ N) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hQpos hQleN
    have hmain_le : 2 * Real.log (paramQ N / 2) ≤ 3 * (paramP N * (Real.log (N : ℝ)) ^ 2) := by
      have h1 : (2 : ℝ) / 3 ≤ paramP N * Real.log (N : ℝ) := by
        calc
          (2 : ℝ) / 3 ≤ Real.log 3 := h23
          _ ≤ Real.log (N : ℝ) := hlog3_le
          _ = (1 : ℝ) * Real.log (N : ℝ) := by ring
          _ ≤ paramP N * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right (paramP_ge_one N) hlogN_nonneg
      have h2 : (2 : ℝ) ≤ 3 * (paramP N * Real.log (N : ℝ)) := by nlinarith [h1]
      have h3 : 2 * Real.log (N : ℝ) ≤ 3 * (paramP N * (Real.log (N : ℝ)) ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left h2 hlogN_nonneg
        nlinarith [hm]
      have h4 : 2 * Real.log (paramQ N / 2) ≤ 2 * Real.log (N : ℝ) := by
        nlinarith [hlog1, hlog2]
      nlinarith [h3, h4]
    have hg_nonneg : 0 ≤ paramP N * (Real.log (N : ℝ)) ^ 2 := by
      exact mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (paramP_ge_one N)) (sq_nonneg (Real.log (N : ℝ)))
    refine ⟨3, 0, by norm_num, ?_⟩
    intro x hx
    have hf_bound : |symPartialSum (Nat.floor x) (fun k => kappa N k)| ≤ 3 * |paramP N * (Real.log (N : ℝ)) ^ 2| := by
      calc
        |symPartialSum (Nat.floor x) (fun k => kappa N k)| ≤ 2 * Real.log (paramQ N / 2) :=
            kappa_symPartialSum_le_log_general N (Nat.floor x) hQ2 hN
        _ ≤ 3 * (paramP N * (Real.log (N : ℝ)) ^ 2) := hmain_le
        _ = 3 * |paramP N * (Real.log (N : ℝ)) ^ 2| := by rw [abs_of_nonneg hg_nonneg]
    simpa [abs_abs] using hf_bound
  · have hQpos : 0 < paramQ N := by dsimp [paramQ]; exact arcScale_pos N hN
    have hQle2 : paramQ N ≤ 2 := le_of_not_gt hQ2
    have h1Qge : (1 : ℝ) / 2 ≤ (1 : ℝ) / paramQ N := by
      simpa [one_div] using ((inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hQpos).mpr hQle2)
    have hvol : MeasureTheory.volume (minorArcs N) = 0 := by
      have hsub := minorArcs_subset_Icc N
      have hIcc : MeasureTheory.volume (Set.Icc ((1 : ℝ) / paramQ N) (1 - (1 : ℝ) / paramQ N)) = 0 := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_of_nonpos (by nlinarith [h1Qge] : (1 - (1 : ℝ) / paramQ N) - (1 : ℝ) / paramQ N ≤ 0)
      exact MeasureTheory.measure_mono_null hsub hIcc
    have hkappa_eq_zero : ∀ k : ℤ, kappa N k = 0 := by
      intro k
      unfold kappa
      exact MeasureTheory.setIntegral_measure_zero (fun α : ℝ => (e ((k : ℝ) * α)).re) hvol
    have hsym_zero : ∀ J : ℕ, symPartialSum J (fun k => kappa N k) = 0 := by
      intro J
      unfold symPartialSum
      simp [hkappa_eq_zero]
    refine ⟨1, 0, by norm_num, ?_⟩
    intro x hx
    have hf : |symPartialSum (Nat.floor x) (fun k => kappa N k)| = 0 := by
      rw [hsym_zero (Nat.floor x)]
      norm_num
    simp [abs_abs, hf]
    positivity

/-- Per-term Fourier identity: `(Λ(n)e(αn))(ρ_p e(αp)) e(-Nα) = Λ(n)ρ_p e((n+p-N)α)`. -/
lemma F_E1_term (N : ℕ) (α : ℝ) (n p : ℕ) :
    ((vonMangoldt n : ℂ) * e (α * (n : ℝ))) * ((weight N p : ℂ) * e (α * (p : ℝ))) * e (-(N : ℝ) * α) =
      (vonMangoldt n : ℂ) * (weight N p : ℂ) * e (((n + p : ℕ) : ℝ) * α - (N : ℝ) * α) := by
  calc
    ((vonMangoldt n : ℂ) * e (α * (n : ℝ))) * ((weight N p : ℂ) * e (α * (p : ℝ))) * e (-(N : ℝ) * α)
        = (vonMangoldt n : ℂ) * (weight N p : ℂ) * (e (α * (n : ℝ)) * e (α * (p : ℝ))) * e (-(N : ℝ) * α) := by ring
    _ = (vonMangoldt n : ℂ) * (weight N p : ℂ) * e (α * (n : ℝ) + α * (p : ℝ)) * e (-(N : ℝ) * α) := by rw [e_add]
    _ = (vonMangoldt n : ℂ) * (weight N p : ℂ) * (e (α * (n : ℝ) + α * (p : ℝ)) * e (-(N : ℝ) * α)) := by rw [mul_assoc]
    _ = (vonMangoldt n : ℂ) * (weight N p : ℂ) * e (α * (n : ℝ) + α * (p : ℝ) - (N : ℝ) * α) := by
        rw [e_add]
        ring_nf
    _ = (vonMangoldt n : ℂ) * (weight N p : ℂ) * e (((n + p : ℕ) : ℝ) * α - (N : ℝ) * α) := by
        apply congr_arg (fun z : ℝ => (vonMangoldt n : ℂ) * (weight N p : ℂ) * e z)
        rw [Nat.cast_add]
        ring

/-- Fourier expansion (un-reindexed): `F·E1·e(-Nα) = ∑_{n,p} Λ(n)ρ_p e((n+p-N)α)`. -/
lemma F_E1_spectral_simple (N : ℕ) (α : ℝ) :
    F N α * E1 N α * e (-(N : ℝ) * α) =
      ∑ n ∈ Finset.range (N + 1), ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime),
        (vonMangoldt n : ℂ) * (weight N p : ℂ) * e (((n + p : ℕ) : ℝ) * α - (N : ℝ) * α) := by
  unfold F E1
  rw [Finset.sum_mul_sum]
  simp_rw [Finset.sum_mul]
  simp_rw [F_E1_term N α]

/-- `V_m = ∫_𝔪 F·(E1-E2)·e(-Nα)`. -/
lemma Vmin_unfold (N : ℕ) :
    Vmin (majorArcs N) N = minorArcIntegral (majorArcs N) (fun α => F N α * (E1 N α - E2 N α) * e (-(N : ℝ) * α)) := by
  simp [Vmin, ES]





/-! ## Trigonometric-sum telescoping (basis of the boundary sums in `kappa_even_moment_bound`) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

lemma two_sin_half_mul_sin (k : ℝ) (θ : ℝ) :
    2 * Real.sin (θ/2) * Real.sin (k*θ)
      = Real.cos ((k - 1/2)*θ) - Real.cos ((k + 1/2)*θ) := by
  rw [Real.cos_sub_cos]
  have h1 : ((k - 1/2)*θ + (k + 1/2)*θ) / 2 = k*θ := by ring
  have h2 : ((k - 1/2)*θ - (k + 1/2)*θ) / 2 = -θ/2 := by ring
  rw [h1, h2, show -θ/2 = -(θ/2) from by ring, Real.sin_neg]
  ring

lemma sum_sin_telescope (M : ℕ) (θ : ℝ) (hθ : Real.sin (θ/2) ≠ 0) :
    ∑ k ∈ Finset.range M, Real.sin (((k:ℝ)+1)*θ)
      = (Real.cos (θ/2) - Real.cos (((M:ℝ)+1/2)*θ)) / (2 * Real.sin (θ/2)) := by
  have hsum2 : ∑ x ∈ Finset.range M,
      (Real.cos (((x:ℝ) + 1/2)*θ) - Real.cos (((x:ℝ) + 3/2)*θ))
      = Real.cos (θ/2) - Real.cos (((M:ℝ) + 1/2)*θ) := by
    induction M with
    | zero =>
        simp only [Finset.sum_range_zero]
        ring
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hcast : ((↑(n+1) : ℝ) + 1/2) = ((n:ℝ) + 1/2) + 1 := by push_cast; ring
        rw [hcast]
        ring
  have hterm : ∀ k ∈ Finset.range M,
      2 * Real.sin (θ/2) * Real.sin (((k:ℝ)+1)*θ)
        = Real.cos (((k:ℝ)+1/2)*θ) - Real.cos (((k:ℝ)+3/2)*θ) := by
    intro k hk
    have h := two_sin_half_mul_sin ((k:ℝ)+1) θ
    rw [h]
    congr 1 <;> ring
  have hsum : 2 * Real.sin (θ/2) * (∑ k ∈ Finset.range M, Real.sin (((k:ℝ)+1)*θ))
      = Real.cos (θ/2) - Real.cos (((M:ℝ)+1/2)*θ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, hsum2]
  field_simp
  rw [show θ * (2 * (M:ℝ) + 1) / 2 = ((M:ℝ) + 1/2) * θ from by ring]
  linarith [hsum]

end


/-! ## Original (17.6): Abel summation bound for Prop 17.5 Step 1 (first step of Lemma 17.3a) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

lemma abel_pow_sin_core (L j : ℕ) (β : ℝ) (hj : 1 ≤ j)
    (hβ0 : 0 < β) (hβ2 : β < 2 * Real.pi) :
    |∑ ℓ ∈ Finset.range L, ((ℓ:ℝ)+1)^(j-1) * Real.sin (((ℓ:ℝ)+1)*β)|
      ≤ 2 * (L:ℝ)^(j-1) / |Real.sin (β/2)| := by
  set f : ℕ → ℝ := fun i => ((i:ℝ)+1)^(j-1) with hf
  set g : ℕ → ℝ := fun i => Real.sin (((i:ℝ)+1)*β) with hg
  set P : ℕ → ℝ := fun m => ∑ i ∈ Finset.range m, g i with hPdef
  have hPbound : ∀ m, |P m| ≤ 1 / |Real.sin (β/2)| := by
    intro m
    simp only [hPdef, hg]
    simpa [Nat.cast_add, Nat.cast_one] using abs_sum_sin_le m β hβ0 hβ2
  have hβhalf : 0 < β/2 ∧ β/2 < Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hspos : 0 < |Real.sin (β/2)| :=
    abs_pos.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hβhalf.1 hβhalf.2))
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
    positivity
  have habel := Finset.sum_range_by_parts (f := f) (g := g) (n := L)
  have habel' : ∑ i ∈ Finset.range L, f i * g i
      = f (L-1) * P L - ∑ i ∈ Finset.range (L-1), (f (i+1) - f i) * P (i+1) := by
    have h := habel
    simp only [smul_eq_mul, hPdef] at h ⊢
    exact h
  have hfmono : ∀ i : ℕ, f i ≤ f (i+1) := by
    intro i
    simp only [hf]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) (j-1)
  have hfLm : f (L-1) = (L:ℝ)^(j-1) := by
    simp only [hf]
    have hcast : ((L-1:ℕ):ℝ) = (L:ℝ) - 1 := by
      push_cast [Nat.cast_sub (show 1 ≤ L from hL)]
      ring
    rw [hcast]; ring_nf
  have hf0 : f 0 = 1 := by simp [hf]
  have hfLm_abs : |f (L-1)| = (L:ℝ)^(j-1) := by
    rw [hfLm, abs_of_nonneg (by positivity)]
  have hsum_tel : ∑ i ∈ Finset.range (L-1), (f (i+1) - f i) = f (L-1) - f 0 :=
    Finset.sum_range_sub f (L-1)
  have hsum_le : ∑ i ∈ Finset.range (L-1), |f (i+1) - f i| ≤ (L:ℝ)^(j-1) := by
    have habs : ∀ i : ℕ, |f (i+1) - f i| = f (i+1) - f i := by
      intro i; rw [abs_of_nonneg (by linarith [hfmono i])]
    rw [Finset.sum_congr rfl (fun i _ => habs i), hsum_tel, hfLm, hf0]
    linarith
  have hgoal : |∑ i ∈ Finset.range L, f i * g i| ≤ 2 * (L:ℝ)^(j-1) / |Real.sin (β/2)| := by
    rw [habel']
    have h1 : |f (L-1) * P L| ≤ (L:ℝ)^(j-1) * (1/|Real.sin (β/2)|) := by
      rw [abs_mul, hfLm_abs]
      exact mul_le_mul (le_refl _) (hPbound L) (abs_nonneg _) (by positivity)
    have h2 : |∑ i ∈ Finset.range (L-1), (f (i+1) - f i) * P (i+1)|
        ≤ (L:ℝ)^(j-1) * (1/|Real.sin (β/2)|) := by
      calc |∑ i ∈ Finset.range (L-1), (f (i+1) - f i) * P (i+1)|
          ≤ ∑ i ∈ Finset.range (L-1), |(f (i+1) - f i) * P (i+1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (L-1), |f (i+1) - f i| * (1/|Real.sin (β/2)|) := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hPbound (i+1)) (abs_nonneg _)
        _ = (∑ i ∈ Finset.range (L-1), |f (i+1) - f i|) * (1/|Real.sin (β/2)|) := by
            rw [Finset.sum_mul]
        _ ≤ (L:ℝ)^(j-1) * (1/|Real.sin (β/2)|) :=
            mul_le_mul_of_nonneg_right hsum_le (by positivity)
    calc |f (L-1) * P L - ∑ i ∈ Finset.range (L-1), (f (i+1) - f i) * P (i+1)|
        ≤ |f (L-1) * P L| + |∑ i ∈ Finset.range (L-1), (f (i+1) - f i) * P (i+1)| := abs_sub _ _
      _ ≤ (L:ℝ)^(j-1) * (1/|Real.sin (β/2)|) + (L:ℝ)^(j-1) * (1/|Real.sin (β/2)|) := add_le_add h1 h2
      _ = 2 * (L:ℝ)^(j-1) / |Real.sin (β/2)| := by
          ring
  exact hgoal

end


/-! ## Original (17.7): Abel summation identity for the Mertens weighted sum (Lemma 17.3a Step 2) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- `mertensM k = Σ_{j≤k} μ(j)`. -/
lemma mertensM_nat (k : ℕ) : mertensM (k:ℝ) = ∑ j ∈ Finset.range (k+1), moebius j := by
  unfold mertensM
  rw [Nat.floor_natCast]

/-- Abel summation identity of the original (17.7): `Σ_{m≤M} m·μ(m) = M·M(M) − Σ_{k<M} M(k)`. -/
lemma moebius_mul_abel (M : ℕ) :
    ∑ m ∈ Finset.range (M+1), (m:ℝ) * moebius m
      = (M:ℝ) * mertensM (M:ℝ) - ∑ k ∈ Finset.range M, mertensM (k:ℝ) := by
  have h := Finset.sum_range_by_parts (f := fun i : ℕ => (i:ℝ))
    (g := fun i : ℕ => moebius i) (n := M+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at h
  rw [h]
  have h2 : ∀ i : ℕ, ((i+1:ℕ):ℝ) - (i:ℝ) = 1 := by intro i; push_cast; ring
  simp only [h2, one_mul]
  rw [mertensM_nat M]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mertensM_nat k]

end


/-! ## Extracted form of the original Theorem 3.18 (the Mertens bound needed for Lemma 17.3a Step 2) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- Extracted form of the original Theorem 3.18 (effective Mertens bound): `|M(x)| ≤ C·x·e^{−c√log x}`. -/
lemma mertens_bigo_extract :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      |mertensM x| ≤ C * |x * Real.exp (-c * Real.sqrt (Real.log x))| := by
  obtain ⟨c, hc, h1, h2, h3⟩ := pnt_effective
  obtain ⟨C, x₀, hC, hB⟩ := h3
  refine ⟨c, C, max x₀ 1, hc, hC, le_max_right _ _, fun x hx => hB x (le_trans (le_max_left _ _) hx)⟩

end


/-! ## Prerequisites for (17.7): √log M → ∞ and M·e^{−(c/2)√log M} → ∞ -/

open scoped BigOperators
open Complex Classical MeasureTheory Filter

noncomputable section

/-- `√(log M) → ∞`. -/
lemma sqrt_log_tendsto :
    Filter.Tendsto (fun M : ℕ => Real.sqrt (Real.log (M:ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- For every `c > 0`, `M·e^{−(c/2)√log M} → ∞` (hence eventually ≥ 1). -/
lemma mul_exp_neg_sqrt_log_tendsto (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun M : ℕ => (M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))))
      Filter.atTop Filter.atTop := by
  -- eventually (c/2)√log M ≤ (1/2)log M, hence e^{−(c/2)√log M} ≥ M^{-1/2}
  have hev : ∀ᶠ M : ℕ in atTop, (c/2) * Real.sqrt (Real.log (M:ℝ)) ≤ Real.log (M:ℝ) / 2 := by
    have h1 : ∀ᶠ M : ℕ in atTop, (c:ℝ) ≤ Real.sqrt (Real.log (M:ℝ)) :=
      sqrt_log_tendsto.eventually_ge_atTop c
    filter_upwards [h1] with M hM
    have hpos : 0 < Real.sqrt (Real.log (M:ℝ)) := lt_of_lt_of_le hc hM
    have hlog0 : 0 ≤ Real.log (M:ℝ) := (Real.sqrt_pos.mp hpos).le
    have : 0 ≤ Real.log (M:ℝ) := hlog0
    have hsq : Real.sqrt (Real.log (M:ℝ)) * Real.sqrt (Real.log (M:ℝ)) = Real.log (M:ℝ) :=
      Real.mul_self_sqrt this
    nlinarith [hM, hsq, Real.sqrt_nonneg (Real.log (M:ℝ)), hc]
  have hmain : ∀ᶠ M : ℕ in atTop,
      Real.sqrt (M:ℝ) ≤ (M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
    filter_upwards [hev, eventually_ge_atTop 2] with M hM hM2
    have hMpos : (0:ℝ) < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlogpos : 0 < Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast hM2)
    have hloghalf : Real.log (M:ℝ) / 2 = Real.log (Real.sqrt (M:ℝ)) := by
      rw [Real.log_sqrt hMpos.le]
    have hexp : Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) ≥ Real.exp (-(Real.log (M:ℝ)/2)) := by
      apply Real.exp_le_exp.mpr
      linarith [hM]
    have h2 : Real.exp (-(Real.log (M:ℝ)/2)) = 1/Real.sqrt (M:ℝ) := by
      rw [hloghalf, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr hMpos)]
      ring
    have h3 : Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) ≥ 1/Real.sqrt (M:ℝ) := by
      rw [← h2]; exact hexp
    calc Real.sqrt (M:ℝ) = (M:ℝ) * (1/Real.sqrt (M:ℝ)) := by
          field_simp
          rw [Real.sq_sqrt hMpos.le]
        _ ≤ (M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
            apply mul_le_mul_of_nonneg_left h3 hMpos.le
  exact tendsto_atTop_mono' atTop hmain (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end


/-! ## Prerequisite for (17.7): crude bound for the Mertens function -/

open scoped BigOperators
open Complex Classical MeasureTheory Filter

noncomputable section

/-- `|M(k)| ≤ k + 1` (since Σ|μ| ≤ k+1). -/
lemma mertensM_abs_le (k : ℕ) : |mertensM (k:ℝ)| ≤ (k:ℝ) + 1 := by
  rw [mertensM_nat k]
  calc |∑ j ∈ Finset.range (k+1), moebius j| ≤ ∑ j ∈ Finset.range (k+1), |moebius j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range (k+1), (1:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact moebius_abs_le_one j
    _ = (k:ℝ) + 1 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring

end


/-! ## Boundary-dominance analysis for Lemma 17.3a: closed form of Σ m·sin(mθ) -/

open scoped BigOperators
open Complex Classical MeasureTheory Filter

noncomputable section

/-- `4 sin²(θ/2) = 2 − 2cos θ`. -/
lemma four_sin_sq_half (θ : ℝ) : 4 * Real.sin (θ/2)^2 = 2 - 2 * Real.cos θ := by
  have h2 : Real.cos (θ/2)^2 = 1 - Real.sin (θ/2)^2 := by
    have := Real.sin_sq_add_cos_sq (θ/2); linarith
  have h1 : Real.cos θ = Real.cos (θ/2)^2 - Real.sin (θ/2)^2 := by
    have h := Real.cos_two_mul' (θ/2)
    rw [show 2 * (θ/2) = θ from by ring] at h
    exact h
  linarith

/-- Closed form of `Σ_{m≤L} m·sin(mθ)` (division-free form; basis of the boundary-dominance analysis). -/
lemma sum_mul_sin_abel (L : ℕ) (θ : ℝ) :
    (∑ m ∈ Finset.range L, (((m:ℝ)+1) * Real.sin (((m:ℝ)+1)*θ))) * (4 * Real.sin (θ/2)^2)
      = ((L:ℝ)+1) * Real.sin ((L:ℝ)*θ) - (L:ℝ) * Real.sin (((L:ℝ)+1)*θ) := by
  induction L with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      have hkey : Real.sin ((↑n + 1 + 1) * θ) + Real.sin ((↑n:ℝ) * θ)
          = 2 * Real.sin ((↑n + 1) * θ) * Real.cos θ := by
        have h1 : ((↑n:ℝ) + 1 + 1) * θ = ((↑n:ℝ) + 1) * θ + θ := by ring
        have h2 : ((↑n:ℝ)) * θ = ((↑n:ℝ) + 1) * θ - θ := by ring
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        ring
      rw [four_sin_sq_half]
      nlinarith [hkey]

/-- Division form: `Σ_{m≤L} m·sin(mθ) = ((L+1)sin(Lθ) − L sin((L+1)θ)) / (4 sin²(θ/2))`. -/
lemma sum_mul_sin_closed (L : ℕ) (θ : ℝ) (hθ : Real.sin (θ/2) ≠ 0) :
    ∑ m ∈ Finset.range L, (((m:ℝ)+1) * Real.sin (((m:ℝ)+1)*θ))
      = (((L:ℝ)+1) * Real.sin ((L:ℝ)*θ) - (L:ℝ) * Real.sin (((L:ℝ)+1)*θ))
          / (4 * Real.sin (θ/2)^2) := by
  have hK : (4 * Real.sin (θ/2)^2) ≠ 0 := by
    have : Real.sin (θ/2)^2 ≠ 0 := pow_ne_zero 2 hθ
    positivity
  rw [eq_div_iff hK]
  exact sum_mul_sin_abel L θ

end


/-! ## Signed-phase analysis for Lemma 17.3a: the q=1 term -/

open scoped BigOperators
open Complex Classical MeasureTheory Filter

noncomputable section

/-- The `q=1` term: exact identity for `Σ_{m≤N} m·sin(2πPm/N)`. -/
lemma sum_mul_sin_q1 (P : ℝ) (N : ℕ) (hN : 0 < N)
    (hθ : Real.sin (Real.pi * P / (N:ℝ)) ≠ 0) :
    ∑ m ∈ Finset.range N, (((m:ℝ)+1) * Real.sin (((m:ℝ)+1)*(2*Real.pi*P/(N:ℝ))))
      = (((N:ℝ)+1) * Real.sin (2*Real.pi*P) - (N:ℝ) * Real.sin (2*Real.pi*P + 2*Real.pi*P/(N:ℝ)))
          / (4 * Real.sin (Real.pi*P/(N:ℝ))^2) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have h := sum_mul_sin_closed N (2*Real.pi*P/(N:ℝ)) (by
    rw [show 2*Real.pi*P/(N:ℝ)/2 = Real.pi*P/(N:ℝ) from by ring]; exact hθ)
  rw [h]
  have hN1 : (N:ℝ) * (2*Real.pi*P/(N:ℝ)) = 2*Real.pi*P := by field_simp
  have hN2 : ((N:ℝ)+1) * (2*Real.pi*P/(N:ℝ)) = 2*Real.pi*P + 2*Real.pi*P/(N:ℝ) := by
    rw [add_mul, one_mul, hN1]
  rw [hN1, hN2, show 2*Real.pi*P/(N:ℝ)/2 = Real.pi*P/(N:ℝ) from by ring]

/-- Upper bound for the `q=1` term: `|Σ_{m≤N} m·sin(2πPm/N)| ≤ 4π²N²/P` (when `1 ≤ P`, `2P ≤ N`). -/
lemma abs_sum_mul_sin_q1_le (P : ℝ) (N : ℕ) (hN : 0 < N) (hP : 1 ≤ P)
    (hPN : 2*P ≤ (N:ℝ)) :
    |∑ m ∈ Finset.range N, (((m:ℝ)+1) * Real.sin (((m:ℝ)+1)*(2*Real.pi*P/(N:ℝ))))|
      ≤ 4 * Real.pi^2 * (N:ℝ)^2 / P := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hx : 0 < Real.pi*P/(N:ℝ) := by positivity
  have hx_le : Real.pi*P/(N:ℝ) ≤ Real.pi/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, hPN]
  have hsin_pos : 0 < Real.sin (Real.pi*P/(N:ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hsin_lb : 2*P/(N:ℝ) ≤ Real.sin (Real.pi*P/(N:ℝ)) := by
    have h1 := Real.mul_le_sin hx.le hx_le
    have h2 : (2/Real.pi) * (Real.pi*P/(N:ℝ)) = 2*P/(N:ℝ) := by field_simp
    linarith [h1, h2]
  have hb := abel_pow_sin_core N 2 (2*Real.pi*P/(N:ℝ)) (by norm_num) (by positivity) (by
    rw [div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos, hPN, hNpos])
  simp only [show (2:ℕ) - 1 = 1 from rfl, pow_one] at hb
  have hβ2 : 2*Real.pi*P/(N:ℝ)/2 = Real.pi*P/(N:ℝ) := by ring
  rw [hβ2, abs_of_pos hsin_pos] at hb
  have hstep : 2 * (N:ℝ) / Real.sin (Real.pi*P/(N:ℝ)) ≤ 2 * (N:ℝ) / (2*P/(N:ℝ)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) hsin_lb
  have hval : 2 * (N:ℝ) / (2*P/(N:ℝ)) = (N:ℝ)^2 / P := by field_simp
  have hfin : (N:ℝ)^2 / P ≤ 4 * Real.pi^2 * (N:ℝ)^2 / P := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hpi : (1:ℝ) ≤ 4 * Real.pi^2 := by nlinarith [Real.pi_gt_three]
    nlinarith [hpi, sq_nonneg (N:ℝ)]
  linarith [hb, hstep, hval, hfin]

end


/-! ## Proof of Lemma 17.3a: sentence-by-sentence translation of the original L2151 -/

open scoped BigOperators
open Complex Classical MeasureTheory Filter

noncomputable section

/-- **First sentence of the original L2151 (upper-bound direction)**: "inner sum (boundary-dominated): `Σ_{|m|≤M} m·sin(mθ) ≪ M/θ`".

The original writes `≍ M/θ`; the lower-bound direction fails when `cos(Mθ) = 0` (the parenthetical
`cos(2πP)=1` in the original L2151 is a typo; §21 L3324 uses the correct `cos(2πP)`). Here we follow the original (17.6)
's actual content and give the upper bound. -/
lemma inner_sum_boundary_le (M : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ < 2 * Real.pi) :
    |∑ m ∈ Finset.range M, (((m:ℝ)+1) * Real.sin (((m:ℝ)+1)*θ))|
      ≤ 2 * (M:ℝ) / |Real.sin (θ/2)| := by
  have h := abel_pow_sin_core M 2 θ (by norm_num) hθ hθ2
  simpa using h

namespace Goldbach.EvenMoment

/-- `c_1(m) = 1`. -/
lemma ramanujanSum_one_eq_one (m : ℕ) : ramanujanSum 1 m = 1 := by
  unfold ramanujanSum
  have hfilter : (Finset.range (1 + 1)).filter (fun d => d ∣ 1 ∧ d ∣ m) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hd2, hd1, -⟩
      interval_cases d <;> simp_all
    · rintro rfl
      exact ⟨by norm_num, one_dvd 1, one_dvd m⟩
  rw [hfilter]
  simp [moebius_one]

/-- **Periodicity**: `c_q(m + q) = c_q(m)` for `q > 0`. -/
lemma ramanujanSum_add_period (q : ℕ) (_hq : 0 < q) (m : ℕ) :
    ramanujanSum q (m + q) = ramanujanSum q m := by
  unfold ramanujanSum
  have hfiltereq : (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ (m + q))
      = (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, hdq, hdmq⟩
      exact ⟨h1, hdq, by simpa using Nat.dvd_sub hdmq hdq⟩
    · rintro ⟨h1, hdq, hdm⟩
      exact ⟨h1, hdq, dvd_add hdm hdq⟩
  rw [hfiltereq]

/-- Iterated periodicity: `c_q(r + q·k) = c_q(r)`. -/
lemma ramanujanSum_add_mul (q : ℕ) (hq : 0 < q) (r : ℕ) :
    ∀ k : ℕ, ramanujanSum q (r + q * k) = ramanujanSum q r := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
    have hstep : r + q * (n + 1) = (r + q * n) + q := by ring
    rw [hstep, ramanujanSum_add_period q hq, ih]

/-- Counting: `#{r < q : d ∣ r+1} = q/d` (for `d > 0`).

From `Nat.card_multiples'` (`#{k ∈ range (q+1) : k ≠ 0 ∧ d ∣ k} = q/d`) via `r ↦ r+1`. -/
lemma card_filter_dvd_succ (q d : ℕ) (_hd : 0 < d) :
    ((Finset.range q).filter (fun r => d ∣ r + 1)).card = q / d := by
  have h1 : ((Finset.range q).filter (fun r => d ∣ r + 1)).card
      = ((Finset.range (q + 1)).filter (fun k => k ≠ 0 ∧ d ∣ k)).card := by
    refine Finset.card_bij (fun r _ => r + 1) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hrq, hdvd⟩ := Finset.mem_filter.mp hr
      have hlt : r < q := Finset.mem_range.mp hrq
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), by omega, hdvd⟩
    · intro a _ b _ hab
      omega
    · intro k hk
      obtain ⟨hkq, hk0, hdvd⟩ := Finset.mem_filter.mp hk
      have hlt : k < q + 1 := Finset.mem_range.mp hkq
      refine ⟨k - 1, ?_, by omega⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hk' : k - 1 + 1 = k := by omega
      rw [hk']; exact hdvd
  rw [h1, Nat.card_multiples']

/-- Indicator-sum form of the counting lemma. -/
lemma sum_ite_dvd_succ (q d : ℕ) (hd : 0 < d) (c : ℝ) :
    (∑ r ∈ Finset.range q, (if d ∣ r + 1 then c else 0)) = ((q / d : ℕ) : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_dvd_succ q d hd, nsmul_eq_mul]

/-- `Σ_{r=1}^{q} c_q(r) = 0` (`q ≥ 2`): the Möbius cancellation of Ramanujan sums. -/
lemma ramanujanSum_block_sum_zero (q : ℕ) (hq : 2 ≤ q) :
    ∑ r ∈ Finset.range q, ramanujanSum q (r + 1) = 0 := by
  have hqpos : 0 < q := by omega
  have hexpand : ∀ r : ℕ,
      ramanujanSum q (r + 1)
        = ∑ d ∈ q.divisors, (if d ∣ r + 1 then (d : ℝ) * moebius (q / d) else 0) := by
    intro r
    unfold ramanujanSum
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun d _ => rfl)
    ext d
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, hdq, hd⟩
      refine ⟨?_, hd⟩
      rw [Nat.mem_divisors]
      exact ⟨hdq, hqpos.ne'⟩
    · rintro ⟨hd, hdvd⟩
      obtain ⟨hdq, -⟩ := Nat.mem_divisors.mp hd
      have hdle : d ≤ q := Nat.le_of_dvd hqpos hdq
      exact ⟨by omega, hdq, hdvd⟩
  calc (∑ r ∈ Finset.range q, ramanujanSum q (r + 1))
      = ∑ r ∈ Finset.range q, ∑ d ∈ q.divisors,
          (if d ∣ r + 1 then (d : ℝ) * moebius (q / d) else 0) :=
        Finset.sum_congr rfl (fun r _ => hexpand r)
    _ = ∑ d ∈ q.divisors, ∑ r ∈ Finset.range q,
          (if d ∣ r + 1 then (d : ℝ) * moebius (q / d) else 0) := Finset.sum_comm
    _ = ∑ d ∈ q.divisors, ((q / d : ℕ) : ℝ) * ((d : ℝ) * moebius (q / d)) := by
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdq hqpos
        simpa using sum_ite_dvd_succ q d hdpos ((d : ℝ) * moebius (q / d))
    _ = (q : ℝ) * (∑ d ∈ q.divisors, moebius (q / d)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hdcast : ((q / d : ℕ) : ℝ) * (d : ℝ) = (q : ℝ) := by
          have hdm : (q / d) * d = q := Nat.div_mul_cancel hdq
          exact_mod_cast hdm
        calc ((q / d : ℕ) : ℝ) * ((d : ℝ) * moebius (q / d))
            = (((q / d : ℕ) : ℝ) * (d : ℝ)) * moebius (q / d) := by ring
          _ = (q : ℝ) * moebius (q / d) := by rw [hdcast]
    _ = 0 := by
        have hbij : (∑ d ∈ q.divisors, moebius (q / d)) = ∑ e ∈ q.divisors, moebius e := by
          refine Finset.sum_bij' (fun d _ => q / d) (fun e _ => q / e) ?_ ?_ ?_ ?_ ?_
          · intro d hd
            rw [Nat.mem_divisors]
            exact ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hqpos.ne'⟩
          · intro e he
            rw [Nat.mem_divisors]
            exact ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors he), hqpos.ne'⟩
          · intro d hd
            exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hqpos.ne'
          · intro e he
            exact Nat.div_div_self (Nat.dvd_of_mem_divisors he) hqpos.ne'
          · intro d _
            rfl
        rw [hbij, sum_moebius, if_neg (by omega : ¬ q = 1), mul_zero]

/-! ## II. Pointwise bounds and the sum of `|c_q|` inside a block

The original §19 (proof of Lemma 19.4a, L2654) uses `Σ_{m|q}μ(m) = 0` to cancel the endpoint branch independent of `q`;
below we give the divisor-sum bound `Σ_{r=1}^q |c_q(r)| ≤ q²` at the |·| level, which closes the in-block estimate. -/

/-- Pointwise bound: `|c_q(m)| ≤ q` (`q > 0`).

Using Hölder's formula `c_q(m) = μ(q/g)·φ(q)/φ(q/g)` (`g = gcd(q,m)`), together with
`|μ| ≤ 1`,`φ(q) ≤ q`,`φ(q/g) ≥ 1`. -/
lemma ramanujanSum_abs_le (q m : ℕ) (hq : 0 < q) : |ramanujanSum q m| ≤ (q : ℝ) := by
  have hgpos : 0 < Nat.gcd q m := Nat.gcd_pos_of_pos_left m hq
  have hgle : Nat.gcd q m ≤ q := Nat.gcd_le_left m hq
  have hqdiv : 0 < q / Nat.gcd q m := Nat.div_pos hgle hgpos
  have hqdivpos : (0 : ℝ) < (eulerPhi (q / Nat.gcd q m) : ℝ) := by
    unfold eulerPhi
    exact_mod_cast Nat.totient_pos.mpr hqdiv
  have hμ : |moebius (q / Nat.gcd q m)| ≤ 1 := moebius_abs_le_one _
  have hφq : |eulerPhi q| ≤ (q : ℝ) := by
    rw [abs_of_nonneg (by unfold eulerPhi; positivity : (0 : ℝ) ≤ eulerPhi q)]
    unfold eulerPhi
    exact_mod_cast Nat.totient_le q
  have hφg : (1 : ℝ) ≤ (eulerPhi (q / Nat.gcd q m) : ℝ) := by
    have h1 : 0 < Nat.totient (q / Nat.gcd q m) := Nat.totient_pos.mpr hqdiv
    unfold eulerPhi
    exact_mod_cast h1
  rw [ramanujanSum_holder, abs_div, abs_mul, abs_of_pos hqdivpos]
  have h1 : |moebius (q / Nat.gcd q m)| * |eulerPhi q| ≤ 1 * (q : ℝ) :=
    mul_le_mul hμ hφq (abs_nonneg _) (by norm_num)
  have h2 : |moebius (q / Nat.gcd q m)| * |eulerPhi q| / (eulerPhi (q / Nat.gcd q m) : ℝ)
      ≤ 1 * (q : ℝ) / (eulerPhi (q / Nat.gcd q m) : ℝ) := by
    apply div_le_div_of_nonneg_right h1 (le_of_lt hqdivpos)
  have h3 : 1 * (q : ℝ) / (eulerPhi (q / Nat.gcd q m) : ℝ) ≤ 1 * (q : ℝ) / 1 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hφg
  linarith

/-- In-block sum of absolute values: `Σ_{r=1}^{q} |c_q(r)| ≤ q²`. -/
lemma sum_abs_ramanujanSum_le (q : ℕ) (hq : 0 < q) :
    ∑ r ∈ Finset.range q, |ramanujanSum q (r + 1)| ≤ (q : ℝ) ^ 2 := by
  calc ∑ r ∈ Finset.range q, |ramanujanSum q (r + 1)|
      ≤ ∑ _r ∈ Finset.range q, (q : ℝ) :=
        Finset.sum_le_sum (fun r _ => ramanujanSum_abs_le q (r + 1) hq)
    _ = (q : ℝ) * (q : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (q : ℝ) ^ 2 := by ring

/-! ## III. Block decomposition

Split `range (q·K)` into `K` blocks of length `q`; inside a block use `Σ_{r=1}^q c_q(r) = 0`
to cancel the constant part of `f` (the original §19 L2654: "`Σ_{m|q}μ(m)=0` cancels the main term independent of `q`"). -/

/-- Block identity: `∑_{n < q·K} g n = ∑_{m < K} ∑_{r < q} g (m·q + r)`. -/
lemma sum_range_block_decomp (q K : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.range (q * K), g n)
      = ∑ m ∈ Finset.range K, ∑ r ∈ Finset.range q, g (m * q + r) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hsplit : (∑ n ∈ Finset.range (q * (k + 1)), g n)
        = (∑ n ∈ Finset.range (q * k), g n) + ∑ r ∈ Finset.range q, g (q * k + r) := by
      have hmul : q * (k + 1) = q * k + q := by ring
      rw [hmul, Finset.sum_range_add]
    have hshift : (∑ r ∈ Finset.range q, g (q * k + r))
        = ∑ r ∈ Finset.range q, g (k * q + r) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [show q * k = k * q from Nat.mul_comm q k]
    have hlast : (∑ m ∈ Finset.range (k + 1), ∑ r ∈ Finset.range q, g (m * q + r))
        = (∑ m ∈ Finset.range k, ∑ r ∈ Finset.range q, g (m * q + r))
          + ∑ r ∈ Finset.range q, g (k * q + r) := by
      rw [Finset.sum_range_succ]
    rw [hsplit, ih, hshift, hlast]

/-! ## IV. In-block estimates

Let `f(n) = n^{j-1}·sin(θn)` (`θ = 2πP/(qN)`). Use:

* periodicity `c_q(mq+r+1) = c_q(r+1)`;
* the block sum is zero, `Σ_r c_q(r+1) = 0` ⟹ we may subtract the constant `f(mq)`;
* Lipschitz bound `|f(a)-f(b)| ≤ ((j-1)N^{j-2} + N^{j-1}θ)|a-b|`;
* `Σ_r |c_q(r+1)| ≤ q²`.

obtaining `|block sum| ≤ q³·((j-1)N^{j-2}+N^{j-1}θ)`. -/

/-- Lipschitz bound for powers: `|a^m - b^m| ≤ m·N^{m-1}·|a-b|` (`a,b ≤ N`). -/
lemma pow_sub_pow_abs_le {N : ℕ} {m : ℕ} (hm : 1 ≤ m) :
    ∀ a b : ℕ, a ≤ N → b ≤ N →
      |(a : ℝ) ^ m - (b : ℝ) ^ m| ≤ (m : ℝ) * (N : ℝ) ^ (m - 1) * |(a : ℝ) - (b : ℝ)| := by
  intro a b ha hb
  have hmain := abs_pow_sub_pow_le (a := (a : ℝ)) (b := (b : ℝ)) (n := m)
  have hmax : max |(a : ℝ)| |(b : ℝ)| ≤ (N : ℝ) := by
    apply max_le
    · rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (a:ℝ))]
      exact_mod_cast ha
    · rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ))]
      exact_mod_cast hb
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmaxnn : (0 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  have hpow : (max |(a : ℝ)| |(b : ℝ)|) ^ (m - 1) ≤ (N : ℝ) ^ (m - 1) :=
    pow_le_pow_left₀ hmaxnn hmax _
  calc |(a : ℝ) ^ m - (b : ℝ) ^ m|
      ≤ |(a : ℝ) - (b : ℝ)| * (m : ℝ) * (max |(a : ℝ)| |(b : ℝ)|) ^ (m - 1) := hmain
    _ ≤ |(a : ℝ) - (b : ℝ)| * (m : ℝ) * (N : ℝ) ^ (m - 1) := by
        have h1 : |(a : ℝ) - (b : ℝ)| * (m : ℝ) * (max |(a : ℝ)| |(b : ℝ)|) ^ (m - 1)
            ≤ |(a : ℝ) - (b : ℝ)| * (m : ℝ) * (N : ℝ) ^ (m - 1) := by
          apply mul_le_mul_of_nonneg_left hpow
          positivity
        linarith [h1]
    _ = (m : ℝ) * (N : ℝ) ^ (m - 1) * |(a : ℝ) - (b : ℝ)| := by ring

/-- Lipschitz bound for `f(n) = n^{j-1}·sin(θn)` (`1 ≤ j`, `a,b ≤ N`, `0 ≤ θ`). -/
lemma f_lip (N j : ℕ) (hj : 1 ≤ j) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∀ a b : ℕ, a ≤ N → b ≤ N →
      |(a : ℝ) ^ (j - 1) * Real.sin (θ * (a : ℝ))
          - (b : ℝ) ^ (j - 1) * Real.sin (θ * (b : ℝ))|
        ≤ (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) * |(a : ℝ) - (b : ℝ)| := by
  intro a b ha hb
  set A : ℝ := (a : ℝ) ^ (j - 1) with hA
  set B : ℝ := (b : ℝ) ^ (j - 1) with hB
  set s : ℝ := Real.sin (θ * (a : ℝ)) with hs
  set t : ℝ := Real.sin (θ * (b : ℝ)) with ht
  have heq : (a : ℝ) ^ (j - 1) * Real.sin (θ * (a : ℝ))
      - (b : ℝ) ^ (j - 1) * Real.sin (θ * (b : ℝ)) = s * (A - B) + B * (s - t) := by
    rw [hA, hB, hs, ht]; ring
  rw [heq]
  have hs1 : |s| ≤ 1 := by rw [hs]; exact Real.abs_sin_le_one _
  have hB1 : |B| ≤ (N : ℝ) ^ (j - 1) := by
    rw [hB, abs_of_nonneg (by positivity : (0:ℝ) ≤ (b:ℝ)^(j-1))]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _
  have hAB : |A - B| ≤ (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2)) * |(a : ℝ) - (b : ℝ)| := by
    rcases j with _ | j'
    · omega
    · rcases j' with _ | j''
      · have h1 : A = 1 := by rw [hA]; simp
        have h2 : B = 1 := by rw [hB]; simp
        rw [h1, h2, sub_self, abs_zero]
        simp
      · have hpow := pow_sub_pow_abs_le (N := N) (m := j'' + 1) (by omega) a b ha hb
        rw [hA, hB]
        have hcast : (((j'' + 2 : ℕ) : ℝ) - 1) = ((j'' + 1 : ℕ) : ℝ) := by push_cast; ring
        have hexp : ((j'' + 1 : ℕ) : ℝ) * (N : ℝ) ^ ((j'' + 1) - 1)
            = (((j'' + 2 : ℕ) : ℝ) - 1) * (N : ℝ) ^ ((j'' + 2) - 2) := by
          rw [hcast]
          norm_num
        rw [hexp] at hpow
        exact hpow
  have hst : |s - t| ≤ θ * |(a : ℝ) - (b : ℝ)| := by
    rw [hs, ht]
    calc |Real.sin (θ * (a : ℝ)) - Real.sin (θ * (b : ℝ))|
        ≤ |θ * (a : ℝ) - θ * (b : ℝ)| := Real.abs_sin_sub_sin_le _ _
      _ = θ * |(a : ℝ) - (b : ℝ)| := by
          rw [show θ * (a : ℝ) - θ * (b : ℝ) = θ * ((a : ℝ) - (b : ℝ)) from by ring, abs_mul,
            abs_of_nonneg hθ]
  have habs : (0 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := abs_nonneg _
  have h1 : |s * (A - B)| ≤ (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2)) * |(a : ℝ) - (b : ℝ)| := by
    rw [abs_mul]
    calc |s| * |A - B| ≤ 1 * ((((j : ℝ) - 1) * (N : ℝ) ^ (j - 2)) * |(a : ℝ) - (b : ℝ)|) :=
          mul_le_mul hs1 hAB (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have h2 : |B * (s - t)| ≤ (N : ℝ) ^ (j - 1) * (θ * |(a : ℝ) - (b : ℝ)|) :=
    calc |B * (s - t)| = |B| * |s - t| := abs_mul _ _
      _ ≤ (N : ℝ) ^ (j - 1) * (θ * |(a : ℝ) - (b : ℝ)|) :=
          mul_le_mul hB1 hst (abs_nonneg _) (by positivity)
  calc |s * (A - B) + B * (s - t)|
      ≤ |s * (A - B)| + |B * (s - t)| := abs_add_le _ _
    _ ≤ (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2)) * |(a : ℝ) - (b : ℝ)|
          + (N : ℝ) ^ (j - 1) * (θ * |(a : ℝ) - (b : ℝ)|) := add_le_add h1 h2
    _ = (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) * |(a : ℝ) - (b : ℝ)| := by
        ring

/-- Upper bound for a single `q`-block: `|Σ_{r<q} c_q(mq+r+1) f(mq+r+1)| ≤ q³·Lip`.

`f(n) = n^{j-1}sin(θn)`;`Lip = ((j-1)N^{j-2} + N^{j-1}θ)`. -/
lemma block_bound_one (N q j m : ℕ) (hj : 1 ≤ j) (hq : 2 ≤ q) (θ : ℝ) (hθ : 0 ≤ θ)
    (hmN : m * q + q ≤ N) :
    |∑ r ∈ Finset.range q,
        ramanujanSum q (m * q + r + 1)
          * ((m * q + r + 1 : ℕ) : ℝ) ^ (j - 1)
          * Real.sin (θ * ((m * q + r + 1 : ℕ) : ℝ))|
      ≤ (q : ℝ) ^ 3 * ((((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ)) := by
  have hqpos : 0 < q := by omega
  -- periodize: c_q(mq+r+1) = c_q(r+1)
  have hper : ∀ r : ℕ, ramanujanSum q (m * q + r + 1) = ramanujanSum q (r + 1) := by
    intro r
    have h1 : m * q + r + 1 = (r + 1) + q * m := by ring
    rw [h1]
    exact ramanujanSum_add_mul q hqpos (r + 1) m
  -- block sum is zero ⟹ subtract the constant f(mq)
  have hzero : ∑ r ∈ Finset.range q, ramanujanSum q (r + 1) = 0 :=
    ramanujanSum_block_sum_zero q hq
  have hcancel : (∑ r ∈ Finset.range q,
        ramanujanSum q (m * q + r + 1)
          * ((m * q + r + 1 : ℕ) : ℝ) ^ (j - 1)
          * Real.sin (θ * ((m * q + r + 1 : ℕ) : ℝ)))
      = ∑ r ∈ Finset.range q, ramanujanSum q (r + 1)
          * ((((m * q + r + 1 : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q + r + 1 : ℕ) : ℝ)))
            - (((m * q : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q : ℕ) : ℝ)))) := by
    have hstep : (∑ r ∈ Finset.range q,
          ramanujanSum q (m * q + r + 1)
            * ((m * q + r + 1 : ℕ) : ℝ) ^ (j - 1)
            * Real.sin (θ * ((m * q + r + 1 : ℕ) : ℝ)))
        = ∑ r ∈ Finset.range q, ramanujanSum q (r + 1)
            * (((m * q + r + 1 : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q + r + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hper r]; ring
    rw [hstep]
    have hsub : (∑ r ∈ Finset.range q, ramanujanSum q (r + 1)
        * (((m * q + r + 1 : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q + r + 1 : ℕ) : ℝ))))
        = ∑ r ∈ Finset.range q, (ramanujanSum q (r + 1)
            * (((m * q + r + 1 : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q + r + 1 : ℕ) : ℝ)))
          - ramanujanSum q (r + 1)
            * (((m * q : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q : ℕ) : ℝ)))) := by
      rw [Finset.sum_sub_distrib]
      have hconst : (∑ r ∈ Finset.range q, ramanujanSum q (r + 1)
          * (((m * q : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q : ℕ) : ℝ)))) = 0 := by
        rw [← Finset.sum_mul, hzero, zero_mul]
      rw [hconst, sub_zero]
    rw [hsub]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    ring
  rw [hcancel]
  -- term-by-term Lipschitz
  have hsum_abs : (∑ r ∈ Finset.range q, |ramanujanSum q (r + 1)|) ≤ (q : ℝ) ^ 2 :=
    sum_abs_ramanujanSum_le q hqpos
  have hlip : ∀ r : ℕ, r < q →
      |(((m * q + r + 1 : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q + r + 1 : ℕ) : ℝ))
        - (((m * q : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q : ℕ) : ℝ))))|
      ≤ (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) * ((r + 1 : ℕ) : ℝ) := by
    intro r hr
    have ha : m * q + r + 1 ≤ N := by omega
    have hb : m * q ≤ N := by omega
    have h := f_lip N j hj θ hθ (m * q + r + 1) (m * q) ha hb
    have hdist : |((m * q + r + 1 : ℕ) : ℝ) - ((m * q : ℕ) : ℝ)| = (r : ℝ) + 1 := by
      have hsub : ((m * q + r + 1 : ℕ) : ℝ) - ((m * q : ℕ) : ℝ) = (r : ℝ) + 1 := by
        push_cast; ring
      rw [hsub, abs_of_nonneg (by positivity)]
    rw [hdist] at h
    calc |((m * q + r + 1 : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q + r + 1 : ℕ) : ℝ))
          - (((m * q : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q : ℕ) : ℝ)))|
        ≤ (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) * ((r : ℝ) + 1) := h
      _ = (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) * ((r + 1 : ℕ) : ℝ) := by
          push_cast; ring
  calc |∑ r ∈ Finset.range q, ramanujanSum q (r + 1)
        * ((((m * q + r + 1 : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q + r + 1 : ℕ) : ℝ)))
          - (((m * q : ℕ) : ℝ) ^ (j - 1) * Real.sin (θ * ((m * q : ℕ) : ℝ))))|
      ≤ ∑ r ∈ Finset.range q, |ramanujanSum q (r + 1)|
          * ((((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) * ((r + 1 : ℕ) : ℝ)) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun r hr => ?_))
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left
        · exact hlip r (Finset.mem_range.mp hr)
        · exact abs_nonneg _
    _ ≤ ∑ r ∈ Finset.range q, |ramanujanSum q (r + 1)|
          * ((((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) * (q : ℝ)) := by
        refine Finset.sum_le_sum (fun r hr => ?_)
        have hrq : r < q := Finset.mem_range.mp hr
        have hnn : (0 : ℝ) ≤ |ramanujanSum q (r + 1)| := abs_nonneg _
        have hmono : ((r + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
          have : r + 1 ≤ q := by omega
          exact_mod_cast this
        have hbase : (0 : ℝ) ≤ ((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ := by
          have h1 : (0 : ℝ) ≤ ((j : ℝ) - 1) := by
            have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            linarith
          have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (j - 2) := by positivity
          have h3 : (0 : ℝ) ≤ (N : ℝ) ^ (j - 1) := by positivity
          nlinarith [mul_nonneg h1 h2, mul_nonneg h3 hθ]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmono hbase) hnn
    _ = (∑ r ∈ Finset.range q, |ramanujanSum q (r + 1)|)
          * ((((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) * (q : ℝ)) := by
        rw [Finset.sum_mul]
    _ ≤ (q : ℝ) ^ 2 * ((((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) * (q : ℝ)) := by
        apply mul_le_mul_of_nonneg_right hsum_abs
        have hbase : (0 : ℝ) ≤ ((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ := by
          have h1 : (0 : ℝ) ≤ ((j : ℝ) - 1) := by
            have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
            linarith
          have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (j - 2) := by positivity
          have h3 : (0 : ℝ) ≤ (N : ℝ) ^ (j - 1) := by positivity
          nlinarith [mul_nonneg h1 h2, mul_nonneg h3 hθ]
        positivity
    _ = (q : ℝ) ^ 3 * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) := by ring
/-- Estimate for the whole range when `q ≥ 2` (block decomposition + tail): `|Σ_{k<N} g(k)| ≤ jN^{j-1}q² + 2πPN^{j-1}q + q²N^{j-1}`,

where `g(k) = (k+1)^{j-1} c_q(k+1) sin(θ(k+1))`, `θ = 2πP/(qN)`, `2 ≤ j`, `q ≤ N`. -/
lemma q_ge_two_bound (N j q : ℕ) (P : ℝ) (hj2 : 2 ≤ j) (hj : 1 ≤ j) (hq : 2 ≤ q) (hqN : q ≤ N)
    (hP : 0 < P) :
    let θ : ℝ := 2 * Real.pi * P / ((q : ℝ) * (N : ℝ))
    |∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (j - 1) * ramanujanSum q (k + 1)
        * Real.sin (θ * ((k + 1 : ℕ) : ℝ))|
      ≤ (j : ℝ) * (N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2 + 2 * Real.pi * P * (N : ℝ) ^ (j - 1) * (q : ℝ)
        + (q : ℝ) ^ 2 * (N : ℝ) ^ (j - 1) := by
  intro θ
  have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
  set K : ℕ := N / q with hK
  set R : ℕ := N % q with hR
  have hqpos : 0 < q := by omega
  have hNpos : 0 < N := by omega
  have hKR : q * K + R = N := by
    rw [hK, hR]
    have := Nat.div_add_mod N q
    omega
  have hKN : q * K ≤ N := by omega
  have hRlt : R < q := by rw [hR]; exact Nat.mod_lt N hqpos
  set g : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ) ^ (j - 1) * ramanujanSum q (k + 1)
    * Real.sin (θ * ((k + 1 : ℕ) : ℝ)) with hg
  have hsplit : (∑ k ∈ Finset.range N, g k)
      = (∑ k ∈ Finset.range (q * K), g k) + ∑ i ∈ Finset.range R, g (q * K + i) := by
    rw [← hKR, Finset.sum_range_add]
  -- block bound
  have hblock : |∑ k ∈ Finset.range (q * K), g k|
      ≤ (K : ℝ) * ((q : ℝ) ^ 3 * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ)) := by
    rw [sum_range_block_decomp q K g]
    calc |∑ m ∈ Finset.range K, ∑ r ∈ Finset.range q, g (m * q + r)|
        ≤ ∑ m ∈ Finset.range K, |∑ r ∈ Finset.range q, g (m * q + r)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range K,
            ((q : ℝ) ^ 3 * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ)) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hmK : m < K := Finset.mem_range.mp hm
          have hmq : m * q + q ≤ N := by
            have h1 : m + 1 ≤ K := by omega
            calc m * q + q = (m + 1) * q := by ring
              _ ≤ K * q := Nat.mul_le_mul_right q h1
              _ = q * K := by ring
              _ ≤ N := hKN
          have hb := block_bound_one N q j m hj hq θ hθ hmq
          rw [hg]
          simpa only [mul_comm, mul_left_comm, mul_assoc] using hb
      _ = (K : ℝ) * ((q : ℝ) ^ 3 * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- tail
  have htail : |∑ i ∈ Finset.range R, g (q * K + i)| ≤ (R : ℝ) * ((q : ℝ) * (N : ℝ) ^ (j - 1)) := by
    calc |∑ i ∈ Finset.range R, g (q * K + i)|
        ≤ ∑ i ∈ Finset.range R, |g (q * K + i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range R, ((q : ℝ) * (N : ℝ) ^ (j - 1)) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hiR : i < R := Finset.mem_range.mp hi
          have hk : q * K + i + 1 ≤ N := by omega
          have h1 : |ramanujanSum q (q * K + i + 1)| ≤ (q : ℝ) :=
            ramanujanSum_abs_le q (q * K + i + 1) hqpos
          have h2 : |((q * K + i + 1 : ℕ) : ℝ) ^ (j - 1)| ≤ (N : ℝ) ^ (j - 1) := by
            rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ ((q*K+i+1:ℕ):ℝ)^(j-1))]
            exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) _
          have h3 : |Real.sin (θ * ((q * K + i + 1 : ℕ) : ℝ))| ≤ 1 := Real.abs_sin_le_one _
          rw [hg]
          simp only
          rw [abs_mul, abs_mul]
          calc |((q * K + i + 1 : ℕ) : ℝ) ^ (j - 1)| * |ramanujanSum q (q * K + i + 1)|
                * |Real.sin (θ * ((q * K + i + 1 : ℕ) : ℝ))|
              ≤ (N : ℝ) ^ (j - 1) * (q : ℝ) * 1 := by
                apply mul_le_mul
                · exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
                · exact h3
                · exact abs_nonneg _
                · positivity
            _ = (q : ℝ) * (N : ℝ) ^ (j - 1) := by ring
      _ = (R : ℝ) * ((q : ℝ) * (N : ℝ) ^ (j - 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- combine numerically
  have hRq : (R : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_of_lt hRlt)
  have hKq : (K : ℝ) * (q : ℝ) ≤ (N : ℝ) := by
    have h1 : ((q * K : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
    have h2 : ((q * K : ℕ) : ℝ) = (K : ℝ) * (q : ℝ) := by push_cast; ring
    linarith
  have hlipnn : (0 : ℝ) ≤ (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) := by
    have h1 : (0 : ℝ) ≤ ((j : ℝ) - 1) := by
      have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (j - 2) := by positivity
    have h3 : (0 : ℝ) ≤ (N : ℝ) ^ (j - 1) := by positivity
    nlinarith [mul_nonneg h1 h2, mul_nonneg h3 hθ]
  have hblock2 : (K : ℝ) * ((q : ℝ) ^ 3 * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ))
      ≤ (N : ℝ) * (q : ℝ) ^ 2
          * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) := by
    have hq2 : (0 : ℝ) ≤ (q : ℝ) ^ 2 := by positivity
    have h1 : (K : ℝ) * (q : ℝ) ^ 3 ≤ (N : ℝ) * (q : ℝ) ^ 2 := by
      have heq : (K : ℝ) * (q : ℝ) ^ 3 = ((K : ℝ) * (q : ℝ)) * (q : ℝ) ^ 2 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hKq hq2
    calc (K : ℝ) * ((q : ℝ) ^ 3 * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ))
        = ((K : ℝ) * (q : ℝ) ^ 3) * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) := by
          ring
      _ ≤ ((N : ℝ) * (q : ℝ) ^ 2) * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ) :=
          mul_le_mul_of_nonneg_right h1 hlipnn
  have htail2 : (R : ℝ) * ((q : ℝ) * (N : ℝ) ^ (j - 1)) ≤ (q : ℝ) ^ 2 * (N : ℝ) ^ (j - 1) := by
    calc (R : ℝ) * ((q : ℝ) * (N : ℝ) ^ (j - 1))
        ≤ (q : ℝ) * ((q : ℝ) * (N : ℝ) ^ (j - 1)) := by
          apply mul_le_mul_of_nonneg_right hRq
          positivity
      _ = (q : ℝ) ^ 2 * (N : ℝ) ^ (j - 1) := by ring
  -- key algebraic identity: N·N^{j-2} = N^{j-1} (j ≥ 2)
  have hpow : (N : ℝ) * (N : ℝ) ^ (j - 2) = (N : ℝ) ^ (j - 1) := by
    have hj' : j - 1 = (j - 2) + 1 := by omega
    rw [hj', pow_succ']
  have hexpand : (N : ℝ) * (q : ℝ) ^ 2
      * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ)
      = ((j : ℝ) - 1) * (N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2
        + 2 * Real.pi * P * (N : ℝ) ^ (j - 1) * (q : ℝ) := by
    have hθval : (N : ℝ) * ((N : ℝ) ^ (j - 1) * θ) * (q : ℝ) ^ 2
        = 2 * Real.pi * P * (N : ℝ) ^ (j - 1) * (q : ℝ) := by
      simp only [θ]
      field_simp
    calc (N : ℝ) * (q : ℝ) ^ 2
          * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ)
        = (q : ℝ) ^ 2 * (((j : ℝ) - 1) * ((N : ℝ) * (N : ℝ) ^ (j - 2)))
            + (q : ℝ) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ (j - 1) * θ)) := by ring
      _ = (q : ℝ) ^ 2 * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 1))
            + (q : ℝ) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ (j - 1) * θ)) := by rw [hpow]
      _ = ((j : ℝ) - 1) * (N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2
            + (q : ℝ) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ (j - 1) * θ)) := by ring
      _ = ((j : ℝ) - 1) * (N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2
            + 2 * Real.pi * P * (N : ℝ) ^ (j - 1) * (q : ℝ) := by
          rw [← hθval]; ring
  calc |∑ k ∈ Finset.range N, g k|
      ≤ |∑ k ∈ Finset.range (q * K), g k| + |∑ i ∈ Finset.range R, g (q * K + i)| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ (N : ℝ) * (q : ℝ) ^ 2 * (((j : ℝ) - 1) * (N : ℝ) ^ (j - 2) + (N : ℝ) ^ (j - 1) * θ)
          + (q : ℝ) ^ 2 * (N : ℝ) ^ (j - 1) :=
        add_le_add (le_trans hblock hblock2) (le_trans htail htail2)
    _ = ((j : ℝ) - 1) * (N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2
          + 2 * Real.pi * P * (N : ℝ) ^ (j - 1) * (q : ℝ) + (q : ℝ) ^ 2 * (N : ℝ) ^ (j - 1) := by
        rw [hexpand]
    _ ≤ (j : ℝ) * (N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2
          + 2 * Real.pi * P * (N : ℝ) ^ (j - 1) * (q : ℝ) + (q : ℝ) ^ 2 * (N : ℝ) ^ (j - 1) := by
        have hqc : (0 : ℝ) ≤ (N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2 := by positivity
        have hstep : ((j : ℝ) - 1) * ((N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2)
            ≤ (j : ℝ) * ((N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hqc
        nlinarith [hstep]
/-! ## V. `P⁴ ≤ N` (transcribed from the same-named lemma in Chapter21; restated here due to import order) -/

set_option maxHeartbeats 1600000 in
lemma eventually_paramP_pow4_le' : ∀ᶠ N : ℕ in Filter.atTop, (paramP N)^4 ≤ (N:ℝ) := by
  have hlog : ∀ᶠ N : ℕ in Filter.atTop, (7:ℝ) ≤ Real.log (N:ℝ) := by
    have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact h.eventually (Filter.eventually_ge_atTop 7)
  filter_upwards [hlog, Filter.eventually_ge_atTop 3] with N hlog7 hN3
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0:ℝ) < Real.log (N:ℝ) := by linarith
  set x : ℝ := (Real.log (N:ℝ))^(1/4:ℝ) with hx
  have hxnonneg : 0 ≤ x := Real.rpow_nonneg (le_of_lt hLpos) _
  have hx4 : x^4 = Real.log (N:ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hLpos)]
    norm_num
  have hx16 : (8/5:ℝ) ≤ x := by
    have h1 : (8/5:ℝ)^4 ≤ x^4 := by rw [hx4]; norm_num; linarith
    have hB : ((8/5:ℝ))^2 ≤ x^2 := by nlinarith [h1, sq_nonneg (x^2 - (8/5)^2), sq_nonneg (x^2 + (8/5)^2), hxnonneg]
    nlinarith [hB, sq_nonneg (x - 8/5), hxnonneg]
  have h4x : 4*x ≤ x^4 := by
    have h2 : (4:ℝ) ≤ x^3 := by
      have h3 : ((8/5:ℝ))^3 ≤ x^3 := by gcongr
      norm_num at h3 ⊢
      linarith
    nlinarith [h2, hxnonneg]
  have hP : paramP N = Real.exp x := by
    rw [hx]
    rfl
  have hexp : (Real.exp x)^4 = Real.exp (4*x) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hP4 : (paramP N)^4 = Real.exp (4*x) := by rw [hP, hexp]
  rw [hP4, ← Real.exp_log hNpos]
  exact Real.exp_le_exp.mpr (le_trans h4x (le_of_eq hx4))

/-- The `q = 1` main term: `|Σ_{k<N} (k+1)^{j-1} sin(2πP(k+1)/N)| ≤ N^j/P` (`2P ≤ N`). -/
lemma q_one_bound (N j : ℕ) (P : ℝ) (hj : 1 ≤ j) (hP : 0 < P) (hN : 2 * P ≤ (N : ℝ)) :
    |∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (j - 1)
        * Real.sin (2 * Real.pi * P / (N : ℝ) * ((k + 1 : ℕ) : ℝ))|
      ≤ (N : ℝ) ^ j / P := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℝ) < 2 * P := by positivity
    linarith
  set β : ℝ := 2 * Real.pi * P / (N : ℝ) with hβ
  have hβ0 : 0 < β := by
    rw [hβ]; positivity
  have hβ2 : β < 2 * Real.pi := by
    rw [hβ]
    rw [div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos, hN]
  have hcore := abel_pow_sin_core N j β hj hβ0 hβ2
  have hsin : |Real.sin (β / 2)| = Real.sin (Real.pi * P / (N : ℝ)) := by
    have hβhalf : β / 2 = Real.pi * P / (N : ℝ) := by rw [hβ]; ring
    rw [hβhalf]
    have hpos : 0 < Real.pi * P / (N : ℝ) := by positivity
    have hle : Real.pi * P / (N : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_iff₀ hNpos]
      nlinarith [Real.pi_pos, hN]
    exact abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos]))
  -- sin ≥ 2P/N
  have hxpos : 0 < Real.pi * P / (N : ℝ) := by positivity
  have hxle : Real.pi * P / (N : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hNpos]
    nlinarith [Real.pi_pos, hN]
  have hmul := Real.mul_le_sin (le_of_lt hxpos) hxle
  have hmul' : 2 * P / (N : ℝ) ≤ Real.sin (Real.pi * P / (N : ℝ)) := by
    have h2 : (2 / Real.pi) * (Real.pi * P / (N : ℝ)) = 2 * P / (N : ℝ) := by field_simp
    linarith [hmul, h2]
  have hsinlb : 2 * P / (N : ℝ) ≤ |Real.sin (β / 2)| := by rw [hsin]; exact hmul'
  -- 2·N^{j-1}/sin ≤ 2N^{j-1}·N/(2P) = N^j/P
  have hstep : 2 * (N : ℝ) ^ (j - 1) / |Real.sin (β / 2)| ≤ (N : ℝ) ^ j / P := by
    have hN1 : (0 : ℝ) < (N : ℝ) ^ (j - 1) := by positivity
    have hsinpos : 0 < |Real.sin (β / 2)| := lt_of_lt_of_le (by positivity : (0:ℝ) < 2*P/(N:ℝ)) hsinlb
    calc 2 * (N : ℝ) ^ (j - 1) / |Real.sin (β / 2)|
        ≤ 2 * (N : ℝ) ^ (j - 1) / (2 * P / (N : ℝ)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hsinlb
      _ = (N : ℝ) ^ j / P := by
          have h1 : 2 * (N : ℝ) ^ (j - 1) / (2 * P / (N : ℝ)) = (N : ℝ) ^ (j - 1) * (N : ℝ) / P := by
            field_simp
          rw [h1]
          rcases Nat.exists_eq_add_of_le hj with ⟨k, hk⟩
          rw [hk]
          have hk1 : 1 + k - 1 = k := by omega
          rw [hk1, show 1 + k = k + 1 from by omega, pow_succ']
          ring
  calc |∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (j - 1)
        * Real.sin (2 * Real.pi * P / (N : ℝ) * ((k + 1 : ℕ) : ℝ))|
      = |∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (j - 1) * Real.sin (((k + 1 : ℕ) : ℝ) * β)| := by
        congr 1
        refine Finset.sum_congr rfl (fun k _ => ?_)
        congr 2
        ring
    _ ≤ 2 * (N : ℝ) ^ (j - 1) / |Real.sin (β / 2)| := by
        have hc := hcore
        simp only [Nat.cast_add, Nat.cast_one] at hc ⊢
        exact hc
    _ ≤ (N : ℝ) ^ j / P := hstep
/-! ## VI. Fubini bridge: Ramanujan expansion of `symPartialSum` -/

/-- For even `j ≥ 2`, `symPartialSum` reduces to twice the one-sided moment sum. -/
lemma sym_moment_eq (N j : ℕ) (hj : Even j) (hj1 : 1 ≤ j) :
    symPartialSum N (fun k : ℤ => (k : ℝ) ^ j * kappa N k)
      = 2 * ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) ^ j * kappa N (((k + 1 : ℕ)) : ℤ)) := by
  have h := symPartialSum_congr_pow N j (fun k : ℤ => (k : ℝ) ^ j * kappa N k) ?_ ?_
  · rw [h, Even.neg_one_pow hj]
    norm_num
  · change ((0 : ℤ) : ℝ) ^ j * kappa N 0 = 0
    rw [Int.cast_zero]
    have hz : (0 : ℝ) ^ j = 0 := zero_pow (by omega)
    rw [hz, zero_mul]
  · intro k
    change ((-k : ℤ) : ℝ) ^ j * kappa N (-k) = (-1 : ℝ) ^ j * (((k : ℤ) : ℝ) ^ j * kappa N k)
    rw [kappa_even N k]
    rw [show ((-k : ℤ) : ℝ) = -((k : ℤ) : ℝ) from by exact_mod_cast (Int.cast_neg k)]
    rw [neg_pow]
    ring
/-- Pointwise expansion (Int→Real coercion form of `k+1`, strictly aligned with `kappa_ramanujan_expansion`). -/
lemma moment_summand_eq (N j k : ℕ) (hj1 : 1 ≤ j)
    (hN2P : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (((((k + 1 : ℕ)) : ℤ) : ℝ)) ^ j * kappa N (((k + 1 : ℕ)) : ℤ)
      = -(1 / Real.pi) * ∑ q ∈ ramanujanD N,
          ((((((k + 1 : ℕ)) : ℤ) : ℝ)) ^ (j - 1) * ramanujanSum q (k + 1)
            * Real.sin (2 * Real.pi * ((((k + 1 : ℕ)) : ℤ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))) := by
  set x : ℝ := ((((k + 1 : ℕ)) : ℤ) : ℝ) with hx
  set D : Finset ℕ := ramanujanD N with hD
  set S : ℝ := ∑ q ∈ D, ramanujanSum q (k + 1) * Real.sin (2 * Real.pi * x * paramP N / ((q : ℝ) * (N : ℝ))) with hS
  have hk1 : (((k + 1 : ℕ)) : ℤ) ≠ 0 := by exact_mod_cast (by omega : (k + 1 : ℕ) ≠ 0)
  have hxne : x ≠ 0 := by rw [hx]; exact_mod_cast hk1
  have hraw := kappa_ramanujan_expansion N (((k + 1 : ℕ)) : ℤ) hk1 hN2P
  simp only [Int.natAbs_natCast] at hraw
  have hexp : kappa N (((k + 1 : ℕ)) : ℤ) = -(1 / (Real.pi * x)) * S := by
    rw [hS]
    rw [hD]
    rw [show ramanujanD N = (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q) from rfl]
    rw [hx]
    simpa using hraw
  have hXj : x ^ j = x ^ (j - 1) * x := by
    have hj1' : j = (j - 1) + 1 := by omega
    nth_rewrite 1 [hj1']
    rw [pow_succ]
  have hmain : x ^ j * kappa N (((k + 1 : ℕ)) : ℤ) = -(1 / Real.pi) * (x ^ (j - 1) * S) := by
    rw [hexp, hXj]
    field_simp [hxne]
  rw [show (((((k + 1 : ℕ)) : ℤ) : ℝ)) ^ j * kappa N (((k + 1 : ℕ)) : ℤ)
      = -(1 / Real.pi) * (x ^ (j - 1) * S) from by rw [hx]; exact hmain]
  rw [hS, Finset.mul_sum]
  rw [hx, hD]
  congr 1
  refine Finset.sum_congr rfl (fun q _ => ?_)
  ring

/-- Ramanujan expansion of the one-sided moment (sum over `k` + Fubini). -/
lemma moment_expand (N j : ℕ) (hj1 : 1 ≤ j)
    (hN2P : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ k ∈ Finset.range N, ((((k + 1 : ℕ)) : ℤ) : ℝ) ^ j * kappa N (((k + 1 : ℕ)) : ℤ))
      = -(1 / Real.pi) * ∑ q ∈ ramanujanD N, ∑ k ∈ Finset.range N,
          ((((((k + 1 : ℕ)) : ℤ) : ℝ)) ^ (j - 1) * ramanujanSum q (k + 1)
            * Real.sin (2 * Real.pi * ((((k + 1 : ℕ)) : ℤ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))) := by
  rw [Finset.sum_congr rfl (fun k _ => moment_summand_eq N j k hj1 hN2P)]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]

/-- Swap the order of `↑↑(k+1)` and the `sin` argument into the target form. -/
lemma moment_expand' (N j : ℕ) (hj1 : 1 ≤ j)
    (hN2P : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ k ∈ Finset.range N, ((((k + 1 : ℕ)) : ℤ) : ℝ) ^ j * kappa N (((k + 1 : ℕ)) : ℤ))
      = -(1 / Real.pi) * ∑ q ∈ ramanujanD N, ∑ k ∈ Finset.range N,
          (((k + 1 : ℕ) : ℝ) ^ (j - 1) * ramanujanSum q (k + 1)
            * Real.sin (2 * Real.pi * paramP N / ((q : ℝ) * (N : ℝ)) * ((k + 1 : ℕ) : ℝ))) := by
  rw [moment_expand N j hj1 hN2P]
  congr 1
  refine Finset.sum_congr rfl (fun q _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hcast : ((((k + 1 : ℕ)) : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hsin : Real.sin (2 * Real.pi * ((((k + 1 : ℕ)) : ℤ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))
      = Real.sin (2 * Real.pi * paramP N / ((q : ℝ) * (N : ℝ)) * ((((k + 1 : ℕ)) : ℤ) : ℝ)) := by
    congr 1; ring
  rw [hsin, hcast]/-! ## VII. Summing over `q` (q=1 main term + q≥2 blocks) -/

/-- Inner sum (`q` fixed). -/
noncomputable def innerQ (N j q : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (j - 1) * ramanujanSum q (k + 1)
    * Real.sin (2 * Real.pi * paramP N / ((q : ℝ) * (N : ℝ)) * ((k + 1 : ℕ) : ℝ))

/-- The inner sum for `q = 1` equals a pure sine sum. -/
lemma innerQ_one (N j : ℕ) :
    innerQ N j 1 = ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (j - 1)
      * Real.sin (2 * Real.pi * paramP N / (N : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
  unfold innerQ
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [ramanujanSum_one_eq_one]
  ring

/-- `2P ≤ N` (from `2P² ≤ N` and `P ≥ 1`). -/
lemma two_paramP_le (N : ℕ) (hN2P : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    2 * paramP N ≤ (N : ℝ) := by
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0 : ℝ) < paramP N := paramP_pos N
  nlinarith

/-- `P ≤ N`. -/
lemma paramP_le_N (N : ℕ) (hN2P : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    paramP N ≤ (N : ℝ) := by
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0 : ℝ) < paramP N := paramP_pos N
  nlinarith

/-- `D ⊆ {1, ..., ⌊P⌋}`: its elements satisfy `1 ≤ q ≤ ⌊P⌋`. -/
lemma mem_ramanujanD_le (N q : ℕ) (hq : q ∈ ramanujanD N) :
    0 < q ∧ q ≤ Nat.floor (paramP N) := by
  unfold ramanujanD at hq
  obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
  have hlt : q < Nat.floor (paramP N) + 1 := Finset.mem_range.mp hq1
  exact ⟨hq2, by omega⟩

/-- Single-block bound for `q ≥ 2` and `q ≤ P`. -/
lemma innerQ_ge_two_le (N j q : ℕ) (hj1 : 1 ≤ j) (hj2 : 2 ≤ j) (hN2P : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hq : 2 ≤ q) (hqP : (q : ℝ) ≤ paramP N) :
    |innerQ N j q| ≤ ((j : ℝ) + 2 * Real.pi + 1) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 2) := by
  have hPpos : (0 : ℝ) < paramP N := paramP_pos N
  have hPleN : paramP N ≤ (N : ℝ) := paramP_le_N N hN2P
  have hqN : q ≤ N := by
    have h1 : (q : ℝ) ≤ (N : ℝ) := le_trans hqP hPleN
    exact_mod_cast h1
  have hbound := q_ge_two_bound N j q (paramP N) hj2 hj1 hq hqN hPpos
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hNnn : (0 : ℝ) ≤ (N : ℝ) ^ (j - 1) := by positivity
  have hq2le : (q : ℝ) ^ 2 ≤ (paramP N) ^ 2 := by
    exact pow_le_pow_left₀ hqnn hqP 2
  have hqqP : (q : ℝ) ≤ paramP N := hqP
  -- enlarge term by term
  have e1 : (j : ℝ) * (N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2
      ≤ (j : ℝ) * (N : ℝ) ^ (j - 1) * (paramP N) ^ 2 := by
    apply mul_le_mul_of_nonneg_left hq2le (by positivity)
  have e2 : 2 * Real.pi * paramP N * (N : ℝ) ^ (j - 1) * (q : ℝ)
      ≤ 2 * Real.pi * paramP N * (N : ℝ) ^ (j - 1) * paramP N := by
    apply mul_le_mul_of_nonneg_left hqqP (by positivity)
  have e3 : (q : ℝ) ^ 2 * (N : ℝ) ^ (j - 1) ≤ (paramP N) ^ 2 * (N : ℝ) ^ (j - 1) :=
    mul_le_mul_of_nonneg_right hq2le hNnn
  have hfin : (j : ℝ) * (N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2
        + 2 * Real.pi * paramP N * (N : ℝ) ^ (j - 1) * (q : ℝ) + (q : ℝ) ^ 2 * (N : ℝ) ^ (j - 1)
      ≤ ((j : ℝ) + 2 * Real.pi + 1) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 2) := by
    nlinarith [e1, e2, e3]
  calc |innerQ N j q| ≤ (j : ℝ) * (N : ℝ) ^ (j - 1) * (q : ℝ) ^ 2
        + 2 * Real.pi * paramP N * (N : ℝ) ^ (j - 1) * (q : ℝ) + (q : ℝ) ^ 2 * (N : ℝ) ^ (j - 1) := hbound
    _ ≤ ((j : ℝ) + 2 * Real.pi + 1) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 2) := hfin

/-- The cardinality of `D \ {1}` is ≤ 2P. -/
lemma card_D_ne_one_le (N : ℕ) :
    ((ramanujanD N).filter (fun q => ¬ q = 1)).card ≤ 2 * Nat.floor (paramP N) + 2 := by
  unfold ramanujanD
  refine le_trans (Finset.card_filter_le _ _) ?_
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Finset.card_range]
  omega

/-- Bound for the sum over `q`:
`|Σ_{q∈D} innerQ N j q| ≤ (2j+4π+3)·N^j/P` (under `2P² ≤ N`, `P⁴ ≤ N`). -/
lemma sum_over_q_bound (N j : ℕ) (hj1 : 1 ≤ j) (hj2 : 2 ≤ j)
    (hN2P : 2 * paramP N * paramP N ≤ (N : ℝ)) (hP4 : (paramP N) ^ 4 ≤ (N : ℝ)) :
    |∑ q ∈ ramanujanD N, innerQ N j q| ≤ ((4 * (j : ℝ) + 8 * Real.pi + 5)) * ((N : ℝ) ^ j / paramP N) := by
  have hP1 : (1 : ℝ) ≤ paramP N := paramP_ge_one N
  have hPpos : (0 : ℝ) < paramP N := paramP_pos N
  have hPleN : paramP N ≤ (N : ℝ) := paramP_le_N N hN2P
  have h2PleN : 2 * paramP N ≤ (N : ℝ) := two_paramP_le N hN2P
  have hNpos : (0 : ℝ) < (N : ℝ) := by nlinarith [hPpos, hN2P]
  -- split
  have hsplit : (∑ q ∈ ramanujanD N, innerQ N j q)
      = (∑ q ∈ (ramanujanD N).filter (fun q => q = 1), innerQ N j q)
        + ∑ q ∈ (ramanujanD N).filter (fun q => ¬ q = 1), innerQ N j q := by
    rw [Finset.sum_filter_add_sum_filter_not (s := ramanujanD N) (p := fun q => q = 1)
      (f := fun q => innerQ N j q)]
  -- q = 1 part
  have h1 : |∑ q ∈ (ramanujanD N).filter (fun q => q = 1), innerQ N j q| ≤ (N : ℝ) ^ j / paramP N := by
    have hsingle : (∑ q ∈ (ramanujanD N).filter (fun q => q = 1), innerQ N j q) = innerQ N j 1 := by
      rw [Finset.sum_filter]
      rw [Finset.sum_ite_eq']
      have hmem : (1 : ℕ) ∈ ramanujanD N := by
        unfold ramanujanD
        rw [Finset.mem_filter, Finset.mem_range]
        constructor
        · have h2 : (1 : ℕ) ≤ Nat.floor (paramP N) := Nat.le_floor (by exact_mod_cast hP1)
          omega
        · norm_num
      rw [if_pos hmem]
    rw [hsingle, innerQ_one]
    exact q_one_bound N j (paramP N) hj1 hPpos h2PleN
  -- q ≠ 1 part
  have h2 : |∑ q ∈ (ramanujanD N).filter (fun q => ¬ q = 1), innerQ N j q|
      ≤ (2 * Nat.floor (paramP N) + 2 : ℕ) * (((j : ℝ) + 2 * Real.pi + 1) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 2)) := by
    calc |∑ q ∈ (ramanujanD N).filter (fun q => ¬ q = 1), innerQ N j q|
        ≤ ∑ q ∈ (ramanujanD N).filter (fun q => ¬ q = 1), |innerQ N j q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ (ramanujanD N).filter (fun q => ¬ q = 1),
            (((j : ℝ) + 2 * Real.pi + 1) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 2)) := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          obtain ⟨hqD, hqne⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqpos, hqlefloor⟩ := mem_ramanujanD_le N q hqD
          have hq2 : 2 ≤ q := by omega
          have hqP : (q : ℝ) ≤ paramP N := by
            have h1 : (q : ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast hqlefloor
            exact le_trans h1 (Nat.floor_le (le_of_lt hPpos))
          exact innerQ_ge_two_le N j q hj1 hj2 hN2P hq2 hqP
      _ = ((ramanujanD N).filter (fun q => ¬ q = 1)).card
            * (((j : ℝ) + 2 * Real.pi + 1) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Nat.floor (paramP N) + 2 : ℕ)
            * (((j : ℝ) + 2 * Real.pi + 1) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_D_ne_one_le N
  -- combine numerically
  have hfloor_real : ((2 * Nat.floor (paramP N) + 2 : ℕ) : ℝ) ≤ 4 * paramP N := by
    have h1 : ((Nat.floor (paramP N) : ℕ) : ℝ) ≤ paramP N := Nat.floor_le (le_of_lt hPpos)
    push_cast
    nlinarith
  -- key: N^{j-1}P²·P = N^{j-1}P³ ≤ N^j/P
  have hkey : (N : ℝ) ^ (j - 1) * (paramP N) ^ 3 ≤ (N : ℝ) ^ j / paramP N := by
    have hNj : (N : ℝ) ^ j = (N : ℝ) ^ (j - 1) * (N : ℝ) := by
      have hj1' : j = (j - 1) + 1 := by omega
      nth_rewrite 1 [hj1']
      rw [pow_succ]
    rw [hNj]
    have hNnn : (0 : ℝ) ≤ (N : ℝ) ^ (j - 1) := by positivity
    rw [le_div_iff₀ hPpos]
    calc (N : ℝ) ^ (j - 1) * (paramP N) ^ 3 * paramP N
        = (N : ℝ) ^ (j - 1) * ((paramP N) ^ 4) := by ring
      _ ≤ (N : ℝ) ^ (j - 1) * (N : ℝ) := mul_le_mul_of_nonneg_left hP4 hNnn
  -- merge
  have htri : |∑ q ∈ ramanujanD N, innerQ N j q|
      ≤ |∑ q ∈ (ramanujanD N).filter (fun q => q = 1), innerQ N j q|
        + |∑ q ∈ (ramanujanD N).filter (fun q => ¬ q = 1), innerQ N j q| := by
    rw [hsplit]
    exact abs_add_le _ _
  have hcoef : (0 : ℝ) ≤ ((j : ℝ) + 2 * Real.pi + 1) := by positivity
  calc |∑ q ∈ ramanujanD N, innerQ N j q|
      ≤ |∑ q ∈ (ramanujanD N).filter (fun q => q = 1), innerQ N j q|
        + |∑ q ∈ (ramanujanD N).filter (fun q => ¬ q = 1), innerQ N j q| := htri
    _ ≤ (N : ℝ) ^ j / paramP N
        + (2 * Nat.floor (paramP N) + 2 : ℕ) * (((j : ℝ) + 2 * Real.pi + 1) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 2)) :=
        add_le_add h1 h2
    _ ≤ (N : ℝ) ^ j / paramP N
        + (4 * paramP N) * (((j : ℝ) + 2 * Real.pi + 1) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 2)) := by
        have h2' : ((2 * Nat.floor (paramP N) + 2 : ℕ) : ℝ) * (((j : ℝ) + 2 * Real.pi + 1) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 2))
            ≤ (4 * paramP N) * (((j : ℝ) + 2 * Real.pi + 1) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 2)) := by
          apply mul_le_mul_of_nonneg_right hfloor_real (by positivity)
        linarith [h2']
    _ = (N : ℝ) ^ j / paramP N + (4 * ((j : ℝ) + 2 * Real.pi + 1)) * ((N : ℝ) ^ (j - 1) * (paramP N) ^ 3) := by
        ring
    _ ≤ (N : ℝ) ^ j / paramP N + (4 * ((j : ℝ) + 2 * Real.pi + 1)) * ((N : ℝ) ^ j / paramP N) := by
        have hc : (0 : ℝ) ≤ 4 * ((j : ℝ) + 2 * Real.pi + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hkey hc]
    _ = ((4 * (j : ℝ) + 8 * Real.pi + 5)) * ((N : ℝ) ^ j / paramP N) := by ring
/-! ## VIII. Final form of Lemma 17.3a (the statement left open in Ch17) -/

set_option maxHeartbeats 800000 in
/-- **Lemma 17.3a (original L2145)**: for even `j ≥ 2`,
`|Σ_{|k|≤N} k^j κ(k)| ≤ C·N^j/P`. -/
theorem kappa_even_moment_bound' (j : ℕ) (hj : Even j) (hj2 : 2 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      |symPartialSum N (fun k : ℤ => (k : ℝ) ^ j * kappa N k)|
        ≤ C * ((N : ℝ) ^ j / paramP N) := by
  have hCpos : (0 : ℝ) < (2 / Real.pi) * (4 * (j : ℝ) + 8 * Real.pi + 5) + 1 := by
    have h1 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hpi := Real.pi_pos
    positivity
  refine ⟨(2 / Real.pi) * (4 * (j : ℝ) + 8 * Real.pi + 5) + 1, hCpos, ?_⟩
  filter_upwards [paramP_sq_le_eventually, eventually_paramP_pow4_le'] with N hN2P hP4
  have hj1 : 1 ≤ j := by omega
  have hsym := sym_moment_eq N j hj hj1
  have hexp := moment_expand' N j hj1 hN2P
  -- bridge the Nat and Int coercions
  have hbridge : (∑ k ∈ Finset.range N, ((((k + 1 : ℕ)) : ℤ) : ℝ) ^ j * kappa N (((k + 1 : ℕ)) : ℤ))
      = ∑ k ∈ Finset.range N, (((k + 1 : ℕ)) : ℝ) ^ j * kappa N (((k + 1 : ℕ)) : ℤ) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hcast : ((((k + 1 : ℕ)) : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
  -- bound for the inner sum
  have hsumbound := sum_over_q_bound N j hj1 hj2 hN2P hP4
  have hPpos := paramP_pos N
  have hXnn : (0 : ℝ) ≤ (N : ℝ) ^ j / paramP N := by positivity
  have hinner : |∑ q ∈ ramanujanD N, innerQ N j q|
      ≤ (4 * (j : ℝ) + 8 * Real.pi + 5) * ((N : ℝ) ^ j / paramP N) := by
    have h1 := hsumbound
    have heq : ((2 * (j : ℝ) + 4 * Real.pi + 3)) * ((N : ℝ) ^ j / paramP N)
        ≤ (4 * (j : ℝ) + 8 * Real.pi + 5) * ((N : ℝ) ^ j / paramP N) := by
      apply mul_le_mul_of_nonneg_right _ hXnn
      linarith [Real.pi_pos]
    linarith [h1, heq]
  -- assembly
  have hmain : symPartialSum N (fun k : ℤ => (k : ℝ) ^ j * kappa N k)
      = 2 * (-(1 / Real.pi) * ∑ q ∈ ramanujanD N, innerQ N j q) := by
    rw [hsym, ← hbridge, hexp]
    rfl
  rw [hmain, abs_mul, abs_mul]
  have hpi : |-(1 / Real.pi)| = 1 / Real.pi := by
    rw [abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / Real.pi)]
  rw [hpi]
  have hC : (0 : ℝ) ≤ 4 * (j : ℝ) + 8 * Real.pi + 5 := by positivity
  calc |(2 : ℝ)| * ((1 / Real.pi) * |∑ q ∈ ramanujanD N, innerQ N j q|)
      = 2 * ((1 / Real.pi) * |∑ q ∈ ramanujanD N, innerQ N j q|) := by norm_num
    _ ≤ 2 * ((1 / Real.pi) * ((4 * (j : ℝ) + 8 * Real.pi + 5) * ((N : ℝ) ^ j / paramP N))) := by
        have hpi' : (0 : ℝ) ≤ 1 / Real.pi := by positivity
        have := mul_le_mul_of_nonneg_left hinner hpi'
        nlinarith [this]
    _ = ((2 / Real.pi) * (4 * (j : ℝ) + 8 * Real.pi + 5)) * ((N : ℝ) ^ j / paramP N) := by
        field_simp
    _ ≤ ((2 / Real.pi) * (4 * (j : ℝ) + 8 * Real.pi + 5) + 1) * ((N : ℝ) ^ j / paramP N) := by
        nlinarith [hXnn]

end Goldbach.EvenMoment

/-! ## Lemma 17.3a: sharp bound for even moments (formerly left unproved) -/

/-- **Lemma 17.3a** (original L2145): for even `j ≥ 2`, `|Σ_{|k|≤N} k^j κ(k)| ≤ C·N^j/P`. -/
theorem kappa_even_moment_bound (j : ℕ) (hj : Even j) (hj2 : 2 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      |symPartialSum N (fun k => (k : ℝ) ^ j * kappa N k)| ≤ C * ((N : ℝ) ^ j / paramP N) :=
  Goldbach.EvenMoment.kappa_even_moment_bound' j hj hj2
end
