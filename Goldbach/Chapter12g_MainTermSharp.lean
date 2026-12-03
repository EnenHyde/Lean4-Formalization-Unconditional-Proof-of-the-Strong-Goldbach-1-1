import Goldbach.Chapter12d_MainTerm
import Goldbach.Chapter12f_Tail

/-!
# Chapter 12g: Exact error separation for the main term (structure of the original (12.4) + (12.5))

Using the exact kernel integral from Ch12f (Lemma 10.6 / equation (12.3)):
`MainSum = N·CoeffSum − (Q/π²)·FejerSum + O(Σ|c_q|μ²q²Q²/(φ²N))`.
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.MainTermSharp

open Goldbach.MainTerm

set_option maxHeartbeats 1600000 in
/-- Notation: Fejér correction sum `Σ_q c_q(−N)(μ/φ)²·q` (original (12.5)). -/
noncomputable def FejerSum (N : ℕ) : ℂ :=
  ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
    (ramanujanSum q N : ℂ) * ((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (q : ℂ)

set_option maxHeartbeats 2400000 in
/-- **Exact error separation for the main term**:
`MainSum = N·CoeffSum − (Q/π²)·FejerSum + error`,
`‖MainSum − N·CoeffSum + (Q/π²)·FejerSum‖ ≤ Σ_q |c_q|(μ²/φ²)·q²Q²/(π³N)`. -/
lemma Cmin_main_sharp_error (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) :
    ‖MainSum N - (N:ℂ) * CoeffSum N + ((paramQ N / Real.pi^2 : ℝ) : ℂ) * FejerSum N‖
      ≤ ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2)
            * (((q:ℝ)^2 * (paramQ N)^2) / (Real.pi^3 * (N:ℝ))) := by
  have hNpos : 1 ≤ N := by
    have hP1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
    have h2 : (2:ℝ) ≤ (N:ℝ) := by nlinarith [paramP_pos N]
    exact le_trans (by norm_num : 1 ≤ 2) (by exact_mod_cast h2)
  have hsplit : MainSum N - (N:ℂ) * CoeffSum N + ((paramQ N / Real.pi^2 : ℝ) : ℂ) * FejerSum N
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (ramanujanSum q N : ℂ) * ((moebius q : ℂ)/(eulerPhi q : ℂ))^2
            * (Jq N q - (N:ℂ) + (((q:ℝ) * paramQ N / Real.pi^2 : ℝ) : ℂ)) := by
    unfold MainSum CoeffSum FejerSum Jq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    push_cast
    ring
  rw [hsplit]
  refine le_trans (norm_sum_le _ _) ?_
  apply Finset.sum_le_sum
  intro q hq
  rw [Finset.mem_filter, Finset.mem_range] at hq
  have hqpos : 1 ≤ q := by omega
  have hJ := Goldbach.Tail.kernel_integral_error N q hNpos hqpos
  have hnorm : ‖(ramanujanSum q N : ℂ) * ((moebius q : ℂ)/(eulerPhi q : ℂ))^2
        * (Jq N q - (N:ℂ) + (((q:ℝ) * paramQ N / Real.pi^2 : ℝ) : ℂ))‖
      = |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2)
        * ‖Jq N q - (N:ℂ) + (((q:ℝ) * paramQ N / Real.pi^2 : ℝ) : ℂ)‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    rw [div_pow, sq_abs]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left hJ (by positivity)
set_option maxHeartbeats 1600000 in
/-- **Main-term coefficient sum = truncated singular series** (pure summatory rearrangement). -/
lemma CoeffSum_eq_singularSeriesTruncated (N : ℕ) :
    CoeffSum N = ((singularSeriesTruncated N (Nat.floor (paramP N)) : ℝ) : ℂ) := by
  unfold CoeffSum singularSeriesTruncated
  rw [show ((∑ q ∈ Finset.range (Nat.floor (paramP N) + 1),
        (moebius q)^2 * ramanujanSum q N / (eulerPhi q)^2 : ℝ) : ℂ)
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ((((moebius q)^2 * ramanujanSum q N / (eulerPhi q)^2 : ℝ)) : ℂ) from by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_range] at hq
    by_cases h0 : 0 < q
    · rw [if_pos h0]
    · rw [if_neg h0]
      have hq0 : q = 0 := by omega
      subst hq0
      simp [moebius_zero]]
  apply Finset.sum_congr rfl
  intro q hq
  push_cast
  ring

noncomputable def FejerSumR (N : ℕ) : ℝ :=
  ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
    ramanujanSum q N * (moebius q / eulerPhi q)^2 * (q:ℝ)

set_option maxHeartbeats 3200000 in
/-- **Double-sum decomposition of the Fejér correction sum** (structure of original §12.4 / Lemma 12.5):
`Σ_{q≤P} μ²(q)c_q q/φ(q)² = Σ_{g|N,g≤P} (g/φ(g))·Σ_{q'≤P/g,(q',N)=1} μ(q')q'/φ(q')²`
(both sides restricted to squarefree numbers; non-squarefree terms vanish). -/
lemma FejerSumR_decompose (N : ℕ) :
    FejerSumR N
      = ∑ g ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
            (fun g => g ∣ N ∧ Squarefree g),
          ((g:ℝ) / eulerPhi g)
            * (∑ q' ∈ (Finset.range (Nat.floor (paramP N) / g + 1)).filter
                (fun q' => 0 < q' ∧ Squarefree q' ∧ Nat.Coprime q' N),
                moebius q' * (q':ℝ) / (eulerPhi q')^2) := by
  unfold FejerSumR
  -- step 1: drop q=0, pass to squarefree
  have hstep1 : (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        ramanujanSum q N * (moebius q / eulerPhi q)^2 * (q:ℝ))
      = (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
          (fun q => 0 < q ∧ Squarefree q), ramanujanSum q N * (q:ℝ) / (eulerPhi q)^2) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mem_range] at hq
    by_cases h0 : 0 < q
    · by_cases hsq : Squarefree q
      · rw [if_pos h0, if_pos ⟨h0, hsq⟩]
        have hμ1 : (moebius q)^2 = 1 := (moebius_sq_eq_one_iff_squarefree q).mpr hsq
        rw [div_pow, hμ1, one_div]
        field_simp
      · rw [if_pos h0, if_neg (by tauto)]
        have hμ0 : moebius q = 0 := moebius_eq_zero_of_not_squarefree hsq
        rw [hμ0]
        simp
    · rw [if_neg h0, if_neg (by tauto)]
  rw [hstep1]
  -- step 2: sigma sum
  rw [show (∑ g ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
        (fun g => g ∣ N ∧ Squarefree g),
        ((g:ℝ) / eulerPhi g)
          * (∑ q' ∈ (Finset.range (Nat.floor (paramP N) / g + 1)).filter
              (fun q' => 0 < q' ∧ Squarefree q' ∧ Nat.Coprime q' N),
              moebius q' * (q':ℝ) / (eulerPhi q')^2))
      = ∑ g ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter
          (fun g => g ∣ N ∧ Squarefree g),
          ∑ q' ∈ (Finset.range (Nat.floor (paramP N) / g + 1)).filter
              (fun q' => 0 < q' ∧ Squarefree q' ∧ Nat.Coprime q' N),
            ((g:ℝ) / eulerPhi g) * (moebius q' * (q':ℝ) / (eulerPhi q')^2) from by
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum]]
  rw [← Finset.sum_sigma
    ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun g => g ∣ N ∧ Squarefree g))
    (fun g => (Finset.range (Nat.floor (paramP N) / g + 1)).filter
      (fun q' => 0 < q' ∧ Squarefree q' ∧ Nat.Coprime q' N))
    (fun p => ((p.1:ℝ) / eulerPhi p.1) * (moebius p.2 * (p.2:ℝ) / (eulerPhi p.2)^2))]
  refine Finset.sum_bij (fun q _ => Sigma.mk (q.gcd N) (q / q.gcd N)) ?_ ?_ ?_ ?_
  · -- mem
    intro q hq
    rw [Finset.mem_sigma]
    have hq_data := Finset.mem_filter.mp hq
    have hqP : q < Nat.floor (paramP N) + 1 := Finset.mem_range.mp (Finset.mem_of_mem_filter q hq)
    have hq_pos : 0 < q := hq_data.2.1
    have hsq : Squarefree q := hq_data.2.2
    constructor
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_of_le_of_lt (Nat.gcd_le_left N hq_pos) hqP, Nat.gcd_dvd_right q N,
        hsq.gcd_left N⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      have hg_pos : 0 < q.gcd N := Nat.gcd_pos_of_pos_left N hq_pos
      have hcop : Nat.Coprime (q / q.gcd N) N := coprime_div_gcd_N_of_squarefree q N hsq
      have hle : q / q.gcd N ≤ Nat.floor (paramP N) / q.gcd N :=
        Nat.div_le_div_right (by omega : q ≤ Nat.floor (paramP N))
      exact ⟨Nat.lt_succ_of_le hle, Nat.div_pos (Nat.gcd_le_left N hq_pos) hg_pos,
        Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q N)) hsq, hcop⟩
  · -- inj
    intro a ha b hb h
    injection h with hg hq'
    have ha_eq : a = a.gcd N * (a / a.gcd N) := by
      rw [Nat.mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left a N)).symm
    have hb_eq : b = b.gcd N * (b / b.gcd N) := by
      rw [Nat.mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left b N)).symm
    rw [ha_eq, hb_eq, hq', hg]
  · -- surj
    intro b hb
    rcases b with ⟨g, q'⟩
    refine ⟨g * q', ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      have hgP : g < Nat.floor (paramP N) + 1 :=
        Finset.mem_range.mp (Finset.mem_of_mem_filter g (Finset.mem_sigma.mp hb).1)
      have hg_data := Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1
      have hgN : g ∣ N := hg_data.2.1
      have hg_sq : Squarefree g := hg_data.2.2
      have hq'_data := Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2
      have hq'_pos : 0 < q' := hq'_data.2.1
      have hq'_sq : Squarefree q' := hq'_data.2.2.1
      have hq'N : Nat.Coprime q' N := hq'_data.2.2.2
      have hq'le : q' ≤ Nat.floor (paramP N) / g :=
        Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_of_mem_filter q' (Finset.mem_sigma.mp hb).2))
      have hg_pos : 0 < g := Nat.pos_of_ne_zero (by
        intro h0; rw [h0] at hg_sq
        exact (Nat.squarefree_iff_prime_squarefree.mp hg_sq) 2 Nat.prime_two (by norm_num : 2*2 ∣ 0))
      have hcop : Nat.Coprime g q' := (Nat.Coprime.coprime_dvd_right hgN hq'N).symm
      constructor
      · rw [Nat.lt_succ_iff, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hg_pos).mp hq'le
      · exact ⟨Nat.mul_pos hg_pos hq'_pos, (Nat.squarefree_mul hcop).mpr ⟨hg_sq, hq'_sq⟩⟩
    · -- the composite map equals the identity
      have hgP : g < Nat.floor (paramP N) + 1 :=
        Finset.mem_range.mp (Finset.mem_of_mem_filter g (Finset.mem_sigma.mp hb).1)
      have hgN : g ∣ N := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2.1
      have hq'N : Nat.Coprime q' N := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).2.2.2
      have hgcd : (g * q').gcd N = g := gcd_mul_coprime_left g q' N hgN hq'N
      have hg_sq : Squarefree g := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2.2
      have hg_pos : 0 < g := Nat.pos_of_ne_zero (by
        intro h0; rw [h0] at hg_sq
        exact (Nat.squarefree_iff_prime_squarefree.mp hg_sq) 2 Nat.prime_two (by norm_num : 2*2 ∣ 0))
      have hdiv : (g * q') / (g * q').gcd N = q' := by
        rw [hgcd]; exact Nat.mul_div_right q' hg_pos
      apply Sigma.ext
      · exact hgcd
      · exact heq_of_eq hdiv
  · -- values agree
    intro q hq
    have hq_data := Finset.mem_filter.mp hq
    have hq_pos : 0 < q := hq_data.2.1
    have hsq : Squarefree q := hq_data.2.2
    have hqP : q < Nat.floor (paramP N) + 1 := Finset.mem_range.mp (Finset.mem_of_mem_filter q hq)
    set g := q.gcd N with hg
    set q' := q / q.gcd N with hq'
    have hgN : g ∣ N := Nat.gcd_dvd_right q N
    have hcosq : Nat.Coprime q' N := coprime_div_gcd_N_of_squarefree q N hsq
    have hg_sq : Squarefree g := hsq.gcd_left N
    have hq'_sq : Squarefree q' := Squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q N)) hsq
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left N hq_pos
    have hq'_pos : 0 < q' := Nat.div_pos (Nat.gcd_le_left N hq_pos) hg_pos
    have hcop : Nat.Coprime g q' := (coprime_div_gcd_of_squarefree hsq).symm
    have hq_eq : q = g * q' := by
      rw [Nat.mul_comm]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left q N)).symm
    have hφ : eulerPhi q = eulerPhi g * eulerPhi q' := by
      have h := eulerPhi_mul g q' hcop
      rw [congrArg eulerPhi hq_eq]; exact h
    have hφg : eulerPhi g ≠ 0 := ne_of_gt (eulerPhi_pos g hg_pos)
    have hφq' : eulerPhi q' ≠ 0 := ne_of_gt (eulerPhi_pos q' hq'_pos)
    have hh := ramanujanSum_squarefree_holder q N hsq
    rw [show q.gcd N = g from rfl, show q / q.gcd N = q' from rfl] at hh
    rw [hh, hφ]
    rw [hq_eq]
    push_cast
    field_simp
set_option maxHeartbeats 1600000 in
/-- Relation between `FejerSum` (complex) and the real version `FejerSumR`. -/
lemma FejerSum_eq_ofReal_FejerSumR (N : ℕ) :
    FejerSum N = ((FejerSumR N : ℝ) : ℂ) := by
  unfold FejerSum FejerSumR
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro q _
  push_cast
  ring

end Goldbach.MainTermSharp
