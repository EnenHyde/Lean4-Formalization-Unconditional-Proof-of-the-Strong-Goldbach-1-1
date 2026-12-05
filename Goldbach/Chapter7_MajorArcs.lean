import Goldbach.Literature
import Goldbach.TotientSumEstimate

/-!
# Chapter 7: Construction of the Major Arcs

Objects of Chapter 7: the parameters P, Q, Delta_q (Definition 7.1), the single
arc M(q,a) and the unions M, m (Definition 7.2), mutual disjointness
(Lemma 7.4), measure (Lemma 7.5), integer isolation (Proposition 7.6),
d-fold separation (Proposition 7.7), and the admissible interval
(Proposition 7.8).

The arcs M and m are already declared in Goldbach.Definitions as
majorArcs and minorArcs; this file adds the single-arc object and the parameters.
-/

open scoped BigOperators

noncomputable section

/-- eta_P := L^{-3/4} (Definition 7.1), the exponent with Q = N^{1-eta_P}. -/
def paramEtaP (N : ℕ) : ℝ := (Real.log (N : ℝ)) ^ ((-3 : ℝ) / 4)

/-- P := e^{L^{1/4}} (Definition 7.1), the major-arc cutoff. -/
def paramP (N : ℕ) : ℝ := arcCutoff N

/-- Q := N / P = N^{1-eta_P} (Definition 7.1). -/
def paramQ (N : ℕ) : ℝ := arcScale N

/-- Delta_q := 1/(q Q) = P/(q N) (Definition 7.1), the width of the arc with denominator q. -/
def paramDelta (N : ℕ) (q : ℕ) : ℝ :=
  1 / ((q : ℝ) * paramQ N)

lemma paramDelta_pos (N q : ℕ) (hN : 0 < N) (hq : 0 < q) : 0 < paramDelta N q := by
  unfold paramDelta paramQ arcScale arcCutoff
  positivity

lemma paramDelta_lt_half (N q : ℕ) (hq : 0 < q) (hN3 : 3 ≤ N) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) : paramDelta N q < 1 / 2 := by
  have hdelta : paramDelta N q = paramP N / ((q : ℝ) * (N : ℝ)) := by
    unfold paramDelta paramQ arcScale paramP
    field_simp [ne_of_gt (by exact_mod_cast (by omega : 0 < N) : 0 < (N : ℝ))]
  rw [hdelta]
  have hqN : 0 < (q : ℝ) * (N : ℝ) := by positivity
  rw [div_lt_iff₀ hqN]
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hq2 : 1 ≤ (q : ℝ) ^ 2 := by nlinarith [sq_nonneg (q : ℝ), hq1]
  have h2N_lt : 2 * (N : ℝ) < ((q : ℝ) * (N : ℝ)) ^ 2 := by
    rw [mul_pow]
    nlinarith [hq2, hN3r, sq_nonneg (N : ℝ)]
  have h4P : 4 * paramP N * paramP N ≤ 2 * (N : ℝ) := by nlinarith [hN]
  have hlt : 4 * paramP N * paramP N < ((q : ℝ) * (N : ℝ)) ^ 2 := lt_of_le_of_lt h4P h2N_lt
  have h2P : (2 * paramP N) ^ 2 < ((q : ℝ) * (N : ℝ)) ^ 2 := by nlinarith [hlt]
  have h2P_abs : |2 * paramP N| < |(q : ℝ) * (N : ℝ)| := sq_lt_sq.mp h2P
  have hP_nonneg : 0 ≤ paramP N := by unfold paramP arcCutoff; positivity
  have h2P_lt : 2 * paramP N < (q : ℝ) * (N : ℝ) := by
    simpa [abs_of_nonneg (by nlinarith [hP_nonneg] : 0 ≤ 2 * paramP N), abs_of_nonneg (le_of_lt hqN)] using h2P_abs
  nlinarith [h2P_lt]

lemma paramP_pos (N : ℕ) : 0 < paramP N := by
  unfold paramP arcCutoff
  positivity

lemma paramP_ge_one (N : ℕ) : 1 ≤ paramP N := by
  unfold paramP arcCutoff
  by_cases hN : N = 0
  · subst hN; norm_num [arcCutoff]
  · have h1 : 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hN))
    exact Real.one_le_exp (by
      exact Real.rpow_nonneg (Real.log_nonneg h1) ((1 : ℝ) / 4))

lemma zero_mem_majorArcs (N : ℕ) : (0 : ℝ) ∈ majorArcs N := by
  unfold majorArcs
  constructor
  · norm_num
  constructor
  · norm_num
  refine ⟨1, by norm_num, ?_, 0, by norm_num, ?_, ?_⟩
  · simpa [paramP] using paramP_ge_one N
  · norm_num [Nat.Coprime]
  · rw [arcHalfWidth]
    norm_num [distToInteger_zero]
    have hpos : 0 ≤ arcScale N := by
      unfold arcScale arcCutoff
      exact div_nonneg (Nat.cast_nonneg N) (le_of_lt (Real.exp_pos _))
    have h' : 0 ≤ 1 / arcScale N := one_div_nonneg.mpr hpos
    simpa using h'

lemma zero_not_mem_minorArcs (N : ℕ) : (0 : ℝ) ∉ minorArcs N := by
  intro h
  exact h.2 (zero_mem_majorArcs N)

noncomputable def minorArcsIndicator (N : ℕ) : ℝ → ℂ := Set.indicator (minorArcs N) (fun _ => (1 : ℂ))

/-- χ_𝔪(0) = 0. -/
lemma minorArcsIndicator_zero (N : ℕ) : minorArcsIndicator N 0 = 0 := by
  unfold minorArcsIndicator
  simp [zero_not_mem_minorArcs N]

lemma paramP_gt_one (N : ℕ) (hN2 : 2 ≤ N) : 1 < paramP N := by
  unfold paramP arcCutoff
  have h1lt : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos h1lt
  have hrpow : 0 < Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hlog _
  exact Real.one_lt_exp_iff.mpr hrpow

lemma hNpos_of_hN (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) : 0 < N := by
  have hP : 0 < paramP N := paramP_pos N
  have h : 0 < 2 * paramP N * paramP N := by positivity
  have hNpos : 0 < (N : ℝ) := lt_of_lt_of_le h hN
  exact_mod_cast hNpos

lemma hN3_of_hN (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) : 3 ≤ N := by
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hNge2 : 2 ≤ (N : ℝ) := by nlinarith [hN, hP1]
  have hN2nat : 2 ≤ N := by exact_mod_cast hNge2
  have hPgt : 1 < paramP N := paramP_gt_one N hN2nat
  have hgt2 : 2 < (N : ℝ) := by nlinarith [hN, hPgt]
  have hN3 : 3 ≤ N := by
    have h : 2 < N := by exact_mod_cast hgt2
    exact Nat.succ_le_of_lt h
  exact hN3

/-- The single major arc `M(q,a) = [a/q − Δ_q, a/q + Δ_q]` (Definition 7.2). -/
def majorArc (N : ℕ) (q : ℕ) (a : ℕ) : Set ℝ :=
  {x | 0 ≤ x ∧ x ≤ 1 ∧ distToInteger (x - (a : ℝ) / (q : ℝ)) ≤ paramDelta N q}

/-! ## Helper lemmas for §7.4 -/

/-- For |x| < 1, distToInteger x = min |x| (1 - |x|). -/
lemma distToInteger_eq_min_abs (x : ℝ) (hx : |x| < 1) :
    distToInteger x = min |x| (1 - |x|) := by
  rw [distToInteger]
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0]
    have hx_lt1 : x < 1 := by rwa [abs_of_nonneg hx0] at hx
    by_cases hx_eq0 : x = 0
    · subst hx_eq0; simp
    · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_eq0)
      have hfloor : Int.floor x = 0 := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hx0, by simpa using hx_lt1⟩
      have hceil : Int.ceil x = 1 := Int.ceil_eq_iff.mpr ⟨by simpa using hx_pos, by simpa using (le_of_lt hx_lt1)⟩
      simp [hfloor, hceil]
  · have hx_neg : x < 0 := lt_of_not_ge hx0
    rw [abs_of_neg hx_neg] at hx ⊢
    have hx_gt_neg1 : -1 < x := by nlinarith [hx]
    have hfloor : Int.floor x = -1 := Int.floor_eq_iff.mpr ⟨by simpa using (le_of_lt hx_gt_neg1), by simpa using hx_neg⟩
    have hceil : Int.ceil x = 0 := Int.ceil_eq_iff.mpr ⟨by simpa using hx_gt_neg1, by simpa using (le_of_lt hx_neg)⟩
    simp [hfloor, hceil]
    ac_rfl
/-- distToInteger x ≤ |x| (0 is an integer). -/
lemma distToInteger_le_abs (x : ℝ) : distToInteger x ≤ |x| := by
  rw [distToInteger]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have h : (0 : ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr hx)
    exact le_trans (min_le_left _ _) (by nlinarith)
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [abs_of_neg hx']
    have hle : x ≤ (0 : ℤ) := by exact_mod_cast (le_of_lt hx')
    have h : (Int.ceil x : ℝ) ≤ 0 := by exact_mod_cast (Int.ceil_le.mpr hle)
    exact le_trans (min_le_right _ _) (by nlinarith)
/-- The reduced fraction: m/d = a/q with q ≤ d and gcd(a,q)=1. -/
lemma reduced_fraction_nat (m d : ℕ) (hd : d ≠ 0) :
    ∃ a q : ℕ, (a : ℝ) / (q : ℝ) = (m : ℝ) / (d : ℝ) ∧ q ≤ d ∧ Nat.Coprime a q ∧ 1 ≤ q := by
  let g := Nat.gcd m d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hd)
  refine ⟨m / g, d / g, ?_, ?_, ?_, ?_⟩
  · have hm : m = g * (m / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m d)).symm
    have hd' : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m d)).symm
    have hmR : (m : ℝ) = (g : ℝ) * (↑(m / g) : ℝ) := by exact_mod_cast hm
    have hdR : (d : ℝ) = (g : ℝ) * (↑(d / g) : ℝ) := by exact_mod_cast hd'
    have hcross : (↑(m / g) : ℝ) * (d : ℝ) = (m : ℝ) * (↑(d / g) : ℝ) := by
      rw [hdR, hmR]
      ring
    have hq_ne : ((d / g : ℕ) : ℝ) ≠ 0 := by
      have h : g ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.gcd_dvd_right m d)
      have hpos : 0 < d / g := Nat.div_pos h hg_pos
      exact_mod_cast (hpos.ne' : d / g ≠ 0)
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    rw [div_eq_div_iff hq_ne hd_ne]
    exact hcross
  · exact Nat.div_le_self d g
  · exact Nat.coprime_div_gcd_div_gcd hg_pos
  · exact Nat.succ_le_of_lt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.gcd_dvd_right m d)) hg_pos)

/-- M(q,a) ⊆ 𝔐 for q ≤ P, a < q, gcd(a,q)=1. -/
lemma majorArc_subset_majorArcs (N q a : ℕ) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ paramP N)
    (ha : a < q) (hc : Nat.Coprime a q) :
    majorArc N q a ⊆ majorArcs N := by
  intro x hx
  refine ⟨hx.1, hx.2.1, q, hq, ?_, a, ha, hc, ?_⟩
  · simpa [paramP] using hqP
  · simpa [majorArc, paramDelta, paramQ, arcScale, arcHalfWidth] using hx.2.2


/-- Lemma 7.4 (mutual disjointness): if `2P² ≤ N`, the arcs `M(q,a)` (`q,q' ≤ P`)
    are pairwise disjoint. -/
lemma halfwidth_bound (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (q q' : ℕ)
    (hq : (q : ℝ) ≤ paramP N) (hq' : (q' : ℝ) ≤ paramP N) (hq_pos : 0 < q) (hq'_pos : 0 < q') :
    paramDelta N q + paramDelta N q' ≤ 1 / ((q : ℝ) * (q' : ℝ)) := by
  have hP_pos : 0 < paramP N := by
    unfold paramP arcCutoff
    exact Real.exp_pos _
  have hN_pos : 0 < (N : ℝ) := by
    have h2P2_pos : 0 < 2 * paramP N * paramP N := by positivity
    exact lt_of_lt_of_le h2P2_pos hN
  have hq_pos' : 0 < (q : ℝ) := by exact_mod_cast hq_pos
  have hq'_pos' : 0 < (q' : ℝ) := by exact_mod_cast hq'_pos
  -- paramDelta N q = P/(q*N),Δ_q+Δ_q' = P(q+q')/(qq'N) ≤ 2P²/(qq'N) ≤ 1/(qq')
  have hDelta : paramDelta N q + paramDelta N q' = (paramP N * ((q : ℝ) + (q' : ℝ))) / (((q : ℝ) * (q' : ℝ)) * (N : ℝ)) := by
    unfold paramDelta paramQ paramP arcScale
    field_simp [hq_pos', hq'_pos', hP_pos.ne', hN_pos.ne']
    ring
  rw [hDelta]
  -- P(q+q')/(qq'N) ≤ 2P²/(qq'N) ≤ 1/(qq')
  have hle1 : paramP N * ((q : ℝ) + (q' : ℝ)) ≤ 2 * paramP N * paramP N := by
    have hq_le : (q : ℝ) + (q' : ℝ) ≤ 2 * paramP N := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hq_le (le_of_lt hP_pos)]
  have hdenom_pos : 0 < ((q : ℝ) * (q' : ℝ)) * (N : ℝ) := mul_pos (mul_pos hq_pos' hq'_pos') hN_pos
  have hmain : paramP N * ((q : ℝ) + (q' : ℝ)) / (((q : ℝ) * (q' : ℝ)) * (N : ℝ)) ≤ 1 / ((q : ℝ) * (q' : ℝ)) := by
    field_simp [hdenom_pos.ne', (mul_pos hq_pos' hq'_pos').ne']
    nlinarith [hle1, hN]
  exact hmain

lemma center_separation (q q' a a' : ℕ) (hq : q ≠ 0) (hq' : q' ≠ 0) (ha : a < q) (ha' : a' < q')
    (hc : Nat.Coprime a q) (hc' : Nat.Coprime a' q') (hne : (q, a) ≠ (q', a')) :
    1 / ((q : ℝ) * (q' : ℝ)) ≤ distToInteger ((a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  have hq'_pos : 0 < q' := Nat.pos_of_ne_zero hq'
  have hq_pos' : 0 < (q : ℝ) := by exact_mod_cast hq_pos
  have hq'_pos' : 0 < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hdiff_ne : (a * q' : ℕ) ≠ (a' * q : ℕ) := by
    intro hEq
    by_cases ha0 : a = 0
    · have hq1 : q = 1 := by
        have hg : Nat.gcd a q = 1 := hc
        rw [ha0, Nat.gcd_zero_left] at hg
        exact hg
      have ha'_dvd : a' ∣ a := by
        have ha'_dvd_aq' : a' ∣ a * q' := ⟨q, hEq⟩
        exact (Nat.Coprime.dvd_of_dvd_mul_left hc' (by simpa [Nat.mul_comm] using ha'_dvd_aq'))
      have ha'0 : a' = 0 := by
        have ha'q_zero : a' * q = 0 := by
          rw [hEq.symm, ha0]
          simp
        exact (Nat.mul_eq_zero.mp ha'q_zero).resolve_right hq
      have hq'1 : q' = 1 := by
        have hg : Nat.gcd a' q' = 1 := hc'
        rw [ha'0, Nat.gcd_zero_left] at hg
        exact hg
      exact hne (by simp [hq1, ha0, hq'1, ha'0])
    · have ha_dvd : a ∣ a' := by
        have ha_dvd_aq : a ∣ a' * q := ⟨q', hEq.symm⟩
        exact (Nat.Coprime.dvd_of_dvd_mul_left hc (by simpa [Nat.mul_comm] using ha_dvd_aq))
      have ha'_dvd : a' ∣ a := by
        have ha'_dvd_aq' : a' ∣ a * q' := ⟨q, hEq⟩
        exact (Nat.Coprime.dvd_of_dvd_mul_left hc' (by simpa [Nat.mul_comm] using ha'_dvd_aq'))
      have ha_eq : a = a' := Nat.dvd_antisymm ha_dvd ha'_dvd
      have hq_eq : q = q' := by
        apply Nat.mul_left_cancel (Nat.pos_of_ne_zero ha0)
        rw [hEq, ha_eq, Nat.mul_comm]
      exact hne (by simp [hq_eq, ha_eq])
  have habs_ge : 1 / ((q : ℝ) * (q' : ℝ)) ≤ |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| := by
    have habs : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| = |((a * q' : ℕ) : ℝ) - ((a' * q : ℕ) : ℝ)| / ((q : ℝ) * (q' : ℝ)) := by
      rw [div_sub_div (a := (a : ℝ)) (b := (q : ℝ)) (c := (a' : ℝ)) (d := (q' : ℝ)) (hb := hq_pos'.ne') (hd := hq'_pos'.ne')]
      rw [abs_div]
      congr 1
      · norm_num; ring_nf
      · rw [abs_of_nonneg (le_of_lt (mul_pos hq_pos' hq'_pos'))]
    rw [habs]
    have hint : 1 ≤ |((a * q' : ℕ) : ℝ) - ((a' * q : ℕ) : ℝ)| := by
      have hz_ne : ((a * q' : ℕ) : ℤ) ≠ ((a' * q : ℕ) : ℤ) := by exact_mod_cast hdiff_ne
      have hz : (1 : ℤ) ≤ |(((a * q' : ℕ) : ℤ) - ((a' * q : ℕ) : ℤ))| := Int.one_le_abs (sub_ne_zero.mpr hz_ne)
      have hz_real : (1 : ℝ) ≤ |(((a * q' : ℕ) : ℤ) - ((a' * q : ℕ) : ℤ) : ℝ)| := by exact_mod_cast hz
      simpa [Int.cast_sub] using hz_real
    exact div_le_div_of_nonneg_right hint (le_of_lt (mul_pos hq_pos' hq'_pos'))
  have habs_le : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| ≤ 1 - 1 / ((q : ℝ) * (q' : ℝ)) := by
    have habs : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| = |((a * q' : ℕ) : ℝ) - ((a' * q : ℕ) : ℝ)| / ((q : ℝ) * (q' : ℝ)) := by
      rw [div_sub_div (a := (a : ℝ)) (b := (q : ℝ)) (c := (a' : ℝ)) (d := (q' : ℝ)) (hb := hq_pos'.ne') (hd := hq'_pos'.ne')]
      rw [abs_div]
      congr 1
      · norm_num; ring_nf
      · rw [abs_of_nonneg (le_of_lt (mul_pos hq_pos' hq'_pos'))]
    rw [habs]
    have haR : (a : ℝ) < (q : ℝ) := by exact_mod_cast ha
    have ha'R : (a' : ℝ) < (q' : ℝ) := by exact_mod_cast ha'
    have hnum : |((a * q' : ℕ) : ℝ) - ((a' * q : ℕ) : ℝ)| ≤ ((q : ℝ) * (q' : ℝ)) - 1 := by
      have ha_nonneg : 0 ≤ (a : ℝ) := by exact_mod_cast (Nat.zero_le a)
      have ha'_nonneg : 0 ≤ (a' : ℝ) := by exact_mod_cast (Nat.zero_le a')
      have hqR : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hq_pos)
      have hq'R : 1 ≤ (q' : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hq'_pos)
      have ha_le : (a : ℝ) ≤ (q : ℝ) - 1 := by
        have : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr ha)
        linarith
      have ha'_le : (a' : ℝ) ≤ (q' : ℝ) - 1 := by
        have : (a' : ℝ) + 1 ≤ (q' : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr ha')
        linarith
      rw [abs_le]
      constructor
      · push_cast
        nlinarith [ha_le, ha'_le, ha_nonneg, ha'_nonneg, hqR, hq'R]
      · push_cast
        nlinarith [ha_le, ha'_le, ha_nonneg, ha'_nonneg, hqR, hq'R]
    have hsub : ((q : ℝ) * (q' : ℝ) - 1) / ((q : ℝ) * (q' : ℝ)) = 1 - 1 / ((q : ℝ) * (q' : ℝ)) := by
      field_simp [hq_pos'.ne', hq'_pos'.ne']
    simpa [hsub] using (div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hq_pos' hq'_pos')))
  have hdist : 1 / ((q : ℝ) * (q' : ℝ)) ≤ distToInteger ((a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)) := by
    have hx_lt_one : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| < 1 := by
      have : 1 - 1 / ((q : ℝ) * (q' : ℝ)) < 1 := by
        have hrec : 0 < 1 / ((q : ℝ) * (q' : ℝ)) := by positivity
        linarith
      exact lt_of_le_of_lt habs_le this
    rw [distToInteger_eq_min_abs ((a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)) hx_lt_one]
    rw [le_min_iff]
    constructor
    · exact habs_ge
    · linarith [habs_le]
  exact hdist

lemma distToInteger_le_abs_sub_int (x : ℝ) (n : ℤ) : distToInteger x ≤ |x - (n : ℝ)| := by
  unfold distToInteger
  by_cases hn : (n : ℝ) ≤ (Int.floor x : ℝ)
  · have hnonneg : 0 ≤ x - (n : ℝ) := by linarith [Int.floor_le x]
    have hle : x - (Int.floor x : ℝ) ≤ x - (n : ℝ) := by linarith
    rw [abs_of_nonneg hnonneg]
    exact le_trans (min_le_left _ _) hle
  · have hfloor_lt : (Int.floor x : ℝ) < (n : ℝ) := lt_of_not_ge hn
    have hn_int : (Int.floor x : ℤ) < n := by exact_mod_cast hfloor_lt
    have hx_le_n : x ≤ (n : ℝ) := by
      have hx_lt : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
      have hfloor_add_le : (Int.floor x : ℝ) + 1 ≤ (n : ℝ) := by
        have : (Int.floor x : ℤ) + 1 ≤ n := by omega
        exact_mod_cast this
      exact le_of_lt (lt_of_lt_of_le hx_lt hfloor_add_le)
    have hceil : (Int.ceil x : ℤ) ≤ n := Int.ceil_le.mpr hx_le_n
    have hceil_le : (Int.ceil x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hceil
    have hnonneg : 0 ≤ (n : ℝ) - x := by linarith [Int.le_ceil x]
    have hle : (Int.ceil x : ℝ) - x ≤ (n : ℝ) - x := by linarith
    rw [abs_of_nonpos (by linarith : x - (n : ℝ) ≤ 0)]
    rw [neg_sub]
    exact le_trans (min_le_right _ _) hle

lemma distToInteger_neg (x : ℝ) : distToInteger (-x) = distToInteger x := by
  unfold distToInteger
  rw [Int.floor_neg, Int.ceil_neg]
  push_cast
  ring_nf
  rw [min_comm]

lemma distToInteger_add_le (x y : ℝ) : distToInteger (x + y) ≤ distToInteger x + distToInteger y := by
  let nx : ℤ := if x - (Int.floor x : ℝ) ≤ (Int.ceil x : ℝ) - x then Int.floor x else Int.ceil x
  let ny : ℤ := if y - (Int.floor y : ℝ) ≤ (Int.ceil y : ℝ) - y then Int.floor y else Int.ceil y
  have hx : distToInteger x = |x - (nx : ℝ)| := by
    unfold nx distToInteger
    by_cases h : x - (Int.floor x : ℝ) ≤ (Int.ceil x : ℝ) - x
    · rw [if_pos h, min_eq_left h, abs_of_nonneg (by linarith [Int.floor_le x])]
    · rw [if_neg h, min_eq_right (le_of_lt (lt_of_not_ge h)), abs_of_nonpos (by linarith [Int.le_ceil x] : x - (Int.ceil x : ℝ) ≤ 0)]
      ring
  have hy : distToInteger y = |y - (ny : ℝ)| := by
    unfold ny distToInteger
    by_cases h : y - (Int.floor y : ℝ) ≤ (Int.ceil y : ℝ) - y
    · rw [if_pos h, min_eq_left h, abs_of_nonneg (by linarith [Int.floor_le y])]
    · rw [if_neg h, min_eq_right (le_of_lt (lt_of_not_ge h)), abs_of_nonpos (by linarith [Int.le_ceil y] : y - (Int.ceil y : ℝ) ≤ 0)]
      ring
  have htri : distToInteger (x + y) ≤ |x + y - ((nx + ny : ℤ) : ℝ)| :=
    distToInteger_le_abs_sub_int (x + y) (nx + ny)
  have habs : |x + y - ((nx + ny : ℤ) : ℝ)| ≤ |x - (nx : ℝ)| + |y - (ny : ℝ)| := by
    have h : x + y - ((nx + ny : ℤ) : ℝ) = (x - (nx : ℝ)) + (y - (ny : ℝ)) := by
      rw [Int.cast_add]
      ring
    rw [h]
    exact abs_add_le _ _
  rw [hx, hy]
  exact le_trans htri habs


lemma halfwidth_bound_strict (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) (q q' : ℕ)
    (hqP : (q : ℝ) ≤ paramP N) (hq'P : (q' : ℝ) ≤ paramP N) (hq_pos : 0 < q) (hq'_pos : 0 < q') (hq_eq : q ≠ q') :
    paramDelta N q + paramDelta N q' < 1 / ((q : ℝ) * (q' : ℝ)) := by
  have hP_pos : 0 < paramP N := by unfold paramP arcCutoff; exact Real.exp_pos _
  have hN_pos : 0 < (N : ℝ) := by
    have h2P2_pos : 0 < 2 * paramP N * paramP N := by positivity
    exact lt_of_lt_of_le h2P2_pos hN
  have hq_pos' : 0 < (q : ℝ) := by exact_mod_cast hq_pos
  have hq'_pos' : 0 < (q' : ℝ) := by exact_mod_cast hq'_pos
  have hDelta : paramDelta N q + paramDelta N q' = (paramP N * ((q : ℝ) + (q' : ℝ))) / (((q : ℝ) * (q' : ℝ)) * (N : ℝ)) := by
    unfold paramDelta paramQ paramP arcScale
    field_simp [hq_pos', hq'_pos', hP_pos.ne', hN_pos.ne']
    ring
  rw [hDelta]
  -- P(q+q')/(qq'N) < 2P²/(qq'N) ≤ 1/(qq')
  have hqq_lt : (q : ℝ) + (q' : ℝ) < 2 * paramP N := by
    have hq_lt_or : q < q' ∨ q' < q := lt_or_gt_of_ne hq_eq
    rcases hq_lt_or with hq_lt | hq'_lt
    · have hq_lt_P : (q : ℝ) < paramP N := lt_of_lt_of_le (by exact_mod_cast hq_lt) hq'P
      nlinarith [hq_lt_P, hq'P]
    · have hq'_lt_P : (q' : ℝ) < paramP N := lt_of_lt_of_le (by exact_mod_cast hq'_lt) hqP
      nlinarith [hqP, hq'_lt_P]
  have hle : paramP N * ((q : ℝ) + (q' : ℝ)) < 2 * paramP N * paramP N := by
    nlinarith [hqq_lt, hP_pos]
  have hdenom_pos : 0 < ((q : ℝ) * (q' : ℝ)) * (N : ℝ) := mul_pos (mul_pos hq_pos' hq'_pos') hN_pos
  have hmain : paramP N * ((q : ℝ) + (q' : ℝ)) / (((q : ℝ) * (q' : ℝ)) * (N : ℝ)) < 1 / ((q : ℝ) * (q' : ℝ)) := by
    field_simp [hdenom_pos.ne', (mul_pos hq_pos' hq'_pos').ne']
    nlinarith [hle, hN]
  exact hmain

lemma center_separation_strict (q a a' : ℕ) (hq_pos : 0 < q) (ha : a < q) (ha' : a' < q) (hne : a ≠ a') :
    1 / ((q : ℝ) * (q : ℝ)) < distToInteger ((a : ℝ) / (q : ℝ) - (a' : ℝ) / (q : ℝ)) := by
  have hq_pos' : 0 < (q : ℝ) := by exact_mod_cast hq_pos
  have hdist_ge : 1 / (q : ℝ) ≤ distToInteger ((a : ℝ) / (q : ℝ) - (a' : ℝ) / (q : ℝ)) := by
    have habs_ge : 1 ≤ |((a : ℕ) : ℝ) - ((a' : ℕ) : ℝ)| := by
      have hz : (1 : ℤ) ≤ |(((a : ℤ) - (a' : ℤ) : ℤ))| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
      exact_mod_cast hz
    have habs_le : |((a : ℕ) : ℝ) - ((a' : ℕ) : ℝ)| ≤ (q : ℝ) - 1 := by
      have ha_le : (a : ℝ) ≤ (q : ℝ) - 1 := by
        have : (a : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr ha)
        linarith
      have ha'_le : (a' : ℝ) ≤ (q : ℝ) - 1 := by
        have : (a' : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr ha')
        linarith
      rw [abs_le]
      constructor <;> nlinarith [ha_le, ha'_le]
    have habs_q : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q : ℝ)| = |((a : ℕ) : ℝ) - ((a' : ℕ) : ℝ)| / (q : ℝ) := by
      rw [div_sub_div (a := (a : ℝ)) (b := (q : ℝ)) (c := (a' : ℝ)) (d := (q : ℝ)) (hb := hq_pos'.ne') (hd := hq_pos'.ne')]
      rw [abs_div]
      rw [abs_of_nonneg (mul_nonneg hq_pos'.le hq_pos'.le)]
      have hnum : |(a : ℝ) * (q : ℝ) - (a' : ℝ) * (q : ℝ)| = |((a : ℕ) : ℝ) - ((a' : ℕ) : ℝ)| * (q : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_nonneg hq_pos'.le]
      rw [show (a : ℝ) * (q : ℝ) - (q : ℝ) * (a' : ℝ) = (a : ℝ) * (q : ℝ) - (a' : ℝ) * (q : ℝ) from by ring]
      rw [hnum]
      field_simp [hq_pos'.ne']
    have hx_lt_one : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q : ℝ)| < 1 := by
      rw [habs_q]
      have hle : |((a : ℕ) : ℝ) - ((a' : ℕ) : ℝ)| / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := div_le_div_of_nonneg_right habs_le hq_pos'.le
      have hlt : ((q : ℝ) - 1) / (q : ℝ) < 1 := by
        rw [div_lt_iff₀ hq_pos']
        nlinarith
      exact lt_of_le_of_lt hle hlt
    rw [distToInteger_eq_min_abs ((a : ℝ) / (q : ℝ) - (a' : ℝ) / (q : ℝ)) hx_lt_one]
    rw [le_min_iff]
    constructor
    · rw [habs_q]
      exact div_le_div_of_nonneg_right habs_ge hq_pos'.le
    · rw [habs_q]
      have hle : |((a : ℕ) : ℝ) - ((a' : ℕ) : ℝ)| / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
        have hle2 : |((a : ℕ) : ℝ) - ((a' : ℕ) : ℝ)| / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := div_le_div_of_nonneg_right habs_le hq_pos'.le
        have hsub : ((q : ℝ) - 1) / (q : ℝ) = 1 - 1 / (q : ℝ) := by field_simp [hq_pos'.ne']
        rw [hsub] at hle2
        exact hle2
      have hle' : |((a : ℕ) : ℝ) - ((a' : ℕ) : ℝ)| ≤ (q : ℝ) - 1 := by
        have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hq_pos')
        field_simp [hq_pos'.ne'] at hmul
        ring_nf at hmul
        nlinarith [hmul]
      nlinarith [hle']
  have hq_gt_one : 1 < q := by omega
  have hstrict : 1 / ((q : ℝ) * (q : ℝ)) < 1 / (q : ℝ) := by
    rw [div_lt_div_iff₀ (mul_pos hq_pos' hq_pos') hq_pos']
    have hq_gt_one' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_gt_one
    nlinarith [hq_gt_one', hq_pos']
  exact lt_of_lt_of_le hstrict hdist_ge

theorem major_arcs_mutually_disjoint (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ∀ q q' a a' : ℕ,
      (q : ℝ) ≤ paramP N → (q' : ℝ) ≤ paramP N →
      a < q → a' < q' → Nat.Coprime a q → Nat.Coprime a' q' →
      (q, a) ≠ (q', a') →
      Disjoint (majorArc N q a) (majorArc N q' a') := by
  intro q q' a a' hqP hq'P haq ha'q' hcop hcop' hne
  rw [Set.disjoint_left]
  intro x hxM hxM'
  have hq_ne : q ≠ 0 := by
    intro hq0
    have : Nat.gcd a 0 = 1 := by simpa [hq0] using hcop
    have ha1 : a = 1 := by rwa [Nat.gcd_zero_right] at this
    have : a < 0 := by simpa [hq0] using haq
    omega
  have hq'_ne : q' ≠ 0 := by
    intro hq'0
    have : Nat.gcd a' 0 = 1 := by simpa [hq'0] using hcop'
    have ha'1 : a' = 1 := by rwa [Nat.gcd_zero_right] at this
    have : a' < 0 := by simpa [hq'0] using ha'q'
    omega
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_ne
  have hq'_pos : 0 < q' := Nat.pos_of_ne_zero hq'_ne
  -- triangle inequality + symmetry
  have htri : distToInteger ((a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)) ≤ paramDelta N q + paramDelta N q' := by
    have h1 : distToInteger ((a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)) ≤ distToInteger ((a : ℝ) / (q : ℝ) - x) + distToInteger (x - (a' : ℝ) / (q' : ℝ)) := by
      have : (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) = ((a : ℝ) / (q : ℝ) - x) + (x - (a' : ℝ) / (q' : ℝ)) := by ring
      rw [this]
      exact distToInteger_add_le _ _
    have h2 : distToInteger ((a : ℝ) / (q : ℝ) - x) = distToInteger (x - (a : ℝ) / (q : ℝ)) := by
      have : (a : ℝ) / (q : ℝ) - x = -(x - (a : ℝ) / (q : ℝ)) := by ring
      rw [this, distToInteger_neg]
    rw [h2] at h1
    exact le_trans h1 (add_le_add hxM.2.2 hxM'.2.2)
  -- center distance ≥ 1/(qq') + width ≤ 1/(qq') → contradiction (strictness)
  have hsep : 1 / ((q : ℝ) * (q' : ℝ)) ≤ distToInteger ((a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)) :=
    center_separation q q' a a' hq_ne hq'_ne haq ha'q' hcop hcop' hne
  have hwid : paramDelta N q + paramDelta N q' ≤ 1 / ((q : ℝ) * (q' : ℝ)) :=
    halfwidth_bound N hN q q' hqP hq'P hq_pos hq'_pos
  -- 1/(qq') ≤ distToInteger ≤ Δ_q+Δ_q' ≤ 1/(qq'), needs strict (exclude tangency)
  by_cases hq_eq : q = q'
  · -- q = q': strict separation (distToInteger > 1/(qq'))
    have hne_a : a ≠ a' := by
      intro ha_eq
      exact hne (by simp [hq_eq, ha_eq])
    have hsep_strict : 1 / ((q : ℝ) * (q' : ℝ)) < distToInteger ((a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)) := by
      have h := center_separation_strict q a a' hq_pos haq (by simpa [hq_eq] using ha'q') hne_a
      simpa [hq_eq] using h
    nlinarith [hsep_strict, htri, hwid]
  · -- q ≠ q': strict width (Δ_q+Δ_q' < 1/(qq'))
    have hstrict : paramDelta N q + paramDelta N q' < 1 / ((q : ℝ) * (q' : ℝ)) :=
      halfwidth_bound_strict N hN q q' hqP hq'P hq_pos hq'_pos hq_eq
    nlinarith [hsep, htri, hstrict]


/-- The measure of the (disjoint) major arcs, `|M| = (2/Q)Σ_{q≤P} φ(q)/q` (Lemma 7.5).
    The `o(1)` conclusion follows from `Σ_{q≤X} φ(q)/q = 6/π² X + O(log²X)` since `P²/N → 0`. -/
def majorArcsMeasure (N : ℕ) : ℝ :=
  (2 / paramQ N) * (∑ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q),
    (Nat.totient q : ℝ) / (q : ℝ))

lemma rpow_quarter_le (x : ℝ) (hx : 0 ≤ x) : x ^ ((1 : ℝ) / 4) ≤ x / 4 + 3 / 4 := by
  have h := Real.geom_mean_le_arith_mean4_weighted (w₁ := (1 : ℝ) / 4) (w₂ := (1 : ℝ) / 4) (w₃ := (1 : ℝ) / 4) (w₄ := (1 : ℝ) / 4)
    (p₁ := x) (p₂ := 1) (p₃ := 1) (p₄ := 1)
    (by norm_num : 0 ≤ (1 : ℝ) / 4) (by norm_num) (by norm_num) (by norm_num)
    hx (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num : (1 : ℝ) / 4 + (1 : ℝ) / 4 + (1 : ℝ) / 4 + (1 : ℝ) / 4 = 1)
  norm_num at h
  ring_nf at h ⊢
  exact h

lemma arcCutoff_sq_div_tendsto :
    Filter.Tendsto (fun n : ℕ => (arcCutoff n) ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hbound : ∀ n : ℕ, (arcCutoff n) ^ 2 / (n : ℝ) ≤ Real.exp (3 / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro n
    by_cases hn : (n : ℝ) = 0
    · simp [hn, arcCutoff]
    · have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by intro h; exact hn (by exact_mod_cast h)))
      have hL_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero (by intro h; exact hn (by exact_mod_cast h)))))
      have hq := rpow_quarter_le (Real.log (n : ℝ)) hL_nonneg
      have h2 : 2 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) ≤ (1 : ℝ) / 2 * Real.log (n : ℝ) + 3 / 2 := by nlinarith [hq]
      have hexp : Real.exp (2 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)) ≤ Real.exp ((1 : ℝ) / 2 * Real.log (n : ℝ) + 3 / 2) := Real.exp_le_exp.mpr h2
      -- (arcCutoff n)^2 / n ≤ e^{3/2} n^(-1/2)
      have hid : (arcCutoff n) ^ 2 / (n : ℝ) = Real.exp (2 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) - Real.log (n : ℝ)) := by
        unfold arcCutoff
        rw [div_eq_mul_inv]
        rw [show (Real.exp ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 4))) ^ 2 = Real.exp (2 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)) from by
          rw [sq, ← Real.exp_add]; congr 1; ring]
        rw [show (n : ℝ)⁻¹ = Real.exp (-Real.log (n : ℝ)) from by
          rw [Real.exp_neg, Real.exp_log hn_pos]]
        rw [← Real.exp_add]
        exact congrArg Real.exp (by ring)
      have hrhs : Real.exp ((1 : ℝ) / 2 * Real.log (n : ℝ) + 3 / 2 - Real.log (n : ℝ)) = Real.exp (3 / 2) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
        have : (1 : ℝ) / 2 * Real.log (n : ℝ) + 3 / 2 - Real.log (n : ℝ) = 3 / 2 + (-(1 : ℝ) / 2) * Real.log (n : ℝ) := by ring
        rw [this, Real.exp_add]
        rw [show (-(1 : ℝ) / 2) * Real.log (n : ℝ) = Real.log (n : ℝ) * (-(1 : ℝ) / 2) from mul_comm _ _]
        rw [Real.exp_mul]
        rw [Real.exp_log hn_pos]
      rw [hid]
      have hexp_sub : Real.exp (2 * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4) - Real.log (n : ℝ)) ≤ Real.exp ((1 : ℝ) / 2 * Real.log (n : ℝ) + 3 / 2 - Real.log (n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-Real.log (n : ℝ))).le
        simpa [← Real.exp_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmul
      exact hrhs ▸ hexp_sub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (by intro n; positivity) hbound
  · have h : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-((1 : ℝ) / 2))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 : ℝ) / 2)).comp (tendsto_natCast_atTop_iff.mpr Filter.tendsto_id)
    simpa [mul_zero, neg_div] using h.const_mul (Real.exp (3 / 2))

/-- P·(log P)²/N → 0: P = e^{L^{1/4}}, (log P)² = L^{1/2}, so
    P·(log P)²/N = e^{L^{1/4}}·L^{1/2}·e^{-L} ≤ e^{3/4}·N^{-1/4} → 0 (L = log N). -/
lemma P_log_sq_div_tendsto :
    Filter.Tendsto (fun n : ℕ => (arcCutoff n) * (Real.log (arcCutoff n)) ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hbound : ∀ n : ℕ, (arcCutoff n) * (Real.log (arcCutoff n)) ^ 2 / (n : ℝ) ≤ 4 * (arcCutoff n) ^ 2 / (n : ℝ) := by
    intro n
    by_cases hn : n = 0
    · simp [hn, arcCutoff]
    · have hP_pos : 0 < arcCutoff n := by unfold arcCutoff; exact Real.exp_pos _
      have hlog_le : Real.log (arcCutoff n) ≤ 2 * Real.sqrt (arcCutoff n) := by
        have hsqrt_pos : 0 < Real.sqrt (arcCutoff n) := Real.sqrt_pos.mpr hP_pos
        have h1 : Real.log (Real.sqrt (arcCutoff n)) ≤ Real.sqrt (arcCutoff n) - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
        have h2 : Real.log (arcCutoff n) = 2 * Real.log (Real.sqrt (arcCutoff n)) := by
          rw [Real.log_sqrt (le_of_lt hP_pos)]
          ring
        rw [h2]
        nlinarith [h1]
      have hlog_nonneg : 0 ≤ Real.log (arcCutoff n) := by
        have hge1 : 1 ≤ arcCutoff n := by
          unfold arcCutoff
          exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hn)))) _)
        exact Real.log_nonneg hge1
      have hlog_sq : (Real.log (arcCutoff n)) ^ 2 ≤ 4 * (arcCutoff n) := by
        nlinarith [hlog_le, hlog_nonneg, Real.sq_sqrt (le_of_lt hP_pos)]
      have hle : (arcCutoff n) * (Real.log (arcCutoff n)) ^ 2 ≤ 4 * (arcCutoff n) ^ 2 := by
        nlinarith [hlog_sq, hP_pos.le]
      have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
      exact div_le_div_of_nonneg_right hle hn_nonneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (by intro n; exact div_nonneg (mul_nonneg (by unfold arcCutoff; exact (Real.exp_pos _).le) (sq_nonneg _)) (Nat.cast_nonneg n)) hbound
  · have h : Filter.Tendsto (fun n : ℕ => (arcCutoff n) ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) := arcCutoff_sq_div_tendsto
    have h4 : Filter.Tendsto (fun n : ℕ => 4 * ((arcCutoff n) ^ 2 / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa using h.const_mul 4
    convert h4 using 1
    ext n
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring

/-- arcCutoff n = e^{(log n)^{1/4}} → ∞(paramP → ∞). -/
lemma arcCutoff_tendsto_atTop :
    Filter.Tendsto (fun n : ℕ => arcCutoff n) Filter.atTop Filter.atTop := by
  unfold arcCutoff
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_iff.mpr Filter.tendsto_id)
  have hpow : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 4)).comp hlog
  exact Real.tendsto_exp_atTop.comp hpow

/-- Lemma 7.5 (measure): `|M| = (12/π²)P²/N(1+o(1)) = o(1)` (i.e. `|M| → 0`). -/
theorem major_arcs_measure :
    Filter.Tendsto (fun n : ℕ => majorArcsMeasure n) Filter.atTop (nhds 0) := by
  rcases totient_sum_estimate with ⟨C, x₀, hC, h⟩
  -- h : ∀ X, x₀ ≤ X → |S(X) − 6/π² X| ≤ C·(log X)²,S(X) = Σ_{q≤X} φ(q)/q
  -- S(P) ≤ 6/π² P + C·(log P)² (P ≥ x₀, by |a − b| ≤ c ⟹ a ≤ b + c)
  have hbound : ∀ᶠ n in Filter.atTop,
      (∑ q ∈ (Finset.range (⌈paramP n⌉₊ + 1)).filter (fun q => 0 < q), (Nat.totient q : ℝ) / (q : ℝ)) ≤
      6 / Real.pi ^ 2 * paramP n + C * (Real.log (paramP n)) ^ 2 := by
    have hx₀ : ∀ᶠ n in Filter.atTop, x₀ ≤ paramP n :=
      arcCutoff_tendsto_atTop.eventually (Filter.eventually_atTop.mpr ⟨x₀, fun y hy => hy⟩)
    refine hx₀.mono (fun n hn => ?_)
    have hle : (∑ q ∈ (Finset.range (⌈paramP n⌉₊ + 1)).filter (fun q => 0 < q), (Nat.totient q : ℝ) / (q : ℝ)) - 6 / Real.pi ^ 2 * paramP n ≤ C * (Real.log (paramP n)) ^ 2 := by
      simpa [abs_of_nonneg (sq_nonneg (Real.log (paramP n)))] using le_of_abs_le (h (paramP n) hn)
    nlinarith [hle]
  -- majorArcsMeasure n = (2P/n)·S(P) ≤ 12/π²·P²/n + 2C·P·(log P)²/n
  have hmajor : ∀ᶠ n in Filter.atTop,
      majorArcsMeasure n ≤ 12 / Real.pi ^ 2 * (arcCutoff n) ^ 2 / (n : ℝ) +
        2 * C * (arcCutoff n) * (Real.log (arcCutoff n)) ^ 2 / (n : ℝ) := by
    refine hbound.mono (fun n hn => ?_)
    by_cases hn0 : n = 0
    · simp [hn0, majorArcsMeasure, paramQ, arcScale]
    · have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
      have h2 : 2 / paramQ n = 2 * arcCutoff n / (n : ℝ) := by
        unfold paramQ arcScale
        field_simp [hn_pos.ne']
      unfold majorArcsMeasure paramP
      rw [h2]
      have h3 : 2 * arcCutoff n / (n : ℝ) * (∑ q ∈ (Finset.range (⌈arcCutoff n⌉₊ + 1)).filter (fun q => 0 < q), (Nat.totient q : ℝ) / (q : ℝ)) ≤
          2 * arcCutoff n / (n : ℝ) * (6 / Real.pi ^ 2 * arcCutoff n + C * (Real.log (arcCutoff n)) ^ 2) := by
        exact mul_le_mul_of_nonneg_left hn (div_nonneg (mul_nonneg (by norm_num) (by unfold arcCutoff; exact (Real.exp_pos _).le)) (le_of_lt hn_pos))
      ring_nf at h3 ⊢
      nlinarith [h3]
  have h1 : Filter.Tendsto (fun n : ℕ => 12 / Real.pi ^ 2 * (arcCutoff n) ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h := arcCutoff_sq_div_tendsto.const_mul (12 / Real.pi ^ 2)
    convert h using 1 <;> (try norm_num; try ext n; try rw [div_eq_mul_inv]; try ring)
  have h2 : Filter.Tendsto (fun n : ℕ => 2 * C * (arcCutoff n) * (Real.log (arcCutoff n)) ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h := P_log_sq_div_tendsto.const_mul (2 * C)
    convert h using 1 <;> (try norm_num; try ext n; try rw [div_eq_mul_inv]; try ring)
  have hsum : Filter.Tendsto (fun n : ℕ => 12 / Real.pi ^ 2 * (arcCutoff n) ^ 2 / (n : ℝ) + 2 * C * (arcCutoff n) * (Real.log (arcCutoff n)) ^ 2 / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) from tendsto_const_nhds) hsum ?_ ?_
  · refine Filter.Eventually.of_forall (fun n => ?_)
    unfold majorArcsMeasure
    exact mul_nonneg (by unfold paramQ arcScale; exact div_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg n) (by unfold arcCutoff; exact (Real.exp_pos _).le)))
      (Finset.sum_nonneg (fun q hq => div_nonneg (by exact_mod_cast (Nat.zero_le (Nat.totient q))) (by exact_mod_cast (Nat.zero_le q))))
  · exact hmajor

/-- Proposition 7.6 (integer isolation): α ∈ m ⟹ ‖α‖ ≥ 1/Q = P/N. -/
theorem integer_isolation (N : ℕ) (α : ℝ) (hα : α ∈ minorArcs N) :
    1 / paramQ N ≤ distToInteger α := by
  rw [minorArcs] at hα
  rcases hα with ⟨hα01, hα_not_major⟩
  have hM0 : majorArc N 1 0 ⊆ majorArcs N := by
    intro x hx
    refine ⟨hx.1, hx.2.1, 1, by norm_num, ?_, 0, by norm_num, ?_, ?_⟩
    · dsimp [arcCutoff]
      have h : (0 : ℝ) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
      simpa using (Real.one_le_exp h)
    · norm_num [Nat.Coprime]
    · simpa [majorArc, paramDelta, paramQ, arcScale, arcHalfWidth] using hx.2.2
  have h : distToInteger α > paramDelta N 1 :=
    not_le.mp (fun h => hα_not_major (hM0 (by simpa [majorArc] using ⟨hα01.1, hα01.2, h⟩)))
  simpa [paramDelta, paramQ, arcScale] using le_of_lt h

/-- Proposition 7.7 (d-fold separation): if α ∈ m and d ≤ P, then ‖dα‖ ≥ d/(d'Q) ≥ 1/Q. -/
theorem dfold_separation (N : ℕ) (α : ℝ) (d : ℕ) (hα : α ∈ minorArcs N)
    (hd : (d : ℝ) ≤ paramP N) (hd_pos : 0 < d) (hN : 0 < N) :
    1 / paramQ N ≤ distToInteger ((d : ℝ) * α) := by
  rw [minorArcs] at hα
  rcases hα with ⟨⟨hα_ge0, hα_le1⟩, hα_not_major⟩
  rw [distToInteger]
  refine le_min ?_ ?_
  · by_contra hneg
    have hlt : (d : ℝ) * α - (Int.floor ((d : ℝ) * α) : ℝ) < 1 / paramQ N := lt_of_not_ge hneg
    have hdα_ge0 : 0 ≤ (d : ℝ) * α := mul_nonneg (Nat.cast_nonneg d) hα_ge0
    have hfloor_ge0 : (0 : ℤ) ≤ Int.floor ((d : ℝ) * α) := Int.floor_nonneg.mpr hdα_ge0
    let m : ℕ := (Int.floor ((d : ℝ) * α)).toNat
    have hm : (m : ℤ) = Int.floor ((d : ℝ) * α) := by simp [m, Int.toNat_of_nonneg hfloor_ge0]
    have hmR : (m : ℝ) = (Int.floor ((d : ℝ) * α) : ℝ) := by exact_mod_cast hm
    have hlt' : (d : ℝ) * α - (m : ℝ) < 1 / paramQ N := by simpa [← hmR] using hlt
    have hnonneg : 0 ≤ (d : ℝ) * α - (m : ℝ) := by
      rw [hmR]
      exact sub_nonneg.mpr (Int.floor_le ((d : ℝ) * α))
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hQ_pos : 0 < paramQ N := by
      dsimp [paramQ, arcScale]
      exact div_pos (by exact_mod_cast hN) (Real.exp_pos _)
    rcases reduced_fraction_nat m d (by exact_mod_cast hd_pos.ne') with ⟨a, q, haq, hq_le, hcop, hq_ge1⟩
    have hα_lt1 : α < 1 := by
      by_contra h
      have hα_eq1 : α = 1 := le_antisymm hα_le1 (le_of_not_gt h)
      have h1_mem : (1 : ℝ) ∈ majorArc N 1 0 := by
        rw [majorArc]
        dsimp [paramDelta, paramQ, arcScale]
        norm_num [distToInteger]
        simpa [paramQ, arcScale] using (div_nonneg zero_le_one (le_of_lt hQ_pos))
      exact hα_not_major (majorArc_subset_majorArcs N 1 0 (by norm_num) (by
        dsimp [paramP, arcCutoff]
        have hh : (0 : ℝ) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
        simpa using (Real.one_le_exp hh)) (by norm_num) (by norm_num [Nat.Coprime]) (by simpa [← hα_eq1] using h1_mem))
    have hm_lt_d : m < d := by
      have hdα_lt_d : (d : ℝ) * α < (d : ℝ) := by nlinarith [hα_lt1, hdR_pos]
      have hfloor_lt : Int.floor ((d : ℝ) * α) < (d : ℤ) := by
        exact_mod_cast (Int.floor_lt.mpr hdα_lt_d)
      have h : (m : ℤ) < (d : ℤ) := by rwa [hm]
      exact_mod_cast h
    have ha_lt_q : a < q := by
      have hlt1 : (a : ℝ) / (q : ℝ) < 1 := by
        rw [haq]
        exact (div_lt_one hdR_pos).mpr (by exact_mod_cast hm_lt_d)
      have hq_posR : 0 < (q : ℝ) := by exact_mod_cast hq_ge1
      have h : (a : ℝ) < (q : ℝ) := by simpa using ((div_lt_iff₀ hq_posR).mp hlt1)
      exact_mod_cast h
    have h_not_arc : α ∉ majorArc N q a := by
      intro hmem
      exact hα_not_major (majorArc_subset_majorArcs N q a hq_ge1 (le_trans (by exact_mod_cast hq_le) hd) ha_lt_q hcop hmem)
    have hdist : paramDelta N q < distToInteger (α - (a : ℝ) / (q : ℝ)) := by
      by_contra hle
      apply h_not_arc
      rw [majorArc]
      exact ⟨hα_ge0, hα_le1, le_of_not_gt hle⟩
    have habs_ge : paramDelta N q < abs (α - (a : ℝ) / (q : ℝ)) := by
      exact lt_of_lt_of_le hdist (distToInteger_le_abs (α - (a : ℝ) / (q : ℝ)))
    have hm_div : (m : ℝ) = (d : ℝ) * ((a : ℝ) / (q : ℝ)) := by
      rw [haq]
      field_simp [hdR_pos.ne']
    have habs_pos : 0 ≤ α - (a : ℝ) / (q : ℝ) := by
      have hmle : (m : ℝ) ≤ (d : ℝ) * α := by
        rw [hmR]
        exact Int.floor_le ((d : ℝ) * α)
      have hmd_le : (m : ℝ) / (d : ℝ) ≤ α := (div_le_iff₀ hdR_pos).mpr (by simpa [mul_comm] using hmle)
      have haq_le : (a : ℝ) / (q : ℝ) ≤ α := by rwa [haq.symm] at hmd_le
      exact sub_nonneg.mpr haq_le
    have hdag : (d : ℝ) * α - (m : ℝ) = (d : ℝ) * abs (α - (a : ℝ) / (q : ℝ)) := by
      rw [hm_div]
      rw [abs_of_nonneg habs_pos]
      ring
    have hgt : (d : ℝ) * abs (α - (a : ℝ) / (q : ℝ)) > 1 / paramQ N := by
      have h1 : (d : ℝ) * (1 / ((q : ℝ) * paramQ N)) < (d : ℝ) * abs (α - (a : ℝ) / (q : ℝ)) := by
        have habs_ge' : 1 / ((q : ℝ) * paramQ N) < abs (α - (a : ℝ) / (q : ℝ)) := by
          simpa [paramDelta, paramQ] using habs_ge
        exact mul_lt_mul_of_pos_left habs_ge' hdR_pos
      have h2 : (d : ℝ) * (1 / ((q : ℝ) * paramQ N)) ≥ 1 / paramQ N := by
        have hq_leR : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hq_le
        have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq_ge1
        field_simp [hQ_pos.ne', hq_pos.ne']
        nlinarith
      exact lt_of_le_of_lt h2 h1
    nlinarith [hlt', hdag, hgt]
  · -- ⌈dα⌉ - dα ≥ 1/Q (symmetry)
    by_contra hneg
    have hlt : (Int.ceil ((d : ℝ) * α) : ℝ) - (d : ℝ) * α < 1 / paramQ N := lt_of_not_ge hneg
    have hdα_ge0 : 0 ≤ (d : ℝ) * α := mul_nonneg (Nat.cast_nonneg d) hα_ge0
    have hceil_ge0 : (0 : ℤ) ≤ Int.ceil ((d : ℝ) * α) := by
      exact_mod_cast (le_trans hdα_ge0 (Int.le_ceil ((d : ℝ) * α)))
    let M : ℕ := (Int.ceil ((d : ℝ) * α)).toNat
    have hM : (M : ℤ) = Int.ceil ((d : ℝ) * α) := by simp [M, Int.toNat_of_nonneg hceil_ge0]
    have hMR : (M : ℝ) = (Int.ceil ((d : ℝ) * α) : ℝ) := by exact_mod_cast hM
    have hlt' : (M : ℝ) - (d : ℝ) * α < 1 / paramQ N := by simpa [← hMR] using hlt
    have hnonneg : 0 ≤ (M : ℝ) - (d : ℝ) * α := by
      rw [hMR]
      exact sub_nonneg.mpr (Int.le_ceil ((d : ℝ) * α))
    have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hQ_pos : 0 < paramQ N := by
      dsimp [paramQ, arcScale]
      exact div_pos (by exact_mod_cast hN) (Real.exp_pos _)
    rcases reduced_fraction_nat M d (by exact_mod_cast hd_pos.ne') with ⟨a, q, haq, hq_le, hcop, hq_ge1⟩
    have hα_lt1 : α < 1 := by
      by_contra h
      have hα_eq1 : α = 1 := le_antisymm hα_le1 (le_of_not_gt h)
      have h1_mem : (1 : ℝ) ∈ majorArc N 1 0 := by
        rw [majorArc]
        dsimp [paramDelta, paramQ, arcScale]
        norm_num [distToInteger]
        simpa [paramQ, arcScale] using (div_nonneg zero_le_one (le_of_lt hQ_pos))
      exact hα_not_major (majorArc_subset_majorArcs N 1 0 (by norm_num) (by
        dsimp [paramP, arcCutoff]
        have hh : (0 : ℝ) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
        simpa using (Real.one_le_exp hh)) (by norm_num) (by norm_num [Nat.Coprime]) (by simpa [← hα_eq1] using h1_mem))
    by_cases hMd : M = d
    · -- M = d:⌈dα⌉ - dα = d(1-α) ≥ d·distToInteger α > d/Q ≥ 1/Q
      have h_not_arc0 : α ∉ majorArc N 1 0 := by
        intro hmem
        exact hα_not_major (majorArc_subset_majorArcs N 1 0 (by norm_num) (by
          dsimp [paramP, arcCutoff]
          have hh : (0 : ℝ) ≤ Real.log (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
          simpa using (Real.one_le_exp hh)) (by norm_num) (by norm_num [Nat.Coprime]) hmem)
      have hdist_α : 1 / paramQ N < distToInteger α := by
        have hnot : ¬ distToInteger α ≤ paramDelta N 1 := by
          intro hle
          exact h_not_arc0 ⟨hα_ge0, hα_le1, by simpa using hle⟩
        simpa [paramDelta, paramQ, arcScale] using not_le.mp hnot
      have hgt : 1 / paramQ N < (M : ℝ) - (d : ℝ) * α := by
        rw [hMd]
        have hle1 : (Int.ceil α : ℝ) ≤ 1 := by
          exact_mod_cast (Int.ceil_le.mpr (by exact_mod_cast hα_le1 : α ≤ (1 : ℤ)))
        have hle : distToInteger α ≤ 1 - α := by
          rw [distToInteger]
          exact le_trans (min_le_right _ _) (sub_le_sub_right hle1 α)
        have h1 : (d : ℝ) * (1 - α) ≥ (d : ℝ) * distToInteger α :=
          mul_le_mul_of_nonneg_left hle (le_of_lt hdR_pos)
        have h2 : (d : ℝ) * distToInteger α > 1 / paramQ N := by
          have h : (d : ℝ) * (1 / paramQ N) < (d : ℝ) * distToInteger α :=
            mul_lt_mul_of_pos_left hdist_α hdR_pos
          have h3 : 1 / paramQ N ≤ (d : ℝ) * (1 / paramQ N) := by
            have h1le : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hd_pos)
            nlinarith [h1le, hQ_pos]
          exact lt_of_le_of_lt h3 h
        have h1' : (d : ℝ) - (d : ℝ) * α ≥ (d : ℝ) * distToInteger α := by
          simpa [mul_sub] using h1
        exact lt_of_lt_of_le h2 h1'
      nlinarith [hlt', hgt]
    · -- M ≠ d (i.e., M < d)
      have hM_le_d : M ≤ d := by
        have hceil_le : Int.ceil ((d : ℝ) * α) ≤ (d : ℤ) := by
          have hdα_le : (d : ℝ) * α ≤ (d : ℤ) := by exact_mod_cast (le_of_lt (by nlinarith [hα_lt1, hdR_pos]))
          exact_mod_cast (Int.ceil_le.mpr hdα_le)
        have h : (M : ℤ) ≤ (d : ℤ) := by rwa [hM]
        exact_mod_cast h
      have hM_lt_d : M < d := lt_of_le_of_ne hM_le_d (by intro h; exact hMd h)
      have ha_lt_q : a < q := by
        have hlt1 : (a : ℝ) / (q : ℝ) < 1 := by
          rw [haq]
          exact (div_lt_one hdR_pos).mpr (by exact_mod_cast hM_lt_d)
        have hq_posR : 0 < (q : ℝ) := by exact_mod_cast hq_ge1
        have h : (a : ℝ) < (q : ℝ) := by simpa using ((div_lt_iff₀ hq_posR).mp hlt1)
        exact_mod_cast h
      have h_not_arc : α ∉ majorArc N q a := by
        intro hmem
        exact hα_not_major (majorArc_subset_majorArcs N q a hq_ge1 (le_trans (by exact_mod_cast hq_le) hd) ha_lt_q hcop hmem)
      have hdist : paramDelta N q < distToInteger (α - (a : ℝ) / (q : ℝ)) := by
        by_contra hle
        apply h_not_arc
        rw [majorArc]
        exact ⟨hα_ge0, hα_le1, le_of_not_gt hle⟩
      have habs_ge : paramDelta N q < abs (α - (a : ℝ) / (q : ℝ)) := by
        exact lt_of_lt_of_le hdist (distToInteger_le_abs (α - (a : ℝ) / (q : ℝ)))
      have hM_div : (M : ℝ) = (d : ℝ) * ((a : ℝ) / (q : ℝ)) := by
        rw [haq]
        field_simp [hdR_pos.ne']
      have habs_pos : 0 ≤ (a : ℝ) / (q : ℝ) - α := by
        have hMge : (d : ℝ) * α ≤ (M : ℝ) := by
          rw [hMR]
          exact Int.le_ceil ((d : ℝ) * α)
        have hmd_ge : α ≤ (M : ℝ) / (d : ℝ) := (le_div_iff₀ hdR_pos).mpr (by simpa [mul_comm] using hMge)
        have haq_ge : α ≤ (a : ℝ) / (q : ℝ) := by rwa [haq.symm] at hmd_ge
        exact sub_nonneg.mpr haq_ge
      have hdag : (M : ℝ) - (d : ℝ) * α = (d : ℝ) * abs (α - (a : ℝ) / (q : ℝ)) := by
        rw [hM_div]
        have habs_eq : abs (α - (a : ℝ) / (q : ℝ)) = (a : ℝ) / (q : ℝ) - α := by
          have hle : α - (a : ℝ) / (q : ℝ) ≤ 0 := sub_nonpos.mpr (sub_nonneg.mp habs_pos)
          rw [abs_of_nonpos hle]
          ring
        rw [habs_eq]
        ring
      have hgt : (d : ℝ) * abs (α - (a : ℝ) / (q : ℝ)) > 1 / paramQ N := by
        have h1 : (d : ℝ) * (1 / ((q : ℝ) * paramQ N)) < (d : ℝ) * abs (α - (a : ℝ) / (q : ℝ)) := by
          have habs_ge' : 1 / ((q : ℝ) * paramQ N) < abs (α - (a : ℝ) / (q : ℝ)) := by
            simpa [paramDelta, paramQ] using habs_ge
          exact mul_lt_mul_of_pos_left habs_ge' hdR_pos
        have h2 : (d : ℝ) * (1 / ((q : ℝ) * paramQ N)) ≥ 1 / paramQ N := by
          have hq_leR : (q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hq_le
          have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq_ge1
          field_simp [hQ_pos.ne', hq_pos.ne']
          nlinarith
        exact lt_of_le_of_lt h2 h1
      nlinarith [hlt', hdag, hgt]

/-- Prop 7.8(i): 2P² = 2e^{2L^η} ≤ N for η < 1/3 (eventually, 2L^η ≤ L+O(1) when η<1).
    The original skeleton wrote ∀ N > 1, which is false (N=2,η=1/4 gives 2e^{2·0.69^{1/4}} ≈ 12.4 > 2); corrected to ∀ᶠ. -/
theorem admissible_interval (η : ℝ) (hη : 0 < η ∧ η < (1 : ℝ) / 3) :
    ∀ᶠ N : ℝ in Filter.atTop, 2 * (Real.exp ((Real.log N) ^ η)) ^ 2 ≤ N := by
  have hlog : Filter.Tendsto (fun n : ℝ => Real.log n) Filter.atTop Filter.atTop := Real.tendsto_log_atTop
  have hpow0 : Filter.Tendsto (fun n : ℝ => (Real.log n) ^ (η - 1)) Filter.atTop (nhds 0) := by
    have hpos : 0 < 1 - η := by linarith [hη.2]
    have h' := (tendsto_rpow_neg_atTop hpos).comp hlog
    convert h' using 1
    funext n; congr 1; ring
  have h1 : ∀ᶠ n : ℝ in Filter.atTop, (Real.log n) ^ (η - 1) ≤ (1 : ℝ) / 4 := by
    have h' := hpow0.eventually (eventually_lt_nhds (by norm_num : 0 < (1 : ℝ) / 4))
    exact h'.mono (fun n hn => le_of_lt hn)
  have h2 : ∀ᶠ n : ℝ in Filter.atTop, Real.log 2 ≤ (1 : ℝ) / 2 * Real.log n := by
    have h' := hlog.eventually (Filter.eventually_atTop.mpr ⟨2 * Real.log 2, fun x hx => hx⟩)
    exact h'.mono (fun n hn => by linarith [hn])
  have hn_ev : ∀ᶠ n : ℝ in Filter.atTop, 0 < n := by
    exact Filter.eventually_atTop.mpr ⟨1, fun n hn => by linarith⟩
  refine ((h1.and h2).and hn_ev).mono (fun n h => ?_)
  rcases h with ⟨⟨h1n, h2n⟩, hn_pos⟩
  have hL_pos : 0 < Real.log n := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : 1 < (2 : ℝ))
    have hlt : (2 : ℝ) * Real.log 2 ≤ Real.log n := by linarith [h2n]
    exact lt_of_lt_of_le (by nlinarith [hlog2] : 0 < (2 : ℝ) * Real.log 2) hlt
  have hrpow : (Real.log n) ^ η = (Real.log n) ^ (η - 1) * Real.log n := by
    conv_lhs => rw [show η = (η - 1) + 1 by ring]
    rw [Real.rpow_add hL_pos, Real.rpow_one]
  have hle : Real.log 2 + 2 * (Real.log n) ^ η ≤ Real.log n := by
    rw [hrpow]
    nlinarith [h1n, h2n, hL_pos]
  have h2_exp : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : 0 < (2 : ℝ))).symm
  have ha_sq : (Real.exp ((Real.log n) ^ η)) ^ 2 = Real.exp (2 * (Real.log n) ^ η) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [h2_exp, ha_sq, ← Real.exp_add]
  have hle' := Real.exp_le_exp.mpr hle
  rwa [Real.exp_log hn_pos] at hle'

/-- Proposition 7.8 (admissible interval), constraint (ii) (slow oscillation): `NΔ_q = N/(qQ) ≤ N/Q = P`. -/
theorem admissible_interval_remaining (η : ℝ) (hη : 0 < η ∧ η < (1 : ℝ) / 3) :
    ∀ N q : ℕ, 1 < N → 0 < q → (N : ℝ) * paramDelta N q ≤ paramP N := by
  intro N q hN hq
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hP_pos : 0 < arcCutoff N := by unfold arcCutoff; exact Real.exp_pos _
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq
  unfold paramDelta paramQ arcScale paramP
  field_simp [hN_pos.ne', hP_pos.ne', hq_pos.ne']
  have hq_ge : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  nlinarith [hq_ge, hP_pos]

end
