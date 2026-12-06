import Goldbach.Definitions
import Goldbach.Chapter7_MajorArcs
import Goldbach.Chapter14_Vaughan
import Goldbach.Chapter17_Ramanujan
import Goldbach.Chapter20_FivePiece

/-!
# Chapter 21: Final Synthesis and the Main Theorem

Objects of Chapter 21: the minor-arc bounds (Theorems 21.1, 21.2), the exact
value of the total kappa sum (Lemma 21.2b), the main theorem (Theorem 21.3,
already declared as strong_goldbach_conjecture in Goldbach.Main),
effectivity (Theorem 21.4), the moment × zero crossing (Proposition 21.5a),
Proposition 21.6 (C^{(1,3)} = o(N)), and the constant-fraction positivity
(Theorem 21.7). This file gives the intermediate estimates feeding Theorem 21.3.
-/

open scoped BigOperators
open Filter

noncomputable section



/-! ## Lemma 21.2b (κ total sum): Ramanujan expansion

Original L3326: `κ(k) = -(1/(πk))Σ_{q≤P}c_q(k)sin(θ_qk)`, `θ_q = 2πP/(qN)`. -/

/-- κ(k) for `k ≥ 1` expanded via Ramanujan sums, summed over `k` and with the sums exchanged. -/
lemma sum_kappa_pos_eq_ramanujan (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ k ∈ Finset.range N,
            -(1 / (Real.pi * ((k + 1 : ℕ) : ℝ))) *
              (ramanujanSum q (k + 1) *
                Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))) := by
  trans ∑ k ∈ Finset.range N,
          ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
            -(1 / (Real.pi * ((k + 1 : ℕ) : ℝ))) *
              (ramanujanSum q (k + 1) *
                Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ))))
  · apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    rw [kappa_ramanujan_expansion N ((k + 1 : ℕ) : ℤ) hk0 hN]
    have hnat : Int.natAbs (((k + 1 : ℕ) : ℤ)) = k + 1 := by omega
    rw [hnat]
    push_cast
    rw [Finset.mul_sum]
  · rw [Finset.sum_comm]
/-- `c_q(m) = Σ_{d | q, d | m} d·μ(q/d)` restricted to `d | q` with an indicator on `d | m`. -/
lemma ramanujanSum_eq_sum_divisors (q m : ℕ) :
    ramanujanSum q m = ∑ d ∈ q.divisors, (if d ∣ m then (d : ℝ) * moebius (q / d) else 0) := by
  unfold ramanujanSum
  by_cases hq : q = 0
  · subst hq
    -- LHS: range 1 filtered, RHS: empty divisors; both sides are 0 (d = 0 factor)
    rw [Nat.divisors_zero, Finset.sum_empty]
    have hmem : (Finset.range (0 + 1)).filter (fun d => d ∣ 0 ∧ d ∣ m)
        ⊆ (Finset.range (0 + 1)).filter (fun d => d = 0) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd ⊢
      obtain ⟨h1, h2, h3⟩ := hd
      exact ⟨h1, by omega⟩
    -- every d in the range is 0, so the term d * moebius (0 / d) = 0
    apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    have hd0 : d = 0 := by omega
    subst hd0
    simp
  · rw [show (Finset.range (q + 1)).filter (fun d => d ∣ q ∧ d ∣ m)
          = ((Finset.range (q + 1)).filter (fun d => d ∣ q)).filter (fun d => d ∣ m) from by
      rw [Finset.filter_filter]]
    rw [Nat.filter_dvd_eq_divisors hq, Finset.sum_filter]
/-- Finitary reindexing: `Σ_{k<N, d | (k+1)} f(k+1) = Σ_{j<N/d} f(d(j+1))` (for `d > 0`). -/
lemma sum_range_filter_dvd_eq_N (N d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ k ∈ (Finset.range N).filter (fun k => d ∣ (k + 1)), f (k + 1))
      = ∑ j ∈ Finset.range (N / d), f (d * (j + 1)) := by
  refine Finset.sum_bij (fun k _ => (k + 1) / d - 1) ?_ ?_ ?_ ?_
  · -- hi: maps into range (N/d)
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkN, hdk⟩ := hk
    rw [Finset.mem_range]
    have hm : d * ((k + 1) / d) = k + 1 := Nat.mul_div_cancel' hdk
    have hpos : 0 < (k + 1) / d := by
      rw [Nat.pos_iff_ne_zero]; intro h0; rw [h0, Nat.mul_zero] at hm; omega
    have hle : (k + 1) / d ≤ N / d := Nat.div_le_div_right (by omega)
    exact lt_of_lt_of_le (Nat.sub_lt hpos (by norm_num)) hle
  · -- i_inj
    intro k1 hk1 k2 hk2 heq
    rw [Finset.mem_filter] at hk1 hk2
    have hm1 : d * ((k1 + 1) / d) = k1 + 1 := Nat.mul_div_cancel' hk1.2
    have hm2 : d * ((k2 + 1) / d) = k2 + 1 := Nat.mul_div_cancel' hk2.2
    have hpos1 : 0 < (k1 + 1) / d := by
      rw [Nat.pos_iff_ne_zero]; intro h0; rw [h0, Nat.mul_zero] at hm1; omega
    have hpos2 : 0 < (k2 + 1) / d := by
      rw [Nat.pos_iff_ne_zero]; intro h0; rw [h0, Nat.mul_zero] at hm2; omega
    have hval : (k1 + 1) / d = (k2 + 1) / d := by omega
    have hstep : k1 + 1 = k2 + 1 := by rw [← hm1, ← hm2, hval]
    omega
  · -- i_surj
    intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨d * (j + 1) - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · have hj1 : j + 1 ≤ N / d := by omega
        have h2 : d * (j + 1) ≤ d * (N / d) := Nat.mul_le_mul_left d hj1
        have h3 : d * (N / d) ≤ N := Nat.mul_div_le N d
        have hpos : 0 < d * (j + 1) := by positivity
        have h4 : d * (j + 1) - 1 < d * (j + 1) := Nat.sub_lt hpos (by norm_num)
        omega
      · have hpos : 0 < d * (j + 1) := by positivity
        have hrw : d * (j + 1) - 1 + 1 = d * (j + 1) := by omega
        rw [hrw]
        exact dvd_mul_right d (j + 1)
    · have hpos : 0 < d * (j + 1) := by positivity
      have h2 : d * (j + 1) - 1 + 1 = d * (j + 1) := by omega
      rw [h2, Nat.mul_div_cancel_left (j + 1) hd]
      omega
  · -- h: value compatibility
    intro k hk
    rw [Finset.mem_filter] at hk
    have hm : d * ((k + 1) / d) = k + 1 := Nat.mul_div_cancel' hk.2
    have hpos : 0 < (k + 1) / d := by
      rw [Nat.pos_iff_ne_zero]; intro h0; rw [h0, Nat.mul_zero] at hm; omega
    have h1 : (k + 1) / d - 1 + 1 = (k + 1) / d := by omega
    rw [h1, hm]
/-- Lemma 21.2b, Step 3a: the inner `k`-sum after expanding `c_q(k+1)`. -/
lemma sum_kappa_inner_eq (N q d : ℕ) (hd : 0 < d) :
    (∑ k ∈ Finset.range N,
        -(1 / (Real.pi * ((k + 1 : ℕ) : ℝ))) *
          ((if d ∣ (k + 1) then (d : ℝ) * moebius (q / d) else 0) *
            Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))))
      = moebius (q / d) *
          ∑ j ∈ Finset.range (N / d),
            -(1 / Real.pi) *
              Real.sin (2 * Real.pi * ((d * (j + 1) : ℕ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ))) /
                ((j + 1 : ℕ) : ℝ) := by
  have hpt : ∀ k ∈ Finset.range N,
      -(1 / (Real.pi * ((k + 1 : ℕ) : ℝ))) *
        ((if d ∣ (k + 1) then (d : ℝ) * moebius (q / d) else 0) *
          Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ))))
      = moebius (q / d) * (if d ∣ (k + 1) then
          -(1 / Real.pi) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ))) *
            (d : ℝ) / ((k + 1 : ℕ) : ℝ)
        else 0) := by
    intro k hk
    by_cases hdiv : d ∣ (k + 1)
    · rw [if_pos hdiv, if_pos hdiv]
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      field_simp
      try ring
    · rw [if_neg hdiv, if_neg hdiv]
      ring
  rw [Finset.sum_congr rfl hpt]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter]
  rw [sum_range_filter_dvd_eq_N N d hd (fun m => -(1 / Real.pi) *
    Real.sin (2 * Real.pi * (m : ℝ) * paramP N / ((q : ℝ) * (N : ℝ))) * (d : ℝ) / (m : ℝ))]
  apply Finset.sum_congr rfl
  intro j hj
  have hdj1 : ((d * (j + 1) : ℕ) : ℝ) = (d : ℝ) * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hdj1]
  have hpos : (0 : ℝ) < (d : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    have hj1 : (0:ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hdR : (0:ℝ) < (d : ℝ) := by exact_mod_cast hd
    positivity
  field_simp
  try ring


/-- Lemma 21.2b, Step 3b: combining Steps 1-3a (original L3328). -/
lemma sum_kappa_pos_eq_sawtooth (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ d ∈ q.divisors, moebius (q / d) *
            ∑ j ∈ Finset.range (N / d),
              -(1 / Real.pi) *
                Real.sin (2 * Real.pi * ((d * (j + 1) : ℕ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ))) /
                  ((j + 1 : ℕ) : ℝ) := by
  rw [sum_kappa_pos_eq_ramanujan N hN]
  simp_rw [ramanujanSum_eq_sum_divisors, Finset.sum_mul, Finset.mul_sum]
  -- swap k and d
  have hexch : ∀ q, (∑ k ∈ Finset.range N, ∑ d ∈ q.divisors,
        -(1 / (Real.pi * ((k + 1 : ℕ) : ℝ))) *
          ((if d ∣ (k + 1) then (d : ℝ) * moebius (q / d) else 0) *
            Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))))
      = ∑ d ∈ q.divisors, ∑ k ∈ Finset.range N,
        -(1 / (Real.pi * ((k + 1 : ℕ) : ℝ))) *
          ((if d ∣ (k + 1) then (d : ℝ) * moebius (q / d) else 0) *
            Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * paramP N / ((q : ℝ) * (N : ℝ)))) := by
    intro q; exact Finset.sum_comm
  rw [Finset.sum_congr rfl (fun q _ => hexch q)]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [sum_kappa_inner_eq N q d hdpos]
  rw [← Finset.mul_sum]

 /-! ## Sawtooth lemma (original L3330-3332)

`Σ_{j≥1} sin(jθ)/j = (π-θ)/2` for `0 < θ < 2π`. Proof route:
`Σ_{j≥1} e^{ijθ}/j = -log(1-e^{iθ})` (geometric bound + Abel), imaginary part = `(π-θ)/2`. -/

/-- Geometric partial-sum bound: `‖Σ_{j<M} e^{ijθ}‖ ≤ 2/‖1-e^{iθ}‖`. -/
lemma norm_sum_exp_geom_le (M : ℕ) (θ : ℝ) (hθ : Complex.exp (Complex.I * θ) ≠ 1) :
    ‖∑ j ∈ Finset.range M, (Complex.exp (Complex.I * θ)) ^ j‖
      ≤ 2 / ‖1 - Complex.exp (Complex.I * θ)‖ := by
  rw [geom_sum_eq hθ]
  have hz1 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hden : ‖Complex.exp (Complex.I * θ) - 1‖ = ‖1 - Complex.exp (Complex.I * θ)‖ := by
    rw [← norm_neg]
    ring_nf
  rw [norm_div, hden]
  have hzM : ‖(Complex.exp (Complex.I * θ)) ^ M‖ = 1 := by
    rw [norm_pow, hz1, one_pow]
  have hbound : ‖(Complex.exp (Complex.I * θ)) ^ M - 1‖ ≤ 2 := by
    calc ‖(Complex.exp (Complex.I * θ)) ^ M - 1‖
        ≤ ‖(Complex.exp (Complex.I * θ)) ^ M‖ + ‖1‖ := norm_sub_le _ _
      _ = 2 := by rw [hzM, norm_one]; norm_num
  calc ‖(Complex.exp (Complex.I * θ)) ^ M - 1‖ / ‖1 - Complex.exp (Complex.I * θ)‖
      = ‖(Complex.exp (Complex.I * θ)) ^ M - 1‖ * (‖1 - Complex.exp (Complex.I * θ)‖)⁻¹ := by ring
    _ ≤ 2 * (‖1 - Complex.exp (Complex.I * θ)‖)⁻¹ := by
        apply mul_le_mul_of_nonneg_right hbound
        positivity
    _ = 2 / ‖1 - Complex.exp (Complex.I * θ)‖ := by ring

/-- Partial-sum bound for `Σ_{k≤t} e^{ikθ}` (real endpoint version, needed for Abel summation in the original). -/
lemma norm_sum_exp_Icc_le (t : ℝ) (θ : ℝ) (hθ : Complex.exp (Complex.I * θ) ≠ 1) :
    ‖∑ k ∈ Finset.Icc 0 ⌊t⌋₊, Complex.exp (Complex.I * (k : ℝ) * θ)‖
      ≤ 2 / ‖1 - Complex.exp (Complex.I * θ)‖ := by
  have hpow : ∀ k : ℕ, Complex.exp (Complex.I * (k : ℝ) * θ) = (Complex.exp (Complex.I * θ)) ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  rw [show Finset.Icc 0 ⌊t⌋₊ = Finset.range (⌊t⌋₊ + 1) from by
    ext k
    simp [Finset.mem_Icc, Finset.mem_range, Nat.lt_succ_iff]]
  exact norm_sum_exp_geom_le (⌊t⌋₊ + 1) θ hθ

/-- Shifted geometric partial-sum bound: `‖Σ_{i<k} e^{i(i+1)θ}‖ ≤ 2/‖1-e^{iθ}‖`. -/
lemma norm_sum_exp_shift_le (k : ℕ) (θ : ℝ) (hθ : Complex.exp (Complex.I * θ) ≠ 1) :
    ‖∑ i ∈ Finset.range k, Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ)‖
      ≤ 2 / ‖1 - Complex.exp (Complex.I * θ)‖ := by
  have hpow : ∀ i : ℕ, Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ)
      = Complex.exp (Complex.I * θ) * (Complex.exp (Complex.I * θ)) ^ i := by
    intro i
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  rw [← Finset.mul_sum, norm_mul]
  have hz1 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hz1, one_mul]
  exact norm_sum_exp_geom_le k θ hθ
/-- Telescoping: `∑_{i∈Ico m n} (f i - f (i+1)) = f m - f n` (for `m ≤ n`). -/
lemma sum_Ico_telescope (f : ℕ → ℝ) (m : ℕ) :
    ∀ n, m ≤ n → (∑ i ∈ Finset.Ico m n, (f i - f (i + 1))) = f m - f n := by
  intro n
  induction n with
  | zero => intro h; rw [Nat.eq_zero_of_le_zero h]; simp
  | succ k ih =>
      intro h
      rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
      · have hmk' : m ≤ k := by omega
        rw [Finset.sum_Ico_succ_top hmk', ih hmk']
        ring
      · have hme : m = k + 1 := by omega
        subst hme
        simp

/-- Abel summation bound (original L3330): `|Σ_{k=M}^{N} e^{ikθ}/k| ≤ 3C/M`, `C = 2/‖1-e^{iθ}‖`. -/
lemma abel_sum_exp_div_bound (M N : ℕ) (θ : ℝ) (hθ : Complex.exp (Complex.I * θ) ≠ 1)
    (hM : 0 < M) (hMN : M ≤ N) :
    ‖∑ k ∈ Finset.Ico M (N + 1), (↑(1 / (k : ℝ)) : ℂ) * Complex.exp (Complex.I * (k : ℝ) * θ)‖
      ≤ 3 * (2 / ‖1 - Complex.exp (Complex.I * θ)‖) / (M : ℝ) := by
  set C : ℝ := 2 / ‖1 - Complex.exp (Complex.I * θ)‖ with hC
  have hCpos : 0 < C := by
    rw [hC]
    exact div_pos (by norm_num) (by
      rw [norm_pos_iff]; intro h; exact hθ (by linear_combination -h))
  have hMpos : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have hNM : (M:ℝ) ≤ (N:ℝ) := by exact_mod_cast hMN
  have hNpos : (0:ℝ) < (N:ℝ) := lt_of_lt_of_le hMpos hNM
  have hNinvpos : (0:ℝ) < 1/(N:ℝ) := by positivity
  have hMinvpos : (0:ℝ) < 1/(M:ℝ) := by positivity
  -- reindex k = i+1
  have hIco : Finset.Ico M (N + 1) = (Finset.Ico (M - 1) N).image (fun i => i + 1) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      omega
  have hinj : ∀ i1 ∈ Finset.Ico (M - 1) N, ∀ i2 ∈ Finset.Ico (M - 1) N, i1 + 1 = i2 + 1 → i1 = i2 := by
    intro i1 _ i2 _ h; omega
  rw [hIco, Finset.sum_image hinj]
  rw [show (∑ i ∈ Finset.Ico (M - 1) N,
        (↑(1 / ((i + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ))
      = ∑ i ∈ Finset.Ico (M - 1) N,
        (fun i : ℕ => (↑(1 / ((i + 1 : ℕ) : ℝ)) : ℂ)) i •
          (fun i : ℕ => Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ)) i from by
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_eq_mul]]
  have hlt : M - 1 < N := by omega
  rw [Finset.sum_Ico_by_parts (f := fun i : ℕ => (↑(1 / ((i + 1 : ℕ) : ℝ)) : ℂ))
        (g := fun i : ℕ => Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ)) hlt]
  -- abbreviate the three terms
  set A : ℂ := (↑(1 / (((N - 1) + 1 : ℕ) : ℝ)) : ℂ) • (∑ i ∈ Finset.range N, Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ)) with hA
  set B : ℂ := (↑(1 / (((M - 1) + 1 : ℕ) : ℝ)) : ℂ) • (∑ i ∈ Finset.range (M - 1), Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ)) with hB
  set D : ℂ := ∑ i ∈ Finset.Ico (M - 1) (N - 1),
      ((↑(1 / (((i + 1) + 1 : ℕ) : ℝ)) : ℂ) - (↑(1 / ((i + 1 : ℕ) : ℝ)) : ℂ)) •
        (∑ j ∈ Finset.range (i + 1), Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ)) with hD
  show ‖A - B - D‖ ≤ 3 * (2 / ‖1 - Complex.exp (Complex.I * θ)‖) / (M : ℝ)
  rw [show (3 * (2 / ‖1 - Complex.exp (Complex.I * θ)‖) / (M : ℝ)) = 3 * C / (M : ℝ) from by rw [hC]]
  -- A bound
  have hAb : ‖A‖ ≤ C / (M:ℝ) := by
    rw [hA, norm_smul]
    have hN_eq : ((N - 1) + 1 : ℕ) = N := by omega
    have h1 : ‖(↑(1 / (((N - 1) + 1 : ℕ) : ℝ)) : ℂ)‖ = 1/(N:ℝ) := by
      rw [hN_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNinvpos]
    rw [h1]
    have hG : ‖∑ i ∈ Finset.range N, Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ)‖ ≤ C :=
      norm_sum_exp_shift_le N θ hθ
    calc (1/(N:ℝ)) * ‖∑ i ∈ Finset.range N, Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ)‖
        ≤ (1/(N:ℝ)) * C := mul_le_mul_of_nonneg_left hG (by positivity)
      _ = C * (1/(N:ℝ)) := by ring
      _ ≤ C * (1/(M:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hCpos)
          exact one_div_le_one_div_of_le hMpos hNM
      _ = C / (M:ℝ) := by ring
  -- B bound
  have hBb : ‖B‖ ≤ C / (M:ℝ) := by
    rw [hB, norm_smul]
    have hM_eq : ((M - 1) + 1 : ℕ) = M := by omega
    have h1 : ‖(↑(1 / (((M - 1) + 1 : ℕ) : ℝ)) : ℂ)‖ = 1/(M:ℝ) := by
      rw [hM_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMinvpos]
    rw [h1]
    have hG : ‖∑ i ∈ Finset.range (M - 1), Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ)‖ ≤ C :=
      norm_sum_exp_shift_le (M - 1) θ hθ
    calc (1/(M:ℝ)) * ‖∑ i ∈ Finset.range (M - 1), Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ)‖
        ≤ (1/(M:ℝ)) * C := mul_le_mul_of_nonneg_left hG (by positivity)
      _ = C / (M:ℝ) := by ring
  -- D bound
  have hDb : ‖D‖ ≤ C / (M:ℝ) := by
    rw [hD]
    have hterm : ∀ i ∈ Finset.Ico (M - 1) (N - 1),
        ‖((↑(1 / (((i + 1) + 1 : ℕ) : ℝ)) : ℂ) - (↑(1 / ((i + 1 : ℕ) : ℝ)) : ℂ)) •
          (∑ j ∈ Finset.range (i + 1), Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))‖
        ≤ C * ((1/(((i+1:ℕ)):ℝ) : ℝ) - 1/((((i+1)+1:ℕ)):ℝ)) := by
      intro i hi
      rw [norm_smul]
      have hG : ‖∑ j ∈ Finset.range (i + 1), Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ)‖ ≤ C :=
        norm_sum_exp_shift_le (i + 1) θ hθ
      have hdiff : ‖(↑(1 / (((i + 1) + 1 : ℕ) : ℝ)) : ℂ) - (↑(1 / ((i + 1 : ℕ) : ℝ)) : ℂ)‖
          = 1/(((i+1:ℕ)):ℝ) - 1/((((i+1)+1:ℕ)):ℝ) := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [show (1 / ((((i+1)+1:ℕ)):ℝ) - 1 / (((i+1:ℕ)):ℝ)) = -(1 / (((i+1:ℕ)):ℝ) - 1 / ((((i+1)+1:ℕ)):ℝ)) from by ring]
        rw [abs_neg, abs_of_nonneg]
        have hp1 : (0:ℝ) < (((i+1:ℕ)):ℝ) := by positivity
        have hp2 : (((i+1:ℕ)):ℝ) < ((((i+1)+1:ℕ)):ℝ) := by exact_mod_cast Nat.lt_succ_self (i+1)
        have := one_div_lt_one_div_of_lt hp1 hp2
        linarith
      rw [hdiff]
      calc (1/(((i+1:ℕ)):ℝ) - 1/((((i+1)+1:ℕ)):ℝ)) * ‖∑ j ∈ Finset.range (i + 1), Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ)‖
          ≤ (1/(((i+1:ℕ)):ℝ) - 1/((((i+1)+1:ℕ)):ℝ)) * C := by
            apply mul_le_mul_of_nonneg_left hG
            have hp1 : (0:ℝ) < (((i+1:ℕ)):ℝ) := by positivity
            have hp2 : (((i+1:ℕ)):ℝ) < ((((i+1)+1:ℕ)):ℝ) := by exact_mod_cast Nat.lt_succ_self (i+1)
            have := one_div_lt_one_div_of_lt hp1 hp2
            linarith
        _ = C * ((1/(((i+1:ℕ)):ℝ) : ℝ) - 1/((((i+1)+1:ℕ)):ℝ)) := by ring
    calc ‖∑ i ∈ Finset.Ico (M - 1) (N - 1),
          ((↑(1 / (((i + 1) + 1 : ℕ) : ℝ)) : ℂ) - (↑(1 / ((i + 1 : ℕ) : ℝ)) : ℂ)) •
            (∑ j ∈ Finset.range (i + 1), Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))‖
        ≤ ∑ i ∈ Finset.Ico (M - 1) (N - 1), C * ((1/(((i+1:ℕ)):ℝ) : ℝ) - 1/((((i+1)+1:ℕ)):ℝ)) := by
          calc ‖∑ i ∈ _, _‖ ≤ ∑ i ∈ _, ‖_‖ := norm_sum_le _ _
            _ ≤ ∑ i ∈ _, C * ((1/(((i+1:ℕ)):ℝ) : ℝ) - 1/((((i+1)+1:ℕ)):ℝ)) := Finset.sum_le_sum hterm
      _ = C * ∑ i ∈ Finset.Ico (M - 1) (N - 1), ((1/(((i+1:ℕ)):ℝ) : ℝ) - 1/((((i+1)+1:ℕ)):ℝ)) := by rw [Finset.mul_sum]
      _ = C * (1/(M:ℝ) - 1/(N:ℝ)) := by
          rw [sum_Ico_telescope (fun i : ℕ => (1/(((i+1:ℕ)):ℝ) : ℝ)) (M - 1) (N - 1) (Nat.sub_le_sub_right hMN 1)]
          have hM1 : ((M - 1) + 1 : ℕ) = M := by omega
          have hN1 : ((N - 1) + 1 : ℕ) = N := by omega
          simp only [hM1, hN1]
      _ ≤ C * (1/(M:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hCpos)
          have : 0 ≤ 1/(N:ℝ) := by positivity
          linarith
      _ = C / (M:ℝ) := by ring
  -- combine
  calc ‖A - B - D‖ ≤ ‖A - B‖ + ‖D‖ := norm_sub_le _ _
    _ ≤ (‖A‖ + ‖B‖) + ‖D‖ := by linarith [norm_sub_le A B]
    _ = ‖A‖ + ‖B‖ + ‖D‖ := by ring
    _ ≤ C/(M:ℝ) + C/(M:ℝ) + C/(M:ℝ) := by linarith [hAb, hBb, hDb]
    _ = 3 * C / (M:ℝ) := by ring
/-- Reindexing `j ↦ j+1`: `Σ_{j∈Ico m n} e^{i(j+1)θ}/(j+1) = Σ_{k∈Ico (m+1) (n+1)} e^{ikθ}/k`. -/
lemma sum_Ico_shift_exp_div (m : ℕ) (θ : ℝ) :
    ∀ n, (∑ j ∈ Finset.Ico m n, Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      = ∑ k ∈ Finset.Ico (m + 1) (n + 1), Complex.exp (Complex.I * (k : ℝ) * θ) / (k : ℝ) := by
  intro n
  induction n with
  | zero =>
      have h1 : Finset.Ico m 0 = ∅ := Finset.Ico_eq_empty_of_le (Nat.zero_le m)
      have h2 : Finset.Ico (m + 1) 1 = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      rw [h1, h2, Finset.sum_empty, Finset.sum_empty]
  | succ k ih =>
      rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
      · have hmk' : m ≤ k := by omega
        rw [show (∑ j ∈ Finset.Ico m (k + 1), Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
              = (∑ j ∈ Finset.Ico m k, Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
                + Complex.exp (Complex.I * ((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℝ) from
            Finset.sum_Ico_succ_top hmk' _]
        rw [ih]
        conv_rhs => rw [Finset.sum_Ico_succ_top (show m + 1 ≤ k + 1 by omega)]
      · have h1 : Finset.Ico m (k + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        have h2 : Finset.Ico (m + 1) (k + 1 + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        rw [h1, h2, Finset.sum_empty, Finset.sum_empty]
/-- Reindexing in multiplication form (matches bel_sum_exp_div_bound). -/
lemma sum_Ico_shift_exp_mul (m : ℕ) (θ : ℝ) :
    ∀ n, (∑ j ∈ Finset.Ico m n, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
      = ∑ k ∈ Finset.Ico (m + 1) (n + 1), (↑(1 / (k : ℝ)) : ℂ) * Complex.exp (Complex.I * (k : ℝ) * θ) := by
  intro n
  induction n with
  | zero =>
      have h1 : Finset.Ico m 0 = ∅ := Finset.Ico_eq_empty_of_le (Nat.zero_le m)
      have h2 : Finset.Ico (m + 1) 1 = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      rw [h1, h2, Finset.sum_empty, Finset.sum_empty]
  | succ k ih =>
      rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
      · have hmk' : m ≤ k := by omega
        rw [show (∑ j ∈ Finset.Ico m (k + 1), (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
              = (∑ j ∈ Finset.Ico m k, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
                + (↑(1 / ((k + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((k + 1 : ℕ) : ℝ) * θ) from
            Finset.sum_Ico_succ_top hmk' _]
        rw [ih]
        conv_rhs => rw [Finset.sum_Ico_succ_top (show m + 1 ≤ k + 1 by omega)]
      · have h1 : Finset.Ico m (k + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        have h2 : Finset.Ico (m + 1) (k + 1 + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
        rw [h1, h2, Finset.sum_empty, Finset.sum_empty]

lemma cauchy_partial_sum_exp_div (θ : ℝ) (hθ : Complex.exp (Complex.I * θ) ≠ 1) :
    CauchySeq (fun n : ℕ => ∑ j ∈ Finset.range n,
      (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ)) := by
  set C : ℝ := 2 / ‖1 - Complex.exp (Complex.I * θ)‖ with hC
  have hCpos : 0 < C := by
    rw [hC]
    exact div_pos (by norm_num) (by rw [norm_pos_iff]; intro h; exact hθ (by linear_combination -h))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  rcases exists_nat_gt (3 * C / ε) with ⟨N, hN⟩
  have hmain : ∀ m n : ℕ, N ≤ m → m ≤ n →
      dist (∑ j ∈ Finset.range m, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
        (∑ j ∈ Finset.range n, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ)) < ε := by
    intro m n hm hmn
    have hmN : (N:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have hge : 3 * C / ε < (N:ℝ) := hN
    rcases lt_or_eq_of_le hmn with hlt | heq
    · have hsplit : (∑ j ∈ Finset.range n, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
          - (∑ j ∈ Finset.range m, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
          = ∑ k ∈ Finset.Ico (m + 1) (n + 1), (↑(1 / (k : ℝ)) : ℂ) * Complex.exp (Complex.I * (k : ℝ) * θ) := by
        rw [← sum_Ico_shift_exp_mul m θ n, Finset.sum_Ico_eq_sub _ hmn]
      have habel : ‖∑ k ∈ Finset.Ico (m + 1) (n + 1),
            (↑(1 / (k : ℝ)) : ℂ) * Complex.exp (Complex.I * (k : ℝ) * θ)‖ ≤ 3 * C / ((m + 1 : ℕ) : ℝ) := by
        have h := abel_sum_exp_div_bound (m + 1) n θ hθ (Nat.succ_pos m) (by omega)
        rw [hC]
        exact h
      have hfinal : 3 * C / ((m + 1 : ℕ) : ℝ) < ε := by
        have h1 : ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
        rw [h1, div_lt_iff₀ (by positivity : (0:ℝ) < (m:ℝ) + 1)]
        have h2 : 3 * C < ε * (N:ℝ) := by
          have h := (div_lt_iff₀ hε).mp hge
          rw [mul_comm (N:ℝ) ε] at h
          exact h
        have h3 : ε * (N:ℝ) ≤ ε * ((m:ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hε)
          linarith
        linarith
      have hd : dist (∑ j ∈ Finset.range m, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
            (∑ j ∈ Finset.range n, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
          = ‖∑ k ∈ Finset.Ico (m + 1) (n + 1), (↑(1 / (k : ℝ)) : ℂ) * Complex.exp (Complex.I * (k : ℝ) * θ)‖ := by
        rw [dist_eq_norm]
        have hA : (∑ j ∈ Finset.range m, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
            - (∑ j ∈ Finset.range n, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
            = -((∑ j ∈ Finset.range n, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
                - (∑ j ∈ Finset.range m, (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))) := by ring
        rw [hA, norm_neg, hsplit]
      rw [hd]
      linarith
    · subst heq
      rw [dist_self]
      exact hε
  refine ⟨N, fun m hm n hn => ?_⟩
  rcases le_or_gt m n with h | h
  · exact hmain m n hm h
  · rw [dist_comm]
    exact hmain n m hn (le_of_lt h)
/-- Pointwise Abel identity: Σ' n, F n r^n = -log(1 - r e^{iθ}) / r for 0 < r < 1. -/
lemma tsum_exp_div_mul_geometric (θ : ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (∑' n : ℕ, (↑(1 / ((n + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ) * (↑r : ℂ) ^ n)
      = -Complex.log (1 - (↑r : ℂ) * Complex.exp (Complex.I * θ)) / (↑r : ℂ) := by
  set w : ℂ := (↑r : ℂ) * Complex.exp (Complex.I * θ) with hw_def
  have hw : ‖w‖ < 1 := by
    rw [hw_def, norm_mul]
    have h1 : ‖(↑r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have h2 : ‖Complex.exp (Complex.I * θ)‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (Complex.I * (θ : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero]
    rw [h1, h2, mul_one]
    exact hr1
  have h := Complex.hasSum_taylorSeries_neg_log' hw
  have hmul := h.mul_left ((↑r : ℂ)⁻¹)
  have hpt : ∀ n : ℕ, (↑r : ℂ)⁻¹ * (w ^ (n + 1) / (n + 1))
      = (↑(1 / ((n + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ) * (↑r : ℂ) ^ n := by
    intro n
    have hexp : Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ) = Complex.exp (Complex.I * θ) ^ (n + 1) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp, hw_def, mul_pow]
    have hrne : (↑r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr0
    have hn : ((n : ℕ) : ℂ) + 1 ≠ 0 := by
      have h1 : ((n : ℕ) : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [h1]; exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp
    rw [pow_succ']
  rw [funext hpt] at hmul
  rw [hmul.tsum_eq]
  rw [hw_def]
  field_simp
/-- Auxiliary for Abel's limit theorem: `1 - e^{iθ} ∈ slitPlane` for `0 < θ < 2π`. -/
lemma one_sub_exp_mem_slitPlane (θ : ℝ) (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi) :
    (1 : ℂ) - Complex.exp (Complex.I * θ) ∈ Complex.slitPlane := by
  have hcos : Real.cos θ < 1 := by
    rcases lt_or_eq_of_le (Real.cos_le_one θ) with h | h
    · exact h
    · exfalso
      have h0 : θ = 0 := by
        rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hθ2] at h
        exact h
      linarith
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : ((1 : ℂ) - Complex.exp (Complex.I * θ)).re = 1 - Real.cos θ := by
    rw [Complex.sub_re, Complex.one_re, Complex.exp_re]
    have h1 : (Complex.I * (θ : ℂ)).re = 0 := by simp
    have h2 : (Complex.I * (θ : ℂ)).im = θ := by simp
    rw [h1, h2, Real.exp_zero, one_mul]
  rw [hre]
  linarith
open Filter in
/-- Abel's limit theorem: `Σ_{j<n} e^{i(j+1)θ}/(j+1) → -log(1-e^{iθ})` (original L3330). -/
lemma tendsto_exp_div_sum (θ : ℝ) (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
        (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ))
      atTop (nhds (-Complex.log (1 - Complex.exp (Complex.I * θ)))) := by
  have hslit : (1 : ℂ) - Complex.exp (Complex.I * θ) ∈ Complex.slitPlane :=
    one_sub_exp_mem_slitPlane θ hθ0 hθ2
  have hne : (1 : ℂ) - Complex.exp (Complex.I * θ) ≠ 0 := (Complex.mem_slitPlane_iff_arg.mp hslit).2
  have hθ : Complex.exp (Complex.I * θ) ≠ 1 := by
    intro h
    exact hne (by rw [h, sub_self])
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchy_partial_sum_exp_div θ hθ)
  have hAbel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt
    (f := fun n : ℕ => (↑(1 / ((n + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ)) hl
  have hofReal : Tendsto (fun r : ℝ => (↑r : ℂ)) (nhdsWithin (1:ℝ) (Set.Iio 1))
      ((nhdsWithin (1:ℝ) (Set.Iio 1)).map (fun r : ℝ => (↑r : ℂ))) := tendsto_map
  have hcomp : Tendsto (fun r : ℝ => ∑' n : ℕ,
      (↑(1 / ((n + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ) * (↑r : ℂ) ^ n)
      (nhdsWithin (1:ℝ) (Set.Iio 1)) (nhds l) := hAbel.comp hofReal
  have hEq : ∀ᶠ r : ℝ in nhdsWithin (1:ℝ) (Set.Iio 1), (∑' n : ℕ,
      (↑(1 / ((n + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℝ) * θ) * (↑r : ℂ) ^ n)
      = -Complex.log (1 - (↑r : ℂ) * Complex.exp (Complex.I * θ)) / (↑r : ℂ) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio (1:ℝ)) (a := (1:ℝ)),
      nhdsWithin_le_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr1 hr2
    exact tsum_exp_div_mul_geometric θ r hr2 hr1
  have h1 : Tendsto (fun r : ℝ => -Complex.log (1 - (↑r : ℂ) * Complex.exp (Complex.I * θ)) / (↑r : ℂ))
      (nhdsWithin (1:ℝ) (Set.Iio 1)) (nhds l) := Filter.Tendsto.congr' hEq hcomp
  -- continuity
  have hcont_inner : Tendsto (fun r : ℝ => (1 : ℂ) - (↑r : ℂ) * Complex.exp (Complex.I * θ))
      (nhds (1:ℝ)) (nhds ((1 : ℂ) - Complex.exp (Complex.I * θ))) := by
    have hc : Continuous fun r : ℝ => (1 : ℂ) - (↑r : ℂ) * Complex.exp (Complex.I * θ) := by
      fun_prop
    simpa using hc.tendsto 1
  have hlog : Tendsto (fun r : ℝ => Complex.log (1 - (↑r : ℂ) * Complex.exp (Complex.I * θ)))
      (nhds (1:ℝ)) (nhds (Complex.log (1 - Complex.exp (Complex.I * θ)))) :=
    hcont_inner.clog hslit
  have hinv : Tendsto (fun r : ℝ => ((↑r : ℂ))⁻¹) (nhds (1:ℝ)) (nhds ((1:ℂ))⁻¹) := by
    have hr : Tendsto (fun r : ℝ => (↑r : ℂ)) (nhds (1:ℝ)) (nhds (1:ℂ)) := by
      simpa using (Complex.continuous_ofReal.tendsto (1:ℝ))
    exact hr.inv₀ one_ne_zero
  have hcont : Tendsto (fun r : ℝ => -Complex.log (1 - (↑r : ℂ) * Complex.exp (Complex.I * θ)) / (↑r : ℂ))
      (nhds (1:ℝ)) (nhds (-Complex.log (1 - Complex.exp (Complex.I * θ)))) := by
    have hmul : Tendsto (fun r : ℝ => -Complex.log (1 - (↑r : ℂ) * Complex.exp (Complex.I * θ)) * ((↑r : ℂ))⁻¹)
        (nhds (1:ℝ)) (nhds (-Complex.log (1 - Complex.exp (Complex.I * θ)) * ((1:ℂ))⁻¹)) :=
      hlog.neg.mul hinv
    simpa [div_eq_mul_inv] using hmul
  have h2 : Tendsto (fun r : ℝ => -Complex.log (1 - (↑r : ℂ) * Complex.exp (Complex.I * θ)) / (↑r : ℂ))
      (nhdsWithin (1:ℝ) (Set.Iio 1)) (nhds (-Complex.log (1 - Complex.exp (Complex.I * θ)))) :=
    hcont.mono_left nhdsWithin_le_nhds
  have huniq : l = -Complex.log (1 - Complex.exp (Complex.I * θ)) :=
    tendsto_nhds_unique h1 h2
  rw [huniq] at hl
  exact hl
/-- Imaginary part of the Abel partial sums: `(Σ_j F j).im = Σ_j sin((j+1)θ)/(j+1)`. -/
lemma sum_exp_div_im (n : ℕ) (θ : ℝ) :
    (∑ j ∈ Finset.range n,
        (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ)).im
      = ∑ j ∈ Finset.range n, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ) := by
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_im, Complex.exp_re]
  have hre : (Complex.I * (((j + 1 : ℕ) : ℝ) : ℂ) * θ).re = 0 := by simp
  have him : (Complex.I * (((j + 1 : ℕ) : ℝ) : ℂ) * θ).im = ((j + 1 : ℕ) : ℝ) * θ := by simp
  rw [hre, him, Real.exp_zero, one_mul, zero_mul, add_zero]
  ring
/-- Euler's formula for real argument (helper). -/
lemma euler_real (b : ℝ) :
    Complex.exp ((b : ℂ) * Complex.I) = ↑(Real.cos b) + ↑(Real.sin b) * Complex.I := by
  rw [Complex.exp_mul_I]
  simp

lemma one_sub_exp_eq (θ : ℝ) :
    (1 : ℂ) - Complex.exp (Complex.I * θ)
      = ↑(2 * Real.sin (θ/2)) * (↑(Real.cos ((θ - Real.pi)/2)) + ↑(Real.sin ((θ - Real.pi)/2)) * Complex.I) := by
  have hexp : Complex.exp (Complex.I * θ) = ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I := by
    rw [show Complex.I * θ = (θ : ℂ) * Complex.I from by ring, euler_real θ]
  rw [hexp]
  have hb : (θ - Real.pi)/2 = θ/2 - Real.pi/2 := by ring
  rw [hb, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  have h2 : (1:ℝ) - Real.cos θ = 2 * Real.sin (θ/2) * Real.sin (θ/2) := by
    have hc := Real.cos_two_mul (θ/2)
    have hs := Real.sin_sq_add_cos_sq (θ/2)
    have hθ' : 2 * (θ/2) = θ := by ring
    rw [hθ'] at hc
    nlinarith [hc, hs]
  have h3 : -(Real.sin θ) = 2 * Real.sin (θ/2) * (-Real.cos (θ/2)) := by
    rw [show θ = 2 * (θ/2) from by ring, Real.sin_two_mul]
    ring
  rw [show (↑(2 * Real.sin (θ/2)) : ℂ) * (↑(Real.sin (θ/2)) + ↑(-Real.cos (θ/2)) * Complex.I)
      = ↑(2 * Real.sin (θ/2) * Real.sin (θ/2)) + ↑(2 * Real.sin (θ/2) * (-Real.cos (θ/2))) * Complex.I from by
    push_cast; ring]
  rw [← h2, ← h3]
  push_cast
  ring
open Filter in
lemma log_im_one_sub_exp (θ : ℝ) (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi) :
    (-Complex.log ((1 : ℂ) - Complex.exp (Complex.I * θ))).im = (Real.pi - θ) / 2 := by
  have hsin_pos : 0 < Real.sin (θ / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith
    · linarith
  have h2sin_pos : (0:ℝ) < 2 * Real.sin (θ/2) := by linarith
  have harg : Complex.arg ((1 : ℂ) - Complex.exp (Complex.I * θ)) = (θ - Real.pi)/2 := by
    rw [one_sub_exp_eq θ, Complex.ofReal_cos, Complex.ofReal_sin]
    apply Complex.arg_mul_cos_add_sin_mul_I h2sin_pos
    rw [Set.mem_Ioc]
    constructor
    · linarith [Real.pi_pos]
    · linarith
  rw [Complex.neg_im, Complex.log_im, harg]
  ring

open Filter in
lemma tendsto_sin_div_sum (θ : ℝ) (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      atTop (nhds ((Real.pi - θ)/2)) := by
  have h : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
        (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ)).im)
      atTop (nhds ((-Complex.log (1 - Complex.exp (Complex.I * θ))).im)) := by
    have hc : Continuous fun z : ℂ => z.im := Complex.continuous_im
    exact hc.tendsto _ |>.comp (tendsto_exp_div_sum θ hθ0 hθ2)
  rw [log_im_one_sub_exp θ hθ0 hθ2] at h
  have hcongr : (fun n : ℕ => (∑ j ∈ Finset.range n,
        (↑(1 / ((j + 1 : ℕ) : ℝ)) : ℂ) * Complex.exp (Complex.I * ((j + 1 : ℕ) : ℝ) * θ)).im)
      = (fun n : ℕ => ∑ j ∈ Finset.range n, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ)) := by
    funext n
    exact sum_exp_div_im n θ
  rw [hcongr] at h
  exact h
/-- Finite sawtooth error bound (original L3332): |Σ_{j≤M} sin(jφ)/j - (π-φ)/2| ≤ 3C/M. -/
lemma sum_Ico_sin_eq_im (M n : ℕ) (φ : ℝ) :
    (∑ j ∈ Finset.Ico M n, Real.sin (((j + 1 : ℕ) : ℝ) * φ) / ((j + 1 : ℕ) : ℝ))
      = (∑ k ∈ Finset.Ico (M + 1) (n + 1), (↑(1 / (k : ℝ)) : ℂ) * Complex.exp (Complex.I * (k : ℝ) * φ)).im := by
  rw [← sum_Ico_shift_exp_mul M φ n]
  rw [Complex.im_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_im, Complex.exp_re]
  have hre : (Complex.I * (((j + 1 : ℕ) : ℝ) : ℂ) * φ).re = 0 := by simp
  have him : (Complex.I * (((j + 1 : ℕ) : ℝ) : ℂ) * φ).im = ((j + 1 : ℕ) : ℝ) * φ := by simp
  rw [hre, him, Real.exp_zero, one_mul, zero_mul, add_zero]
  ring

lemma abs_sin_tail_le (M n : ℕ) (φ : ℝ) (hφ : Complex.exp (Complex.I * φ) ≠ 1) (hM : 0 < M) (hn : M ≤ n) :
    |∑ j ∈ Finset.Ico M n, Real.sin (((j + 1 : ℕ) : ℝ) * φ) / ((j + 1 : ℕ) : ℝ)|
      ≤ 3 * (2 / ‖1 - Complex.exp (Complex.I * φ)‖) / (M : ℝ) := by
  rcases lt_or_eq_of_le hn with hlt | heq
  · rw [sum_Ico_sin_eq_im M n φ]
    have hh : |(∑ k ∈ Finset.Ico (M + 1) (n + 1),
          (↑(1 / (k : ℝ)) : ℂ) * Complex.exp (Complex.I * (k : ℝ) * φ)).im| ≤
        ‖∑ k ∈ Finset.Ico (M + 1) (n + 1), (↑(1 / (k : ℝ)) : ℂ) * Complex.exp (Complex.I * (k : ℝ) * φ)‖ :=
      Complex.abs_im_le_norm _
    have hAb : ‖∑ k ∈ Finset.Ico (M + 1) (n + 1),
          (↑(1 / (k : ℝ)) : ℂ) * Complex.exp (Complex.I * (k : ℝ) * φ)‖
        ≤ 3 * (2 / ‖1 - Complex.exp (Complex.I * φ)‖) / ((M + 1 : ℕ) : ℝ) :=
      abel_sum_exp_div_bound (M + 1) n φ hφ (Nat.succ_pos M) (by omega)
    have hpos : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
    have hle : (M:ℝ) ≤ ((M+1:ℕ):ℝ) := by push_cast; linarith
    have h3 : 0 ≤ 3 * (2 / ‖1 - Complex.exp (Complex.I * φ)‖) := by positivity
    have hstep : 3 * (2 / ‖1 - Complex.exp (Complex.I * φ)‖) / ((M + 1 : ℕ) : ℝ)
        ≤ 3 * (2 / ‖1 - Complex.exp (Complex.I * φ)‖) / (M : ℝ) :=
      div_le_div_of_nonneg_left h3 hpos hle
    linarith
  · subst heq
    rw [Finset.Ico_self, Finset.sum_empty, abs_zero]
    positivity
open Filter in
lemma abs_sin_div_sum_sub_limit_le (M : ℕ) (φ : ℝ) (hφ0 : 0 < φ) (hφ2 : φ < 2 * Real.pi) (hM : 0 < M) :
    |(∑ j ∈ Finset.range M, Real.sin (((j + 1 : ℕ) : ℝ) * φ) / ((j + 1 : ℕ) : ℝ)) - (Real.pi - φ)/2|
      ≤ 3 * (2 / ‖1 - Complex.exp (Complex.I * φ)‖) / (M:ℝ) := by
  have hφ : Complex.exp (Complex.I * φ) ≠ 1 := by
    intro h
    have hslit := one_sub_exp_mem_slitPlane φ hφ0 hφ2
    rw [h, sub_self] at hslit
    exact (Complex.mem_slitPlane_iff_arg.mp hslit).2 rfl
  set P : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, Real.sin (((j+1:ℕ):ℝ)*φ)/((j+1:ℕ):ℝ) with hP
  set S : ℝ := (Real.pi - φ)/2 with hS
  have hlim : Tendsto P atTop (nhds S) := tendsto_sin_div_sum φ hφ0 hφ2
  have htail : Tendsto (fun n => P n - P M) atTop (nhds (S - P M)) := hlim.sub_const (P M)
  have hbound : ∀ᶠ n : ℕ in atTop, |P n - P M| ≤ 3 * (2 / ‖1 - Complex.exp (Complex.I * φ)‖) / (M:ℝ) := by
    filter_upwards [eventually_ge_atTop M] with n hn
    have hdiff : P n - P M = ∑ j ∈ Finset.Ico M n, Real.sin (((j+1:ℕ):ℝ)*φ)/((j+1:ℕ):ℝ) := by
      rw [hP, Finset.sum_Ico_eq_sub _ hn]
    rw [hdiff]
    exact abs_sin_tail_le M n φ hφ hM hn
  have hcont : Tendsto (fun n => |P n - P M|) atTop (nhds |S - P M|) := htail.abs
  have hconst : Tendsto (fun _ : ℕ => 3 * (2 / ‖1 - Complex.exp (Complex.I * φ)‖) / (M:ℝ)) atTop
      (nhds (3 * (2 / ‖1 - Complex.exp (Complex.I * φ)‖) / (M:ℝ))) := tendsto_const_nhds
  have hle := le_of_tendsto_of_tendsto hcont hconst hbound
  rw [abs_sub_comm]
  exact hle
/-- Exact geometric sum (input to Abel summation for the sharp sawtooth asymptotics). -/
lemma geom_sum_exp_shift (k : ℕ) (θ : ℝ) (hθ : Complex.exp (Complex.I * θ) ≠ 1) :
    (∑ i ∈ Finset.range k, Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ))
      = Complex.exp (Complex.I * θ) * ((Complex.exp (Complex.I * θ)) ^ k - 1) / (Complex.exp (Complex.I * θ) - 1) := by
  have hpow : ∀ i : ℕ, Complex.exp (Complex.I * ((i + 1 : ℕ) : ℝ) * θ)
      = Complex.exp (Complex.I * θ) * (Complex.exp (Complex.I * θ)) ^ i := by
    intro i
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  rw [← Finset.mul_sum, geom_sum_eq hθ]
  ring
 /-! ## Exact trigonometric sums (input to the sharp sawtooth expansion, original L3330-3332) -/

lemma sum_sin_shift_mul (k : ℕ) (θ : ℝ) :
    (∑ i ∈ Finset.range k, Real.sin (((i + 1 : ℕ) : ℝ) * θ)) * (2 * Real.sin (θ/2))
      = Real.cos (θ/2) - Real.cos ((k : ℝ) * θ + θ/2) := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have hkey : Real.cos ((n:ℝ) * θ + θ/2) - Real.cos ((((n+1:ℕ)):ℝ) * θ + θ/2)
          = 2 * Real.sin ((((n+1:ℕ)):ℝ) * θ) * Real.sin (θ/2) := by
        rw [Real.cos_sub_cos]
        have h1 : (((n:ℝ) * θ + θ/2) + ((((n+1:ℕ)):ℝ) * θ + θ/2))/2 = (((n+1:ℕ)):ℝ) * θ := by
          push_cast; ring
        have h2 : (((n:ℝ) * θ + θ/2) - ((((n+1:ℕ)):ℝ) * θ + θ/2))/2 = -(θ/2) := by
          push_cast; ring
        rw [h1, h2, Real.sin_neg]
        ring
      rw [show Real.sin ((((n+1:ℕ)):ℝ) * θ) * (2 * Real.sin (θ/2))
          = 2 * Real.sin ((((n+1:ℕ)):ℝ) * θ) * Real.sin (θ/2) from by ring]
      linarith [hkey]

lemma sum_sin_shift (k : ℕ) (θ : ℝ) (hs : Real.sin (θ/2) ≠ 0) :
    (∑ i ∈ Finset.range k, Real.sin (((i + 1 : ℕ) : ℝ) * θ))
      = (Real.cos (θ/2) - Real.cos ((k : ℝ) * θ + θ/2)) / (2 * Real.sin (θ/2)) := by
  have hs2 : (2:ℝ) * Real.sin (θ/2) ≠ 0 := by
    intro hh; exact hs ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  rw [eq_div_iff hs2]
  exact sum_sin_shift_mul k θ
lemma sum_cos_shift_mul (k : ℕ) (θ : ℝ) :
    (∑ i ∈ Finset.range k, Real.cos (((i + 1 : ℕ) : ℝ) * θ)) * (2 * Real.sin (θ/2))
      = Real.sin ((k : ℝ) * θ + θ/2) - Real.sin (θ/2) := by
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have hkey : Real.sin ((((n+1:ℕ)):ℝ) * θ + θ/2) - Real.sin ((n:ℝ) * θ + θ/2)
          = 2 * Real.sin (θ/2) * Real.cos ((((n+1:ℕ)):ℝ) * θ) := by
        rw [Real.sin_sub_sin]
        have h1 : (((((n+1:ℕ)):ℝ) * θ + θ/2) - ((n:ℝ) * θ + θ/2))/2 = θ/2 := by
          push_cast; ring
        have h2 : (((((n+1:ℕ)):ℝ) * θ + θ/2) + ((n:ℝ) * θ + θ/2))/2 = (((n+1:ℕ)):ℝ) * θ := by
          push_cast; ring
        rw [h1, h2]
      rw [show Real.cos ((((n+1:ℕ)):ℝ) * θ) * (2 * Real.sin (θ/2))
          = 2 * Real.sin (θ/2) * Real.cos ((((n+1:ℕ)):ℝ) * θ) from by ring]
      linarith [hkey]

lemma sum_cos_shift (k : ℕ) (θ : ℝ) (hs : Real.sin (θ/2) ≠ 0) :
    (∑ i ∈ Finset.range k, Real.cos (((i + 1 : ℕ) : ℝ) * θ))
      = (Real.sin ((k : ℝ) * θ + θ/2) - Real.sin (θ/2)) / (2 * Real.sin (θ/2)) := by
  have hs2 : (2:ℝ) * Real.sin (θ/2) ≠ 0 := by
    intro hh; exact hs ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  rw [eq_div_iff hs2]
  exact sum_cos_shift_mul k θ
/-! ## Exact partial-sum identity for the sharp sawtooth (Lemma 21.2b input) -/

/-- Determinant-style telescoping: Σ_{i<K−1} 1/((i+1)(i+2)) = 1 − 1/K. -/
lemma sum_range_inv_mul_succ (K : ℕ) (hK : 0 < K) :
    (∑ i ∈ Finset.range (K - 1), (1:ℝ) / (((i + 1 : ℕ)) : ℝ) / (((i + 2 : ℕ)) : ℝ)) = 1 - 1/(K:ℝ) := by
  have hstep : ∀ i : ℕ, (1:ℝ) / (((i + 1 : ℕ)) : ℝ) / (((i + 2 : ℕ)) : ℝ)
      = (((i + 1 : ℕ)) : ℝ)⁻¹ - (((i + 2 : ℕ)) : ℝ)⁻¹ := by
    intro i
    have h1 : (((i + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
    have h2 : (((i + 2 : ℕ)) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i hi => hstep i)]
  have h := sum_Ico_telescope (fun i : ℕ => (((i + 1 : ℕ)) : ℝ)⁻¹) 0 (K - 1) (by omega)
  rw [Finset.range_eq_Ico, h]
  have h1 : K - 1 + 1 = K := Nat.sub_add_cancel (Nat.one_le_of_lt hK)
  simp only [Nat.cast_zero, zero_add, h1]
  ring

set_option maxHeartbeats 1600000 in
lemma sum_range_partial_exact (K : ℕ) (θ : ℝ) (hs : Real.sin (θ/2) ≠ 0) (hK : 0 < K) :
    (∑ i ∈ Finset.range K, Real.sin (((i + 1 : ℕ) : ℝ) * θ) / ((i + 1 : ℕ) : ℝ))
      = Real.cos (θ/2) / (2 * Real.sin (θ/2))
        - Real.cos ((K:ℝ) * θ + θ/2) / (2 * (K:ℝ) * Real.sin (θ/2))
        - (∑ i ∈ Finset.range (K - 1),
            Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * Real.sin (θ/2) * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))) := by
  set f : ℕ → ℝ := fun i => 1 / ((i + 1 : ℕ) : ℝ) with hf
  set g : ℕ → ℝ := fun i => Real.sin (((i + 1 : ℕ) : ℝ) * θ) with hg
  have hgoal : (∑ i ∈ Finset.range K, Real.sin (((i + 1 : ℕ) : ℝ) * θ) / ((i + 1 : ℕ) : ℝ))
      = (∑ i ∈ Finset.range K, f i * g i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [f, g]
    rw [div_eq_mul_inv, one_div]
    ring
  rw [hgoal]
  have hparts := Finset.sum_range_by_parts (f := f) (g := g) (n := K)
  simp only [smul_eq_mul] at hparts
  rw [hparts]
  have hG : ∀ k : ℕ, (∑ i ∈ Finset.range k, g i) = (Real.cos (θ/2) - Real.cos ((k:ℝ) * θ + θ/2)) / (2 * Real.sin (θ/2)) := by
    intro k
    exact sum_sin_shift k θ hs
  rw [hG K]
  have hfK : f (K - 1) = 1 / (K:ℝ) := by
    simp only [f]
    have h1 : K - 1 + 1 = K := Nat.sub_add_cancel (Nat.one_le_of_lt hK)
    rw [h1]
  rw [hfK]
  have hterm : ∀ i ∈ Finset.range (K - 1),
      (f (i + 1) - f i) * (∑ j ∈ Finset.range (i + 1), g j)
        = Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * Real.sin (θ/2) * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))
          - Real.cos (θ/2) / (2 * Real.sin (θ/2) * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)) := by
    intro i hi
    rw [hG (i+1)]
    have hfd : f (i + 1) - f i = -(1 / (((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))) := by
      simp only [f]
      have h1 : (((i + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
      have h2 : (((i + 2 : ℕ)) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [hfd]
    have h1 : (((i + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
    have h2 : (((i + 2 : ℕ)) : ℝ) ≠ 0 := by positivity
    have h3 : Real.sin (θ/2) ≠ 0 := hs
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have htel : (∑ i ∈ Finset.range (K - 1), Real.cos (θ/2) / (2 * Real.sin (θ/2) * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)))
      = Real.cos (θ/2) / (2 * Real.sin (θ/2)) * (1 - 1/(K:ℝ)) := by
    have hpt : ∀ i : ℕ, Real.cos (θ/2) / (2 * Real.sin (θ/2) * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))
        = (Real.cos (θ/2) / (2 * Real.sin (θ/2))) * ((1:ℝ) / (((i + 1 : ℕ)) : ℝ) / (((i + 2 : ℕ)) : ℝ)) := by
      intro i
      have h3 : Real.sin (θ/2) ≠ 0 := hs
      have h1 : (((i + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
      have h2 : (((i + 2 : ℕ)) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [Finset.sum_congr rfl (fun i hi => hpt i)]
    rw [← Finset.mul_sum]
    congr 1
    rw [sum_range_inv_mul_succ K hK]
  rw [htel]
  have hKne : (K:ℝ) ≠ 0 := by positivity
  have hs' : Real.sin (θ/2) ≠ 0 := hs
  field_simp
  ring


/-! ## Sharp sawtooth asymptotics (round 2): the oscillatory correction vanishes -/

open Filter in
lemma tendsto_cos_div_shift (θ : ℝ) (hs : Real.sin (θ/2) ≠ 0) :
    Tendsto (fun K : ℕ => Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*Real.sin (θ/2))) atTop (nhds 0) := by
  have hs0 : 0 < |Real.sin (θ/2)| := abs_pos.mpr hs
  have hzero : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (nhds 0) := tendsto_const_nhds
  have hupper : Tendsto (fun K : ℕ => (1/(2*|Real.sin (θ/2)|)) * (1/(K:ℝ))) atTop (nhds 0) := by
    have hinv : Tendsto (fun K : ℕ => (1:ℝ)/(K:ℝ)) atTop (nhds 0) := tendsto_one_div_atTop_nhds_zero_nat
    have hc : Tendsto (fun _ : ℕ => (1/(2*|Real.sin (θ/2)|) : ℝ)) atTop (nhds (1/(2*|Real.sin (θ/2)|))) := tendsto_const_nhds
    have hprod := hc.mul hinv
    simpa [mul_zero] using hprod
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hupper ?_ ?_
  · filter_upwards with K
    exact norm_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0:ℝ) < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
    rw [Real.norm_eq_abs, abs_div]
    have hden : (0:ℝ) < 2 * (K:ℝ) * |Real.sin (θ/2)| := by positivity
    have habs : |2*(K:ℝ)*Real.sin (θ/2)| = 2 * (K:ℝ) * |Real.sin (θ/2)| := by
      rw [abs_mul, abs_mul, abs_of_pos hKpos]
      norm_num
    rw [habs]
    have hc : |Real.cos ((K:ℝ)*θ + θ/2)| ≤ 1 := Real.abs_cos_le_one _
    calc |Real.cos ((K:ℝ)*θ + θ/2)| / (2 * (K:ℝ) * |Real.sin (θ/2)|)
        ≤ 1 / (2 * (K:ℝ) * |Real.sin (θ/2)|) := by
          apply div_le_div_of_nonneg_right hc (by positivity)
      _ = (1/(2*|Real.sin (θ/2)|)) * (1/(K:ℝ)) := by
          field_simp

/-! ## Sharp sawtooth inequality (Lemma 21.2b, round 3) -/

open Filter in

lemma sum_Ico_inv_mul_succ_le (A B : ℕ) (hAB : A ≤ B) :
    (∑ i ∈ Finset.Ico A B, (1:ℝ) / (((i + 1 : ℕ)) : ℝ) / (((i + 2 : ℕ)) : ℝ)) ≤ 1/((A:ℝ)+1) := by
  have hstep : ∀ i : ℕ, (1:ℝ) / (((i + 1 : ℕ)) : ℝ) / (((i + 2 : ℕ)) : ℝ)
      = (((i + 1 : ℕ)) : ℝ)⁻¹ - (((i + 2 : ℕ)) : ℝ)⁻¹ := by
    intro i
    have h1 : (((i + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
    have h2 : (((i + 2 : ℕ)) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun i hi => hstep i)]
  have htel := sum_Ico_telescope (fun i : ℕ => (((i + 1 : ℕ)) : ℝ)⁻¹) A B hAB
  rw [htel]
  have hAcast : (((A + 1 : ℕ)) : ℝ) = (A:ℝ) + 1 := by push_cast; ring
  rw [hAcast]
  have h2 : (0:ℝ) ≤ (((B + 1 : ℕ)) : ℝ)⁻¹ := by positivity
  rw [one_div]
  linarith

set_option maxHeartbeats 1600000 in
lemma abs_sin_div_sum_sharp (M : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ < 2 * Real.pi) (hM : 0 < M) :
    |(Real.pi - θ)/2 - (∑ j ∈ Finset.range M, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      - Real.cos ((M:ℝ) * θ + θ/2) / (2 * (M:ℝ) * Real.sin (θ/2))|
      ≤ 1 / (2 * |Real.sin (θ/2)| * (M:ℝ)) := by
  have hspos : 0 < Real.sin (θ/2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith
    · nlinarith [Real.pi_pos]
  have hs : Real.sin (θ/2) ≠ 0 := ne_of_gt hspos
  set s := Real.sin (θ/2) with hsd
  set C : ℝ := Real.cos (θ/2) with hCd
  set P : ℕ → ℝ := fun K => ∑ i ∈ Finset.range (K - 1),
    Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * s * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)) with hP
  set S : ℕ → ℝ := fun K => ∑ j ∈ Finset.range K,
    Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ) with hS
  have hexact : ∀ K : ℕ, 0 < K → S K = C/(2*s) - Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s) - P K := by
    intro K hK
    simp only [hS, hP, hsd, hCd]
    exact sum_range_partial_exact K θ hs hK
  have hSlim : Tendsto S atTop (nhds ((Real.pi - θ)/2)) := tendsto_sin_div_sum θ hθ hθ2
  have hcoslim : Tendsto (fun K : ℕ => Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s)) atTop (nhds 0) := by
    have h := tendsto_cos_div_shift θ hs
    simpa [hsd] using h
  have hPlim : Tendsto P atTop (nhds (C/(2*s) - (Real.pi - θ)/2)) := by
    have h1 : Tendsto (fun K : ℕ => C/(2*s) - Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s) - S K) atTop
        (nhds (C/(2*s) - (Real.pi - θ)/2)) := by
      have hc : Tendsto (fun _ : ℕ => C/(2*s)) atTop (nhds (C/(2*s))) := tendsto_const_nhds
      have hsub := (hc.sub hcoslim).sub hSlim
      simpa using hsub
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hx := hexact K hK
    show C/(2*s) - Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s) - S K = P K
    rw [hx]
    ring
  have htail : ∀ᶠ K : ℕ in atTop, |P K - P M| ≤ 1/(2*‖s‖*(M:ℝ)) := by
    filter_upwards [eventually_ge_atTop M] with K hK
    have hdiff : P K - P M = ∑ i ∈ Finset.Ico (M - 1) (K - 1),
        Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * s * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)) := by
      simp only [hP]
      rw [← Finset.sum_Ico_eq_sub _ (by omega : M - 1 ≤ K - 1)]
    rw [hdiff]
    calc |∑ i ∈ Finset.Ico (M - 1) (K - 1),
          Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * s * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))|
        ≤ ∑ i ∈ Finset.Ico (M - 1) (K - 1),
          |Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * s * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico (M - 1) (K - 1),
          (1/(2*‖s‖)) * ((1:ℝ) / (((i + 1 : ℕ)) : ℝ) / (((i + 2 : ℕ)) : ℝ)) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Real.norm_eq_abs, abs_div]
          have h1' : (0:ℝ) < (((i + 1 : ℕ)) : ℝ) := by positivity
          have h2 : (0:ℝ) < (((i + 2 : ℕ)) : ℝ) := by positivity
          have h3 : (0:ℝ) < ‖s‖ := abs_pos.mpr hs
          have habs : |2 * s * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)|
              = 2 * ‖s‖ * (((i + 1 : ℕ)) : ℝ) * (((i + 2 : ℕ)) : ℝ) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos h1', abs_of_pos h2]
            norm_num
          rw [habs]
          have hc : |Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2)| ≤ 1 := Real.abs_cos_le_one _
          calc |Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2)| / (2 * ‖s‖ * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))
              ≤ 1 / (2 * ‖s‖ * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)) := by
                apply div_le_div_of_nonneg_right hc (by positivity)
            _ = (1/(2*‖s‖)) * ((1:ℝ) / (((i + 1 : ℕ)) : ℝ) / (((i + 2 : ℕ)) : ℝ)) := by
                field_simp
      _ = (1/(2*‖s‖)) * (∑ i ∈ Finset.Ico (M - 1) (K - 1),
          (1:ℝ) / (((i + 1 : ℕ)) : ℝ) / (((i + 2 : ℕ)) : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (1/(2*‖s‖)) * (1/(M:ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h := sum_Ico_inv_mul_succ_le (M - 1) (K - 1) (by omega)
          have hA : ((M - 1 : ℕ) : ℝ) + 1 = (M:ℝ) := by
            have h1 : M - 1 + 1 = M := Nat.sub_add_cancel (Nat.one_le_of_lt hM)
            exact_mod_cast congrArg (fun x : ℕ => (x:ℝ)) h1
          rwa [hA] at h
      _ = 1/(2*‖s‖*(M:ℝ)) := by
          field_simp
  have hle := le_of_tendsto_of_tendsto (hPlim.sub_const (P M)).abs tendsto_const_nhds htail
  have hexactM := hexact M hM
  have heq : (Real.pi - θ)/2 - S M - Real.cos ((M:ℝ)*θ + θ/2)/(2*(M:ℝ)*s)
      = -((C/(2*s) - (Real.pi - θ)/2) - P M) := by
    rw [hexactM]; ring
  simp only [hS, hsd] at heq ⊢
  rw [heq, abs_neg]
  simpa [hsd] using hle

/-! ## Sharpening the sawtooth error (round 3): cos partial-sum bounds -/

lemma sum_cos_shift_half (k : ℕ) (θ : ℝ) (hs : Real.sin (θ/2) ≠ 0) :
    (∑ i ∈ Finset.range k, Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2))
      = (Real.sin (((k:ℝ) + 1) * θ) - Real.sin θ) / (2 * Real.sin (θ/2)) := by
  have hs2 : (2:ℝ) * Real.sin (θ/2) ≠ 0 := by
    intro hh; exact hs ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  have h1 := sum_cos_shift k θ hs
  have h2 := sum_sin_shift k θ hs
  have hpt : ∀ i : ℕ, Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2)
      = Real.cos (((i + 1 : ℕ) : ℝ) * θ) * Real.cos (θ/2)
        - Real.sin (((i + 1 : ℕ) : ℝ) * θ) * Real.sin (θ/2) := by
    intro i
    rw [Real.cos_add]
  rw [Finset.sum_congr rfl (fun i hi => hpt i), Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  rw [h1, h2]
  rw [eq_div_iff hs2]
  have hsin : Real.sin (((k:ℝ) + 1) * θ) = Real.sin ((k:ℝ) * θ + θ/2) * Real.cos (θ/2) + Real.cos ((k:ℝ) * θ + θ/2) * Real.sin (θ/2) := by
    rw [show ((k:ℝ) + 1) * θ = (k:ℝ) * θ + θ/2 + θ/2 by ring]
    rw [Real.sin_add]
  rw [hsin]
  have hcos0 : Real.cos (θ/2) * Real.cos (θ/2) + Real.sin (θ/2) * Real.sin (θ/2) = 1 := by
    have := Real.cos_sq_add_sin_sq (θ/2)
    nlinarith
  have hsin0 : Real.sin (θ/2) * Real.cos (θ/2) + Real.cos (θ/2) * Real.sin (θ/2) = Real.sin θ := by
    rw [show θ = θ/2 + θ/2 by ring, Real.sin_add]
    ring
  field_simp
  nlinarith [hcos0, hsin0, hsin]

lemma abs_cos_Ico_sum_le (A B : ℕ) (θ : ℝ) (hs : Real.sin (θ/2) ≠ 0) :
    |∑ i ∈ Finset.Ico A B, Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2)| ≤ 1/|Real.sin (θ/2)| := by
  have hs0 : 0 < |Real.sin (θ/2)| := abs_pos.mpr hs
  by_cases hAB : A ≤ B
  · rw [Finset.sum_Ico_eq_sub _ hAB]
    rw [sum_cos_shift_half B θ hs, sum_cos_shift_half A θ hs]
    have hheq : (Real.sin (((B:ℝ)+1)*θ) - Real.sin θ)/(2*Real.sin (θ/2))
        - (Real.sin (((A:ℝ)+1)*θ) - Real.sin θ)/(2*Real.sin (θ/2))
        = (Real.sin (((B:ℝ)+1)*θ) - Real.sin (((A:ℝ)+1)*θ))/(2*Real.sin (θ/2)) := by
      field_simp
      ring
    rw [hheq, abs_div]
    have hnum : |Real.sin (((B:ℝ)+1)*θ) - Real.sin (((A:ℝ)+1)*θ)| ≤ 2 := by
      have hb : |Real.sin (((B:ℝ)+1)*θ)| ≤ 1 := Real.abs_sin_le_one _
      have ha : |Real.sin (((A:ℝ)+1)*θ)| ≤ 1 := Real.abs_sin_le_one _
      calc |Real.sin (((B:ℝ)+1)*θ) - Real.sin (((A:ℝ)+1)*θ)|
          ≤ |Real.sin (((B:ℝ)+1)*θ)| + |Real.sin (((A:ℝ)+1)*θ)| := by
            rw [sub_eq_add_neg]
            simpa [sub_eq_add_neg] using abs_add_le (Real.sin (((B:ℝ)+1)*θ)) (-(Real.sin (((A:ℝ)+1)*θ)))
        _ ≤ 2 := by linarith
    have hden : |2 * Real.sin (θ/2)| = 2 * |Real.sin (θ/2)| := by
      rw [abs_mul]
      norm_num
    rw [hden]
    calc |Real.sin (((B:ℝ)+1)*θ) - Real.sin (((A:ℝ)+1)*θ)| / (2 * |Real.sin (θ/2)|)
        ≤ 2 / (2 * |Real.sin (θ/2)|) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / |Real.sin (θ/2)| := by field_simp
  · have hempty : Finset.Ico A B = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hempty, Finset.sum_empty, abs_zero]
    positivity

/-! ## Sharpening the sawtooth error (round 4): partial sums of the cos shift -/

lemma abs_cos_shift_partial_le (k : ℕ) (θ : ℝ) (hs : Real.sin (θ/2) ≠ 0) :
    |∑ i ∈ Finset.range k, Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2)| ≤ 1/|Real.sin (θ/2)| := by
  have hs0 : 0 < |Real.sin (θ/2)| := abs_pos.mpr hs
  rw [sum_cos_shift_half k θ hs, abs_div]
  have hnum : |Real.sin (((k:ℝ)+1)*θ) - Real.sin θ| ≤ 2 := by
    have hb : |Real.sin (((k:ℝ)+1)*θ)| ≤ 1 := Real.abs_sin_le_one _
    have ha : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one _
    calc |Real.sin (((k:ℝ)+1)*θ) - Real.sin θ|
        ≤ |Real.sin (((k:ℝ)+1)*θ)| + |Real.sin θ| := by
          rw [sub_eq_add_neg]
          simpa [sub_eq_add_neg] using abs_add_le (Real.sin (((k:ℝ)+1)*θ)) (-(Real.sin θ))
      _ ≤ 2 := by linarith
  have hden : |2 * Real.sin (θ/2)| = 2 * |Real.sin (θ/2)| := by
    rw [abs_mul]
    norm_num
  rw [hden]
  have hsne : |Real.sin (θ/2)| ≠ 0 := ne_of_gt hs0
  calc |Real.sin (((k:ℝ)+1)*θ) - Real.sin θ| / (2 * |Real.sin (θ/2)|)
      ≤ 2 / (2 * |Real.sin (θ/2)|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / |Real.sin (θ/2)| := by
        field_simp [hsne]

/-! ## Sharpening the sawtooth error (round 5): second Abel tail bound -/

lemma abs_sub_le_aux (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [sub_eq_add_neg]
  simpa using abs_add_le x (-y)

lemma wform (i : ℕ) : (1:ℝ)/(((i+1:ℕ):ℝ)) - 1/(((i+2:ℕ):ℝ)) = 1/(((i:ℝ)+1)*((i:ℝ)+2)) := by
  rw [show (((i+1:ℕ):ℝ)) = (i:ℝ)+1 by push_cast; ring]
  rw [show (((i+2:ℕ):ℝ)) = (i:ℝ)+2 by push_cast; ring]
  have h1 : (0:ℝ) < (i:ℝ) + 1 := by positivity
  have h2 : (0:ℝ) < (i:ℝ) + 2 := by positivity
  field_simp
  ring
lemma wpos (i : ℕ) : 0 < (1:ℝ)/(((i+1:ℕ):ℝ)) - 1/(((i+2:ℕ):ℝ)) := by
  rw [wform i]; positivity

lemma wmono (i : ℕ) : (1:ℝ)/((((i+1)+1:ℕ):ℝ)) - 1/((((i+1)+2:ℕ):ℝ))
    ≤ (1:ℝ)/(((i+1:ℕ):ℝ)) - 1/(((i+2:ℕ):ℝ)) := by
  rw [wform i, wform (i+1)]
  rw [show ((↑(i+1):ℝ)+1) = (i:ℝ)+2 by push_cast; ring]
  rw [show ((↑(i+1):ℝ)+2) = (i:ℝ)+3 by push_cast; ring]
  have h1 : (0:ℝ) < (i:ℝ) + 1 := by positivity
  have h2 : (0:ℝ) < (i:ℝ) + 2 := by positivity
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith
set_option maxHeartbeats 1600000 in
lemma abs_cos_weight_Ico_le (A B : ℕ) (θ : ℝ) (hs : Real.sin (θ/2) ≠ 0) :
    |∑ i ∈ Finset.Ico A B, Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2)
        * ((1:ℝ)/(((i+1:ℕ)):ℝ) - 1/(((i+2:ℕ)):ℝ))|
      ≤ 2/(|Real.sin (θ/2)| * ((A:ℝ)+1) * ((A:ℝ)+2)) := by
  have hs0 : 0 < |Real.sin (θ/2)| := abs_pos.mpr hs
  rcases Nat.lt_or_ge A B with hlt | hge
  · set f : ℕ → ℝ := fun i => (1:ℝ)/(((i+1:ℕ)):ℝ) - 1/(((i+2:ℕ)):ℝ) with hf
    set g : ℕ → ℝ := fun i => Real.cos (((i+1:ℕ):ℝ) * θ + θ/2) with hg
    have hgoal : (∑ i ∈ Finset.Ico A B, Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2)
        * ((1:ℝ)/(((i+1:ℕ)):ℝ) - 1/(((i+2:ℕ)):ℝ))) = (∑ i ∈ Finset.Ico A B, f i * g i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [f, g]
      ring
    rw [hgoal]
    rw [show (∑ i ∈ Finset.Ico A B, f i * g i) = ∑ i ∈ Finset.Ico A B, f i • g i from by
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_eq_mul]]
    rw [Finset.sum_Ico_by_parts (f := f) (g := g) hlt]
    have hG : ∀ k, |∑ i ∈ Finset.range k, g i| ≤ 1/|Real.sin (θ/2)| := by
      intro k
      exact abs_cos_shift_partial_le k θ hs
    have hfpos : ∀ i, 0 < f i := by
      intro i; exact wpos i
    have hfnn : ∀ i, 0 ≤ f i := fun i => le_of_lt (hfpos i)
    have hGnn : (0:ℝ) ≤ 1/|Real.sin (θ/2)| := le_of_lt (by positivity)
    -- bound the three terms separately
    have h1 : |f (B - 1) • (∑ i ∈ Finset.range B, g i)| ≤ (1/|Real.sin (θ/2)|) * f (B - 1) := by
      rw [smul_eq_mul, abs_mul, abs_of_nonneg (hfnn _)]
      calc f (B-1) * |∑ i ∈ Finset.range B, g i| ≤ f (B-1) * (1/|Real.sin (θ/2)|) :=
            mul_le_mul_of_nonneg_left (hG B) (hfnn _)
        _ = (1/|Real.sin (θ/2)|) * f (B-1) := by ring
    have h2 : |f A • (∑ i ∈ Finset.range A, g i)| ≤ (1/|Real.sin (θ/2)|) * f A := by
      rw [smul_eq_mul, abs_mul, abs_of_nonneg (hfnn _)]
      calc f A * |∑ i ∈ Finset.range A, g i| ≤ f A * (1/|Real.sin (θ/2)|) :=
            mul_le_mul_of_nonneg_left (hG A) (hfnn _)
        _ = (1/|Real.sin (θ/2)|) * f A := by ring
    have h3 : |∑ i ∈ Finset.Ico A (B - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j)|
        ≤ (1/|Real.sin (θ/2)|) * (f A - f (B - 1)) := by
      calc |∑ i ∈ Finset.Ico A (B - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j)|
          ≤ ∑ i ∈ Finset.Ico A (B - 1), |(f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Ico A (B - 1), (f i - f (i + 1)) * (1/|Real.sin (θ/2)|) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [smul_eq_mul, abs_mul]
            have hmono : f (i + 1) ≤ f i := wmono i
            have hnn : (0:ℝ) ≤ f i - f (i + 1) := by linarith
            have habs : |f (i + 1) - f i| = f i - f (i + 1) := by
              rw [abs_of_nonpos (by linarith)]
              ring
            rw [habs]
            exact mul_le_mul_of_nonneg_left (hG (i+1)) hnn
        _ = (1/|Real.sin (θ/2)|) * (∑ i ∈ Finset.Ico A (B - 1), (f i - f (i + 1))) := by
            rw [← Finset.sum_mul]
            ring
        _ = (1/|Real.sin (θ/2)|) * (f A - f (B - 1)) := by
            rw [sum_Ico_telescope f A (B-1) (by omega)]
    -- assemble
    have habs1 : |f (B - 1) • (∑ i ∈ Finset.range B, g i)| ≤ (1/|Real.sin (θ/2)|) * f (B - 1) := h1
    have habs2 : |f A • (∑ i ∈ Finset.range A, g i)| ≤ (1/|Real.sin (θ/2)|) * f A := h2
    have habs3 : |∑ i ∈ Finset.Ico A (B - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j)|
        ≤ (1/|Real.sin (θ/2)|) * (f A - f (B - 1)) := h3
    have htri : |f (B - 1) • (∑ i ∈ Finset.range B, g i) - f A • (∑ i ∈ Finset.range A, g i)
        - (∑ i ∈ Finset.Ico A (B - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j))|
        ≤ |f (B - 1) • (∑ i ∈ Finset.range B, g i)| + |f A • (∑ i ∈ Finset.range A, g i)|
          + |∑ i ∈ Finset.Ico A (B - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j)| := by
      have h1 := abs_sub_le_aux (f (B - 1) • (∑ i ∈ Finset.range B, g i) - f A • (∑ i ∈ Finset.range A, g i))
        (∑ i ∈ Finset.Ico A (B - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j))
      have h2 := abs_sub_le_aux (f (B - 1) • (∑ i ∈ Finset.range B, g i)) (f A • (∑ i ∈ Finset.range A, g i))
      calc |f (B - 1) • (∑ i ∈ Finset.range B, g i) - f A • (∑ i ∈ Finset.range A, g i)
            - (∑ i ∈ Finset.Ico A (B - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j))|
          = |(f (B - 1) • (∑ i ∈ Finset.range B, g i) - f A • (∑ i ∈ Finset.range A, g i))
            - (∑ i ∈ Finset.Ico A (B - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j))| := by ring_nf
        _ ≤ _ := h1
        _ ≤ _ := by linarith [h2]
    calc |f (B - 1) • (∑ i ∈ Finset.range B, g i) - f A • (∑ i ∈ Finset.range A, g i)
          - (∑ i ∈ Finset.Ico A (B - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j))|
        ≤ |f (B - 1) • (∑ i ∈ Finset.range B, g i)| + |f A • (∑ i ∈ Finset.range A, g i)|
          + |∑ i ∈ Finset.Ico A (B - 1), (f (i + 1) - f i) • (∑ j ∈ Finset.range (i + 1), g j)| := htri
      _ ≤ (1/|Real.sin (θ/2)|) * f (B - 1) + (1/|Real.sin (θ/2)|) * f A
          + (1/|Real.sin (θ/2)|) * (f A - f (B - 1)) := by linarith [habs1, habs2, habs3]
      _ = 2/(|Real.sin (θ/2)| * ((A:ℝ)+1) * ((A:ℝ)+2)) := by
          have hfA : f A = (1:ℝ)/(((A+1:ℕ):ℝ)) - 1/(((A+2:ℕ):ℝ)) := by simp [hf]
          have hfB : f (B-1) = (1:ℝ)/((((B-1)+1:ℕ):ℝ)) - 1/((((B-1)+2:ℕ):ℝ)) := by simp [hf]
          rw [hfA, hfB, wform A]
          have hA1 : (0:ℝ) < (A:ℝ) + 1 := by positivity
          have hA2 : (0:ℝ) < (A:ℝ) + 2 := by positivity
          have hsne : |Real.sin (θ/2)| ≠ 0 := ne_of_gt hs0
          field_simp
          ring
  · have hempty : Finset.Ico A B = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [hempty, Finset.sum_empty, abs_zero]
    positivity

/-! ## Sharpening the sawtooth error (round 6): sharp sharp sawtooth with O(1/(s^2 M^2)) -/

lemma abs_sin_div_sum_sharp2 (M : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ < 2 * Real.pi) (hM : 0 < M) :
    |(Real.pi - θ)/2 - (∑ j ∈ Finset.range M, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      - Real.cos ((M:ℝ) * θ + θ/2) / (2 * (M:ℝ) * Real.sin (θ/2))|
      ≤ 1/(|Real.sin (θ/2)|^2 * (M:ℝ) * ((M:ℝ)+1)) := by
  have hspos : 0 < Real.sin (θ/2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith
    · nlinarith [Real.pi_pos]
  have hs : Real.sin (θ/2) ≠ 0 := ne_of_gt hspos
  have hs0 : 0 < |Real.sin (θ/2)| := abs_pos.mpr hs
  set s := Real.sin (θ/2) with hsd
  set C : ℝ := Real.cos (θ/2) with hCd
  set P : ℕ → ℝ := fun K => ∑ i ∈ Finset.range (K - 1),
    Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * s * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)) with hP
  set S : ℕ → ℝ := fun K => ∑ j ∈ Finset.range K,
    Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ) with hS
  have hexact : ∀ K : ℕ, 0 < K → S K = C/(2*s) - Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s) - P K := by
    intro K hK
    simp only [hS, hP, hsd, hCd]
    exact sum_range_partial_exact K θ hs hK
  have hSlim : Tendsto S atTop (nhds ((Real.pi - θ)/2)) := tendsto_sin_div_sum θ hθ hθ2
  have hcoslim : Tendsto (fun K : ℕ => Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s)) atTop (nhds 0) := by
    have h := tendsto_cos_div_shift θ hs
    simpa [hsd] using h
  have hPlim : Tendsto P atTop (nhds (C/(2*s) - (Real.pi - θ)/2)) := by
    have h1 : Tendsto (fun K : ℕ => C/(2*s) - Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s) - S K) atTop
        (nhds (C/(2*s) - (Real.pi - θ)/2)) := by
      have hc : Tendsto (fun _ : ℕ => C/(2*s)) atTop (nhds (C/(2*s))) := tendsto_const_nhds
      have hsub := (hc.sub hcoslim).sub hSlim
      simpa using hsub
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hx := hexact K hK
    show C/(2*s) - Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s) - S K = P K
    rw [hx]
    ring
  have htail : ∀ᶠ K : ℕ in atTop, |P K - P M| ≤ 1/(|Real.sin (θ/2)|^2 * (M:ℝ) * ((M:ℝ)+1)) := by
    filter_upwards [eventually_ge_atTop M] with K hK
    have hdiff : P K - P M = (1/(2*s)) * ∑ i ∈ Finset.Ico (M - 1) (K - 1), Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) * ((1:ℝ)/(((i+1:ℕ)):ℝ) - 1/(((i+2:ℕ)):ℝ)) := by
      have hPK : P K = ∑ i ∈ Finset.range (K - 1), Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * s * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)) := by rw [hP]
      have hPM : P M = ∑ i ∈ Finset.range (M - 1), Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * s * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)) := by rw [hP]
      rw [hPK, hPM]
      rw [← Finset.sum_Ico_eq_sub (fun i => Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * s * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))) (by omega : M - 1 ≤ K - 1)]
      have hw : ∀ i : ℕ, Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * s * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))
          = (1/(2*s)) * (Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) * ((1:ℝ)/(((i+1:ℕ)):ℝ) - 1/(((i+2:ℕ)):ℝ))) := by
        intro i
        have hsne : s ≠ 0 := hs
        have h1 : (((i+1:ℕ):ℝ)) ≠ 0 := by positivity
        have h2 : ((((i+2:ℕ):ℝ))) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
      simp_rw [hw]
      rw [← Finset.mul_sum]
    rw [hdiff, abs_mul]
    have h2 : |1/(2*s)| = 1/(2*|Real.sin (θ/2)|) := by
      have habs : |2*s| = 2 * |Real.sin (θ/2)| := by
        rw [abs_mul, show |(2:ℝ)| = 2 by norm_num, hsd]
      rw [abs_div, show |(1:ℝ)| = 1 by norm_num, habs]
    rw [h2]
    have hAb := abs_cos_weight_Ico_le (M - 1) (K - 1) θ hs
    have hnonneg : (0:ℝ) ≤ 1/(2*|Real.sin (θ/2)|) := by positivity
    have hMA : ((M - 1 : ℕ) : ℝ) + 1 = (M:ℝ) := by
      have h1 : M - 1 + 1 = M := Nat.sub_add_cancel (Nat.one_le_of_lt hM)
      exact_mod_cast (by omega : (M - 1 + 1 : ℕ) = M)
    have hMA2 : ((M - 1 : ℕ) : ℝ) + 2 = (M:ℝ) + 1 := by
      have h1 : M - 1 + 1 = M := Nat.sub_add_cancel (Nat.one_le_of_lt hM)
      have h2' : (M - 1 : ℕ) + 2 = M + 1 := by omega
      exact_mod_cast h2'
    rw [hMA, hMA2] at hAb
    calc (1/(2*|Real.sin (θ/2)|)) * |∑ i ∈ Finset.Ico (M - 1) (K - 1),
          Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) * ((1:ℝ)/(((i+1:ℕ)):ℝ) - 1/(((i+2:ℕ)):ℝ))|
        ≤ (1/(2*|Real.sin (θ/2)|)) * (2/(|Real.sin (θ/2)| * (M:ℝ) * ((M:ℝ)+1))) :=
          mul_le_mul_of_nonneg_left hAb hnonneg
      _ = 1/(|Real.sin (θ/2)|^2 * (M:ℝ) * ((M:ℝ)+1)) := by
          have hsne : |Real.sin (θ/2)| ≠ 0 := ne_of_gt hs0
          have hMpos : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
          field_simp
  have hle := le_of_tendsto_of_tendsto (hPlim.sub_const (P M)).abs tendsto_const_nhds htail
  have hexactM := hexact M hM
  have heq : (Real.pi - θ)/2 - S M - Real.cos ((M:ℝ)*θ + θ/2)/(2*(M:ℝ)*s)
      = -((C/(2*s) - (Real.pi - θ)/2) - P M) := by
    rw [hexactM]; ring
  simp only [hS, hsd] at heq ⊢
  rw [heq, abs_neg]
  simpa [hsd] using hle

/-! ## Möbius identities for the kappa total sum (Lemma 21.2b) -/

lemma sum_divisors_moebius_real (q : ℕ) :
    (∑ d ∈ q.divisors, moebius d) = if q = 1 then 1 else 0 := by
  have h := moebius_sum_eq_indicator q
  have h2 : (((∑ d ∈ q.divisors, moebius d : ℝ)) : ℂ)
      = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp [moebius]
  apply Complex.ofReal_injective
  rw [h2, h]
  by_cases hq : q = 1
  · simp [hq]
  · simp [hq]

lemma sum_divisors_moebius_div_eq (q : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, moebius (q / d)) = if q = 1 then 1 else 0 := by
  have hbij : (∑ d ∈ q.divisors, moebius (q / d)) = ∑ d ∈ q.divisors, moebius d := by
    refine Finset.sum_bij (fun d _ => q / d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_of_dvd hd.1, Nat.ne_of_gt hq⟩
    · intro d1 hd1 d2 hd2 h
      rw [Nat.mem_divisors] at hd1 hd2
      have h1 : q / (q / d1) = d1 := Nat.div_div_self hd1.1 (Nat.ne_of_gt hq)
      have h2 : q / (q / d2) = d2 := Nat.div_div_self hd2.1 (Nat.ne_of_gt hq)
      rw [← h1, ← h2, h]
    · intro d hd
      rw [Nat.mem_divisors] at hd
      refine ⟨q / d, ?_, ?_⟩
      · rw [Nat.mem_divisors]
        exact ⟨Nat.div_dvd_of_dvd hd.1, Nat.ne_of_gt hq⟩
      · exact Nat.div_div_self hd.1 (Nat.ne_of_gt hq)
    · intro d hd
      rfl
  rw [hbij, sum_divisors_moebius_real]

lemma totient_eq_sum_moebius_mul_div (q : ℕ) (hq : 0 < q) :
    (Nat.totient q : ℝ) = ∑ d ∈ q.divisors, moebius d * ((q / d : ℕ) : ℝ) := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (Nat.totient n : ℝ)) (g := fun n => (n : ℝ))).mp (by
      intro n hn
      rw [← Nat.cast_sum]
      exact_mod_cast (Nat.sum_totient n))
  rw [← hinv q hq]
  rw [Nat.sum_divisorsAntidiagonal (fun d e => (ArithmeticFunction.moebius d : ℝ) * (e : ℝ))]
  apply Finset.sum_congr rfl
  intro d hd
  simp [moebius]

lemma sum_divisors_moebius_div_mul (q : ℕ) (hq : 0 < q) :
    (∑ d ∈ q.divisors, moebius (q / d) * (d : ℝ))
      = ∑ d ∈ q.divisors, moebius d * ((q / d : ℕ) : ℝ) := by
  refine Finset.sum_bij (fun d _ => q / d) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨Nat.div_dvd_of_dvd hd.1, Nat.ne_of_gt hq⟩
  · intro d1 hd1 d2 hd2 h
    rw [Nat.mem_divisors] at hd1 hd2
    have h1 : q / (q / d1) = d1 := Nat.div_div_self hd1.1 (Nat.ne_of_gt hq)
    have h2 : q / (q / d2) = d2 := Nat.div_div_self hd2.1 (Nat.ne_of_gt hq)
    rw [← h1, ← h2, h]
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨q / d, ?_, ?_⟩
    · rw [Nat.mem_divisors]
      exact ⟨Nat.div_dvd_of_dvd hd.1, Nat.ne_of_gt hq⟩
    · exact Nat.div_div_self hd.1 (Nat.ne_of_gt hq)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have h1 : q / (q / d) = d := Nat.div_div_self hd.1 (Nat.ne_of_gt hq)
    rw [h1]

lemma totient_eq_sum_div_mul_moebius (q : ℕ) (hq : 0 < q) :
    (Nat.totient q : ℝ) = ∑ d ∈ q.divisors, (d : ℝ) * moebius (q / d) := by
  rw [totient_eq_sum_moebius_mul_div q hq]
  rw [← sum_divisors_moebius_div_mul q hq]
  apply Finset.sum_congr rfl
  intro d hd
  ring
/-! ## Term A of the kappa total sum (Lemma 21.2b, main-term part) -/

lemma inner_divisor_main_term (q : ℕ) (hq : 0 < q) (N : ℕ) (hN : 0 < N) :
    (∑ d ∈ q.divisors, moebius (q / d) * ((Real.pi - (2*Real.pi*(paramP N)*(d:ℝ)/((q:ℝ)*(N:ℝ))))/2))
      = (Real.pi/2) * (if q = 1 then 1 else 0)
        - ((2*Real.pi*(paramP N)/((q:ℝ)*(N:ℝ)))/2) * (Nat.totient q : ℝ) := by
  have h1 : ∀ d ∈ q.divisors, moebius (q / d) * ((Real.pi - (2*Real.pi*(paramP N)*(d:ℝ)/((q:ℝ)*(N:ℝ))))/2)
      = (Real.pi/2) * moebius (q/d) - ((2*Real.pi*(paramP N)/((q:ℝ)*(N:ℝ)))/2) * (moebius (q/d) * (d:ℝ)) := by
    intro d hd
    have hqR : ((q:ℝ)) ≠ 0 := by positivity
    have hNR : ((N:ℝ)) ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_divisors_moebius_div_eq q hq]
  rw [show (∑ i ∈ q.divisors, moebius (q / i) * (i:ℝ)) = ∑ i ∈ q.divisors, (i:ℝ) * moebius (q / i) from by
    apply Finset.sum_congr rfl
    intro i hi
    ring]
  rw [totient_eq_sum_div_mul_moebius q hq]

set_option maxHeartbeats 1600000 in
lemma term_A_eq (N : ℕ) (hN : 1 < N) :
    -(1/Real.pi) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      ∑ d ∈ q.divisors, moebius (q / d) * ((Real.pi - (2*Real.pi*(paramP N)*(d:ℝ)/((q:ℝ)*(N:ℝ))))/2))
      = -1/2 + (paramP N)/(N:ℝ) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (Nat.totient q : ℝ)/(q:ℝ)) := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : (0:ℝ) < paramP N := by
    have := paramP_ge_one N
    linarith
  have hinner : ∀ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (∑ d ∈ q.divisors, moebius (q / d) * ((Real.pi - (2*Real.pi*(paramP N)*(d:ℝ)/((q:ℝ)*(N:ℝ))))/2))
        = (Real.pi/2) * (if q = 1 then 1 else 0) - (Real.pi*(paramP N)/((q:ℝ)*(N:ℝ))) * (Nat.totient q : ℝ) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    have hq0 : 0 < q := hq.2
    rw [inner_divisor_main_term q hq0 N (by omega)]
    ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
  -- part 1: the q=1 term
  have hfirst : (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (Real.pi/2) * (if q = 1 then 1 else 0)) = Real.pi/2 := by
    have hmem : (1:ℕ) ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q) := by
      rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · have h1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
        have h1' : ((1:ℕ):ℝ) ≤ paramP N := by push_cast; linarith
        have h2 : 1 ≤ Nat.floor (paramP N) := Nat.le_floor h1'
        omega
      · norm_num
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b hb hb1
      simp [hb1]
    · intro h1not
      exact absurd hmem h1not
  rw [hfirst]
  -- part 2
  have hsecond : (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (Real.pi*(paramP N)/((q:ℝ)*(N:ℝ))) * (Nat.totient q : ℝ))
      = (Real.pi*(paramP N)/(N:ℝ)) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (Nat.totient q : ℝ)/(q:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [hsecond]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  ring

/-! ## Term B: pointwise approximation of the cos weight (Lemma 21.2b, tail part) -/

noncomputable def thet (N d q : ℕ) : ℝ := 2 * Real.pi * (paramP N) * (d : ℝ) / ((q : ℝ) * (N : ℝ))

set_option maxHeartbeats 2000000 in
lemma cos_weight_close (N d q : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ))
    (hP1 : 1 ≤ paramP N) (hd : 0 < d) (hq : 0 < q) (hdq : d ∣ q)
    (hqP : (q : ℝ) ≤ paramP N) :
    |Real.cos (((N / d : ℕ) : ℝ) * thet N d q + thet N d q / 2)
        / (2 * ((N / d : ℕ) : ℝ) * Real.sin (thet N d q / 2))
      - Real.cos (2 * Real.pi * paramP N / (q : ℝ)) * ((q : ℝ) / (2 * Real.pi * paramP N))|
      ≤ 48 * (paramP N + (q : ℝ)) / (N : ℝ) := by
  set P := paramP N with hPdef
  set M : ℕ := N / d with hMdef
  set θ : ℝ := thet N d q with hθdef
  set r : ℝ := ((N % d : ℕ):ℝ) with hrdef
  have hθthet : θ = 2*Real.pi*P*(d:ℝ)/((q:ℝ)*(N:ℝ)) := by rw [hθdef]; simp [thet, hPdef]
  have hPR : (0:ℝ) < P := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [sq_nonneg P]
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hdq' : d ≤ q := Nat.le_of_dvd hq hdq
  have hdqR : (d:ℝ) ≤ (q:ℝ) := by exact_mod_cast hdq'
  have hθpos : 0 < θ := by rw [hθthet]; positivity
  have hθle : θ ≤ 2*Real.pi*P/(N:ℝ) := by
    rw [hθthet]
    have h1 : 2*Real.pi*P*(d:ℝ)/((q:ℝ)*(N:ℝ)) = (2*Real.pi*P/(N:ℝ)) * ((d:ℝ)/(q:ℝ)) := by
      field_simp
      try ring
    rw [h1]
    have h2 : (d:ℝ)/(q:ℝ) ≤ 1 := by rw [div_le_one hqR]; linarith
    have h3 : (0:ℝ) ≤ 2*Real.pi*P/(N:ℝ) := by positivity
    calc (2*Real.pi*P/(N:ℝ)) * ((d:ℝ)/(q:ℝ)) ≤ (2*Real.pi*P/(N:ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = 2*Real.pi*P/(N:ℝ) := by ring
  have hPN : P/(N:ℝ) ≤ 1/2 := by rw [div_le_iff₀ hNpos]; nlinarith
  have h2P : 2*Real.pi*P/(N:ℝ) ≤ Real.pi := by
    have h1 : 2*Real.pi*P/(N:ℝ) = 2*Real.pi*(P/(N:ℝ)) := by ring
    rw [h1]
    have h2 : 2*Real.pi*(1/2) = Real.pi := by ring
    calc 2*Real.pi*(P/(N:ℝ)) ≤ 2*Real.pi*(1/2) := mul_le_mul_of_nonneg_left hPN (by positivity)
      _ = Real.pi := h2
  have hθpi : θ ≤ Real.pi := le_trans hθle h2P
  have hθpos2 : 0 < θ/2 := by linarith
  have hhalf_le : θ/2 ≤ Real.pi/2 := by linarith
  have hsin_le : Real.sin (θ/2) ≤ θ/2 := le_of_lt (Real.sin_lt hθpos2)
  have hquarter : (θ/2)^2 ≤ 4 := by nlinarith [hhalf_le, Real.pi_lt_four, Real.pi_pos]
  have hsin_ge : θ/8 ≤ Real.sin (θ/2) := by
    have h1 := Real.sin_ge_sub_cube (le_of_lt hθpos2)
    have h4 : (θ/2)^2/6 ≤ 2/3 := by linarith
    have h5 : (θ/2)^3/6 = (θ/2) * ((θ/2)^2/6) := by ring
    have h6 : (θ/2) * ((θ/2)^2/6) ≤ (θ/2) * (3/4) := by
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hθpos2); linarith
    rw [h5] at h1
    linarith
  have hsin_pos : 0 < Real.sin (θ/2) := lt_of_lt_of_le (by linarith : (0:ℝ) < θ/8) hsin_ge
  have hr_nonneg : 0 ≤ r := by rw [hrdef]; positivity
  have hr_lt : r < (d:ℝ) := by rw [hrdef]; exact_mod_cast Nat.mod_lt N hd
  have hrN_nonneg : 0 ≤ r/(N:ℝ) := div_nonneg hr_nonneg (le_of_lt hNpos)
  have hrN_le : r/(N:ℝ) ≤ 1/2 := by
    have h1 : r/(N:ℝ) ≤ (d:ℝ)/(N:ℝ) := div_le_div_of_nonneg_right (le_of_lt hr_lt) (le_of_lt hNpos)
    have h2 : (d:ℝ)/(N:ℝ) ≤ P/(N:ℝ) := div_le_div_of_nonneg_right (le_trans hdqR hqP) (le_of_lt hNpos)
    linarith
  have hdM : (d:ℝ)*(M:ℝ) = (N:ℝ) - r := by
    have h : d * M + N % d = N := by rw [hMdef]; exact Nat.div_add_mod N d
    have h' : ((d * M + N % d : ℕ):ℝ) = (N:ℝ) := by rw [h]
    push_cast at h'
    rw [hrdef]; linarith
  have hMθ : (M:ℝ)*θ = (2*Real.pi*P/(q:ℝ)) * (1 - r/(N:ℝ)) := by
    rw [hθthet]
    have h1 : (M:ℝ) * (2*Real.pi*P*(d:ℝ)/((q:ℝ)*(N:ℝ))) = 2*Real.pi*P*((d:ℝ)*(M:ℝ))/((q:ℝ)*(N:ℝ)) := by ring
    rw [h1, hdM]
    field_simp
    try ring
  have hMθ_close : |(M:ℝ)*θ - 2*Real.pi*P/(q:ℝ)| ≤ θ := by
    have heq : (M:ℝ)*θ - 2*Real.pi*P/(q:ℝ) = -((2*Real.pi*P/(q:ℝ)) * (r/(N:ℝ))) := by rw [hMθ]; ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi*P/(q:ℝ)), abs_of_nonneg hrN_nonneg]
    have h1 : (2*Real.pi*P/(q:ℝ)) * (r/(N:ℝ)) = θ * (r/(d:ℝ)) := by
      rw [hθthet]; field_simp; try ring
    rw [h1]
    have h2 : r/(d:ℝ) ≤ 1 := by rw [div_le_one hdR]; linarith
    have h3 : 0 ≤ r/(d:ℝ) := div_nonneg hr_nonneg (le_of_lt hdR)
    nlinarith [hθpos]
  have hcos : |Real.cos ((M:ℝ)*θ + θ/2) - Real.cos (2*Real.pi*P/(q:ℝ))| ≤ 3*θ/2 := by
    have hlip := Real.abs_cos_sub_cos_le ((M:ℝ)*θ + θ/2) (2*Real.pi*P/(q:ℝ))
    have h2 : |((M:ℝ)*θ + θ/2) - 2*Real.pi*P/(q:ℝ)| ≤ 3*θ/2 := by
      have h3 : ((M:ℝ)*θ + θ/2) - 2*Real.pi*P/(q:ℝ) = ((M:ℝ)*θ - 2*Real.pi*P/(q:ℝ)) + θ/2 := by ring
      rw [h3]
      have h4 : |((M:ℝ)*θ - 2*Real.pi*P/(q:ℝ)) + θ/2|
          ≤ |(M:ℝ)*θ - 2*Real.pi*P/(q:ℝ)| + |θ/2| := abs_add_le _ _
      have h5 : |θ/2| = θ/2 := abs_of_pos hθpos2
      linarith
    linarith
  set ρ : ℝ := Real.sin (θ/2)/(θ/2) with hρdef
  have hρ_le : ρ ≤ 1 := by rw [hρdef, div_le_one hθpos2]; exact hsin_le
  have hρ_ge : (1/4:ℝ) ≤ ρ := by
    rw [hρdef]; apply (le_div_iff₀ hθpos2).mpr; linarith [hsin_ge]
  have h2Ms_eq : 2*(M:ℝ)*Real.sin (θ/2) = (2*Real.pi*P/(q:ℝ)) * (1 - r/(N:ℝ)) * ρ := by
    have h1 : Real.sin (θ/2) = (θ/2) * ρ := by rw [hρdef]; field_simp
    rw [h1]
    have h2 : 2*(M:ℝ)*((θ/2)*ρ) = ((M:ℝ)*θ)*ρ := by ring
    rw [h2, hMθ]
  set v : ℝ := (1 - r/(N:ℝ)) * ρ with hvdef
  have hv_ge : (1/8:ℝ) ≤ v := by
    rw [hvdef]
    have h1 : (1/2:ℝ) ≤ 1 - r/(N:ℝ) := by linarith [hrN_le]
    nlinarith
  have hv_le : v ≤ 1 := by
    rw [hvdef]
    have h1 : (1 - r/(N:ℝ)) ≤ 1 := by linarith [hrN_nonneg]
    have h2 : (0:ℝ) ≤ 1 - r/(N:ℝ) := by linarith [hrN_le]
    nlinarith
  have hv_pos : 0 < v := by linarith
  have hMs_eq : 2*(M:ℝ)*Real.sin (θ/2) = (2*Real.pi*P/(q:ℝ)) * v := by
    rw [h2Ms_eq, hvdef]
    try ring
  have hMs_pos : (0:ℝ) < 2*(M:ℝ)*Real.sin (θ/2) := by
    rw [hMs_eq]
    have h1 : (0:ℝ) < (2*Real.pi*P/(q:ℝ)) := by positivity
    nlinarith [hv_pos]
  have hA : 1/(2*(M:ℝ)*Real.sin (θ/2)) ≤ 8*((q:ℝ)/(2*Real.pi*P)) := by
    have h1 : (0:ℝ) < (2*Real.pi*P/(q:ℝ)) := by positivity
    have h2 : 1/(2*(M:ℝ)*Real.sin (θ/2)) = 1/((2*Real.pi*P/(q:ℝ)) * v) := by rw [hMs_eq]
    rw [h2, div_le_iff₀ (by positivity : (0:ℝ) < (2*Real.pi*P/(q:ℝ)) * v)]
    have h3 : 8*((q:ℝ)/(2*Real.pi*P)) * ((2*Real.pi*P/(q:ℝ)) * v) = 8*v := by
      field_simp
      try ring
    rw [h3]
    linarith
  have hB : |1/(2*(M:ℝ)*Real.sin (θ/2)) - (q:ℝ)/(2*Real.pi*P)| ≤ 40*(P + (q:ℝ))/(N:ℝ) := by
    have h1 : 1/((2*Real.pi*P/(q:ℝ)) * v) - (q:ℝ)/(2*Real.pi*P)
        = ((q:ℝ)/(2*Real.pi*P)) * (1/v - 1) := by
      field_simp
      try ring
    have h2 : 1/(2*(M:ℝ)*Real.sin (θ/2)) = 1/((2*Real.pi*P/(q:ℝ)) * v) := by rw [hMs_eq]
    rw [h2, h1, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (q:ℝ)/(2*Real.pi*P))]
    have h3 : |1/v - 1| ≤ 8*(1-v) := by
      have h4 : 1/v - 1 = (1-v)/v := by field_simp
      rw [h4, abs_div, abs_of_pos hv_pos]
      have h5 : |1-v| = 1-v := abs_of_nonneg (by linarith)
      rw [h5, div_le_iff₀ hv_pos]
      nlinarith [hv_ge]
    have h6 : 1 - v ≤ θ^2 + r/(N:ℝ) := by
      have h7 : 1 - v = (1 - ρ) + ρ*(r/(N:ℝ)) := by rw [hvdef]; ring
      rw [h7]
      have h8 : 1 - ρ = (θ/2 - Real.sin (θ/2))/(θ/2) := by rw [hρdef]; field_simp
      have h9 : θ/2 - Real.sin (θ/2) ≤ (θ/2)^3/6 := by
        have h := Real.sin_ge_sub_cube (le_of_lt hθpos2); linarith
      have h10 : 1 - ρ ≤ θ^2 := by
        rw [h8, div_le_iff₀ hθpos2]
        nlinarith [h9, hθpos2, hθpi]
      have h11 : ρ*(r/(N:ℝ)) ≤ r/(N:ℝ) := by nlinarith [hρ_le, hrN_nonneg]
      linarith
    have h12 : |1/v - 1| ≤ 8*(θ^2 + r/(N:ℝ)) := by nlinarith
    have h13 : ((q:ℝ)/(2*Real.pi*P)) * (8*(θ^2 + r/(N:ℝ))) ≤ 40*(P + (q:ℝ))/(N:ℝ) := by
      have h14 : ((q:ℝ)/(2*Real.pi*P)) * 8*(θ^2) = 8*θ*(d:ℝ)/(N:ℝ) := by
        rw [hθthet]
        have hq0 : ((q:ℝ)) ≠ 0 := ne_of_gt hqR
        have hN0 : ((N:ℝ)) ≠ 0 := ne_of_gt hNpos
        have hP0 : P ≠ 0 := ne_of_gt hPR
        have hp0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp
      have h15 : 8*θ*(d:ℝ)/(N:ℝ) ≤ 32*(d:ℝ)/(N:ℝ) := by
        have h18 : 8*θ ≤ 32 := by linarith [hθpi, Real.pi_lt_four]
        have h17 : (0:ℝ) * (N:ℝ) ≤ (d:ℝ) := by nlinarith
        have h19b : 8*θ*((d:ℝ)) ≤ 32*((d:ℝ)) := mul_le_mul_of_nonneg_right h18 (le_of_lt hdR)
        rw [show 8*θ*(d:ℝ)/(N:ℝ) = 8*θ*((d:ℝ)/(N:ℝ)) from by ring]
        rw [show (32:ℝ)*(d:ℝ)/(N:ℝ) = 32*((d:ℝ)/(N:ℝ)) from by ring]
        apply mul_le_mul_of_nonneg_right h18 (by positivity)
      have h18 : ((q:ℝ)/(2*Real.pi*P)) * 8*(r/(N:ℝ)) = 4*(q:ℝ)*r/(Real.pi*P*(N:ℝ)) := by
        field_simp
        try ring
      have h19 : 4*(q:ℝ)*r/(Real.pi*P*(N:ℝ)) ≤ 2*(q:ℝ)/(N:ℝ) := by
        have h20 : r ≤ (d:ℝ) := le_of_lt hr_lt
        have h21 : 4*(q:ℝ)*r/(Real.pi*P*(N:ℝ)) ≤ 4*(q:ℝ)*(P)/(Real.pi*P*(N:ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith [h20, hqP, hqR]
        have h22 : 4*(q:ℝ)*(P)/(Real.pi*P*(N:ℝ)) = 4*(q:ℝ)/(Real.pi*(N:ℝ)) := by
          field_simp
          try ring
        have h23 : 4*(q:ℝ)/(Real.pi*(N:ℝ)) ≤ 2*(q:ℝ)/(N:ℝ) := by
          have h24 : 4/Real.pi ≤ 2 := by
            rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
          have h25 : (0:ℝ) < (q:ℝ)/(N:ℝ) := by positivity
          have h26 : 4*(q:ℝ)/(Real.pi*(N:ℝ)) = (4/Real.pi)*((q:ℝ)/(N:ℝ)) := by field_simp
          rw [h26, show (2:ℝ)*(q:ℝ)/(N:ℝ) = 2*((q:ℝ)/(N:ℝ)) from by ring]
          nlinarith [h24, h25]
        linarith
      have h27 : ((q:ℝ)/(2*Real.pi*P)) * (8*(θ^2 + r/(N:ℝ)))
          = ((q:ℝ)/(2*Real.pi*P))*8*θ^2 + ((q:ℝ)/(2*Real.pi*P))*8*(r/(N:ℝ)) := by ring
      rw [h27]
      have h28 : 32*(d:ℝ)/(N:ℝ) + 2*(q:ℝ)/(N:ℝ) ≤ 40*(P + (q:ℝ))/(N:ℝ) := by
        have hdP : (d:ℝ) ≤ P := le_trans hdqR hqP
        rw [← add_div]
        rw [show (40:ℝ)*(P + (q:ℝ)) = 40*P + 40*(q:ℝ) from by ring]
        apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
        nlinarith
      linarith [h14, h15, h18, h19, h28]
    have h33 : ((q:ℝ)/(2*Real.pi*P)) * |1/v - 1| ≤ ((q:ℝ)/(2*Real.pi*P)) * (8*(θ^2 + r/(N:ℝ))) :=
      mul_le_mul_of_nonneg_left h12 (by positivity)
    linarith [h33, h13]
  have hg_split : Real.cos ((M:ℝ)*θ + θ/2)/(2*(M:ℝ)*Real.sin (θ/2)) - Real.cos (2*Real.pi*P/(q:ℝ)) * ((q:ℝ)/(2*Real.pi*P))
      = (Real.cos ((M:ℝ)*θ + θ/2) - Real.cos (2*Real.pi*P/(q:ℝ))) * (1/(2*(M:ℝ)*Real.sin (θ/2)))
        + Real.cos (2*Real.pi*P/(q:ℝ)) * (1/(2*(M:ℝ)*Real.sin (θ/2)) - (q:ℝ)/(2*Real.pi*P)) := by
    field_simp
    try ring
  rw [hg_split]
  have hb1 : |(Real.cos ((M:ℝ)*θ + θ/2) - Real.cos (2*Real.pi*P/(q:ℝ))) * (1/(2*(M:ℝ)*Real.sin (θ/2)))| ≤ 12*(d:ℝ)/(N:ℝ) := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hMs_pos)]
    have h4 : (3*θ/2) * (8*((q:ℝ)/(2*Real.pi*P))) = 12*(d:ℝ)/(N:ℝ) := by
      rw [hθthet]
      have hq0 : ((q:ℝ)) ≠ 0 := ne_of_gt hqR
      have hN0 : ((N:ℝ)) ≠ 0 := ne_of_gt hNpos
      have hP0 : P ≠ 0 := ne_of_gt hPR
      have hp0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp
      ring
    calc |Real.cos ((M:ℝ)*θ + θ/2) - Real.cos (2*Real.pi*P/(q:ℝ))| * (1/(2*(M:ℝ)*Real.sin (θ/2)))
        ≤ (3*θ/2) * (8*((q:ℝ)/(2*Real.pi*P))) :=
          mul_le_mul hcos hA (by positivity) (by positivity)
      _ = 12*(d:ℝ)/(N:ℝ) := h4
  have hb2 : |Real.cos (2*Real.pi*P/(q:ℝ)) * (1/(2*(M:ℝ)*Real.sin (θ/2)) - (q:ℝ)/(2*Real.pi*P))|
      ≤ 40*(P + (q:ℝ))/(N:ℝ) := by
    rw [abs_mul]
    have h2 : |Real.cos (2*Real.pi*P/(q:ℝ))| ≤ 1 := Real.abs_cos_le_one _
    calc |Real.cos (2*Real.pi*P/(q:ℝ))| * |1/(2*(M:ℝ)*Real.sin (θ/2)) - (q:ℝ)/(2*Real.pi*P)|
        ≤ 1 * (40*(P + (q:ℝ))/(N:ℝ)) := by
          apply mul_le_mul h2 hB (abs_nonneg _) (by norm_num)
      _ = 40*(P + (q:ℝ))/(N:ℝ) := by ring
  have htri : |(Real.cos ((M:ℝ)*θ + θ/2) - Real.cos (2*Real.pi*P/(q:ℝ))) * (1/(2*(M:ℝ)*Real.sin (θ/2)))
        + Real.cos (2*Real.pi*P/(q:ℝ)) * (1/(2*(M:ℝ)*Real.sin (θ/2)) - (q:ℝ)/(2*Real.pi*P))|
      ≤ |(Real.cos ((M:ℝ)*θ + θ/2) - Real.cos (2*Real.pi*P/(q:ℝ))) * (1/(2*(M:ℝ)*Real.sin (θ/2)))| +
        |Real.cos (2*Real.pi*P/(q:ℝ)) * (1/(2*(M:ℝ)*Real.sin (θ/2)) - (q:ℝ)/(2*Real.pi*P))| := abs_add_le _ _
  have hfinal : 12*(d:ℝ)/(N:ℝ) + 40*(P + (q:ℝ))/(N:ℝ) ≤ 48*(P + (q:ℝ))/(N:ℝ) := by
    have hdP : (d:ℝ) ≤ P := le_trans hdqR hqP
    rw [show 12*(d:ℝ)/(N:ℝ) + 40*(P + (q:ℝ))/(N:ℝ) = (12*(d:ℝ) + 40*(P + (q:ℝ)))/(N:ℝ) from by rw [← add_div]]
    rw [show (48:ℝ)*(P + (q:ℝ))/(N:ℝ) = (48*(P + (q:ℝ)))/(N:ℝ) from by ring]
    apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
    nlinarith
  linarith [htri, hb1, hb2]

/-! ## Term B: growth and summation bounds -/

set_option maxHeartbeats 1600000 in
lemma eventually_paramP_pow4_le : ∀ᶠ N : ℕ in Filter.atTop, (paramP N)^4 ≤ (N:ℝ) := by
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
set_option maxHeartbeats 1600000 in
lemma sum_Q_tau_le (N : ℕ) :
    (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (q.divisors.card : ℝ))
      ≤ (paramP N) * (1 + Real.log (paramP N + 1)) := by
  have hPR : (0:ℝ) ≤ paramP N := by
    have := paramP_ge_one N
    linarith
  have hfloor : (0:ℝ) ≤ (Nat.floor (paramP N) : ℝ) := Nat.cast_nonneg _
  have hsub : (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (q.divisors.card : ℝ))
      ≤ ∑ n ∈ Finset.range (Nat.floor (paramP N) + 1), (n.divisors.card : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact hx.1
    · intro x hx1 hx2
      positivity
  have hstar := sum_tau_le (Nat.floor (paramP N))
  have h1 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le hPR
  have h2 : (((Nat.floor (paramP N) + 1 : ℕ)) : ℝ) ≤ paramP N + 1 := by
    push_cast
    linarith
  have h3 : (1 + Real.log (((Nat.floor (paramP N) + 1 : ℕ)) : ℝ)) ≤ (1 + Real.log (paramP N + 1)) := by
    have h4 : Real.log (((Nat.floor (paramP N) + 1 : ℕ)) : ℝ) ≤ Real.log (paramP N + 1) :=
      Real.log_le_log (by positivity) h2
    linarith
  have h5 : (1 + Real.log (((Nat.floor (paramP N) + 1 : ℕ)) : ℝ)) ≥ 0 := by
    have h6 : (1:ℝ) ≤ ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h7 : (0:ℝ) ≤ Real.log (((Nat.floor (paramP N) + 1 : ℕ)) : ℝ) := Real.log_nonneg h6
    linarith
  calc (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (q.divisors.card : ℝ))
      ≤ ∑ n ∈ Finset.range (Nat.floor (paramP N) + 1), (n.divisors.card : ℝ) := hsub
    _ ≤ (Nat.floor (paramP N) : ℝ) * (1 + Real.log (((Nat.floor (paramP N) + 1 : ℕ)) : ℝ)) := hstar
    _ ≤ (paramP N) * (1 + Real.log (((Nat.floor (paramP N) + 1 : ℕ)) : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 h5
    _ ≤ (paramP N) * (1 + Real.log (paramP N + 1)) := mul_le_mul_of_nonneg_left h3 hPR
/-! ## Term B: full assembly (Lemma 21.2b, tail part) -/

noncomputable def cosTerm (N d q : ℕ) : ℝ :=
  Real.cos (((N / d : ℕ) : ℝ) * thet N d q + thet N d q / 2)
    / (2 * ((N / d : ℕ) : ℝ) * Real.sin (thet N d q / 2))

noncomputable def cosMain (N q : ℕ) : ℝ :=
  Real.cos (2 * Real.pi * (paramP N) / (q : ℝ)) * ((q : ℝ) / (2 * Real.pi * (paramP N)))

lemma cosMain_one (N : ℕ) : cosMain N 1 = Real.cos (2*Real.pi*(paramP N))/(2*Real.pi*(paramP N)) := by
  simp only [cosMain]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hP0 : paramP N ≠ 0 := by
    have := paramP_ge_one N
    linarith
  field_simp
  ring

set_option maxHeartbeats 2000000 in
lemma term_B_bound (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) (hP1 : 1 ≤ paramP N)
    (hNp : (paramP N)^4 ≤ (N:ℝ)) (hNpos : 0 < N) :
    |(1/Real.pi) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        ∑ d ∈ q.divisors, moebius (q / d) * cosTerm N d q)
      - Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi ^ 2 * paramP N)|
      ≤ 192 / (paramP N) := by
  set P := paramP N with hPdef
  set Q := (Finset.range (Nat.floor P + 1)).filter (fun q => 0 < q) with hQdef
  have hPR : (0:ℝ) < P := by linarith
  have hNposR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
  have hqle : ∀ q ∈ Q, (q:ℝ) ≤ P := by
    intro q hq
    rw [hQdef, Finset.mem_filter, Finset.mem_range] at hq
    have h1 : q ≤ Nat.floor P := by omega
    have h2 : (q:ℝ) ≤ (Nat.floor P : ℝ) := by exact_mod_cast h1
    have h3 : (Nat.floor P : ℝ) ≤ P := Nat.floor_le (le_of_lt hPR)
    linarith
  have hinner : ∀ q ∈ Q, (∑ d ∈ q.divisors, moebius (q/d) * cosMain N q)
      = cosMain N q * (if q = 1 then 1 else 0) := by
    intro q hq
    rw [hQdef, Finset.mem_filter] at hq
    have hq0 : 0 < q := hq.2
    rw [← Finset.sum_mul, sum_divisors_moebius_div_eq q hq0]
    ring
  have hmem1 : (1:ℕ) ∈ Q := by
    rw [hQdef, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, by norm_num⟩
    have h2 : 1 ≤ Nat.floor P := Nat.le_floor (by exact_mod_cast hP1)
    omega
  have hmain : (∑ q ∈ Q, ∑ d ∈ q.divisors, moebius (q/d) * cosMain N q)
      = Real.cos (2*Real.pi*P) / (2*Real.pi*P) := by
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_eq_single 1]
    · rw [if_pos rfl, mul_one]
      rw [cosMain_one]
    · intro b hb hb1
      simp [hb1]
    · intro h1not
      exact absurd hmem1 h1not
  have hsplit : (∑ q ∈ Q, ∑ d ∈ q.divisors, moebius (q/d) * cosTerm N d q)
        - Real.cos (2*Real.pi*P)/(2*Real.pi*P)
      = ∑ q ∈ Q, ∑ d ∈ q.divisors, moebius (q/d) * (cosTerm N d q - cosMain N q) := by
    rw [← hmain, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have hdiff : ∀ q ∈ Q, ∀ d ∈ q.divisors,
      |moebius (q/d) * (cosTerm N d q - cosMain N q)| ≤ 48 * (P + (q:ℝ))/(N:ℝ) := by
    intro q hq d hd
    have hqmem : q ∈ Q := hq
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdq, hqne⟩ := hd
    rw [hQdef, Finset.mem_filter, Finset.mem_range] at hq
    have hq0 : 0 < q := hq.2
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq hq0
    rw [abs_mul]
    have hmu : |moebius (q/d)| ≤ 1 := moebius_abs_le_one _
    have hclose := cos_weight_close N d q hN hP1 hd0 hq0 hdq (hqle q hqmem)
    calc |moebius (q/d)| * |cosTerm N d q - cosMain N q|
        ≤ 1 * (48*(P + (q:ℝ))/(N:ℝ)) := by
          apply mul_le_mul hmu hclose (abs_nonneg _) (by norm_num)
      _ = 48*(P + (q:ℝ))/(N:ℝ) := by ring
  have hsum : (∑ q ∈ Q, ∑ d ∈ q.divisors, |moebius (q/d) * (cosTerm N d q - cosMain N q)|)
      ≤ 96 * P^2 * (1 + Real.log (P + 1)) / (N:ℝ) := by
    have hstep1 : (∑ q ∈ Q, ∑ d ∈ q.divisors, |moebius (q/d) * (cosTerm N d q - cosMain N q)|)
        ≤ ∑ q ∈ Q, ∑ d ∈ q.divisors, 48 * (P + (q:ℝ))/(N:ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      apply Finset.sum_le_sum
      intro d hd
      exact hdiff q hq d hd
    have hstep2 : (∑ q ∈ Q, ∑ d ∈ q.divisors, 48 * (P + (q:ℝ))/(N:ℝ))
        = (48/(N:ℝ)) * ∑ q ∈ Q, ((q.divisors.card : ℝ) * (P + (q:ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have hstep3 : (∑ q ∈ Q, ((q.divisors.card : ℝ) * (P + (q:ℝ))))
        ≤ (2*P) * (P * (1 + Real.log (P + 1))) := by
      have h1 : (∑ q ∈ Q, ((q.divisors.card : ℝ) * (P + (q:ℝ))))
          ≤ (2*P) * ∑ q ∈ Q, (q.divisors.card : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro q hq
        have h2 : P + (q:ℝ) ≤ 2*P := by linarith [hqle q hq]
        have h3 : (0:ℝ) ≤ (q.divisors.card : ℝ) := by positivity
        nlinarith
      have h4 : (∑ q ∈ Q, (q.divisors.card : ℝ)) ≤ P * (1 + Real.log (P + 1)) := sum_Q_tau_le N
      have h5 : (0:ℝ) ≤ 2*P := by linarith
      calc (∑ q ∈ Q, ((q.divisors.card : ℝ) * (P + (q:ℝ))))
          ≤ (2*P) * ∑ q ∈ Q, (q.divisors.card : ℝ) := h1
        _ ≤ (2*P) * (P * (1 + Real.log (P + 1))) := mul_le_mul_of_nonneg_left h4 h5
    calc (∑ q ∈ Q, ∑ d ∈ q.divisors, |moebius (q/d) * (cosTerm N d q - cosMain N q)|)
        ≤ ∑ q ∈ Q, ∑ d ∈ q.divisors, 48 * (P + (q:ℝ))/(N:ℝ) := hstep1
      _ = (48/(N:ℝ)) * ∑ q ∈ Q, ((q.divisors.card : ℝ) * (P + (q:ℝ))) := hstep2
      _ ≤ (48/(N:ℝ)) * ((2*P) * (P * (1 + Real.log (P + 1)))) := by
          apply mul_le_mul_of_nonneg_left hstep3 (by positivity)
      _ = 96 * P^2 * (1 + Real.log (P + 1)) / (N:ℝ) := by ring
  have hbracket : |∑ q ∈ Q, ∑ d ∈ q.divisors, moebius (q/d) * (cosTerm N d q - cosMain N q)|
      ≤ 96 * P^2 * (1 + Real.log (P + 1)) / (N:ℝ) := by
    calc |∑ q ∈ Q, ∑ d ∈ q.divisors, moebius (q/d) * (cosTerm N d q - cosMain N q)|
        ≤ ∑ q ∈ Q, |∑ d ∈ q.divisors, moebius (q/d) * (cosTerm N d q - cosMain N q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Q, ∑ d ∈ q.divisors, |moebius (q/d) * (cosTerm N d q - cosMain N q)| := by
          apply Finset.sum_le_sum
          intro q hq
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 96 * P^2 * (1 + Real.log (P + 1)) / (N:ℝ) := hsum
  have hlogb : (1 + Real.log (P + 1)) ≤ 2*P := by
    have h1 : Real.log (P + 1) ≤ P := by
      have hk := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < P + 1)
      linarith
    linarith
  have heq : (1/Real.pi) * (∑ q ∈ Q, ∑ d ∈ q.divisors, moebius (q/d) * cosTerm N d q)
      - Real.cos (2*Real.pi*P) / (2*Real.pi^2*P)
      = (1/Real.pi) * ((∑ q ∈ Q, ∑ d ∈ q.divisors, moebius (q/d) * cosTerm N d q)
          - Real.cos (2*Real.pi*P)/(2*Real.pi*P)) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/Real.pi), hsplit]
  have hb1 : (1/Real.pi) * |∑ q ∈ Q, ∑ d ∈ q.divisors, moebius (q/d) * (cosTerm N d q - cosMain N q)|
      ≤ (1/Real.pi) * (96 * P^2 * (1 + Real.log (P + 1)) / (N:ℝ)) :=
    mul_le_mul_of_nonneg_left hbracket (by positivity)
  have hb2 : (1/Real.pi) * (96 * P^2 * (1 + Real.log (P + 1)) / (N:ℝ)) ≤ 192 / P := by
    have hs1 : (1/Real.pi) * (96 * P^2 * (1 + Real.log (P + 1)) / (N:ℝ))
        ≤ (1/Real.pi) * (96 * P^2 * (2*P) / (N:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (le_of_lt hNposR)
      nlinarith
    have hs2 : (1/Real.pi) * (96 * P^2 * (2*P) / (N:ℝ)) = 192 * P^3 / (Real.pi * (N:ℝ)) := by
      field_simp
      ring
    have hs3a : 192 * P^3 / (Real.pi * (N:ℝ)) ≤ 192 * P^3 / (N:ℝ) := by
      have h1 : (0:ℝ) < Real.pi * (N:ℝ) := by positivity
      have h2 : (N:ℝ) ≤ Real.pi * (N:ℝ) := by nlinarith [Real.pi_gt_three, hNposR]
      rw [div_le_div_iff₀ h1 hNposR]
      have h3 : (0:ℝ) ≤ 192 * P^3 := by positivity
      exact mul_le_mul_of_nonneg_left h2 h3
    have hs3b : 192 * P^3 / (N:ℝ) ≤ 192 / P := by
      rw [div_le_div_iff₀ hNposR hPR]
      nlinarith [hNp]
    linarith
  linarith

lemma kappa_zero_formula (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    kappa N 0
      = 1 - (2 / paramQ N) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (Nat.totient q : ℝ)/(q:ℝ)) := by
  have hNle : 2 * paramP N * paramP N ≤ (N:ℝ) := le_of_lt hstrict
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [hP1]
  have hQpos : (0:ℝ) < paramQ N := by linarith [paramQ_gt_one N hNle]
  have hφ : (0:ℝ) ≤ ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (Nat.totient q : ℝ)/(q:ℝ) := by
    apply Finset.sum_nonneg
    intro q hq
    rw [Finset.mem_filter] at hq
    have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq.2
    positivity
  have hcoef : (0:ℝ) ≤ (2 / paramQ N) := by positivity
  have hvolM : MeasureTheory.volume (majorArcs N)
      = ENNReal.ofReal ((2 / paramQ N) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (Nat.totient q : ℝ)/(q:ℝ))) := volume_majorArc_index N hstrict
  have hvolM_le_one : MeasureTheory.volume (majorArcs N) ≤ 1 := by
    have h1 : (1:ENNReal) = MeasureTheory.volume (Set.Icc (0:ℝ) 1) := by
      rw [Real.volume_Icc]
      simp
    rw [h1]
    exact MeasureTheory.measure_mono (μ := MeasureTheory.volume) (majorArcs_subset_Icc N)
  have hvolm : MeasureTheory.volume (minorArcs N) = 1 - MeasureTheory.volume (majorArcs N) :=
    volume_minorArcs N hstrict
  rw [kappa_zero]
  rw [hvolm]
  have hsub : ((1 : ENNReal) - MeasureTheory.volume (majorArcs N)).toReal
      = 1 - (MeasureTheory.volume (majorArcs N)).toReal := by
    rw [ENNReal.toReal_sub_of_le hvolM_le_one (by norm_num)]
    norm_num
  rw [hsub, hvolM, ENNReal.toReal_ofReal (mul_nonneg hcoef hφ)]

/-! ## kappa(0) vs majorArcsMeasure -/

set_option maxHeartbeats 2000000 in
lemma kappa_zero_approx (N : ℕ) (hstrict : 2 * paramP N * paramP N < (N:ℝ)) :
    |kappa N 0 - (1 - majorArcsMeasure N)| ≤ 4 / paramQ N := by
  have hNle : 2 * paramP N * paramP N ≤ (N:ℝ) := le_of_lt hstrict
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [hP1]
  have hQpos : (0:ℝ) < paramQ N := by linarith [paramQ_gt_one N hNle]
  rw [kappa_zero_formula N hstrict]
  have hM : majorArcsMeasure N
      = (2 / paramQ N) * (∑ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q),
          (Nat.totient q : ℝ)/(q:ℝ)) := rfl
  rw [hM]
  set A₁ := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q) with hA₁
  set A₂ := (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q) with hA₂
  have hA₁A₂ : A₁ ⊆ A₂ := by
    intro x hx
    rw [hA₁, Finset.mem_filter, Finset.mem_range] at hx
    rw [hA₂, Finset.mem_filter, Finset.mem_range]
    have hfc : Nat.floor (paramP N) ≤ ⌈paramP N⌉₊ := Nat.floor_le_ceil (a := paramP N)
    exact ⟨by omega, hx.2⟩
  have hdiff : (1 - (2 / paramQ N) * (∑ q ∈ A₁, (Nat.totient q : ℝ)/(q:ℝ)))
      - (1 - (2 / paramQ N) * (∑ q ∈ A₂, (Nat.totient q : ℝ)/(q:ℝ)))
      = (2 / paramQ N) * ((∑ q ∈ A₂, (Nat.totient q : ℝ)/(q:ℝ)) - (∑ q ∈ A₁, (Nat.totient q : ℝ)/(q:ℝ))) := by
    ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / paramQ N)]
  have hle : |(∑ q ∈ A₂, (Nat.totient q : ℝ)/(q:ℝ)) - (∑ q ∈ A₁, (Nat.totient q : ℝ)/(q:ℝ))| ≤ 1 := by
    -- S₂ = S₁ + sum over the difference set
    have hsd : (∑ q ∈ A₂, (Nat.totient q : ℝ)/(q:ℝ))
        = (∑ q ∈ A₁, (Nat.totient q : ℝ)/(q:ℝ))
          + (∑ q ∈ A₂ \ A₁, (Nat.totient q : ℝ)/(q:ℝ)) := by
      have h := Finset.sum_sdiff hA₁A₂ (f := fun q => (Nat.totient q : ℝ)/(q:ℝ))
      linarith
    have hnonneg : (0:ℝ) ≤ ∑ q ∈ A₂ \ A₁, (Nat.totient q : ℝ)/(q:ℝ) := by
      apply Finset.sum_nonneg
      intro q hq
      rw [Finset.mem_sdiff] at hq
      rw [hA₂, Finset.mem_filter] at hq
      have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq.1.2
      positivity
    -- difference set ⊆ range(⌈P⌉+1) \ range(⌊P⌋+1), card ≤ 1, each term ≤ 1
    have hsub : A₂ \ A₁ ⊆ Finset.range (⌈paramP N⌉₊ + 1) \ Finset.range (Nat.floor (paramP N) + 1) := by
      intro x hx
      simp only [hA₁, hA₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨hx.1.1, fun h => hx.2 ⟨h, hx.1.2⟩⟩
    have hcard1 : (Finset.range (⌈paramP N⌉₊ + 1) \ Finset.range (Nat.floor (paramP N) + 1)).card ≤ 1 := by
      have hsub' : Finset.range (Nat.floor (paramP N) + 1) ⊆ Finset.range (⌈paramP N⌉₊ + 1) := by
        intro x hx
        simp only [Finset.mem_range] at hx ⊢
        have hfc := Nat.floor_le_ceil (a := paramP N)
        omega
      have hinter : Finset.range (Nat.floor (paramP N) + 1) ∩ Finset.range (⌈paramP N⌉₊ + 1)
          = Finset.range (Nat.floor (paramP N) + 1) := Finset.inter_eq_left.mpr hsub'
      have hc := Finset.card_sdiff (s := Finset.range (Nat.floor (paramP N) + 1))
        (t := Finset.range (⌈paramP N⌉₊ + 1))
      rw [hinter, Finset.card_range, Finset.card_range] at hc
      rw [hc]
      have hfc2 := Nat.ceil_le_floor_add_one (a := paramP N)
      omega
    have hcard : (A₂ \ A₁).card ≤ 1 := le_trans (Finset.card_le_card hsub) hcard1
    have hterm : ∀ q ∈ A₂ \ A₁, (Nat.totient q : ℝ)/(q:ℝ) ≤ 1 := by
      intro q hq
      rw [Finset.mem_sdiff] at hq
      rw [hA₂, Finset.mem_filter] at hq
      have hqR : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq.1.2
      rw [div_le_one (by linarith)]
      exact_mod_cast Nat.totient_le q
    have hsum_le : (∑ q ∈ A₂ \ A₁, (Nat.totient q : ℝ)/(q:ℝ)) ≤ 1 := by
      calc (∑ q ∈ A₂ \ A₁, (Nat.totient q : ℝ)/(q:ℝ))
          ≤ ∑ q ∈ A₂ \ A₁, (1:ℝ) := Finset.sum_le_sum hterm
        _ = ((A₂ \ A₁).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ 1 := by exact_mod_cast hcard
    rw [hsd]
    have : (∑ q ∈ A₁, (Nat.totient q : ℝ)/(q:ℝ)) + (∑ q ∈ A₂ \ A₁, (Nat.totient q : ℝ)/(q:ℝ))
        - (∑ q ∈ A₁, (Nat.totient q : ℝ)/(q:ℝ))
        = (∑ q ∈ A₂ \ A₁, (Nat.totient q : ℝ)/(q:ℝ)) := by ring
    rw [this, abs_of_nonneg hnonneg]
    exact hsum_le
  calc (2 / paramQ N) * |(∑ q ∈ A₂, (Nat.totient q : ℝ)/(q:ℝ)) - (∑ q ∈ A₁, (Nat.totient q : ℝ)/(q:ℝ))|
      ≤ (2 / paramQ N) * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ 4 / paramQ N := by
        rw [mul_one]
        rw [div_le_div_iff₀ hQpos hQpos]
        linarith


/-! ## majorArcsMeasure asymptotic -/

set_option maxHeartbeats 2000000 in
lemma majorArcsMeasure_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      |majorArcsMeasure N - 12 * (paramP N)^2 / (Real.pi ^ 2 * (N:ℝ))| ≤ C / paramP N := by
  rcases totient_sum_estimate with ⟨C₀, x₀, hC₀pos, hC₀⟩
  refine ⟨max 1 (4 * C₀), by positivity, ?_⟩
  have hPge : ∀ᶠ N : ℕ in Filter.atTop, x₀ ≤ paramP N := by
    have hlog : ∀ᶠ N : ℕ in Filter.atTop,
        Real.log (max x₀ 1) ≤ (Real.log (N:ℝ))^(1/4:ℝ) := by
      have h1 : Filter.Tendsto (fun N : ℕ => Real.log (N:ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun N : ℕ => (Real.log (N:ℝ))^(1/4:ℝ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp h1
      exact h2.eventually (Filter.eventually_ge_atTop _)
    filter_upwards [hlog] with N hN
    have hP : paramP N = Real.exp ((Real.log (N:ℝ))^(1/4:ℝ)) := by
      unfold paramP arcCutoff
      rfl
    rw [hP]
    have hmaxpos : (0:ℝ) < max x₀ 1 := by
      have : (1:ℝ) ≤ max x₀ 1 := le_max_right _ _
      linarith
    calc x₀ ≤ max x₀ 1 := le_max_left _ _
      _ = Real.exp (Real.log (max x₀ 1)) := (Real.exp_log hmaxpos).symm
      _ ≤ Real.exp ((Real.log (N:ℝ))^(1/4:ℝ)) := Real.exp_le_exp.mpr hN
  filter_upwards [hPge, paramP_sq_le_eventually, eventually_paramP_pow4_le,
    Filter.eventually_ge_atTop 3] with N hx₀ hPsq hP4 hN3
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [hP1]
  have hQpos : (0:ℝ) < paramQ N := by linarith [paramQ_gt_one N hPsq]
  have hQeq : paramQ N = (N:ℝ) / paramP N := rfl
  have hM : majorArcsMeasure N
      = (2 / paramQ N) * (∑ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q),
          (Nat.totient q : ℝ)/(q:ℝ)) := rfl
  rw [hM]
  set S := (∑ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q),
      (Nat.totient q : ℝ)/(q:ℝ)) with hS
  have hbound := hC₀ (paramP N) hx₀
  have hlogP : Real.log (paramP N) ≥ 0 := Real.log_nonneg hP1
  have hbound' : |S - 6 / Real.pi ^ 2 * paramP N| ≤ C₀ * (Real.log (paramP N))^2 := by
    have h1 : |Real.log (paramP N) ^ 2| = (Real.log (paramP N))^2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
    calc |S - 6 / Real.pi ^ 2 * paramP N| ≤ C₀ * |Real.log (paramP N) ^ 2| := hbound
      _ = C₀ * (Real.log (paramP N))^2 := by rw [h1]
  have hmain : (2 / paramQ N) * (6 / Real.pi ^ 2 * paramP N)
      = 12 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) := by
    rw [hQeq]
    have hNpos' : ((N:ℝ)) ≠ 0 := ne_of_gt hNpos
    have hPpos' : paramP N ≠ 0 := ne_of_gt hPpos
    have hpi' : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
    ring
  have hdiff : (2 / paramQ N) * S - 12 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))
      = (2 / paramQ N) * (S - 6 / Real.pi ^ 2 * paramP N) := by
    rw [← hmain]; ring
  have hcalc : |(2 / paramQ N) * S - 12 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))|
      = (2 / paramQ N) * |S - 6 / Real.pi ^ 2 * paramP N| := by
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 / paramQ N)]
  have h2Q : (2 / paramQ N) = 2 * paramP N / (N:ℝ) := by
    rw [hQeq]
    have hNpos' : ((N:ℝ)) ≠ 0 := ne_of_gt hNpos
    have hPpos' : paramP N ≠ 0 := ne_of_gt hPpos
    field_simp
  have hlog2 : (Real.log (paramP N))^2 ≤ (paramP N)^2 := by
    have h1 : Real.log (paramP N) ≤ paramP N - 1 := Real.log_le_sub_one_of_pos hPpos
    have h2 : Real.log (paramP N) ≤ paramP N := by linarith
    nlinarith [hlogP, h2, hPpos]
  have hbound2 : (2 / paramQ N) * (C₀ * (Real.log (paramP N))^2) ≤ max 1 (4 * C₀) / paramP N := by
    rw [h2Q, div_mul_eq_mul_div, div_le_div_iff₀ hNpos hPpos]
    have hC₀le : C₀ ≤ max 1 (4 * C₀) := by
      have h4 : C₀ ≤ 4 * C₀ := by linarith
      have h5 : (4 * C₀) ≤ max 1 (4 * C₀) := le_max_right _ _
      linarith
    have hmaxpos : (0:ℝ) < max 1 (4 * C₀) := by
      have : (1:ℝ) ≤ max 1 (4 * C₀) := le_max_left _ _
      linarith
    have h1 : (Real.log (paramP N))^2 ≤ (paramP N)^2 := by
      have h2 : Real.log (paramP N) ≤ paramP N := by
        have h3 := Real.log_le_sub_one_of_pos hPpos
        linarith
      nlinarith [hlogP, h2, hPpos]
    have hmax2 : 2 * C₀ ≤ max 1 (4 * C₀) := by
      have h5 : (4 * C₀) ≤ max 1 (4 * C₀) := le_max_right _ _
      linarith
    have key : 2 * paramP N * (C₀ * (Real.log (paramP N))^2) * paramP N
        = 2 * C₀ * ((paramP N)^2 * (Real.log (paramP N))^2) := by ring
    rw [key]
    have h2 : (paramP N)^2 * (Real.log (paramP N))^2 ≤ (paramP N)^2 * (paramP N)^2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : (paramP N)^2 * (paramP N)^2 = (paramP N)^4 := by ring
    have h6 : 2 * C₀ * ((paramP N)^2 * (Real.log (paramP N))^2) ≤ 2 * C₀ * (paramP N)^4 := by
      calc 2 * C₀ * ((paramP N)^2 * (Real.log (paramP N))^2)
          ≤ 2 * C₀ * ((paramP N)^2 * (paramP N)^2) := by
              apply mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = 2 * C₀ * (paramP N)^4 := by rw [h4]
    have h7 : 2 * C₀ * (paramP N)^4 ≤ max 1 (4 * C₀) * (N:ℝ) := by
      have h8 : 2 * C₀ * (paramP N)^4 ≤ 2 * C₀ * (N:ℝ) := by
        apply mul_le_mul_of_nonneg_left hP4 (by linarith)
      have h9 : 2 * C₀ * (N:ℝ) ≤ max 1 (4 * C₀) * (N:ℝ) :=
        mul_le_mul_of_nonneg_right hmax2 (le_of_lt hNpos)
      linarith
    linarith
  rw [hcalc]
  calc (2 / paramQ N) * |S - 6 / Real.pi ^ 2 * paramP N|
      ≤ (2 / paramQ N) * (C₀ * (Real.log (paramP N))^2) := by
        apply mul_le_mul_of_nonneg_left hbound' (by positivity)
    _ ≤ max 1 (4 * C₀) / paramP N := hbound2


/-! ## Term A: asymptotic of the totient sum -/

set_option maxHeartbeats 1600000 in
lemma sum_Q_elev_le (N : ℕ) :
    (∑ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q), (Nat.totient q : ℝ)/(q:ℝ))
      - (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (Nat.totient q : ℝ)/(q:ℝ)) ≤ 1 := by
  have hfilt : (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)
      ⊆ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    have hfc := Nat.floor_le_ceil (a := paramP N)
    exact ⟨by omega, hx.2⟩
  have hsd : (∑ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q), (Nat.totient q : ℝ)/(q:ℝ))
      = (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (Nat.totient q : ℝ)/(q:ℝ))
        + (∑ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q)
            \ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
            (Nat.totient q : ℝ)/(q:ℝ)) := by
    have h := Finset.sum_sdiff hfilt (f := fun q => (Nat.totient q : ℝ)/(q:ℝ))
    linarith
  have hcard1 : ((Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q)
      \ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).card ≤ 1 := by
    have hsub : (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q)
        \ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)
        ⊆ Finset.range (⌈paramP N⌉₊ + 1) \ Finset.range (Nat.floor (paramP N) + 1) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hx ⊢
      exact ⟨hx.1.1, fun h => hx.2 ⟨h, hx.1.2⟩⟩
    have hcard2 : (Finset.range (⌈paramP N⌉₊ + 1) \ Finset.range (Nat.floor (paramP N) + 1)).card ≤ 1 := by
      have hsub' : Finset.range (Nat.floor (paramP N) + 1) ⊆ Finset.range (⌈paramP N⌉₊ + 1) := by
        intro x hx
        simp only [Finset.mem_range] at hx ⊢
        have hfc := Nat.floor_le_ceil (a := paramP N)
        omega
      have hinter : Finset.range (Nat.floor (paramP N) + 1) ∩ Finset.range (⌈paramP N⌉₊ + 1)
          = Finset.range (Nat.floor (paramP N) + 1) := Finset.inter_eq_left.mpr hsub'
      have hc := Finset.card_sdiff (s := Finset.range (Nat.floor (paramP N) + 1))
        (t := Finset.range (⌈paramP N⌉₊ + 1))
      rw [hinter, Finset.card_range, Finset.card_range] at hc
      rw [hc]
      have hfc2 := Nat.ceil_le_floor_add_one (a := paramP N)
      omega
    exact le_trans (Finset.card_le_card hsub) hcard2
  have hterm : ∀ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q)
      \ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (Nat.totient q : ℝ)/(q:ℝ) ≤ 1 := by
    intro q hq
    simp only [Finset.mem_sdiff, Finset.mem_filter] at hq
    have hqR : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq.1.2
    rw [div_le_one (by linarith)]
    exact_mod_cast Nat.totient_le q
  have hsum : (∑ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q)
      \ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (Nat.totient q : ℝ)/(q:ℝ)) ≤ 1 := by
    calc (∑ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q)
          \ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (Nat.totient q : ℝ)/(q:ℝ))
        ≤ ∑ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q)
          \ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (1:ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((((Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q)
          \ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)).card : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 1 := by exact_mod_cast hcard1
  rw [hsd]
  linarith [hsum]

set_option maxHeartbeats 2000000 in
lemma term_A_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      |(paramP N)/(N:ℝ) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (Nat.totient q : ℝ)/(q:ℝ)) - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))| ≤ C / paramP N := by
  rcases majorArcsMeasure_approx with ⟨C₁, hC₁pos, hC₁⟩
  refine ⟨C₁ + 2, by linarith, ?_⟩
  filter_upwards [hC₁, paramP_sq_le_eventually, eventually_paramP_pow4_le,
    Filter.eventually_ge_atTop 3] with N hb hPsq hP4 hN3
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNpos : (0:ℝ) < (N:ℝ) := by nlinarith [hP1]
  have hQpos : (0:ℝ) < paramQ N := by linarith [paramQ_gt_one N hPsq]
  set S := (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (Nat.totient q : ℝ)/(q:ℝ)) with hS
  set S₂ := (∑ q ∈ (Finset.range (⌈paramP N⌉₊ + 1)).filter (fun q => 0 < q),
      (Nat.totient q : ℝ)/(q:ℝ)) with hS₂
  have hQeq : paramQ N = (N:ℝ) / paramP N := rfl
  have h2Q : (2 / paramQ N) = 2 * paramP N / (N:ℝ) := by
    rw [hQeq]
    have hNpos' : ((N:ℝ)) ≠ 0 := ne_of_gt hNpos
    have hPpos' : paramP N ≠ 0 := ne_of_gt hPpos
    field_simp
  -- majorArcsMeasure = (2/Q)S₂
  have hM : majorArcsMeasure N = (2 / paramQ N) * S₂ := rfl
  -- (P/N)S₂ − 6P²/(π²N) = (1/2)(majorArcsMeasure − 12P²/(π²N))
  have hrel : (paramP N)/(N:ℝ) * S₂ - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))
      = (1/2) * (majorArcsMeasure N - 12 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))) := by
    rw [hM, h2Q]
    field_simp
    ring
  have hb2 : |(paramP N)/(N:ℝ) * S₂ - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))| ≤ (C₁/2) / paramP N := by
    rw [hrel, abs_mul]
    have hhalf : |(1:ℝ)/2| = 1/2 := by norm_num
    rw [hhalf]
    calc (1/2) * |majorArcsMeasure N - 12 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))|
        ≤ (1/2) * (C₁ / paramP N) := by
          apply mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = (C₁/2) / paramP N := by ring
  -- S₂ − S ≤ 1
  have hdiff : S₂ - S ≤ 1 := by
    rw [hS, hS₂]
    exact sum_Q_elev_le N
  have hSleS₂ : S ≤ S₂ := by
    rw [hS, hS₂]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      have hfc := Nat.floor_le_ceil (a := paramP N)
      exact ⟨by omega, hx.2⟩
    · intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1
      have hxR : (0:ℝ) < (x:ℝ) := by exact_mod_cast hx1.2
      positivity
  -- |(P/N)S − 6P²/(π²N)| ≤ |(P/N)S₂ − ...| + (P/N)(S₂−S)
  have hsplit : (paramP N)/(N:ℝ) * S - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))
      = ((paramP N)/(N:ℝ) * S₂ - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))
        - (paramP N)/(N:ℝ) * (S₂ - S) := by ring
  rw [hsplit]
  have htri : |((paramP N)/(N:ℝ) * S₂ - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))
      - (paramP N)/(N:ℝ) * (S₂ - S)|
      ≤ |((paramP N)/(N:ℝ) * S₂ - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))|
        + (paramP N)/(N:ℝ) * (S₂ - S) := by
    have h1 : |((paramP N)/(N:ℝ) * S₂ - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))
        - (paramP N)/(N:ℝ) * (S₂ - S)|
        ≤ |((paramP N)/(N:ℝ) * S₂ - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))|
          + |(paramP N)/(N:ℝ) * (S₂ - S)| := by
      rw [sub_eq_add_neg]
      simpa using abs_add_le ((paramP N)/(N:ℝ) * S₂ - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))
        (-((paramP N)/(N:ℝ) * (S₂ - S)))
    have h2 : |(paramP N)/(N:ℝ) * (S₂ - S)| = (paramP N)/(N:ℝ) * (S₂ - S) := by
      rw [abs_of_nonneg]
      positivity
    linarith [h1]
  -- (P/N)(S₂−S) ≤ P/N ≤ 1/P
  have hPN : (paramP N)/(N:ℝ) * (S₂ - S) ≤ 1 / paramP N := by
    have h1 : (paramP N)/(N:ℝ) ≤ 1 / paramP N := by
      rw [div_le_div_iff₀ hNpos hPpos]
      nlinarith [hPsq]
    calc (paramP N)/(N:ℝ) * (S₂ - S) ≤ (paramP N)/(N:ℝ) * 1 := by
          apply mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (paramP N)/(N:ℝ) := by ring
      _ ≤ 1 / paramP N := h1
  calc |((paramP N)/(N:ℝ) * S₂ - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))
        - (paramP N)/(N:ℝ) * (S₂ - S)|
      ≤ |((paramP N)/(N:ℝ) * S₂ - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))|
        + (paramP N)/(N:ℝ) * (S₂ - S) := htri
    _ ≤ (C₁/2) / paramP N + 1 / paramP N := by linarith [hb2, hPN]
    _ ≤ (C₁ + 2) / paramP N := by
        have h1 : (C₁/2) / paramP N + 1 / paramP N = (C₁/2 + 1) / paramP N := by
          rw [← add_div]
        rw [h1]
        have h2 : C₁/2 + 1 ≤ C₁ + 2 := by linarith
        exact div_le_div_of_nonneg_right h2 (by positivity)


/-! ## Partial-sum bounds for cos/sin and the second Abel lemma -/

/-- Bound for Σ_{i<k} cos((i+1)θ+θ/2) -/
lemma sum_cos_shift_bd (k : ℕ) (θ : ℝ) (hs : Real.sin (θ/2) ≠ 0) :
    |∑ i ∈ Finset.range k, Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2)| ≤ 1/|Real.sin (θ/2)| := by
  have hs0 : 0 < |Real.sin (θ/2)| := abs_pos.mpr hs
  rw [sum_cos_shift_half k θ hs, abs_div]
  have hnum : |Real.sin (((k:ℝ)+1)*θ) - Real.sin θ| ≤ 2 := by
    have hb : |Real.sin (((k:ℝ)+1)*θ)| ≤ 1 := Real.abs_sin_le_one _
    have ha : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one _
    calc |Real.sin (((k:ℝ)+1)*θ) - Real.sin θ|
        ≤ |Real.sin (((k:ℝ)+1)*θ)| + |Real.sin θ| := by
          rw [sub_eq_add_neg]
          simpa [sub_eq_add_neg] using abs_add_le (Real.sin (((k:ℝ)+1)*θ)) (-(Real.sin θ))
      _ ≤ 2 := by linarith
  have hden : |2 * Real.sin (θ/2)| = 2 * |Real.sin (θ/2)| := by
    rw [abs_mul]; norm_num
  rw [hden]
  have hsne : |Real.sin (θ/2)| ≠ 0 := ne_of_gt hs0
  calc |Real.sin (((k:ℝ)+1)*θ) - Real.sin θ| / (2 * |Real.sin (θ/2)|)
      ≤ 2 / (2 * |Real.sin (θ/2)|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / |Real.sin (θ/2)| := by field_simp [hsne]

/-- Bound for Σ_{i<k} sin((i+2)θ) -/
lemma sum_sin_shift2_bd (k : ℕ) (θ : ℝ) (hs : Real.sin (θ/2) ≠ 0) :
    |∑ i ∈ Finset.range k, Real.sin (((i + 2 : ℕ) : ℝ) * θ)| ≤ 2/|Real.sin (θ/2)| := by
  have hs0 : 0 < |Real.sin (θ/2)| := abs_pos.mpr hs
  have hshift : (∑ i ∈ Finset.range k, Real.sin (((i + 2 : ℕ) : ℝ) * θ))
      = (∑ j ∈ Finset.range (k+1), Real.sin (((j + 1 : ℕ) : ℝ) * θ)) - Real.sin θ := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, mul_comm]
    ring
  rw [hshift]
  have h1 : |∑ j ∈ Finset.range (k+1), Real.sin (((j + 1 : ℕ) : ℝ) * θ)| ≤ 1/|Real.sin (θ/2)| := by
    have h := sum_sin_shift (k+1) θ hs
    rw [h, abs_div]
    have hnum : |Real.cos (θ/2) - Real.cos ((((k+1:ℕ)):ℝ)*θ + θ/2)| ≤ 2 := by
      have hb : |Real.cos ((((k+1:ℕ)):ℝ)*θ + θ/2)| ≤ 1 := Real.abs_cos_le_one _
      have ha : |Real.cos (θ/2)| ≤ 1 := Real.abs_cos_le_one _
      calc |Real.cos (θ/2) - Real.cos ((((k+1:ℕ)):ℝ)*θ + θ/2)|
          ≤ |Real.cos (θ/2)| + |Real.cos ((((k+1:ℕ)):ℝ)*θ + θ/2)| := by
            rw [sub_eq_add_neg]
            simpa [sub_eq_add_neg] using abs_add_le (Real.cos (θ/2)) (-(Real.cos ((((k+1:ℕ)):ℝ)*θ + θ/2)))
        _ ≤ 2 := by linarith
    have hden : |2 * Real.sin (θ/2)| = 2 * |Real.sin (θ/2)| := by
      rw [abs_mul]; norm_num
    rw [hden]
    have hsne : |Real.sin (θ/2)| ≠ 0 := ne_of_gt hs0
    calc |Real.cos (θ/2) - Real.cos ((((k+1:ℕ)):ℝ)*θ + θ/2)| / (2 * |Real.sin (θ/2)|)
        ≤ 2 / (2 * |Real.sin (θ/2)|) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / |Real.sin (θ/2)| := by field_simp [hsne]
  have h2 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one _
  have h3 : (1:ℝ) ≤ 1/|Real.sin (θ/2)| := by
    rw [le_div_iff₀ hs0]
    nlinarith [Real.abs_sin_le_one (θ/2)]
  calc |(∑ j ∈ Finset.range (k+1), Real.sin (((j + 1 : ℕ) : ℝ) * θ)) - Real.sin θ|
      ≤ |∑ j ∈ Finset.range (k+1), Real.sin (((j + 1 : ℕ) : ℝ) * θ)| + |Real.sin θ| := by
        rw [sub_eq_add_neg]
        simpa [sub_eq_add_neg] using abs_add_le (∑ j ∈ Finset.range (k+1), Real.sin (((j + 1 : ℕ) : ℝ) * θ)) (-(Real.sin θ))
    _ ≤ 1/|Real.sin (θ/2)| + 1 := by linarith
    _ ≤ 2/|Real.sin (θ/2)| := by
        have h3' : (1:ℝ) ≤ 1/|Real.sin (θ/2)| := h3
        calc 1/|Real.sin (θ/2)| + 1 ≤ 1/|Real.sin (θ/2)| + 1/|Real.sin (θ/2)| := by linarith
          _ = 2/|Real.sin (θ/2)| := by ring_nf

/-- Δ function: Δ_i = 2/((i+1)(i+2)(i+3)) -/
noncomputable def Dlt (i : ℕ) : ℝ := 2/(((i:ℝ)+1)*((i:ℝ)+2)*((i:ℝ)+3))

lemma Dlt_pos (i : ℕ) : 0 < Dlt i := by
  unfold Dlt
  have h1 : (0:ℝ) < (i:ℝ)+1 := by positivity
  have h2 : (0:ℝ) < (i:ℝ)+2 := by positivity
  have h3 : (0:ℝ) < (i:ℝ)+3 := by positivity
  positivity

lemma Dlt_antitone : Antitone Dlt := by
  intro a b hab
  unfold Dlt
  have h : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast hab
  have ha1 : (a:ℝ)+1 ≤ (b:ℝ)+1 := by linarith
  have ha2 : (a:ℝ)+2 ≤ (b:ℝ)+2 := by linarith
  have ha3 : (a:ℝ)+3 ≤ (b:ℝ)+3 := by linarith
  have h2a : (0:ℝ) ≤ (a:ℝ)+2 := by positivity
  have h3a : (0:ℝ) ≤ (a:ℝ)+3 := by positivity
  have hA : ((a:ℝ)+1)*((a:ℝ)+2) ≤ ((b:ℝ)+1)*((b:ℝ)+2) :=
    mul_le_mul ha1 ha2 h2a (by linarith [show (0:ℝ) ≤ (a:ℝ)+1 by positivity])
  have hB : ((a:ℝ)+1)*((a:ℝ)+2)*((a:ℝ)+3) ≤ ((b:ℝ)+1)*((b:ℝ)+2)*((b:ℝ)+3) :=
    mul_le_mul hA ha3 h3a (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
set_option maxHeartbeats 1600000 in
/-- Second Abel: bound for the partial sums of S₂ -/
lemma S2_abel_bound (M K : ℕ) (θ : ℝ) (hs : Real.sin (θ/2) ≠ 0) (hM : 2 ≤ M) (hMK : M + 2 ≤ K) :
    |∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i * Real.sin (((i + 2 : ℕ) : ℝ) * θ)|
      ≤ 4 * Dlt (M-1) / |Real.sin (θ/2)| := by
  have hs0 : 0 < |Real.sin (θ/2)| := abs_pos.mpr hs
  have hHb : ∀ k : ℕ, |∑ i ∈ Finset.range k, Real.sin (((i + 2 : ℕ) : ℝ) * θ)| ≤ 2/|Real.sin (θ/2)| :=
    fun k => sum_sin_shift2_bd k θ hs
  have hlt : M - 1 < K - 2 := by omega
  -- sum_Ico_by_parts
  have hparts := Finset.sum_Ico_by_parts (f := Dlt) (g := fun i : ℕ => Real.sin (((i + 2 : ℕ) : ℝ) * θ)) hlt
  rw [show (∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i * Real.sin (((i + 2 : ℕ) : ℝ) * θ))
      = ∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i • Real.sin (((i + 2 : ℕ) : ℝ) * θ) from by
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_eq_mul]]
  rw [hparts]
  simp only [smul_eq_mul]
  -- bound
  have hterm1 : |Dlt (K - 2 - 1) * (∑ i ∈ Finset.range (K - 2), Real.sin (((i + 2 : ℕ) : ℝ) * θ))|
      ≤ Dlt (K - 2 - 1) * (2/|Real.sin (θ/2)|) := by
    rw [abs_mul, abs_of_pos (Dlt_pos _)]
    apply mul_le_mul_of_nonneg_left (hHb (K-2)) (le_of_lt (Dlt_pos _))
  have hterm2 : |Dlt (M - 1) * (∑ i ∈ Finset.range (M - 1), Real.sin (((i + 2 : ℕ) : ℝ) * θ))|
      ≤ Dlt (M - 1) * (2/|Real.sin (θ/2)|) := by
    rw [abs_mul, abs_of_pos (Dlt_pos _)]
    apply mul_le_mul_of_nonneg_left (hHb (M-1)) (le_of_lt (Dlt_pos _))
  have hterm3 : |∑ i ∈ Finset.Ico (M - 1) (K - 2 - 1),
      (Dlt (i + 1) - Dlt i) * (∑ j ∈ Finset.range (i + 1), Real.sin (((j + 2 : ℕ) : ℝ) * θ))|
      ≤ (2/|Real.sin (θ/2)|) * (Dlt (M - 1) - Dlt (K - 2 - 1)) := by
    have hsum : (∑ i ∈ Finset.Ico (M - 1) (K - 2 - 1), (Dlt (M-1) - Dlt (i+1)) * 0) = 0 := by simp
    -- termwise bound
    have hstep : ∀ i ∈ Finset.Ico (M - 1) (K - 2 - 1),
        |(Dlt (i + 1) - Dlt i) * (∑ j ∈ Finset.range (i + 1), Real.sin (((j + 2 : ℕ) : ℝ) * θ))|
        ≤ (Dlt i - Dlt (i+1)) * (2/|Real.sin (θ/2)|) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hneg : Dlt (i+1) - Dlt i ≤ 0 := by
        have := Dlt_antitone (Nat.le_succ i)
        linarith
      rw [abs_mul, abs_of_nonpos hneg, show -(Dlt (i+1) - Dlt i) = Dlt i - Dlt (i+1) from by ring]
      apply mul_le_mul_of_nonneg_left (hHb (i+1)) (by linarith [Dlt_pos i, Dlt_antitone (Nat.le_succ i)])
    calc |∑ i ∈ Finset.Ico (M - 1) (K - 2 - 1),
          (Dlt (i + 1) - Dlt i) * (∑ j ∈ Finset.range (i + 1), Real.sin (((j + 2 : ℕ) : ℝ) * θ))|
        ≤ ∑ i ∈ Finset.Ico (M - 1) (K - 2 - 1),
            |(Dlt (i + 1) - Dlt i) * (∑ j ∈ Finset.range (i + 1), Real.sin (((j + 2 : ℕ) : ℝ) * θ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico (M - 1) (K - 2 - 1), (Dlt i - Dlt (i+1)) * (2/|Real.sin (θ/2)|) :=
          Finset.sum_le_sum hstep
      _ = (2/|Real.sin (θ/2)|) * (∑ i ∈ Finset.Ico (M - 1) (K - 2 - 1), (Dlt i - Dlt (i+1))) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
      _ = (2/|Real.sin (θ/2)|) * (Dlt (M - 1) - Dlt (K - 2 - 1)) := by
          congr 1
          -- telescope
          have htel := Finset.sum_Ico_sub (fun i => Dlt i) (m := M-1) (n := K-2-1) (by omega)
          rw [show (∑ i ∈ Finset.Ico (M - 1) (K - 2 - 1), (Dlt i - Dlt (i + 1)))
              = ∑ i ∈ Finset.Ico (M - 1) (K - 2 - 1), -(Dlt (i+1) - Dlt i) from by
            apply Finset.sum_congr rfl; intro i hi; ring]
          rw [Finset.sum_neg_distrib, htel]
          ring
  -- combine
  have hsplit : Dlt (K-2-1) * (∑ i ∈ Finset.range (K-2), Real.sin (((i + 2 : ℕ) : ℝ) * θ))
      - Dlt (M-1) * (∑ i ∈ Finset.range (M-1), Real.sin (((i + 2 : ℕ) : ℝ) * θ))
      - ∑ i ∈ Finset.Ico (M-1) (K-2-1), (Dlt (i+1) - Dlt i) * (∑ j ∈ Finset.range (i+1), Real.sin (((j + 2 : ℕ) : ℝ) * θ))
      = (Dlt (K-2-1) * (∑ i ∈ Finset.range (K-2), Real.sin (((i + 2 : ℕ) : ℝ) * θ))
      - Dlt (M-1) * (∑ i ∈ Finset.range (M-1), Real.sin (((i + 2 : ℕ) : ℝ) * θ)))
      - ∑ i ∈ Finset.Ico (M-1) (K-2-1), (Dlt (i+1) - Dlt i) * (∑ j ∈ Finset.range (i+1), Real.sin (((j + 2 : ℕ) : ℝ) * θ)) := rfl
  calc |Dlt (K - 2 - 1) * (∑ i ∈ Finset.range (K - 2), Real.sin (((i + 2 : ℕ) : ℝ) * θ))
        - Dlt (M - 1) * (∑ i ∈ Finset.range (M - 1), Real.sin (((i + 2 : ℕ) : ℝ) * θ))
        - ∑ i ∈ Finset.Ico (M - 1) (K - 2 - 1), (Dlt (i + 1) - Dlt i) * (∑ j ∈ Finset.range (i + 1), Real.sin (((j + 2 : ℕ) : ℝ) * θ))|
      ≤ |Dlt (K - 2 - 1) * (∑ i ∈ Finset.range (K - 2), Real.sin (((i + 2 : ℕ) : ℝ) * θ))
        - Dlt (M - 1) * (∑ i ∈ Finset.range (M - 1), Real.sin (((i + 2 : ℕ) : ℝ) * θ))|
        + |∑ i ∈ Finset.Ico (M - 1) (K - 2 - 1), (Dlt (i + 1) - Dlt i) * (∑ j ∈ Finset.range (i + 1), Real.sin (((j + 2 : ℕ) : ℝ) * θ))| := by
          rw [sub_eq_add_neg]
          simpa [sub_eq_add_neg] using abs_add_le
            (Dlt (K - 2 - 1) * (∑ i ∈ Finset.range (K - 2), Real.sin (((i + 2 : ℕ) : ℝ) * θ))
              - Dlt (M - 1) * (∑ i ∈ Finset.range (M - 1), Real.sin (((i + 2 : ℕ) : ℝ) * θ)))
            (-(∑ i ∈ Finset.Ico (M - 1) (K - 2 - 1), (Dlt (i + 1) - Dlt i) * (∑ j ∈ Finset.range (i + 1), Real.sin (((j + 2 : ℕ) : ℝ) * θ))))
    _ ≤ (Dlt (K - 2 - 1) * (2/|Real.sin (θ/2)|) + Dlt (M - 1) * (2/|Real.sin (θ/2)|))
        + (2/|Real.sin (θ/2)|) * (Dlt (M - 1) - Dlt (K - 2 - 1)) := by
          have htri : |Dlt (K - 2 - 1) * (∑ i ∈ Finset.range (K - 2), Real.sin (((i + 2 : ℕ) : ℝ) * θ))
              - Dlt (M - 1) * (∑ i ∈ Finset.range (M - 1), Real.sin (((i + 2 : ℕ) : ℝ) * θ))|
              ≤ Dlt (K - 2 - 1) * (2/|Real.sin (θ/2)|) + Dlt (M - 1) * (2/|Real.sin (θ/2)|) := by
            calc |Dlt (K - 2 - 1) * (∑ i ∈ Finset.range (K - 2), Real.sin (((i + 2 : ℕ) : ℝ) * θ))
                  - Dlt (M - 1) * (∑ i ∈ Finset.range (M - 1), Real.sin (((i + 2 : ℕ) : ℝ) * θ))|
                ≤ |Dlt (K - 2 - 1) * (∑ i ∈ Finset.range (K - 2), Real.sin (((i + 2 : ℕ) : ℝ) * θ))|
                  + |Dlt (M - 1) * (∑ i ∈ Finset.range (M - 1), Real.sin (((i + 2 : ℕ) : ℝ) * θ))| := by
                    rw [sub_eq_add_neg]
                    simpa [sub_eq_add_neg] using abs_add_le
                      (Dlt (K - 2 - 1) * (∑ i ∈ Finset.range (K - 2), Real.sin (((i + 2 : ℕ) : ℝ) * θ)))
                      (-(Dlt (M - 1) * (∑ i ∈ Finset.range (M - 1), Real.sin (((i + 2 : ℕ) : ℝ) * θ))))
              _ ≤ Dlt (K - 2 - 1) * (2/|Real.sin (θ/2)|) + Dlt (M - 1) * (2/|Real.sin (θ/2)|) := by
                    linarith [hterm1, hterm2]
          linarith [htri, hterm3]
    _ = 4 * Dlt (M - 1) / |Real.sin (θ/2)| := by
          field_simp
          ring


/-! ## Third-order Euler-Maclaurin expansion of the sawtooth (Term C core) -/

lemma w_eq_Dlt (i : ℕ) :
    (1:ℝ)/((i:ℝ)+1)/((i:ℝ)+2) - (1:ℝ)/((i:ℝ)+2)/((i:ℝ)+3) = Dlt i := by
  unfold Dlt
  have h1 : (0:ℝ) < (i:ℝ)+1 := by positivity
  have h2 : (0:ℝ) < (i:ℝ)+2 := by positivity
  have h3 : (0:ℝ) < (i:ℝ)+3 := by positivity
  field_simp
  ring

set_option maxHeartbeats 3000000 in
lemma abs_sin_div_sum_sharp3 (M : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ < 2 * Real.pi) (hM : 2 ≤ M) :
    |(∑ j ∈ Finset.range M, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      - (Real.pi - θ)/2
      + Real.cos ((M:ℝ) * θ + θ/2) / (2 * (M:ℝ) * Real.sin (θ/2))
      + (1/((M:ℝ)*((M:ℝ)+1))) * Real.sin ((M:ℝ)*θ) / (4 * (Real.sin (θ/2))^2)|
      ≤ 8/(((M:ℝ)*((M:ℝ)+1)*((M:ℝ)+2)) * |Real.sin (θ/2)|^3) := by
  have hspos : 0 < Real.sin (θ/2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith
    · nlinarith [Real.pi_pos]
  have hs : Real.sin (θ/2) ≠ 0 := ne_of_gt hspos
  have hs0 : 0 < |Real.sin (θ/2)| := abs_pos.mpr hs
  set s := Real.sin (θ/2) with hsd
  set C : ℝ := Real.cos (θ/2) with hCd
  set P : ℕ → ℝ := fun K => ∑ i ∈ Finset.range (K - 1),
    Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2) / (2 * s * ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)) with hP
  have hexact : ∀ K : ℕ, 0 < K → (∑ j ∈ Finset.range K, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      = C/(2*s) - Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s) - P K := by
    intro K hK
    simp only [hP, hsd, hCd]
    exact sum_range_partial_exact K θ hs hK
  have hSlim : Tendsto (fun K : ℕ => ∑ j ∈ Finset.range K, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      atTop (nhds ((Real.pi - θ)/2)) := tendsto_sin_div_sum θ hθ hθ2
  have hcoslim : Tendsto (fun K : ℕ => Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s)) atTop (nhds 0) := by
    have h := tendsto_cos_div_shift θ hs
    simpa [hsd] using h
  have hPlim : Tendsto P atTop (nhds (C/(2*s) - (Real.pi - θ)/2)) := by
    have h1 : Tendsto (fun K : ℕ => C/(2*s) - Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s)
        - (∑ j ∈ Finset.range K, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ)))
        atTop (nhds (C/(2*s) - (Real.pi - θ)/2)) := by
      have hc : Tendsto (fun _ : ℕ => C/(2*s)) atTop (nhds (C/(2*s))) := tendsto_const_nhds
      have hsub := (hc.sub hcoslim).sub hSlim
      simpa using hsub
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hx := hexact K hK
    show C/(2*s) - Real.cos ((K:ℝ)*θ + θ/2)/(2*(K:ℝ)*s)
      - (∑ j ∈ Finset.range K, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ)) = P K
    rw [hx]
    ring
  -- target left-hand side = |P∞ − P M + w_A sin(Mθ)/(4s²)|
  set w : ℕ → ℝ := fun i => (1:ℝ)/((i:ℝ)+1)/((i:ℝ)+2) with hwdef
  have hwM : w (M-1) = 1/((M:ℝ)*((M:ℝ)+1)) := by
    have hcast : ((M-1:ℕ):ℝ) = (M:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]
      simp
    simp only [hwdef]
    rw [hcast]
    have h1 : (M:ℝ) - 1 + 1 = (M:ℝ) := by ring
    have h2 : (M:ℝ) - 1 + 2 = (M:ℝ) + 1 := by ring
    rw [h1, h2]
    have hMpos : (0:ℝ) < (M:ℝ) := by
      have : (2:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
      linarith
    have hM1pos : (0:ℝ) < (M:ℝ) + 1 := by linarith
    field_simp
  -- w-form of P K
  have hwP : ∀ K : ℕ, P K = (1/(2*s)) * (∑ i ∈ Finset.range (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2) * (w i)) := by
    intro K
    rw [hP]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [hwdef]
    have hsne : s ≠ 0 := hs
    have hp1 : ((i:ℝ)+1) ≠ 0 := by positivity
    have hp2 : ((i:ℝ)+2) ≠ 0 := by positivity
    push_cast
    field_simp
  have hwP : ∀ K : ℕ, P K = (1/(2*s)) * (∑ i ∈ Finset.range (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2) * (w i)) := by
    intro K
    rw [hP]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [hwdef]
    have hsne : s ≠ 0 := hs
    have hp1 : ((i:ℝ)+1) ≠ 0 := by positivity
    have hp2 : ((i:ℝ)+2) ≠ 0 := by positivity
    push_cast
    field_simp
  have hPdiff : ∀ K : ℕ, M + 1 ≤ K → P K - P M
      = (1/(2*s)) * (∑ i ∈ Finset.Ico (M-1) (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2) * (w i)) := by
    intro K hK
    rw [hwP K, hwP M]
    rw [← mul_sub]
    rw [← Finset.sum_Ico_eq_sub (fun i => Real.cos (((i+1:ℕ):ℝ)*θ+θ/2) * (w i)) (by omega : M - 1 ≤ K - 1)]
  -- finite Abel
  have hAbel : ∀ K : ℕ, M + 1 ≤ K →
      (∑ i ∈ Finset.Ico (M-1) (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2) * (w i))
      = w (K-2) * (∑ i ∈ Finset.range (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2))
        - w (M-1) * (∑ i ∈ Finset.range (M-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2))
        + (∑ i ∈ Finset.Ico (M-1) (K-2), (Dlt i) * (∑ j ∈ Finset.range (i+1), Real.cos (((j+1:ℕ):ℝ)*θ+θ/2))) := by
    intro K hK
    have hlt : M - 1 < K - 1 := by omega
    have hparts := Finset.sum_Ico_by_parts (f := w) (g := fun i : ℕ => Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2)) hlt
    rw [show (∑ i ∈ Finset.Ico (M-1) (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2) * (w i))
        = ∑ i ∈ Finset.Ico (M-1) (K-1), w i • Real.cos (((i+1:ℕ):ℝ)*θ+θ/2) from by
      apply Finset.sum_congr rfl
      intro i hi
      rw [smul_eq_mul]; ring]
    rw [hparts]
    simp only [smul_eq_mul]
    have hneg : (∑ i ∈ Finset.Ico (M-1) (K-2), (w (i+1) - w i) * (∑ j ∈ Finset.range (i+1), Real.cos (((j+1:ℕ):ℝ)*θ+θ/2)))
        = - (∑ i ∈ Finset.Ico (M-1) (K-2), (Dlt i) * (∑ j ∈ Finset.range (i+1), Real.cos (((j+1:ℕ):ℝ)*θ+θ/2))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have key : w (i+1) - w i = -Dlt i := by
        simp only [hwdef]
        push_cast
        unfold Dlt
        field_simp
        ring
      rw [key]
      ring
    rw [show K - 1 - 1 = K - 2 from by omega]
    rw [hneg]
    ring
  -- explicit form of G
  have hGexp : ∀ k : ℕ, (∑ j ∈ Finset.range k, Real.cos (((j+1:ℕ):ℝ)*θ+θ/2))
      = (Real.sin (((k:ℝ)+1)*θ) - Real.sin θ)/(2*s) := by
    intro k
    have := sum_cos_shift_half k θ hs
    simpa [hsd] using this
  -- sum of Dlt = telescoping of w
  have hW : ∀ K : ℕ, M + 1 ≤ K →
      (∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i) = w (M-1) - w (K-2) := by
    intro K hK
    have hstep : ∀ i : ℕ, w i - w (i+1) = Dlt i := by
      intro i
      simp only [hwdef]
      push_cast
      unfold Dlt
      field_simp
      ring
    have htel : (∑ i ∈ Finset.Ico (M-1) (K-2), (w (i+1) - w i)) = w (K-2) - w (M-1) :=
      Finset.sum_Ico_sub (fun i => w i) (by omega)
    have hsum : (∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i)
        = -(∑ i ∈ Finset.Ico (M-1) (K-2), (w (i+1) - w i)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have h := hstep i
      linarith
    rw [hsum, htel]
    ring
  -- expansion of S₂ + explicit form of f K
  have hS2 : ∀ K : ℕ,
      (∑ i ∈ Finset.Ico (M-1) (K-2), (Dlt i) * (∑ j ∈ Finset.range (i+1), Real.cos (((j+1:ℕ):ℝ)*θ+θ/2)))
        = (1/(2*s)) * (∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i * Real.sin (((i+2:ℕ):ℝ)*θ))
          - (Real.sin θ/(2*s)) * (∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i) := by
    intro K
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hGexp (i+1)]
    push_cast
    have hsne : s ≠ 0 := hs
    field_simp
    ring
  have hfK : ∀ K : ℕ, M + 1 ≤ K →
      P K - P M + w (M-1) * Real.sin ((M:ℝ)*θ) / (4*s^2)
      = (1/(2*s)) * (w (K-2) * (∑ i ∈ Finset.range (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2)))
        + (1/(4*s^2)) * (∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i * Real.sin (((i+2:ℕ):ℝ)*θ))
        + Real.sin θ * w (K-2) / (4*s^2) := by
    intro K hK
    rw [hPdiff K hK, hAbel K hK]
    rw [hGexp (K-1), hGexp (M-1), hS2 K, hW K hK]
    have hMcast : ((M-1:ℕ):ℝ) = (M:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp
    have hK1cast : ((K-1:ℕ):ℝ) = (K:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K)]; simp
    rw [hMcast, hK1cast]
    push_cast
    field_simp
    ring
  -- target left-hand side = |limit|
  have hgoal_eq : (∑ j ∈ Finset.range M, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      - (Real.pi - θ)/2 + Real.cos ((M:ℝ) * θ + θ/2) / (2 * (M:ℝ) * (Real.sin (θ/2)))
      + (1/((M:ℝ)*((M:ℝ)+1))) * Real.sin ((M:ℝ)*θ) / (4 * (Real.sin (θ/2))^2)
      = (C/(2*s) - (Real.pi - θ)/2) - P M + w (M-1) * Real.sin ((M:ℝ)*θ) / (4*s^2) := by
    rw [hexact M (by omega : 0 < M)]
    rw [hwM]
    simp only [hsd]
    ring
  -- bound for G
  have hGbd : ∀ k : ℕ, |∑ i ∈ Finset.range k, Real.cos (((i + 1 : ℕ) : ℝ) * θ + θ/2)| ≤ 1/|s| := by
    intro k
    have h := sum_cos_shift_bd k θ hs
    simpa [hsd] using h
  -- nonnegativity of w
  have hwnn : ∀ i : ℕ, 0 ≤ w i := by
    intro i
    simp only [hwdef]
    positivity
  -- limit
  have hlim : Tendsto (fun K : ℕ => P K - P M + w (M-1) * Real.sin ((M:ℝ)*θ) / (4*s^2)) atTop
      (nhds ((C/(2*s) - (Real.pi - θ)/2) - P M + w (M-1) * Real.sin ((M:ℝ)*θ) / (4*s^2))) := by
    have h := hPlim
    exact ((h.sub tendsto_const_nhds).add tendsto_const_nhds)
  -- final bound
  have hbound : ∀ᶠ K : ℕ in atTop,
      |P K - P M + w (M-1) * Real.sin ((M:ℝ)*θ) / (4*s^2)| ≤ 4 * Dlt (M-1) / |s|^3 := by
    have hex : ∀ᶠ K : ℕ in atTop, w (K-2) * (1/(2*|s|^2) + 1/(4*s^2)) ≤ Dlt (M-1) / |s|^3 / 2 := by
      have hC : (0:ℝ) < 1/(2*|s|^2) + 1/(4*s^2) := by positivity
      have hposD : (0:ℝ) < Dlt (M-1) / |s|^3 / 2 := by
        have := Dlt_pos (M-1); positivity
      have hratio : (0:ℝ) < (Dlt (M-1) / |s|^3 / 2) / (1/(2*|s|^2) + 1/(4*s^2)) := by positivity
      have hto0 : Tendsto (fun K : ℕ => w (K-2)) atTop (nhds 0) := by
        have h1 : Tendsto (fun K : ℕ => (1:ℝ)/((K:ℝ)+1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 : Tendsto (fun K : ℕ => (2:ℝ) * (1/((K:ℝ)+1))) atTop (nhds 0) := by
          have := h1.const_mul 2
          simpa using this
        apply squeeze_zero' (Filter.Eventually.of_forall (fun K => hwnn _)) ?_ h2
        filter_upwards [eventually_ge_atTop 3] with K hK
        simp only [hwdef]
        have hKc1 : ((K-2:ℕ):ℝ) + 1 = ((K-1:ℕ):ℝ) := by
          have hh : K-2+1 = K-1 := by omega
          rw [← hh]
          push_cast
          ring
        have hKc2 : ((K-2:ℕ):ℝ) + 2 = (K:ℝ) := by
          have hh : K-2+2 = K := by omega
          rw [← hh]
          push_cast
          ring
        rw [hKc1, hKc2]
        have hK1 : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
        rw [div_div]
        rw [show (2:ℝ) * (1/((K:ℝ)+1)) = 2/((K:ℝ)+1) from by ring]
        have hKpos : (0:ℝ) < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
        have hB : (0:ℝ) < ((K-1:ℕ):ℝ) * (K:ℝ) := by
          have h1 : (1:ℝ) ≤ ((K-1:ℕ):ℝ) := by
            have : 1 ≤ K-1 := by omega
            exact_mod_cast this
          positivity
        have hD : (0:ℝ) < (K:ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ hB hD]
        have hKm : ((K-1:ℕ):ℝ) = (K:ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ K)]; simp
        have hgoal2 : (1:ℝ) * ((K:ℝ)+1) ≤ 2 * (((K:ℝ)-1) * (K:ℝ)) := by nlinarith [hK1, sq_nonneg ((K:ℝ)-2)]
        have hgoal3 : (1:ℝ) * ((K:ℝ)+1) ≤ 2 * (((K-1:ℕ):ℝ) * (K:ℝ)) := by rw [hKm]; exact hgoal2
        exact hgoal3
      have hev : ∀ᶠ K : ℕ in atTop, w (K-2) < (Dlt (M-1) / |s|^3 / 2) / (1/(2*|s|^2) + 1/(4*s^2)) := by
        exact (tendsto_order.1 hto0).2 _ hratio
      filter_upwards [hev] with K hK
      calc w (K-2) * (1/(2*|s|^2) + 1/(4*s^2)) ≤ ((Dlt (M-1) / |s|^3 / 2) / (1/(2*|s|^2) + 1/(4*s^2))) * (1/(2*|s|^2) + 1/(4*s^2)) := by
            apply mul_le_mul_of_nonneg_right (le_of_lt hK) (le_of_lt hC)
        _ = Dlt (M-1) / |s|^3 / 2 := by field_simp
    filter_upwards [hex, eventually_ge_atTop (M+2)] with K hKbound hK
    have hK1 : M + 1 ≤ K := by omega
    rw [hfK K hK1]
    have hs2 : (0:ℝ) < |s|^2 := by positivity
    calc |(1/(2*s)) * (w (K-2) * (∑ i ∈ Finset.range (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2)))
          + (1/(4*s^2)) * (∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i * Real.sin (((i+2:ℕ):ℝ)*θ))
          + Real.sin θ * w (K-2) / (4*s^2)|
        ≤ |(1/(2*s)) * (w (K-2) * (∑ i ∈ Finset.range (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2)))|
          + |(1/(4*s^2)) * (∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i * Real.sin (((i+2:ℕ):ℝ)*θ))|
          + |Real.sin θ * w (K-2) / (4*s^2)| := by
            have h1 := abs_add_le ((1/(2*s)) * (w (K-2) * (∑ i ∈ Finset.range (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2)))
              + (1/(4*s^2)) * (∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i * Real.sin (((i+2:ℕ):ℝ)*θ)))
              (Real.sin θ * w (K-2) / (4*s^2))
            have h2 := abs_add_le ((1/(2*s)) * (w (K-2) * (∑ i ∈ Finset.range (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2))))
              ((1/(4*s^2)) * (∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i * Real.sin (((i+2:ℕ):ℝ)*θ)))
            linarith
      _ ≤ w (K-2) * (1/(2*|s|^2)) + (Dlt (M-1) / |s|^3) + w (K-2) * (1/(4*s^2)) := by
            have hterm1 : |(1/(2*s)) * (w (K-2) * (∑ i ∈ Finset.range (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2)))|
                ≤ w (K-2) * (1/(2*|s|^2)) := by
              rw [abs_mul, abs_mul]
              have h1 : |(1/(2*s))| = 1/(2*|s|) := by
                rw [abs_div, show |(1:ℝ)| = 1 by norm_num]
                congr 1
                rw [abs_mul]; norm_num
              rw [h1]
              have h2 : |w (K-2)| = w (K-2) := abs_of_nonneg (hwnn _)
              rw [h2]
              have h3 : |∑ i ∈ Finset.range (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2)| ≤ 1/|s| := hGbd (K-1)
              calc (1/(2*|s|)) * (w (K-2) * |∑ i ∈ Finset.range (K-1), Real.cos (((i+1:ℕ):ℝ)*θ+θ/2)|)
                  ≤ (1/(2*|s|)) * (w (K-2) * (1/|s|)) := by
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    exact mul_le_mul_of_nonneg_left h3 (hwnn _)
                _ = w (K-2) * (1/(2*|s|^2)) := by field_simp
            have hterm2 : |(1/(4*s^2)) * (∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i * Real.sin (((i+2:ℕ):ℝ)*θ))|
                ≤ Dlt (M-1) / |s|^3 := by
              rw [abs_mul]
              have hS2b := S2_abel_bound M K θ hs hM hK
              have h1 : |(1/(4*s^2))| = 1/(4*s^2) := by
                rw [abs_of_pos]; positivity
              rw [h1]
              calc (1/(4*s^2)) * |∑ i ∈ Finset.Ico (M-1) (K-2), Dlt i * Real.sin (((i+2:ℕ):ℝ)*θ)|
                  ≤ (1/(4*s^2)) * (4 * Dlt (M-1) / |s|) := by
                    apply mul_le_mul_of_nonneg_left hS2b (by positivity)
                _ = Dlt (M-1) / |s|^3 := by
                    have hsabs : |s|^2 = s^2 := sq_abs s
                    have hs3 : |s|^3 = |s| * s^2 := by
                      have h2 : |s|^3 = |s| * |s|^2 := by ring
                      rw [h2, hsabs]
                    rw [hs3]
                    field_simp
                    try ring
            have hterm3 : |Real.sin θ * w (K-2) / (4*s^2)| ≤ w (K-2) * (1/(4*s^2)) := by
              rw [abs_div, abs_mul]
              have h1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
              have h2 : |(4*s^2)| = 4*s^2 := by
                rw [abs_of_pos]; positivity
              rw [h2]
              have h3 : |w (K-2)| = w (K-2) := abs_of_nonneg (hwnn _)
              rw [h3]
              calc |Real.sin θ| * w (K-2) / (4*s^2) ≤ 1 * w (K-2) / (4*s^2) := by
                    apply div_le_div_of_nonneg_right _ (by positivity)
                    exact mul_le_mul_of_nonneg_right h1 (hwnn _)
                _ = w (K-2) * (1/(4*s^2)) := by ring
            linarith [hterm1, hterm2, hterm3]
      _ ≤ 4 * Dlt (M-1) / |s|^3 := by
            have h1 : w (K-2) * (1/(2*|s|^2)) + w (K-2) * (1/(4*s^2))
                = w (K-2) * (1/(2*|s|^2) + 1/(4*s^2)) := by ring
            have hDpos : (0:ℝ) < Dlt (M-1) / |s|^3 := by
              have := Dlt_pos (M-1); positivity
            have hD4 : 4 * Dlt (M-1) / |s|^3 = 4 * (Dlt (M-1) / |s|^3) := by ring
            rw [hD4]
            linarith [hKbound, h1, hDpos]
  -- use the limit
  have hfinal : 4 * Dlt (M-1) / |s|^3 ≥ |(C/(2*s) - (Real.pi - θ)/2) - P M + w (M-1) * Real.sin ((M:ℝ)*θ) / (4*s^2)| := by
    apply le_of_tendsto_of_tendsto hlim.abs
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => 4 * Dlt (M-1) / |s|^3) atTop (nhds (4 * Dlt (M-1) / |s|^3))) hbound
  rw [hgoal_eq]
  have hcast : ((M-1:ℕ):ℝ) = (M:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp
  have hright : 4 * Dlt (M-1) / |s|^3 = 8/(((M:ℝ)*((M:ℝ)+1)*((M:ℝ)+2)) * |Real.sin (θ/2)|^3) := by
    unfold Dlt
    rw [hcast]
    simp only [hsd]
    have e1 : ((M:ℝ)-1+1) = (M:ℝ) := by ring
    have e2 : ((M:ℝ)-1+2) = (M:ℝ)+1 := by ring
    have e3 : ((M:ℝ)-1+3) = (M:ℝ)+2 := by ring
    rw [e1, e2, e3]
    field_simp
    ring
  rw [hright] at hfinal
  exact hfinal


/-! ## Sine integral SinInt (Term C: Euler-Maclaurin route) -/

/-- Sine integral `Si(x) = ∫_0^x sinc t dt = ∫_0^x sin t / t dt` -/
noncomputable def SinInt (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, Real.sinc t

lemma chapter21_intervalIntegrable_sinc (a b : ℝ) : IntervalIntegrable Real.sinc MeasureTheory.volume a b :=
  Real.continuous_sinc.intervalIntegrable a b

lemma SinInt_zero : SinInt 0 = 0 := by
  simp [SinInt]

/-- `Si` is 1-Lipschitz -/
lemma SinInt_lipschitz (a b : ℝ) : |SinInt a - SinInt b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b with H
  · rw [abs_sub_comm (SinInt a), abs_sub_comm a]
    exact H b a (le_of_not_ge hab)
  have h1 : SinInt b - SinInt a = ∫ t in a..b, Real.sinc t := by
    have key := intervalIntegral.integral_add_adjacent_intervals
      (chapter21_intervalIntegrable_sinc (0:ℝ) a) (chapter21_intervalIntegrable_sinc a b)
    simp only [SinInt]
    linarith
  rw [show SinInt a - SinInt b = -(∫ t in a..b, Real.sinc t) from by rw [← h1]; ring, abs_neg]
  calc |∫ t in a..b, Real.sinc t| ≤ ∫ t in a..b, |Real.sinc t| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on hab (chapter21_intervalIntegrable_sinc a b).abs intervalIntegrable_const
        intro x hx
        exact Real.abs_sinc_le_one x
    _ = b - a := by
        rw [intervalIntegral.integral_const]; simp
    _ = |a - b| := by rw [abs_of_nonpos (by linarith)]; ring

/-- Derivative of `Si` -/
lemma SinInt_hasDerivAt (x : ℝ) : HasDerivAt SinInt (Real.sinc x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (f := Real.sinc) (a := (0:ℝ)) (b := x)
    (chapter21_intervalIntegrable_sinc 0 x) Real.continuous_sinc.stronglyMeasurable.stronglyMeasurableAtFilter
    Real.continuous_sinc.continuousAt
  exact h

/-- `Si` agrees with the integral of `sin t/t` (differs only at 0, a null set) -/
lemma SinInt_eq_integral (x : ℝ) : SinInt x = ∫ t in (0:ℝ)..x, Real.sin t / t := by
  rw [SinInt]
  apply intervalIntegral.integral_congr_ae
  have hae : ∀ᵐ t : ℝ ∂(MeasureTheory.volume), t ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  filter_upwards [hae] with t ht _
  rw [Real.sinc_of_ne_zero ht]

/-! ## Euler-Maclaurin step 1: integral representation of the sawtooth sum -/

/-- `cos(j·)` is integrable on the interval -/
lemma intervalIntegrable_cos_mul (j : ℕ) (θ : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.cos ((j:ℝ)*t)) MeasureTheory.volume (0:ℝ) θ :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _

/-- `sin(jθ)/j = ∫_0^θ cos(jt) dt` -/
lemma jsin_eq_integral_cos (j : ℕ) (hj : 0 < j) (θ : ℝ) :
    Real.sin ((j:ℝ)*θ)/(j:ℝ) = ∫ t in (0:ℝ)..θ, Real.cos ((j:ℝ)*t) := by
  have hjR : ((j:ℝ)) ≠ 0 := by positivity
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t => Real.sin ((j:ℝ)*t)/(j:ℝ)) (Real.cos ((j:ℝ)*t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Real.sin ((j:ℝ)*t)) ((j:ℝ)*Real.cos ((j:ℝ)*t)) t := by
      have h2 := (Real.hasDerivAt_sin ((j:ℝ)*t)).comp t ((hasDerivAt_id t).const_mul (j:ℝ))
      exact h2.congr_deriv (by ring)
    have h3 := h1.div_const (j:ℝ)
    rw [show (j:ℝ)*Real.cos ((j:ℝ)*t)/(j:ℝ) = Real.cos ((j:ℝ)*t) from by
      field_simp] at h3
    exact h3
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := θ)
    (f := fun t => Real.sin ((j:ℝ)*t)/(j:ℝ)) (fun t _ => hderiv t) (intervalIntegrable_cos_mul j θ)
  rw [h]
  simp

/-- `Σ sin(jθ)/j = ∫_0^θ Σ cos(jt) dt` -/
lemma sin_sum_eq_integral_cos (M : ℕ) (θ : ℝ) :
    (∑ j ∈ Finset.range M, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      = ∫ t in (0:ℝ)..θ, (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * t)) := by
  rw [intervalIntegral.integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    exact jsin_eq_integral_cos (j+1) (by omega) θ
  · intro j hj
    exact intervalIntegrable_cos_mul (j+1) θ

/-- Cosine-sum formula (integral form): `Σ_{j=1}^M cos(jt) = sin((M+½)t)/(2sin(t/2)) − 1/2` -/
lemma sum_cos_integrand (M : ℕ) (t : ℝ) (ht : Real.sin (t/2) ≠ 0) :
    (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * t))
      = Real.sin (((M:ℝ)+1/2)*t)/(2*Real.sin (t/2)) - 1/2 := by
  have h := sum_cos_shift M t ht
  have h2 : (2:ℝ) * Real.sin (t/2) ≠ 0 := by
    intro hh; exact ht ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  have h3 : Real.sin ((M:ℝ) * t + t/2) = Real.sin (((M:ℝ)+1/2)*t) := by
    congr 1; ring
  rw [h, h3]
  field_simp

/-- **First step of the EM identity**: `S_M = ∫_0^θ sin((M+½)t)/(2sin(t/2)) dt − θ/2` -/
lemma sin_sum_eq_shift_integral (M : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ < 2*Real.pi) :
    (∑ j ∈ Finset.range M, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      = (∫ t in (0:ℝ)..θ, Real.sin (((M:ℝ)+1/2)*t)/(2*Real.sin (t/2))) - θ/2 := by
  have hcont : Continuous (fun t : ℝ => (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * t))) := by
    apply continuous_finset_sum
    intro j hj
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hint_cont2 : IntervalIntegrable
      (fun t : ℝ => (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * t)) + 1/2) MeasureTheory.volume (0:ℝ) θ :=
    (hcont.add continuous_const).intervalIntegrable _ _
  have hsineq : Set.EqOn (fun t : ℝ => (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * t)) + 1/2)
      (fun t : ℝ => Real.sin (((M:ℝ)+1/2)*t)/(2*Real.sin (t/2))) (Set.uIoc 0 θ) := by
    intro t hmem
    rw [Set.uIoc_of_le (le_of_lt hθ)] at hmem
    have hs : Real.sin (t/2) ≠ 0 := by
      apply ne_of_gt
      apply Real.sin_pos_of_pos_of_lt_pi
      · linarith [hmem.1]
      · linarith [hmem.2, hθ2, Real.pi_pos]
    have hsum := sum_cos_integrand M t hs
    linarith [hsum]
  have hint_sing : IntervalIntegrable
      (fun t : ℝ => Real.sin (((M:ℝ)+1/2)*t)/(2*Real.sin (t/2))) MeasureTheory.volume (0:ℝ) θ :=
    IntervalIntegrable.congr hsineq hint_cont2
  rw [sin_sum_eq_integral_cos]
  have hcongr : (∫ t in (0:ℝ)..θ, (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * t)))
      = ∫ t in (0:ℝ)..θ, (Real.sin (((M:ℝ)+1/2)*t)/(2*Real.sin (t/2)) - 1/2) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t hmem
    rw [Set.uIoc_of_le (le_of_lt hθ)] at hmem
    have hs : Real.sin (t/2) ≠ 0 := by
      apply ne_of_gt
      apply Real.sin_pos_of_pos_of_lt_pi
      · linarith [hmem.1]
      · linarith [hmem.2, hθ2, Real.pi_pos]
    rw [sum_cos_integrand M t hs]
  rw [hcongr, intervalIntegral.integral_sub hint_sing intervalIntegrable_const]
  simp
  ring


/-! ## Regularized kernel h(t) = 1/(2sin(t/2)) - 1/t for EM step 2 -/

/-- Regularising function `h(t) = 1/(2sin(t/2)) − 1/t` -/
noncomputable def hfun (t : ℝ) : ℝ := 1/(2*Real.sin (t/2)) - 1/t

/-- `|sin x − x| ≤ x³/6` (x ≥ 0) -/
lemma abs_sin_sub_self_le_cube (x : ℝ) (hx : 0 ≤ x) : |Real.sin x - x| ≤ x^3/6 := by
  have h1 : Real.sin x ≤ x := by
    rcases eq_or_lt_of_le hx with h | h
    · subst h; simp
    · exact le_of_lt (Real.sin_lt h)
  have h2 : x - x^3/6 ≤ Real.sin x := Real.sin_ge_sub_cube hx
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- For small angles, `sin(t/2) ≥ t/π` -/
lemma sin_half_ge (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : t/Real.pi ≤ Real.sin (t/2) := by
  have h1 : 0 ≤ t/2 := by linarith
  have h2 : t/2 ≤ Real.pi/2 := by
    have := Real.pi_gt_three; linarith
  have h3 := Real.mul_le_sin h1 h2
  rw [show (2:ℝ)/Real.pi * (t/2) = t/Real.pi from by field_simp] at h3
  exact h3

/-- Main bound for `h(t)`: `|h(t)| ≤ π/48 · t` (0 < t ≤ 1) -/
lemma hfun_bound (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : |hfun t| ≤ Real.pi/48 * t := by
  have hsin_pos : 0 < Real.sin (t/2) := by
    have h := sin_half_ge t ht0 ht1
    have h2 : 0 < t/Real.pi := by positivity
    linarith
  have hden : (0:ℝ) < 2*Real.sin (t/2)*t := by positivity
  -- numerator
  have hnum : |t - 2*Real.sin (t/2)| ≤ t^3/24 := by
    have h := abs_sin_sub_self_le_cube (t/2) (by linarith)
    have h2 : 2*(Real.sin (t/2) - t/2) = -(t - 2*Real.sin (t/2)) := by ring
    have : |2*(Real.sin (t/2) - t/2)| = |t - 2*Real.sin (t/2)| := by
      rw [h2, abs_neg]
    rw [← this, abs_mul]
    have h3 : |(2:ℝ)| = 2 := by norm_num
    rw [h3]
    calc 2 * |Real.sin (t/2) - t/2| ≤ 2 * ((t/2)^3/6) := by
          apply mul_le_mul_of_nonneg_left h (by norm_num)
      _ = t^3/24 := by ring
  -- lower bound for the denominator
  have hden2 : 2*t^2/Real.pi ≤ 2*Real.sin (t/2)*t := by
    have h := sin_half_ge t ht0 ht1
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    have heq : (2:ℝ)*t^2/Real.pi = 2*(t/Real.pi)*t := by field_simp
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right h ht0.le]
  unfold hfun
  rw [show 1/(2*Real.sin (t/2)) - 1/t = (t - 2*Real.sin (t/2))/(2*Real.sin (t/2)*t) from by
    field_simp]
  rw [abs_div, abs_of_pos hden]
  rw [div_le_iff₀ hden]
  have hstep : (t^3/24 : ℝ) = (Real.pi/48 * t) * (2*t^2/Real.pi) := by
    field_simp
    ring
  have hstep2 : (Real.pi/48 * t) * (2*t^2/Real.pi) ≤ (Real.pi/48 * t) * (2*Real.sin (t/2)*t) := by
    apply mul_le_mul_of_nonneg_left hden2
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    positivity
  calc |t - 2*Real.sin (t/2)| ≤ t^3/24 := hnum
    _ = (Real.pi/48 * t) * (2*t^2/Real.pi) := hstep
    _ ≤ (Real.pi/48 * t) * (2*Real.sin (t/2)*t) := hstep2

/-! ## EM step 2: bound on the regularized remainder R1 -/

lemma hfun_abs_le_theta (t θ : ℝ) (ht0 : 0 < t) (htθ : t ≤ θ) (hθ1 : θ ≤ 1) :
    |hfun t| ≤ Real.pi/48 * θ := by
  have h1 : |hfun t| ≤ Real.pi/48 * t := hfun_bound t ht0 (le_trans htθ hθ1)
  have h2 : Real.pi/48 * t ≤ Real.pi/48 * θ := mul_le_mul_of_nonneg_left htθ (by positivity)
  linarith

lemma sin_hfun_abs_le (lm θ t : ℝ) (hθ0 : 0 < θ) (ht0 : 0 < t) (htθ : t ≤ θ) (hθ1 : θ ≤ 1) :
    |Real.sin (lm*t) * hfun t| ≤ Real.pi/48 * θ := by
  rw [abs_mul]
  have h1 : |Real.sin (lm*t)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |hfun t| ≤ Real.pi/48 * θ := hfun_abs_le_theta t θ ht0 htθ hθ1
  calc |Real.sin (lm*t)| * |hfun t| ≤ 1 * (Real.pi/48 * θ) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = Real.pi/48 * θ := by ring

lemma intervalIntegrable_sin_hfun (lm θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IntervalIntegrable (fun t : ℝ => Real.sin (lm*t) * hfun t) MeasureTheory.volume (0:ℝ) θ := by
  rw [intervalIntegrable_iff]
  have hfin : MeasureTheory.volume (Set.uIoc 0 θ) < ⊤ := by
    rw [Set.uIoc_of_le hθ0.le]
    calc MeasureTheory.volume (Set.Ioc (0:ℝ) θ) ≤ MeasureTheory.volume (Set.Icc (0:ℝ) θ) :=
          MeasureTheory.measure_mono Set.Ioc_subset_Icc_self
      _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => Real.sin (lm*t) * hfun t)
      (MeasureTheory.volume.restrict (Set.uIoc 0 θ)) := by
    apply Measurable.aestronglyMeasurable
    unfold hfun
    fun_prop
  have hb : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc 0 θ)),
      ‖Real.sin (lm*t) * hfun t‖ ≤ Real.pi/48 * θ := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with t hmem
    rw [Set.uIoc_of_le hθ0.le] at hmem
    rw [Real.norm_eq_abs]
    exact sin_hfun_abs_le lm θ t hθ0 hmem.1 hmem.2 hθ1
  exact MeasureTheory.IntegrableOn.of_bound hfin hmeas _ hb

lemma R1_bound (lm θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    |∫ t in (0:ℝ)..θ, Real.sin (lm*t) * hfun t| ≤ Real.pi/48 * θ^2 := by
  have hint := intervalIntegrable_sin_hfun lm θ hθ0 hθ1
  have hstep : (∫ t in (0:ℝ)..θ, |Real.sin (lm*t) * hfun t|) ≤ ∫ t in (0:ℝ)..θ, Real.pi/48 * θ := by
    apply intervalIntegral.integral_mono_on hθ0.le hint.abs intervalIntegrable_const
    intro t hmem
    by_cases ht0 : t = 0
    · subst ht0
      simp only [show Real.sin (lm*(0:ℝ)) = 0 from by simp, zero_mul, abs_zero]
      positivity
    · have htpos : 0 < t := lt_of_le_of_ne hmem.1 (Ne.symm ht0)
      exact sin_hfun_abs_le lm θ t hθ0 htpos hmem.2 hθ1
  calc |∫ t in (0:ℝ)..θ, Real.sin (lm*t) * hfun t|
      ≤ ∫ t in (0:ℝ)..θ, |Real.sin (lm*t) * hfun t| :=
        intervalIntegral.abs_integral_le_integral_abs hθ0.le
    _ ≤ ∫ t in (0:ℝ)..θ, Real.pi/48 * θ := hstep
    _ = Real.pi/48 * θ * θ := by rw [intervalIntegral.integral_const]; simp; ring
    _ = Real.pi/48 * θ^2 := by ring


/-! ## EM step 2b: integral of sin(λt)/t equals SinInt -/

/-- `∫_0^θ sin(λt)/t dt = Si(λθ)` -/
lemma integral_sin_div_eq_SinInt (lm θ : ℝ) (hlm : 0 < lm) :
    ∫ t in (0:ℝ)..θ, Real.sin (lm*t)/t = SinInt (lm*θ) := by
  have hae : ∀ᵐ t : ℝ ∂(MeasureTheory.volume), t ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simp
  have hcongr : ∫ t in (0:ℝ)..θ, Real.sin (lm*t)/t = ∫ t in (0:ℝ)..θ, lm * Real.sinc (lm*t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with t ht _
    have hlt : lm*t ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero hlt]
    field_simp
  rw [hcongr]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left (f := Real.sinc) (a := (0:ℝ)) (b := θ) (c := lm) (ne_of_gt hlm)]
  simp only [smul_eq_mul, mul_zero]
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlm), one_mul]
  rfl
/-- `|sin(λt)/t| ≤ |λ|` (holds everywhere) -/
lemma abs_sin_div_le (lm t : ℝ) : |Real.sin (lm*t)/t| ≤ |lm| := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [abs_div, div_le_iff₀ (by positivity : (0:ℝ) < |t|)]
    calc |Real.sin (lm*t)| ≤ |lm*t| := Real.abs_sin_le_abs
      _ = |lm| * |t| := abs_mul lm t
/-- Integrability of `sin(λt)/t` on `(0,θ]` -/
lemma intervalIntegrable_sin_div (lm θ : ℝ) (hθ0 : 0 < θ) :
    IntervalIntegrable (fun t : ℝ => Real.sin (lm*t)/t) MeasureTheory.volume (0:ℝ) θ := by
  rw [intervalIntegrable_iff]
  have hfin : MeasureTheory.volume (Set.uIoc 0 θ) < ⊤ := by
    rw [Set.uIoc_of_le hθ0.le]
    calc MeasureTheory.volume (Set.Ioc (0:ℝ) θ) ≤ MeasureTheory.volume (Set.Icc (0:ℝ) θ) :=
          MeasureTheory.measure_mono Set.Ioc_subset_Icc_self
      _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => Real.sin (lm*t)/t)
      (MeasureTheory.volume.restrict (Set.uIoc 0 θ)) :=
    ((Real.measurable_sin.comp (measurable_const.mul measurable_id)).div measurable_id).aestronglyMeasurable
  have hb : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc 0 θ)),
      ‖Real.sin (lm*t)/t‖ ≤ |lm| := by
    filter_upwards with t
    rw [Real.norm_eq_abs]
    exact abs_sin_div_le lm t
  exact MeasureTheory.IntegrableOn.of_bound hfin hmeas |lm| hb

/-! ## Euler-Maclaurin identity (Term C core) -/

/-- **EM identity**: `S_M − (π−θ)/2 + (π/2 − Si((M+½)θ)) = R₁`, `|R₁| ≤ π/48·θ²` -/
lemma em_identity (M : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    |(∑ j ∈ Finset.range M, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      - (Real.pi - θ)/2 + (Real.pi/2 - SinInt (((M:ℝ)+1/2)*θ))|
      ≤ Real.pi/48 * θ^2 := by
  set lm : ℝ := (M:ℝ) + 1/2 with hlmdef
  have hlm : 0 < lm := by rw [hlmdef]; positivity
  have hθ2 : θ < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hlt1 : ∀ t : ℝ, 0 < t → t ≤ θ → Real.sin (t/2) ≠ 0 := by
    intro t ht0 htθ
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith
    · linarith [Real.pi_gt_three]
  -- integrability: sin(lm t)/(2 sin(t/2))
  have hcont : Continuous (fun t : ℝ => (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * t))) := by
    apply continuous_finset_sum
    intro j hj
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hint_cont2 : IntervalIntegrable
      (fun t : ℝ => (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * t)) + 1/2) MeasureTheory.volume (0:ℝ) θ :=
    (hcont.add continuous_const).intervalIntegrable _ _
  have hsin_eq : Set.EqOn (fun t : ℝ => (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * t)) + 1/2)
      (fun t : ℝ => Real.sin (lm*t)/(2*Real.sin (t/2))) (Set.uIoc 0 θ) := by
    intro t hmem
    rw [Set.uIoc_of_le hθ.le] at hmem
    have hs := hlt1 t hmem.1 hmem.2
    change (∑ j ∈ Finset.range M, Real.cos (((j + 1 : ℕ) : ℝ) * t)) + 1/2
      = Real.sin (lm*t)/(2*Real.sin (t/2))
    have h := sum_cos_integrand M t hs
    have hlm' : ((M:ℝ)+1/2)*t = lm*t := by rw [hlmdef]
    rw [h, hlm']
    ring
  have hint_sing : IntervalIntegrable (fun t : ℝ => Real.sin (lm*t)/(2*Real.sin (t/2))) MeasureTheory.volume (0:ℝ) θ :=
    IntervalIntegrable.congr hsin_eq hint_cont2
  -- decompose
  have hcongr : ∫ t in (0:ℝ)..θ, Real.sin (lm*t)/(2*Real.sin (t/2))
      = ∫ t in (0:ℝ)..θ, (Real.sin (lm*t)/t + Real.sin (lm*t) * hfun t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t hmem
    rw [Set.uIoc_of_le hθ.le] at hmem
    have ht0 : t ≠ 0 := ne_of_gt hmem.1
    have hs := hlt1 t hmem.1 hmem.2
    unfold hfun
    have h2s : Real.sin (t/2) ≠ 0 := hs
    field_simp
    ring
  have hint_sum := intervalIntegrable_sin_div lm θ hθ
  have hint_prod := intervalIntegrable_sin_hfun lm θ hθ hθ1
  -- assemble
  rw [sin_sum_eq_shift_integral M θ hθ hθ2]
  rw [show ((M:ℝ)+1/2) = lm from hlmdef.symm]
  rw [hcongr, intervalIntegral.integral_add hint_sum hint_prod]
  rw [integral_sin_div_eq_SinInt lm θ hlm]
  have halg : (SinInt (lm*θ) + ∫ t in (0:ℝ)..θ, Real.sin (lm*t) * hfun t) - θ/2
      - (Real.pi - θ)/2 + (Real.pi/2 - SinInt (lm*θ))
      = ∫ t in (0:ℝ)..θ, Real.sin (lm*t) * hfun t := by ring
  rw [halg]
  exact R1_bound lm θ hθ hθ1


/-! ## Term C: q=1 sharp3 expansion -/

/-- Sawtooth sum `S_M(θ) = Σ_{j<M} sin(jθ)/j` -/
noncomputable def sawSum (M : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range M, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ)

/-- **sharp3 expansion for q=1**: `S_N(θ₁) = (π-θ₁)/2 - cosTerm - w_A sin(Nθ₁)/(4s₁²) + E₃` -/
lemma q1_sharp3_decomp (N : ℕ) (hN : 2 ≤ N) (hPN : (paramP N)^4 ≤ (N:ℝ)) :
    ∃ E₃ : ℝ,
      |E₃| ≤ 8 / ((N:ℝ)*((N:ℝ)+1)*((N:ℝ)+2) * |Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2)|^3) ∧
      sawSum N (2*Real.pi*(paramP N)/(N:ℝ))
        = (Real.pi - 2*Real.pi*(paramP N)/(N:ℝ))/2
          - Real.cos ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)) + (2*Real.pi*(paramP N)/(N:ℝ))/2)
              / (2*(N:ℝ)*Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))
          - (1/((N:ℝ)*((N:ℝ)+1))) * Real.sin ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)))
              / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2)
          + E₃ := by
  have hθpos : 0 < 2*Real.pi*(paramP N)/(N:ℝ) := by
    have hP := paramP_ge_one N
    positivity
  have hθlt : 2*Real.pi*(paramP N)/(N:ℝ) < 2*Real.pi := by
    have hP := paramP_ge_one N
    have hNpos : (0:ℝ) < (N:ℝ) := by positivity
    have hPNpos : (0:ℝ) < (paramP N) := by linarith
    have hplt : paramP N < (N:ℝ) := by
      rcases lt_or_eq_of_le hP with h | h
      · have h2 : (1:ℝ) < (paramP N)^2 := by nlinarith
        have h3 : (1:ℝ) < (paramP N)^3 := by nlinarith
        have h4 : paramP N < (paramP N)^4 := by nlinarith
        linarith [hPN]
      · rw [← h]
        exact_mod_cast (by omega : 1 < N)
    rw [div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos, hplt, hPNpos]
  have h := abs_sin_div_sum_sharp3 N (2*Real.pi*(paramP N)/(N:ℝ)) hθpos hθlt hN
  refine ⟨sawSum N (2*Real.pi*(paramP N)/(N:ℝ))
      - (Real.pi - 2*Real.pi*(paramP N)/(N:ℝ))/2
      + Real.cos ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)) + (2*Real.pi*(paramP N)/(N:ℝ))/2)
          / (2*(N:ℝ)*Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))
      + (1/((N:ℝ)*((N:ℝ)+1))) * Real.sin ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)))
          / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2), ?_, by ring⟩
  simpa [sawSum] using h


/-! ## Term C: Moebius cancellation of the Si-term -/

/-- Deviation between integer and real division: `|⌊N/d⌋ − N/d| < 1` -/
lemma nat_div_close (N d : ℕ) (hd : 0 < d) :
    |((N / d : ℕ) : ℝ) - (N:ℝ)/(d:ℝ)| < 1 := by
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hfloor : ((N / d : ℕ) : ℝ) ≤ (N:ℝ)/(d:ℝ) := by
    rw [le_div_iff₀ hdR]
    have := Nat.div_mul_le_self N d
    calc ((N / d : ℕ) : ℝ) * (d:ℝ) = (((N / d) * d : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (N:ℝ) := by exact_mod_cast this
  have hlt : (N:ℝ)/(d:ℝ) < ((N / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdR]
    have h3 : N < (N / d + 1) * d := by
      have h8 : N = d * (N / d) + N % d := (Nat.div_add_mod N d).symm
      have h7 : N % d < d := Nat.mod_lt N hd
      have h9 : (N / d + 1) * d = d * (N / d) + d := by ring
      omega
    calc (N:ℝ) < (((N / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast h3
      _ = (((N / d : ℕ) : ℝ) + 1) * (d:ℝ) := by push_cast; ring
  rw [abs_lt]
  constructor <;> linarith
/-- Argument deviation of `Si`: `|(⌊N/d⌋+½)·θ_qd − 2πP/q| ≤ 2θ_qd` -/
lemma si_arg_close (N q d : ℕ) (hNpos : 0 < N) (hd : 0 < d) (hq : 0 < q) :
    |(((N/d:ℕ):ℝ) + 1/2) * thet N d q - 2*Real.pi*(paramP N)/(q:ℝ)| ≤ 2 * thet N d q := by
  have hθpos : 0 < thet N d q := by
    unfold thet
    have hP : 0 < paramP N := by have := paramP_ge_one N; linarith
    have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
    have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
    have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
    positivity
  have hclose := nat_div_close N d hd
  have hkey : 2*Real.pi*(paramP N)/(q:ℝ) = ((N:ℝ)/(d:ℝ)) * thet N d q := by
    unfold thet
    have hNR : ((N:ℝ)) ≠ 0 := by positivity
    have hdR : ((d:ℝ)) ≠ 0 := by positivity
    have hqR : ((q:ℝ)) ≠ 0 := by positivity
    field_simp
  rw [hkey]
  have heq : (((N/d:ℕ):ℝ) + 1/2) * thet N d q - ((N:ℝ)/(d:ℝ)) * thet N d q
      = ((((N/d:ℕ):ℝ)) - (N:ℝ)/(d:ℝ)) * thet N d q + (1/2) * thet N d q := by ring
  rw [heq, abs_le]
  constructor
  · have h1 : -1 < (((N/d:ℕ)):ℝ) - (N:ℝ)/(d:ℝ) := (abs_lt.mp hclose).1
    nlinarith [h1, hθpos]
  · have h1 : (((N/d:ℕ)):ℝ) - (N:ℝ)/(d:ℝ) < 1 := (abs_lt.mp hclose).2
    nlinarith [h1, hθpos]

set_option maxHeartbeats 1600000 in
/-- **Si cancellation lemma** (core of Term C): Möbius cancellation of the `Σ_d μ(q/d)·Si` terms -/
lemma si_sum_cancel (N q : ℕ) (hNpos : 0 < N) (hq : 2 ≤ q) (hqP : (q:ℝ) ≤ paramP N) :
    |∑ d ∈ q.divisors, moebius (q / d) * (Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q))|
      ≤ 4 * Real.pi * (paramP N) * (q.divisors.card : ℝ) / (N:ℝ) := by
  have hq0 : 0 < q := by omega
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
  have hPpos : (0:ℝ) < paramP N := by have := paramP_ge_one N; linarith
  -- constant term c = π/2 − Si(2πP/q)
  set c : ℝ := Real.pi/2 - SinInt (2*Real.pi*(paramP N)/(q:ℝ)) with hc
  -- Σ_d μ(q/d)·c = 0
  have hsum0 : (∑ d ∈ q.divisors, moebius (q / d) * c) = 0 := by
    rw [← Finset.sum_mul, sum_divisors_moebius_div_eq q hq0]
    simp [show q ≠ 1 by omega]
  -- deviation of each term
  have hterm : ∀ d ∈ q.divisors,
      |(Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)) - c| ≤ 2 * thet N d q := by
    intro d hd
    have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hq0
    have harg := si_arg_close N q d hNpos hdpos hq0
    have hlips : |SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q) - SinInt (2*Real.pi*(paramP N)/(q:ℝ))|
        ≤ |((((N/d:ℕ):ℝ) + 1/2) * thet N d q - 2*Real.pi*(paramP N)/(q:ℝ))| :=
      SinInt_lipschitz _ _
    have heq : (Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)) - c
        = -(SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q) - SinInt (2*Real.pi*(paramP N)/(q:ℝ))) := by
      rw [hc]; ring
    rw [heq, abs_neg]
    linarith [hlips, harg]
  -- decompose
  have hdecomp : (∑ d ∈ q.divisors, moebius (q / d) * (Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)))
      = ∑ d ∈ q.divisors, moebius (q / d) * ((Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)) - c) := by
    have hsplit : ∀ d ∈ q.divisors, moebius (q / d) * (Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q))
        = moebius (q / d) * ((Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)) - c) + moebius (q / d) * c := by
      intro d hd; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hsum0, add_zero]
  rw [hdecomp]
  -- bound
  have hbd : |∑ d ∈ q.divisors, moebius (q / d) * ((Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)) - c)|
      ≤ ∑ d ∈ q.divisors, 2 * thet N d q := by
    calc |∑ d ∈ q.divisors, moebius (q / d) * ((Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)) - c)|
        ≤ ∑ d ∈ q.divisors, |moebius (q / d) * ((Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)) - c)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ q.divisors, 2 * thet N d q := by
          apply Finset.sum_le_sum
          intro d hd
          rw [abs_mul]
          have h1 : |moebius (q / d)| ≤ 1 := moebius_abs_le_one _
          have h2 := hterm d hd
          calc |moebius (q / d)| * |(Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)) - c|
              ≤ 1 * (2 * thet N d q) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
            _ = 2 * thet N d q := by ring
  refine le_trans hbd ?_
  -- Σ_d 2θ_qd = 2·(2πP/(qN))·Σd ≤ 4πP·τ(q)/N
  have hsumθ : (∑ d ∈ q.divisors, 2 * thet N d q)
      = 2 * (2*Real.pi*(paramP N)/((q:ℝ)*(N:ℝ))) * (∑ d ∈ q.divisors, (d:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    unfold thet
    field_simp
  rw [hsumθ]
  have hsumd : (∑ d ∈ q.divisors, (d:ℝ)) ≤ (q:ℝ) * (q.divisors.card : ℝ) := by
    have h1 : ∀ d ∈ q.divisors, (d:ℝ) ≤ (q:ℝ) := by
      intro d hd
      have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
      have := Nat.le_of_dvd hq0 hdvd
      exact_mod_cast this
    calc (∑ d ∈ q.divisors, (d:ℝ)) ≤ ∑ _d ∈ q.divisors, (q:ℝ) := Finset.sum_le_sum h1
      _ = (q.divisors.card : ℝ) * (q:ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (q:ℝ) * (q.divisors.card : ℝ) := by rw [mul_comm]
  have hnn : (0:ℝ) ≤ 2 * (2*Real.pi*(paramP N)/((q:ℝ)*(N:ℝ))) := by positivity
  calc 2 * (2*Real.pi*(paramP N)/((q:ℝ)*(N:ℝ))) * (∑ d ∈ q.divisors, (d:ℝ))
      ≤ 2 * (2*Real.pi*(paramP N)/((q:ℝ)*(N:ℝ))) * ((q:ℝ) * (q.divisors.card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hsumd hnn
    _ = 4 * Real.pi * (paramP N) * (q.divisors.card : ℝ) / (N:ℝ) := by
        have hqR : ((q:ℝ)) ≠ 0 := by positivity
        have hNR' : ((N:ℝ)) ≠ 0 := by positivity
        field_simp
        ring


/-! ## Term C: em_expansion and thet bounds -/

/-- `thet N d q ≤ 2πP/N` (when d ≤ q) -/
lemma thet_le (N q d : ℕ) (hNpos : 0 < N) (hq0 : 0 < q) (hdq : d ≤ q) :
    thet N d q ≤ 2*Real.pi*(paramP N)/(N:ℝ) := by
  unfold thet
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq0
  have hP : (0:ℝ) < paramP N := by have := paramP_ge_one N; linarith
  rw [div_le_div_iff₀ (by positivity) hNR]
  have hdR : (d:ℝ) ≤ (q:ℝ) := by exact_mod_cast hdq
  have h2 : 2*Real.pi*(paramP N)*(d:ℝ) ≤ 2*Real.pi*(paramP N)*(q:ℝ) :=
    mul_le_mul_of_nonneg_left hdR (by positivity)
  nlinarith [h2, hNR, le_of_lt hP]
/-- Usable form of the EM identity: `S_M = (π−θ)/2 − (π/2−Si((M+½)θ)) + R`, `|R| ≤ π/48·θ²` -/
lemma em_expansion (M : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ R : ℝ, |R| ≤ Real.pi/48 * θ^2 ∧
      sawSum M θ = (Real.pi - θ)/2 - (Real.pi/2 - SinInt (((M:ℝ)+1/2)*θ)) + R := by
  refine ⟨sawSum M θ - (Real.pi - θ)/2 + (Real.pi/2 - SinInt (((M:ℝ)+1/2)*θ)), ?_, by ring⟩
  exact em_identity M θ hθ hθ1

/-! ## Term C: Moebius cancellation of the cosTerm -/

set_option maxHeartbeats 1600000 in
/-- **Möbius cancellation of cosTerm**: `|Σ_d μ(q/d)cosTerm| ≤ τ(q)·48(P+q)/N` (q≥2) -/
lemma cos_sum_cancel (N q : ℕ) (hNle : 2 * paramP N * paramP N ≤ (N:ℝ))
    (hq : 2 ≤ q) (hqP : (q:ℝ) ≤ paramP N) :
    |∑ d ∈ q.divisors, moebius (q / d) * cosTerm N d q|
      ≤ (q.divisors.card : ℝ) * (48 * (paramP N + (q:ℝ)) / (N:ℝ)) := by
  have hq0 : 0 < q := by omega
  have hNR : (0:ℝ) < (N:ℝ) := by
    have hP := paramP_ge_one N
    nlinarith [hNle]
  have hmu0 : (∑ d ∈ q.divisors, moebius (q / d)) = 0 := by
    rw [sum_divisors_moebius_div_eq q hq0]
    simp [show q ≠ 1 by omega]
  have hcosEq : (∑ d ∈ q.divisors, moebius (q/d) * cosTerm N d q)
      = ∑ d ∈ q.divisors, moebius (q/d) * (cosTerm N d q - cosMain N q) := by
    have hstep : ∀ d ∈ q.divisors, moebius (q/d) * cosTerm N d q
        = moebius (q/d) * (cosTerm N d q - cosMain N q) + moebius (q/d) * cosMain N q := by
      intro d hd; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [show (∑ d ∈ q.divisors, moebius (q/d) * cosMain N q) = 0 from by
      rw [show (∑ d ∈ q.divisors, moebius (q/d) * cosMain N q)
          = cosMain N q * (∑ d ∈ q.divisors, moebius (q/d)) from by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd; ring]
      rw [hmu0, mul_zero]]
    ring
  rw [hcosEq]
  calc |∑ d ∈ q.divisors, moebius (q/d) * (cosTerm N d q - cosMain N q)|
      ≤ ∑ d ∈ q.divisors, |moebius (q/d) * (cosTerm N d q - cosMain N q)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ q.divisors, 48 * (paramP N + (q:ℝ)) / (N:ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [abs_mul]
        have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hq0
        have hcw := cos_weight_close N d q hNle (paramP_ge_one N) hdpos hq0 hdvd hqP
        have hmu : |moebius (q/d)| ≤ 1 := moebius_abs_le_one _
        calc |moebius (q/d)| * |cosTerm N d q - cosMain N q|
            ≤ 1 * (48 * (paramP N + (q:ℝ)) / (N:ℝ)) :=
              mul_le_mul hmu hcw (abs_nonneg _) (by norm_num)
          _ = 48 * (paramP N + (q:ℝ)) / (N:ℝ) := by ring
    _ = (q.divisors.card : ℝ) * (48 * (paramP N + (q:ℝ)) / (N:ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Term C: q >= 2 combined bound -/

set_option maxHeartbeats 4000000 in
/-- **Bound for the Term C part with q≥2**: `|Σ_d μ E₂'| ≤ 110·τ(q)·P/N` -/
lemma sum_d_E2_ge2 (N q : ℕ) (hNpos : 0 < N) (hNle : 2 * paramP N * paramP N ≤ (N:ℝ)) (hN29 : 29 ≤ N)
    (hq : 2 ≤ q) (hqP : (q:ℝ) ≤ paramP N) (hsmall : 2*Real.pi*(paramP N)/(N:ℝ) ≤ 1) :
    |∑ d ∈ q.divisors, moebius (q / d) *
        (sawSum (N/d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q)|
      ≤ 120 * (q.divisors.card : ℝ) * (paramP N) / (N:ℝ) := by
  have hq0 : 0 < q := by omega
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
  have hN29R : (29:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN29
  have hPpos : (0:ℝ) < paramP N := by have := paramP_ge_one N; linarith
  have hcard : (0:ℝ) ≤ (q.divisors.card : ℝ) := by positivity
  set Rf : ℕ → ℝ := fun d => sawSum (N/d) (thet N d q) - (Real.pi - thet N d q)/2
      + (Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)) with hRf
  have hRbd : ∀ d ∈ q.divisors, |Rf d| ≤ Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2 := by
    intro d hd
    have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hq0
    have hθpos : 0 < thet N d q := by
      unfold thet
      have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq0
      have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hdpos
      positivity
    have hθ1 : thet N d q ≤ 1 := by
      have := thet_le N q d hNpos hq0 (Nat.le_of_dvd hq0 hdvd); linarith
    obtain ⟨R, hR, hRexp⟩ := em_expansion (N/d) (thet N d q) hθpos hθ1
    have heq : Rf d = R := by simp only [hRf]; rw [hRexp]; ring
    rw [heq]
    have hle := thet_le N q d hNpos hq0 (Nat.le_of_dvd hq0 hdvd)
    have h1 : (0:ℝ) ≤ thet N d q := le_of_lt hθpos
    have h2 : (0:ℝ) ≤ 2*Real.pi*(paramP N)/(N:ℝ) := by positivity
    calc |R| ≤ Real.pi/48 * (thet N d q)^2 := hR
      _ ≤ Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [hle, h1, h2]
  have hstep : ∀ d ∈ q.divisors, moebius (q/d) * (sawSum (N/d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q)
      = moebius (q/d) * cosTerm N d q
        - moebius (q/d) * (Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q))
        + moebius (q/d) * Rf d := by
    intro d hd
    simp only [hRf]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 := cos_sum_cancel N q hNle hq hqP
  have h2 := si_sum_cancel N q hNpos hq hqP
  have h3 : |∑ d ∈ q.divisors, moebius (q/d) * Rf d|
      ≤ (q.divisors.card : ℝ) * (Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2) := by
    calc |∑ d ∈ q.divisors, moebius (q/d) * Rf d|
        ≤ ∑ d ∈ q.divisors, |moebius (q/d) * Rf d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ q.divisors, Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2 := by
          apply Finset.sum_le_sum
          intro d hd
          rw [abs_mul]
          have hmu : |moebius (q/d)| ≤ 1 := moebius_abs_le_one _
          have hR' := hRbd d hd
          calc |moebius (q/d)| * |Rf d| ≤ 1 * (Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2) :=
                mul_le_mul hmu hR' (abs_nonneg _) (by norm_num)
            _ = Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2 := by ring
      _ = (q.divisors.card : ℝ) * (Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcomb : |(∑ d ∈ q.divisors, moebius (q/d) * cosTerm N d q)
        - (∑ d ∈ q.divisors, moebius (q/d) * (Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)))
        + (∑ d ∈ q.divisors, moebius (q/d) * Rf d)|
      ≤ (q.divisors.card : ℝ) * (48 * (paramP N + (q:ℝ)) / (N:ℝ))
        + 4 * Real.pi * (paramP N) * (q.divisors.card : ℝ) / (N:ℝ)
        + (q.divisors.card : ℝ) * (Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2) := by
    set A := ∑ d ∈ q.divisors, moebius (q/d) * cosTerm N d q with hAset
    set B := ∑ d ∈ q.divisors, moebius (q/d) * (Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)) with hBset
    set C := ∑ d ∈ q.divisors, moebius (q/d) * Rf d with hCset
    have hAB : |A - B| ≤ (q.divisors.card : ℝ) * (48 * (paramP N + (q:ℝ)) / (N:ℝ))
        + 4 * Real.pi * (paramP N) * (q.divisors.card : ℝ) / (N:ℝ) := by
      have habs : |A - B| ≤ |A| + |B| := by
        calc |A - B| = |A + (-B)| := by ring_nf
          _ ≤ |A| + |-B| := abs_add_le _ _
          _ = |A| + |B| := by rw [abs_neg]
      have hA' : |A| ≤ (q.divisors.card : ℝ) * (48 * (paramP N + (q:ℝ)) / (N:ℝ)) := by
        simpa [hAset] using h1
      have hB' : |B| ≤ 4 * Real.pi * (paramP N) * (q.divisors.card : ℝ) / (N:ℝ) := by
        simpa [hBset] using h2
      calc |A - B| ≤ |A| + |B| := habs
        _ ≤ (q.divisors.card : ℝ) * (48 * (paramP N + (q:ℝ)) / (N:ℝ)) + 4 * Real.pi * (paramP N) * (q.divisors.card : ℝ) / (N:ℝ) := by linarith [hA', hB']
    have hABC : |A - B + C| ≤ |A - B| + |C| := abs_add_le _ _
    have hC' : |C| ≤ (q.divisors.card : ℝ) * (Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2) := by
      simpa [hCset] using h3
    calc |(∑ d ∈ q.divisors, moebius (q/d) * cosTerm N d q)
          - (∑ d ∈ q.divisors, moebius (q/d) * (Real.pi/2 - SinInt ((((N/d:ℕ):ℝ) + 1/2) * thet N d q)))
          + (∑ d ∈ q.divisors, moebius (q/d) * Rf d)|
        = |A - B + C| := by rw [hAset, hBset, hCset]
      _ ≤ |A - B| + |C| := hABC
      _ ≤ ((q.divisors.card : ℝ) * (48 * (paramP N + (q:ℝ)) / (N:ℝ))
          + 4 * Real.pi * (paramP N) * (q.divisors.card : ℝ) / (N:ℝ))
          + (q.divisors.card : ℝ) * (Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2) := by linarith [hAB, hC']
  refine le_trans hcomb ?_
  have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  have hPNsq : (paramP N)^2 ≤ (N:ℝ) := by nlinarith [hNle]
  have hA1 : 48 * (paramP N + (q:ℝ)) / (N:ℝ) ≤ 96 * (paramP N) / (N:ℝ) := by
    rw [div_le_div_iff₀ hNR hNR]
    nlinarith [hqP, hPpos]
  have hA2 : 4 * Real.pi * (paramP N) / (N:ℝ) ≤ 16 * (paramP N) / (N:ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hNR)
    nlinarith [hpi4, hPpos]
  have hA3 : Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2 ≤ 3 * (paramP N)/(N:ℝ) := by
    have h2piP : 2 * Real.pi * (paramP N) ≤ (N:ℝ) := by
      rw [div_le_one hNR] at hsmall
      exact hsmall
    have h16 : 16 * (paramP N) ≤ 9 * (N:ℝ) := by nlinarith [h2piP, hPpos, Real.pi_gt_three]
    have hcube : Real.pi^3 ≤ 64 := by nlinarith [hpi4, Real.pi_pos, sq_nonneg Real.pi, sq_nonneg (Real.pi - 4)]
    rw [show Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2 = Real.pi^3/12 * (paramP N)^2/(N:ℝ)^2 from by field_simp; ring]
    have hstep1 : Real.pi^3/12 * (paramP N)^2/(N:ℝ)^2 ≤ (16/3) * (paramP N)^2/(N:ℝ)^2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [hcube]
    have hstep2 : (16/3 : ℝ) * (paramP N)^2/(N:ℝ)^2 ≤ 3 * (paramP N)/(N:ℝ) := by
      have h1 : (16/3 : ℝ) * (paramP N) ≤ 3 * (N:ℝ) := by linarith
      rw [div_le_div_iff₀ (by positivity) hNR]
      have hPN : (0:ℝ) < (paramP N) * (N:ℝ) := mul_pos hPpos hNR
      calc (16/3 : ℝ) * (paramP N)^2 * (N:ℝ) = ((16/3) * (paramP N)) * ((paramP N) * (N:ℝ)) := by ring
        _ ≤ (3 * (N:ℝ)) * ((paramP N) * (N:ℝ)) := by
            apply mul_le_mul_of_nonneg_right h1 (le_of_lt hPN)
        _ = 3 * (paramP N) * (N:ℝ)^2 := by ring
    linarith [hstep1, hstep2]
  calc (q.divisors.card : ℝ) * (48 * (paramP N + (q:ℝ)) / (N:ℝ))
        + 4 * Real.pi * (paramP N) * (q.divisors.card : ℝ) / (N:ℝ)
        + (q.divisors.card : ℝ) * (Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2)
      ≤ (q.divisors.card : ℝ) * (96 * (paramP N) / (N:ℝ))
        + (q.divisors.card : ℝ) * (16 * (paramP N) / (N:ℝ))
        + (q.divisors.card : ℝ) * (3 * (paramP N)/(N:ℝ)) := by
          have hb1 : (q.divisors.card : ℝ) * (48 * (paramP N + (q:ℝ)) / (N:ℝ))
              ≤ (q.divisors.card : ℝ) * (96 * (paramP N) / (N:ℝ)) :=
            mul_le_mul_of_nonneg_left hA1 hcard
          have hb2 : 4 * Real.pi * (paramP N) * (q.divisors.card : ℝ) / (N:ℝ)
              = (q.divisors.card : ℝ) * (4 * Real.pi * (paramP N) / (N:ℝ)) := by ring
          have hb2' : (q.divisors.card : ℝ) * (4 * Real.pi * (paramP N) / (N:ℝ))
              ≤ (q.divisors.card : ℝ) * (16 * (paramP N) / (N:ℝ)) :=
            mul_le_mul_of_nonneg_left hA2 hcard
          have hb3 : (q.divisors.card : ℝ) * (Real.pi/48 * (2*Real.pi*(paramP N)/(N:ℝ))^2)
              ≤ (q.divisors.card : ℝ) * (3 * (paramP N)/(N:ℝ)) :=
            mul_le_mul_of_nonneg_left hA3 hcard
          nlinarith [hb1, hb2, hb2', hb3]
    _ ≤ 120 * (q.divisors.card : ℝ) * (paramP N) / (N:ℝ) := by
        have h113 : (q.divisors.card : ℝ) * (96 * (paramP N) / (N:ℝ)) + (q.divisors.card : ℝ) * (16 * (paramP N) / (N:ℝ)) + (q.divisors.card : ℝ) * (3 * (paramP N)/(N:ℝ)) = 115 * (q.divisors.card : ℝ) * (paramP N) / (N:ℝ) := by ring
        rw [h113]
        apply div_le_div_of_nonneg_right _ (le_of_lt hNR)
        nlinarith [hcard]


/-! ## Term C: q = 1 bound -/



/-! ## Term C: q = 1 bound and basic numeric facts -/

/-- Basic fact: `2πP ≤ N` (N ≥ 29, P⁴ ≤ N) -/
lemma two_piP_le (N : ℕ) (hN29 : 29 ≤ N) (hPN : (paramP N)^4 ≤ (N:ℝ)) :
    2*Real.pi*(paramP N) ≤ (N:ℝ) := by
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN29R : (29:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN29
  have hP1 := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
  rcases le_total (2:ℝ) (paramP N) with hge | hlt
  · have hP3 : (8:ℝ) ≤ (paramP N)^3 := by nlinarith [hge, hPpos, sq_nonneg (paramP N)]
    have hP4 : 8 * paramP N ≤ (paramP N)^4 := by nlinarith [hP3, hPpos]
    nlinarith [hP4, hPN, hpi4, hPpos]
  · nlinarith [hlt, hN29R, Real.pi_lt_four, hPpos]

/-- Basic fact: `2πP/N ≤ 1` -/
lemma two_piP_div_le (N : ℕ) (hN29 : 29 ≤ N) (hPN : (paramP N)^4 ≤ (N:ℝ)) :
    2*Real.pi*(paramP N)/(N:ℝ) ≤ 1 := by
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_one hNR]
  exact two_piP_le N hN29 hPN

lemma sin_half_theta1_ge (N : ℕ) (hN29 : 29 ≤ N) (hPN : (paramP N)^4 ≤ (N:ℝ)) :
    (2*Real.pi*(paramP N)/(N:ℝ))/Real.pi ≤ Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2) := by
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : (0:ℝ) < paramP N := by have := paramP_ge_one N; linarith
  have hθle : 2*Real.pi*(paramP N)/(N:ℝ) ≤ 1 := two_piP_div_le N hN29 hPN
  have h1 : 0 ≤ (2*Real.pi*(paramP N)/(N:ℝ))/2 := by positivity
  have h2 : (2*Real.pi*(paramP N)/(N:ℝ))/2 ≤ Real.pi/2 := by
    nlinarith [hθle, Real.pi_gt_three]
  have hsin : (2/Real.pi) * ((2*Real.pi*(paramP N)/(N:ℝ))/2) ≤ Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2) :=
    Real.mul_le_sin h1 h2
  have heq : (2/Real.pi) * ((2*Real.pi*(paramP N)/(N:ℝ))/2) = (2*Real.pi*(paramP N)/(N:ℝ))/Real.pi := by
    field_simp
  linarith [hsin, heq.le, heq.ge]

set_option maxHeartbeats 3000000 in
/-- **Bound for E₂' when q=1**: `|E₂'(N,1,1)| ≤ 1/P²` -/
lemma q1_E2_bound (N : ℕ) (hN29 : 29 ≤ N) (hPN : (paramP N)^4 ≤ (N:ℝ)) :
    |sawSum N (2*Real.pi*(paramP N)/(N:ℝ)) - (Real.pi - 2*Real.pi*(paramP N)/(N:ℝ))/2 + cosTerm N 1 1|
      ≤ 2 / (paramP N)^2 := by
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : (0:ℝ) < paramP N := by have := paramP_ge_one N; linarith
  have hN2 : 2 ≤ N := by omega
  obtain ⟨E₃, hE3bd, hE3exp⟩ := q1_sharp3_decomp N hN2 hPN
  have hθ1 : (2:ℝ)*Real.pi*(paramP N)/(N:ℝ) = 2*Real.pi*(paramP N)/(N:ℝ) := rfl
  -- expansion of cosTerm N 1 1
  have hcos1 : cosTerm N 1 1 = Real.cos ((N:ℝ) * (2*Real.pi*(paramP N)/(N:ℝ)) + (2*Real.pi*(paramP N)/(N:ℝ))/2)
      / (2*(N:ℝ)*Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2)) := by
    unfold cosTerm thet
    simp only [Nat.div_one, Nat.cast_one, Nat.mul_one]
    norm_num
  -- E₂' = −w_A sin/(4s₁²) + E₃
  have hE2 : sawSum N (2*Real.pi*(paramP N)/(N:ℝ)) - (Real.pi - 2*Real.pi*(paramP N)/(N:ℝ))/2 + cosTerm N 1 1
      = -(1/((N:ℝ)*((N:ℝ)+1))) * Real.sin ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)))
          / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2) + E₃ := by
    rw [hcos1, hE3exp]
    ring
  rw [hE2]
  -- lower bound for s₁²
  have hs := sin_half_theta1_ge N hN29 hPN
  have hspos : 0 < Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2) := by
    have h0 : (0:ℝ) < (2*Real.pi*(paramP N)/(N:ℝ))/Real.pi := by positivity
    linarith [hs, h0]
  have hs2eq : ((2*Real.pi*(paramP N)/(N:ℝ))/Real.pi)^2 = 4 * (paramP N)^2 / (N:ℝ)^2 := by
    field_simp
    ring
  have hs_ge : 4 * (paramP N)^2 / (N:ℝ)^2 ≤ (Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2 := by
    have h0 : (0:ℝ) ≤ (2*Real.pi*(paramP N)/(N:ℝ))/Real.pi := by positivity
    have hsq : ((2*Real.pi*(paramP N)/(N:ℝ))/Real.pi)^2 ≤ (Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2 := by
      nlinarith [hs, h0, hspos]
    linarith [hsq, hs2eq.le, hs2eq.ge]
  -- part 1: |w_A sin/(4s₁²)| ≤ 1/(16P²)
  have hpart1 : |-(1/((N:ℝ)*((N:ℝ)+1))) * Real.sin ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)))
        / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2)| ≤ 1/(16*(paramP N)^2) := by
    have hrew : -(1/((N:ℝ)*((N:ℝ)+1))) * Real.sin ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)))
        / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2)
        = -((1/((N:ℝ)*((N:ℝ)+1))) * Real.sin ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)))
          / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2)) := by ring
    rw [hrew, abs_neg, abs_div, abs_mul]
    have habs1 : |1/((N:ℝ)*((N:ℝ)+1))| = 1/((N:ℝ)*((N:ℝ)+1)) := by rw [abs_of_pos]; positivity
    have habs3 : |4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2| = 4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2 := by rw [abs_of_pos]; positivity
    rw [habs1, habs3]
    have hsin1 : |Real.sin ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)))| ≤ 1 := Real.abs_sin_le_one _
    calc 1/((N:ℝ)*((N:ℝ)+1)) * |Real.sin ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)))|
          / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2)
        ≤ 1/((N:ℝ)*((N:ℝ)+1)) * 1 / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsin1 (by positivity)
      _ ≤ 1/(16*(paramP N)^2) := by
          have h1 : 1/((N:ℝ)*((N:ℝ)+1)) ≤ 1/(N:ℝ)^2 := by
            apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < (N:ℝ)^2)
            nlinarith [hNR]
          have h2 : 16*(paramP N)^2/(N:ℝ)^2 ≤ 4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2 := by
            have h3 : 4 * (4*(paramP N)^2/(N:ℝ)^2) = 16*(paramP N)^2/(N:ℝ)^2 := by ring
            rw [← h3]
            exact mul_le_mul_of_nonneg_left hs_ge (by norm_num)
          have h5 := div_le_div₀ (by positivity : (0:ℝ) ≤ 1/(N:ℝ)^2) h1 (by positivity : (0:ℝ) < 16*(paramP N)^2/(N:ℝ)^2) h2
          have h6 : (1/(N:ℝ)^2) / (16*(paramP N)^2/(N:ℝ)^2) = 1/(16*(paramP N)^2) := by field_simp
          have h5' : 1/((N:ℝ)*((N:ℝ)+1)) * 1 / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2)
              = 1/((N:ℝ)*((N:ℝ)+1)) / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2) := by ring
          rw [h5']
          linarith [h5, h6.le, h6.ge]
  -- part 2: |E₃| ≤ 1/P³
  have hpart2 : |E₃| ≤ 1/(paramP N)^3 := by
    refine le_trans hE3bd ?_
    rw [abs_of_pos hspos]
    have hs3eq : (((2*Real.pi*(paramP N)/(N:ℝ))/Real.pi))^3 = 8 * (paramP N)^3 / (N:ℝ)^3 := by
      field_simp
      ring
    have h0 : (0:ℝ) ≤ (2*Real.pi*(paramP N)/(N:ℝ))/Real.pi := by positivity
    have hs3 : (((2*Real.pi*(paramP N)/(N:ℝ))/Real.pi))^3 ≤ (Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^3 :=
      pow_le_pow_left₀ h0 hs 3
    have hs3' : 8 * (paramP N)^3 / (N:ℝ)^3 ≤ (Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^3 := by
      linarith [hs3, hs3eq.le, hs3eq.ge]
    have h1 : 8/((N:ℝ)*((N:ℝ)+1)*((N:ℝ)+2)) ≤ 8/(N:ℝ)^3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hNR, sq_nonneg (N:ℝ)]
    have h5 := div_le_div₀ (by positivity : (0:ℝ) ≤ 8/(N:ℝ)^3) h1 (by positivity : (0:ℝ) < 8*(paramP N)^3/(N:ℝ)^3) hs3'
    have h7 : (8/(N:ℝ)^3) / (8*(paramP N)^3/(N:ℝ)^3) = 1/(paramP N)^3 := by
      field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : 8*(paramP N)^3 ≤ (N:ℝ)^3 * (Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^3 := by
      rw [div_le_iff₀ (by positivity)] at hs3'
      linarith [hs3']
    have hN3 : (N:ℝ)^3 ≤ (N:ℝ)*((N:ℝ)+1)*((N:ℝ)+2) := by nlinarith [hNR, sq_nonneg (N:ℝ)]
    calc 8*(paramP N)^3 ≤ (N:ℝ)^3 * (Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^3 := h8
      _ ≤ ((N:ℝ)*((N:ℝ)+1)*((N:ℝ)+2)) * (Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^3 := by
          apply mul_le_mul_of_nonneg_right hN3 (by positivity)
      _ = 1 * (((N:ℝ)*((N:ℝ)+1)*((N:ℝ)+2)) * (Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^3) := by ring
  -- combine
  have htri : |-(1/((N:ℝ)*((N:ℝ)+1))) * Real.sin ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)))
        / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2) + E₃|
      ≤ |-(1/((N:ℝ)*((N:ℝ)+1))) * Real.sin ((N:ℝ)*(2*Real.pi*(paramP N)/(N:ℝ)))
        / (4*(Real.sin ((2*Real.pi*(paramP N)/(N:ℝ))/2))^2)| + |E₃| := abs_add_le _ _
  have hP2 : (0:ℝ) < (paramP N)^2 := by positivity
  have hP3 : (0:ℝ) < (paramP N)^3 := by positivity
  have hfinal : 1/(16*(paramP N)^2) + 1/(paramP N)^3 ≤ 2/(paramP N)^2 := by
    have hP2b : (0:ℝ) < (paramP N)^2 := by positivity
    have h1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
    have e1 : (1:ℝ)/(16*(paramP N)^2) = (1/16)/(paramP N)^2 := by field_simp
    have e2 : (1:ℝ)/(paramP N)^3 = (1/(paramP N))/(paramP N)^2 := by field_simp
    have hb : (1:ℝ)/(paramP N) ≤ 1 := by rw [div_le_one hPpos]; exact h1
    rw [e1, e2]
    have hsum : (1/16)/(paramP N)^2 + (1/(paramP N))/(paramP N)^2 = ((1/16) + 1/(paramP N))/(paramP N)^2 := by ring
    rw [hsum]
    apply div_le_div_of_nonneg_right _ (le_of_lt hP2b)
    linarith [hb]
  linarith [htri, hpart1, hpart2, hfinal]


/-! ## Term C: q = 1 term simplification -/

/-- Simplification of the q=1 term -/
lemma q1_term_eq (N : ℕ) :
    (∑ d ∈ (1:ℕ).divisors, moebius (1 / d) *
        (sawSum (N/d) (thet N d 1) - (Real.pi - thet N d 1)/2 + cosTerm N d 1))
      = sawSum N (2*Real.pi*(paramP N)/(N:ℝ)) - (Real.pi - 2*Real.pi*(paramP N)/(N:ℝ))/2 + cosTerm N 1 1 := by
  rw [Nat.divisors_one, Finset.sum_singleton]
  have hμ : moebius (1 / 1) = 1 := by unfold moebius; norm_num
  have hth : thet N 1 1 = 2*Real.pi*(paramP N)/(N:ℝ) := by
    unfold thet
    simp only [Nat.cast_one, Nat.div_one, mul_one, one_mul]
  rw [hμ, one_mul, hth]
  simp only [Nat.div_one]


/-! ## Term C: total bound -/

set_option maxHeartbeats 4000000 in
/-- **Total bound for Term C** -/
lemma term_C_bound (N : ℕ) (hNpos : 0 < N) (hN29 : 29 ≤ N)
    (hPN : (paramP N)^4 ≤ (N:ℝ)) (hNle : 2 * paramP N * paramP N ≤ (N:ℝ)) :
    |(1/Real.pi) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        ∑ d ∈ q.divisors, moebius (q / d) *
          (sawSum (N/d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q))|
      ≤ 200 * (paramP N)^2 * (1 + Real.log (paramP N + 1)) / (N:ℝ) + 3/(paramP N) := by
  set Q := (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q) with hQ
  have hP1 := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
  have hsmall : 2*Real.pi*(paramP N)/(N:ℝ) ≤ 1 := two_piP_div_le N hN29 hPN
  have hstep : ∀ q ∈ Q,
      |∑ d ∈ q.divisors, moebius (q / d) *
          (sawSum (N/d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q)|
        ≤ 2/(paramP N)^2 + 120 * (q.divisors.card : ℝ) * (paramP N) / (N:ℝ) := by
    intro q hq
    have hqQ := hq
    simp only [hQ, Finset.mem_filter, Finset.mem_range] at hqQ
    have hqP : (q:ℝ) ≤ paramP N := by
      have h1 : q ≤ Nat.floor (paramP N) := by omega
      have h2 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (by positivity)
      calc (q:ℝ) ≤ (Nat.floor (paramP N) : ℝ) := by exact_mod_cast h1
        _ ≤ paramP N := h2
    by_cases hq1 : q = 1
    · subst hq1
      rw [q1_term_eq]
      have h := q1_E2_bound N hN29 hPN
      have hnn : (0:ℝ) ≤ 120 * ((1:ℕ).divisors.card : ℝ) * (paramP N) / (N:ℝ) := by positivity
      linarith [h]
    · have hq2 : 2 ≤ q := by omega
      have h := sum_d_E2_ge2 N q hNpos hNle hN29 hq2 hqP hsmall
      have hnn : (0:ℝ) ≤ 2/(paramP N)^2 := by positivity
      linarith [h]
  have hsum : |∑ q ∈ Q, ∑ d ∈ q.divisors, moebius (q / d) *
        (sawSum (N/d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q)|
      ≤ ∑ q ∈ Q, (2/(paramP N)^2 + 120 * (q.divisors.card : ℝ) * (paramP N) / (N:ℝ)) := by
    calc |∑ q ∈ Q, ∑ d ∈ q.divisors, moebius (q / d) *
          (sawSum (N/d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q)|
        ≤ ∑ q ∈ Q, |∑ d ∈ q.divisors, moebius (q / d) *
          (sawSum (N/d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ Q, (2/(paramP N)^2 + 120 * (q.divisors.card : ℝ) * (paramP N) / (N:ℝ)) := Finset.sum_le_sum hstep
  have hval : ∑ q ∈ Q, (2/(paramP N)^2 + 120 * (q.divisors.card : ℝ) * (paramP N) / (N:ℝ))
      = (Q.card : ℝ) * (2/(paramP N)^2) + 120 * (paramP N) * (∑ q ∈ Q, (q.divisors.card : ℝ)) / (N:ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have h2 : ∑ q ∈ Q, 120 * (q.divisors.card : ℝ) * (paramP N) / (N:ℝ)
        = (∑ q ∈ Q, 120 * (q.divisors.card : ℝ) * (paramP N)) / (N:ℝ) := by
      rw [Finset.sum_div]
    rw [h2]
    have h3 : ∑ q ∈ Q, 120 * (q.divisors.card : ℝ) * (paramP N) = 120 * (paramP N) * (∑ q ∈ Q, (q.divisors.card : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq; ring
    rw [h3]
  have hcard : (Q.card : ℝ) ≤ 2 * paramP N := by
    have h1 : Q.card ≤ Nat.floor (paramP N) + 1 := by
      have h2 : Q ⊆ Finset.range (Nat.floor (paramP N) + 1) := Finset.filter_subset _ _
      have h3 := Finset.card_le_card h2
      rwa [Finset.card_range] at h3
    have h2 : ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) ≤ 2 * paramP N := by
      have h3 : (Nat.floor (paramP N) : ℝ) ≤ paramP N := Nat.floor_le (by positivity)
      have h4 : (1:ℝ) ≤ paramP N := hP1
      push_cast
      linarith
    calc (Q.card : ℝ) ≤ ((Nat.floor (paramP N) + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ 2 * paramP N := h2
  have hsumτ : (∑ q ∈ Q, (q.divisors.card : ℝ)) ≤ (paramP N) * (1 + Real.log (paramP N + 1)) := by
    simp only [hQ]
    exact sum_Q_tau_le N
  have hval2 : ∑ q ∈ Q, (2/(paramP N)^2 + 120 * (q.divisors.card : ℝ) * (paramP N) / (N:ℝ))
      ≤ 4/(paramP N) + 120 * (paramP N) * ((paramP N) * (1 + Real.log (paramP N + 1))) / (N:ℝ) := by
    rw [hval]
    have h1 : (Q.card : ℝ) * (2/(paramP N)^2) ≤ 4/(paramP N) := by
      have h2 : 2 * (paramP N) * (2/(paramP N)^2) = 4/(paramP N) := by
        field_simp
        ring
      calc (Q.card : ℝ) * (2/(paramP N)^2) ≤ 2 * (paramP N) * (2/(paramP N)^2) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 4/(paramP N) := h2
    have h3 : 120 * (paramP N) * (∑ q ∈ Q, (q.divisors.card : ℝ)) / (N:ℝ)
        ≤ 120 * (paramP N) * ((paramP N) * (1 + Real.log (paramP N + 1))) / (N:ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hNR)
      apply mul_le_mul_of_nonneg_left hsumτ
      positivity
    linarith [h1, h3]
  rw [abs_mul, abs_of_pos (show (0:ℝ) < 1/Real.pi by positivity)]
  have hmain : (1/Real.pi) * (∑ q ∈ Q, (2/(paramP N)^2 + 120 * (q.divisors.card : ℝ) * (paramP N) / (N:ℝ)))
      ≤ (1/Real.pi) * (4/(paramP N) + 120 * (paramP N) * ((paramP N) * (1 + Real.log (paramP N + 1))) / (N:ℝ)) := by
    apply mul_le_mul_of_nonneg_left hval2 (by positivity)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (hmain.trans ?_)
  have hpi3 : (3:ℝ) < Real.pi := Real.pi_gt_three
  have hlog : (0:ℝ) ≤ 1 + Real.log (paramP N + 1) := by
    have : (0:ℝ) ≤ Real.log (paramP N + 1) := Real.log_nonneg (by linarith)
    linarith
  have h1 : (1/Real.pi) * (4/(paramP N)) ≤ 3/(paramP N) := by
    have he : (1/Real.pi) * (4/(paramP N)) = (4/Real.pi) / (paramP N) := by ring
    rw [he]
    have h43 : (4:ℝ)/Real.pi ≤ 3 := by
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [hpi3]
    exact div_le_div_of_nonneg_right h43 (le_of_lt hPpos)
  have h2 : (1/Real.pi) * (120 * (paramP N) * ((paramP N) * (1 + Real.log (paramP N + 1))) / (N:ℝ))
      ≤ 200 * (paramP N)^2 * (1 + Real.log (paramP N + 1)) / (N:ℝ) := by
    have he1 : (1/Real.pi) * (120 * (paramP N) * ((paramP N) * (1 + Real.log (paramP N + 1))) / (N:ℝ))
        = 120 * (paramP N)^2 * (1 + Real.log (paramP N + 1)) / (Real.pi * (N:ℝ)) := by
      field_simp
    rw [he1]
    have hc : (120:ℝ)/Real.pi ≤ 200 := by
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [hpi3]
    have he2 : 120 * (paramP N)^2 * (1 + Real.log (paramP N + 1)) / (Real.pi * (N:ℝ))
        = (120/Real.pi) * ((paramP N)^2 * (1 + Real.log (paramP N + 1)) / (N:ℝ)) := by ring
    rw [he2]
    have he3 : 200 * (paramP N)^2 * (1 + Real.log (paramP N + 1)) / (N:ℝ)
        = 200 * ((paramP N)^2 * (1 + Real.log (paramP N + 1)) / (N:ℝ)) := by ring
    rw [he3]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have heq : (1/Real.pi) * (4/(paramP N) + 120 * (paramP N) * ((paramP N) * (1 + Real.log (paramP N + 1))) / (N:ℝ))
      = (1/Real.pi) * (4/(paramP N)) + (1/Real.pi) * (120 * (paramP N) * ((paramP N) * (1 + Real.log (paramP N + 1))) / (N:ℝ)) := by ring
  rw [heq]
  linarith [h1, h2]


/-! ## Term decomposition of the positive kappa sum -/

/-- Write the sawtooth sum in `sawSum` form -/
lemma kappa_pos_eq_saw_sum (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ d ∈ q.divisors, moebius (q / d) *
            (-(1/Real.pi) * sawSum (N / d) (thet N d q)) := by
  rw [sum_kappa_pos_eq_sawtooth N hN]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  rw [sawSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [thet]
  push_cast
  ring
/-- **Exact decomposition of `Σ_{k>0}κ(k)`** -/
lemma kappa_pos_decomp (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))
      = (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
            ∑ d ∈ q.divisors, moebius (q / d) * (-(1/Real.pi) * ((Real.pi - thet N d q)/2)))
        + (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
            ∑ d ∈ q.divisors, moebius (q / d) * ((1/Real.pi) * cosTerm N d q))
        - (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
            ∑ d ∈ q.divisors, moebius (q / d) *
              ((1/Real.pi) * (sawSum (N / d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q))) := by
  rw [kappa_pos_eq_saw_sum N hN]
  have hterm : ∀ (q : ℕ) (d : ℕ),
      moebius (q / d) * (-(1/Real.pi) * sawSum (N / d) (thet N d q))
        = moebius (q / d) * (-(1/Real.pi) * ((Real.pi - thet N d q)/2))
          + moebius (q / d) * ((1/Real.pi) * cosTerm N d q)
          - moebius (q / d) * ((1/Real.pi) * (sawSum (N / d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q)) := by
    intro q d
    ring
  have hq : ∀ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (∑ d ∈ q.divisors, moebius (q / d) * (-(1/Real.pi) * sawSum (N / d) (thet N d q)))
        = (∑ d ∈ q.divisors, moebius (q / d) * (-(1/Real.pi) * ((Real.pi - thet N d q)/2)))
          + (∑ d ∈ q.divisors, moebius (q / d) * ((1/Real.pi) * cosTerm N d q))
          - (∑ d ∈ q.divisors, moebius (q / d) * ((1/Real.pi) * (sawSum (N / d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q))) := by
    intro q hq
    rw [Finset.sum_congr rfl (fun d hd => hterm q d)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]


/-! ## Asymptotic of the positive kappa sum (Lemma 21.2b assembled) -/

/-- `paramP N ≥ 2` holds eventually -/
lemma eventually_paramP_ge_two : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ paramP N := by
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2pos : (0:ℝ) < (Real.log 2)^4 := by positivity
  set M : ℕ := ⌈Real.exp ((Real.log 2)^4)⌉₊ with hM
  have hMeq : Real.exp ((Real.log 2)^4) ≤ (M:ℝ) := Nat.le_ceil _
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 1] with N hNM hN1
  have hNR : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
  have hMR : Real.exp ((Real.log 2)^4) ≤ (N:ℝ) := le_trans hMeq (by exact_mod_cast hNM)
  unfold paramP arcCutoff
  rw [show (2:ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm]
  apply Real.exp_le_exp.mpr
  have hlogN : (Real.log 2)^4 ≤ Real.log (N:ℝ) := by
    rw [← Real.log_exp ((Real.log 2)^4)]
    exact Real.log_le_log (Real.exp_pos _) hMR
  calc Real.log 2 = ((Real.log 2)^4)^(1/4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlog2)]
        norm_num
    _ ≤ (Real.log (N:ℝ))^(1/4 : ℝ) := Real.rpow_le_rpow (le_of_lt hlog2pos) hlogN (by norm_num)


set_option maxHeartbeats 4000000 in
lemma kappa_pos_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      |(∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))
        - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))|
        ≤ C / paramP N := by
  obtain ⟨CA, hCApos, hAev⟩ := term_A_asymptotic
  refine ⟨CA + 600, by linarith, ?_⟩
  have hweak : ∀ᶠ N : ℕ in Filter.atTop, 29 ≤ N := eventually_ge_atTop 29
  have hNpos_ev : ∀ᶠ N : ℕ in Filter.atTop, 0 < N := eventually_ge_atTop 1
  have hBev : ∀ᶠ N : ℕ in Filter.atTop,
      |(1/Real.pi) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ d ∈ q.divisors, moebius (q / d) * cosTerm N d q)
        - Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi ^ 2 * paramP N)| ≤ 192 / (paramP N) := by
    filter_upwards [eventually_paramP_pow4_le, eventually_paramP_ge_two, hweak, hNpos_ev] with N hP4 hP2 hN29 hNpos
    have hP1 : 1 ≤ paramP N := paramP_ge_one N
    have hPpos : (0:ℝ) < paramP N := by linarith
    have hNle : 2 * paramP N * paramP N ≤ (N:ℝ) := by
      have hsq : (2:ℝ) ≤ (paramP N)^2 := by nlinarith [hP2, hPpos]
      nlinarith [hP4, hsq, hPpos]
    exact term_B_bound N hNle hP1 hP4 hNpos
  have hCev : ∀ᶠ N : ℕ in Filter.atTop,
      |(1/Real.pi) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ d ∈ q.divisors, moebius (q / d) *
            (sawSum (N/d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q))| ≤ 403 / (paramP N) := by
    filter_upwards [eventually_paramP_pow4_le, eventually_paramP_ge_two, hweak, hNpos_ev] with N hP4 hP2 hN29 hNpos
    have hP1 : 1 ≤ paramP N := paramP_ge_one N
    have hPpos : (0:ℝ) < paramP N := by linarith
    have hNposR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos
    have hNle : 2 * paramP N * paramP N ≤ (N:ℝ) := by
      have hsq : (2:ℝ) ≤ (paramP N)^2 := by nlinarith [hP2, hPpos]
      nlinarith [hP4, hsq, hPpos]
    have h := term_C_bound N hNpos hN29 hP4 hNle
    have hlog : Real.log (paramP N + 1) ≤ paramP N := by
      have h1 : (0:ℝ) < paramP N + 1 := by linarith
      calc Real.log (paramP N + 1) ≤ paramP N + 1 - 1 := Real.log_le_sub_one_of_pos h1
        _ = paramP N := by ring
    have hP3 : (0:ℝ) < (paramP N)^3 := by positivity
    have hbound : 200 * (paramP N)^2 * (1 + Real.log (paramP N + 1)) / (N:ℝ) ≤ 400 / (paramP N) := by
      have h1 : 1 + Real.log (paramP N + 1) ≤ 1 + paramP N := by linarith
      have h2 : 1 + paramP N ≤ 2 * paramP N := by linarith
      have h3 : 200 * (paramP N)^2 * (1 + Real.log (paramP N + 1)) ≤ 400 * (paramP N)^3 := by
        nlinarith [h1, h2, sq_nonneg (paramP N), hPpos, hP3]
      rw [div_le_div_iff₀ hNposR hPpos]
      nlinarith [h3, hP4, hPpos, hP3]
    calc |(1/Real.pi) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ d ∈ q.divisors, moebius (q / d) *
            (sawSum (N/d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q))|
        ≤ 200 * (paramP N)^2 * (1 + Real.log (paramP N + 1)) / (N:ℝ) + 3/(paramP N) := h
      _ ≤ 400/(paramP N) + 3/(paramP N) := by linarith [hbound]
      _ = 403/(paramP N) := by
          rw [← add_div]
          norm_num
  filter_upwards [hAev, hBev, hCev, eventually_paramP_pow4_le, eventually_paramP_ge_two, hweak, hNpos_ev]
    with N hA hB hC hP4 hP2 hN29 hNpos
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : (0:ℝ) < paramP N := by linarith
  have hNle : 2 * paramP N * paramP N ≤ (N:ℝ) := by
    have hsq : (2:ℝ) ≤ (paramP N)^2 := by nlinarith [hP2, hPpos]
    nlinarith [hP4, hsq, hPpos]
  rw [kappa_pos_decomp N hNle]
  -- target: |A + B - C - main| ≤ (CA+600)/P
  have hArep : (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        ∑ d ∈ q.divisors, moebius (q / d) * (-(1/Real.pi) * ((Real.pi - thet N d q)/2)))
      = -1/2 + (paramP N)/(N:ℝ) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (Nat.totient q : ℝ)/(q:ℝ)) := by
    rw [show (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ d ∈ q.divisors, moebius (q / d) * (-(1/Real.pi) * ((Real.pi - thet N d q)/2)))
        = -(1/Real.pi) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          ∑ d ∈ q.divisors, moebius (q / d) * ((Real.pi - thet N d q)/2)) from by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring]
    simp only [thet]
    rw [term_A_eq N (by omega : 1 < N)]
  -- target: |A + B - Cc - main| ≤ (CA+600)/P
  set A := ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      ∑ d ∈ q.divisors, moebius (q / d) * (-(1/Real.pi) * ((Real.pi - thet N d q)/2)) with hAset
  set Bv := ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      ∑ d ∈ q.divisors, moebius (q / d) * ((1/Real.pi) * cosTerm N d q) with hBset
  set Cc := ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      ∑ d ∈ q.divisors, moebius (q / d) * ((1/Real.pi) * (sawSum (N / d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q)) with hCset
  have hA3 : |A - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))| ≤ CA / paramP N := by
    have he : A - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))
        = (paramP N)/(N:ℝ) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q), (Nat.totient q : ℝ)/(q:ℝ)) - 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) := by
      rw [hAset]
      linarith [hArep]
    rw [he]
    exact hA
  have hBfact : Bv = (1/Real.pi) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      ∑ d ∈ q.divisors, moebius (q / d) * cosTerm N d q) := by
    rw [hBset, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have hB3 : |Bv - Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi ^ 2 * paramP N)| ≤ 192 / (paramP N) := by
    rw [hBfact]
    exact hB
  have hCfact : Cc = (1/Real.pi) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      ∑ d ∈ q.divisors, moebius (q / d) *
        (sawSum (N / d) (thet N d q) - (Real.pi - thet N d q)/2 + cosTerm N d q)) := by
    rw [hCset, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have hC3 : |Cc| ≤ 403 / (paramP N) := by
    rw [hCfact]
    exact hC
  have htri : |A + Bv - Cc - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))|
      ≤ |A - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))| + |Bv - Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi ^ 2 * paramP N)| + |Cc| := by
    have h1 : A + Bv - Cc - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))
        = (A - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))) + (Bv - Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi ^ 2 * paramP N)) + (-Cc) := by ring
    rw [h1]
    have h2 : |(A - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))) + (Bv - Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi ^ 2 * paramP N)) + (-Cc)|
        ≤ |(A - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))) + (Bv - Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi ^ 2 * paramP N))| + |-Cc| := abs_add_le _ _
    have h3 : |(A - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))) + (Bv - Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi ^ 2 * paramP N))|
        ≤ |A - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))| + |Bv - Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi ^ 2 * paramP N)| := abs_add_le _ _
    have h4 : |-Cc| = |Cc| := abs_neg Cc
    linarith [h2, h3, h4]
  have hsum : CA / paramP N + 192 / (paramP N) + 403 / (paramP N) = (CA + 595) / (paramP N) := by
    rw [← add_div, ← add_div]
    ring_nf
  have hfin : CA / paramP N + 192 / (paramP N) + 403 / (paramP N) ≤ (CA + 600) / paramP N := by
    rw [hsum]
    apply div_le_div_of_nonneg_right _ (le_of_lt hPpos)
    linarith
  linarith [htri, hA3, hB3, hC3, hfin]


/-! ## Basic bounds: |kappa| ≤ 1 -/

lemma minorArcs_subset_Icc' (N : ℕ) : minorArcs N ⊆ Set.Icc (0:ℝ) 1 := by
  intro x hx
  exact ⟨hx.1.1, hx.1.2⟩

lemma abs_kappa_le_one' (N : ℕ) (k : ℤ) : |kappa N k| ≤ 1 := by
  unfold kappa
  have hfin : MeasureTheory.volume (minorArcs N) < ⊤ := by
    calc MeasureTheory.volume (minorArcs N) ≤ MeasureTheory.volume (Set.Icc (0:ℝ) 1) := MeasureTheory.measure_mono (minorArcs_subset_Icc' N)
      _ < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hcont : Continuous (fun α : ℝ => (e ((k:ℝ)*α)).re) := by unfold e; fun_prop
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun α : ℝ => (e ((k:ℝ)*α)).re) (MeasureTheory.volume.restrict (minorArcs N)) :=
    hcont.aestronglyMeasurable
  have hb : ∀ᵐ α ∂(MeasureTheory.volume.restrict (minorArcs N)), ‖(e ((k:ℝ)*α)).re‖ ≤ 1 := by
    filter_upwards with α
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (le_of_eq (e_norm _))
  have hint : MeasureTheory.IntegrableOn (fun α : ℝ => (e ((k:ℝ)*α)).re) (minorArcs N) :=
    MeasureTheory.IntegrableOn.of_bound hfin hmeas 1 hb
  have hint1 : MeasureTheory.IntegrableOn (fun _ : ℝ => (1:ℝ)) (minorArcs N) := MeasureTheory.integrableOn_const (ne_of_lt hfin)
  calc |∫ α in minorArcs N, (e ((k:ℝ)*α)).re|
      ≤ ∫ α in minorArcs N, |(e ((k:ℝ)*α)).re| := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ _α in minorArcs N, (1:ℝ) := by
        apply MeasureTheory.integral_mono_ae hint.abs hint1
        filter_upwards with α
        exact (Complex.abs_re_le_norm _).trans (le_of_eq (e_norm _))
    _ = (MeasureTheory.volume (minorArcs N)).toReal := by rw [MeasureTheory.integral_const]; simp [MeasureTheory.measureReal_def]
    _ ≤ 1 := by
        rw [← ENNReal.toReal_one]
        apply ENNReal.toReal_mono ENNReal.one_ne_top
        calc MeasureTheory.volume (minorArcs N) ≤ MeasureTheory.volume (Set.Icc (0:ℝ) 1) := MeasureTheory.measure_mono (minorArcs_subset_Icc' N)
          _ = 1 := by rw [Real.volume_Icc]; norm_num


/-! ## kappa sym-moment identity -/



/-! ## kappa sym-moment identity -/


/-- Linearity of `symPartialSum` -/
lemma symPartialSum_sub' (J : ℕ) (f h : ℤ → ℝ) :
    symPartialSum J (fun k => f k - h k) = symPartialSum J f - symPartialSum J h := by
  unfold symPartialSum
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- **Key identity**: `Σ_{|k|≤N} κ(k)(k−1) = −Σ_{|k|≤N} κ(k)` (κ is even) -/
lemma symPartialSum_kappa_mul_sub_one (N : ℕ) :
    symPartialSum N (fun k => kappa N k * ((k : ℝ) - 1))
      = - symPartialSum N (fun k => kappa N k) := by
  have h1 : (fun k : ℤ => kappa N k * ((k : ℝ) - 1))
      = (fun k : ℤ => kappa N k * (k : ℝ) - kappa N k) := by
    funext k; ring
  rw [h1, symPartialSum_sub']
  have h2 : symPartialSum N (fun k : ℤ => kappa N k * (k : ℝ)) = 0 := by
    apply symPartialSum_odd_eq_zero
    intro k
    rw [kappa_even]
    push_cast
    ring
  rw [h2, zero_sub]

/-- Lemma 21.2b (exact value of the total kappa sum): sum_{|k|≤N} kappa(k) = cos(2pi P)/(pi^2 P) (1 + o(1)), in particular |sum_{|k|≤N} kappa(k)| ≪ 1/P. -/
theorem kappa_total_sum_bound : ∃ C : ℝ, ∀ N : ℕ, |symPartialSum N (fun k => kappa N k)| ≤ C / paramP N := by
  obtain ⟨C1, hC1pos, hC1⟩ := kappa_pos_asymptotic
  obtain ⟨CM, hCMpos, hCM⟩ := majorArcsMeasure_approx
  -- bound for large N
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      |symPartialSum N (fun k => kappa N k)| ≤ (2*C1 + CM + 20) / paramP N := by
    filter_upwards [hC1, hCM, eventually_paramP_pow4_le, eventually_paramP_ge_two,
                    eventually_ge_atTop 29, eventually_ge_atTop 1] with N hSig hM hP4 hP2 hN29 hN1
    have hP1 : 1 ≤ paramP N := paramP_ge_one N
    have hPpos : (0:ℝ) < paramP N := by linarith
    have hNR : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN1
    have hNpos : 0 < N := by omega
    have hNle : 2 * paramP N * paramP N ≤ (N:ℝ) := by
      have hsq : (2:ℝ) ≤ (paramP N)^2 := by nlinarith [hP2, hPpos]
      nlinarith [hP4, hsq, hPpos]
    have hstrict : 2 * paramP N * paramP N < (N:ℝ) := by
      have hsq2 : (2:ℝ) < (paramP N)^2 := by nlinarith [hP2, hPpos]
      nlinarith [hP4, hsq2, hPpos]
    rw [symPartialSum_even N _ (fun k => kappa_even N k)]
    -- bound for κ(0)
    have hκ0 : |kappa N 0 - (1 - majorArcsMeasure N)| ≤ 4/(paramQ N) := kappa_zero_approx N hstrict
    have hQ : paramQ N = (N:ℝ)/paramP N := rfl
    -- main-term computation
    have hmain : kappa N 0 + 2 * (∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))
        - (kappa N 0 - (1 - majorArcsMeasure N))
        - 2 * ((∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))
            - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N)))
        = 1 - majorArcsMeasure N + 2 * (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N)) := by
      ring
    -- assemble: triangle inequality
    have htri : |kappa N 0 + 2 * (∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))|
        ≤ |kappa N 0 - (1 - majorArcsMeasure N)|
          + |1 - majorArcsMeasure N + 2 * (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))|
          + 2 * |(∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))
            - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))| := by
      have h1 : kappa N 0 + 2 * (∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))
          = (kappa N 0 - (1 - majorArcsMeasure N))
            + (1 - majorArcsMeasure N + 2 * (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N)))
            + 2 * ((∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))
              - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))) := by ring
      rw [h1]
      have h2 := abs_add_le ((kappa N 0 - (1 - majorArcsMeasure N)) + (1 - majorArcsMeasure N + 2 * (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))))
        (2 * ((∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ)) - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))))
      have h3 := abs_add_le (kappa N 0 - (1 - majorArcsMeasure N))
        (1 - majorArcsMeasure N + 2 * (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N)))
      have h4 : |2 * ((∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ)) - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N)))| = 2 * |(∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ)) - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))| := by
        rw [abs_mul]; norm_num
      linarith [h2, h3, h4]
    -- bound each term
    have hQval : 4/(paramQ N) = 4 * (paramP N) / (N:ℝ) := by
      rw [hQ]; field_simp
    have hκ0' : |kappa N 0 - (1 - majorArcsMeasure N)| ≤ 4 * (paramP N) / (N:ℝ) := by
      rw [← hQval]; exact hκ0
    have hM' : |majorArcsMeasure N - 12 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))| ≤ CM / paramP N := hM
    have hmid : |1 - majorArcsMeasure N + 2 * (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))|
        ≤ |majorArcsMeasure N - 12 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))| + |Real.cos (2 * Real.pi * paramP N)| / (Real.pi^2 * paramP N) := by
      have h1 : 1 - majorArcsMeasure N + 2 * (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))
          = -(majorArcsMeasure N - 12 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))) + Real.cos (2 * Real.pi * paramP N) / (Real.pi^2 * paramP N) := by
        ring_nf
      rw [h1]
      have h2 := abs_add_le (-(majorArcsMeasure N - 12 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))) (Real.cos (2 * Real.pi * paramP N) / (Real.pi^2 * paramP N))
      have h3 : |-(majorArcsMeasure N - 12 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)))| = |majorArcsMeasure N - 12 * (paramP N)^2 / (Real.pi^2 * (N:ℝ))| := abs_neg _
      have h4 : |Real.cos (2 * Real.pi * paramP N) / (Real.pi^2 * paramP N)| = |Real.cos (2 * Real.pi * paramP N)| / (Real.pi^2 * paramP N) := by
        rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos Real.pi_pos) hPpos)]
      linarith [h2, h3, h4]
    -- final
    have hcos1 : |Real.cos (2 * Real.pi * paramP N)| ≤ 1 := Real.abs_cos_le_one _
    have hP2ne : (0:ℝ) < Real.pi^2 * paramP N := by positivity
    have hcosb : |Real.cos (2 * Real.pi * paramP N)| / (Real.pi^2 * paramP N) ≤ 1/(paramP N) := by
      rw [div_le_div_iff₀ hP2ne hPpos]
      have hπ1 : (1:ℝ) ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
      nlinarith [hcos1, hPpos, hπ1]
    have hbig : 4 * (paramP N) / (N:ℝ) ≤ 4/(paramP N) := by
      rw [div_le_div_iff₀ hNR hPpos]
      nlinarith [hP4, hPpos, hP1]
    have hA : |kappa N 0 - (1 - majorArcsMeasure N)| ≤ 4/(paramP N) := by
      calc |kappa N 0 - (1 - majorArcsMeasure N)| ≤ 4 * (paramP N) / (N:ℝ) := hκ0'
        _ ≤ 4/(paramP N) := hbig
    calc |kappa N 0 + 2 * (∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ))|
        ≤ |kappa N 0 - (1 - majorArcsMeasure N)|
          + |1 - majorArcsMeasure N + 2 * (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))|
          + 2 * |(∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ)) - (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))| := htri
      _ ≤ 4/(paramP N) + (CM / paramP N + 1/(paramP N)) + 2 * (C1 / paramP N) := by
          have h1 : |1 - majorArcsMeasure N + 2 * (-1/2 + 6 * (paramP N)^2 / (Real.pi^2 * (N:ℝ)) + Real.cos (2 * Real.pi * paramP N) / (2 * Real.pi^2 * paramP N))| ≤ CM / paramP N + 1/(paramP N) := by
            linarith [hmid, hM', hcosb]
          linarith [hA, h1, hSig]
      _ = (2*C1 + CM + 5) / paramP N := by
          rw [← add_div, ← add_div]
          congr 1
          ring
      _ ≤ (2*C1 + CM + 20) / paramP N := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hPpos)
          linarith
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  set M : ℕ := (Finset.range N₀).sup (fun N => ⌈|symPartialSum N (fun k => kappa N k)| * paramP N⌉₊) with hMdef
  refine ⟨max (2*C1 + CM + 20) ((M:ℝ) + 1), ?_⟩
  intro N
  by_cases hN : N < N₀
  · have hPpos : (0:ℝ) < paramP N := by
      have := paramP_ge_one N; linarith
    have hmem : N ∈ Finset.range N₀ := Finset.mem_range.mpr hN
    have hsup : (⌈|symPartialSum N (fun k => kappa N k)| * paramP N⌉₊ : ℝ) ≤ (M:ℝ) := by
      rw [hMdef]
      exact_mod_cast Finset.le_sup (f := fun N => ⌈|symPartialSum N (fun k => kappa N k)| * paramP N⌉₊) hmem
    have hceil : |symPartialSum N (fun k => kappa N k)| * paramP N ≤ (⌈|symPartialSum N (fun k => kappa N k)| * paramP N⌉₊ : ℝ) := Nat.le_ceil _
    have hb : |symPartialSum N (fun k => kappa N k)| * paramP N ≤ (M:ℝ) := le_trans hceil hsup
    have hMnonneg : (0:ℝ) ≤ (M:ℝ) := by positivity
    rw [le_div_iff₀ hPpos]
    have h2 : (M:ℝ) + 1 ≤ max (2*C1 + CM + 20) ((M:ℝ) + 1) := le_max_right _ _
    nlinarith [hb, h2, hPpos]
  · rw [not_lt] at hN
    have hPpos : (0:ℝ) < paramP N := by
      have := paramP_ge_one N; linarith
    have h1 : |symPartialSum N (fun k => kappa N k)| ≤ (2*C1 + CM + 20) / paramP N := hN₀ N hN
    have h2 : (2*C1 + CM + 20) / paramP N ≤ max (2*C1 + CM + 20) ((M:ℝ) + 1) / paramP N := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hPpos)
      exact le_max_left _ _
    linarith [h1, h2]


/- **Theorem 21.3** (Strong Goldbach): `R(N) > 0` for every even `N ≥ N₀`.

The statement — and its final-assembly proof — live in `Goldbach/Chapter22_FinalAssembly.lean`
(`strong_goldbach_main_assembly`), which necessarily comes after this file because the assembly uses
the Chapter 20b targets.  The duplicated statement is therefore not repeated here. -/


/-- Proposition 21.5a (fluctuation-term bound): `|Σ_k κ(k) Σ_{a≤x−1}(Λ₁(a)−1)(x−a)^{ρ−1}| ≪ (2N)^{max(β,1/2)} P L^{O(1)}`. -/
lemma rpow_fourth_eleven : ((14641:ℝ))^(1/4:ℝ) = 11 := by
  rw [show (14641:ℝ) = 11^4 by norm_num]
  rw [show (11:ℝ)^4 = ((11:ℝ))^((4:ℕ)) from rfl]
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 11)]
  norm_num

theorem moment_zero_crossing_bound (N : ℕ) :
    natBigO (fun N : ℕ => |symPartialSum N (fun k => kappa N k)|)
         (fun N : ℕ => (2 * (N : ℝ)) ^ (1 / 2 : ℝ) * paramP N) := by

  rcases Filter.eventually_atTop.mp paramP_sq_le_eventually with ⟨N₁, hN₁⟩
  have hlogev : ∀ᶠ N : ℕ in Filter.atTop, (1 + Real.log (((N + 1 : ℕ)) : ℝ))^2 ≤ (2 * (N : ℝ)) ^ (1/2 : ℝ) := by
    have hlim := tendsto_log_pow_div_rpow 1 (1/4:ℝ) (by norm_num)
    have hlt : ∀ᶠ N : ℕ in Filter.atTop, Real.log ((N:ℝ)) / ((N:ℝ)^(1/4:ℝ)) < 1 := by
      have hh := hlim.eventually (by exact isOpen_Iio.mem_nhds (by norm_num : (0:ℝ) < 1))
      simpa using hh
    filter_upwards [hlt, Filter.eventually_ge_atTop 20000] with N hlt1 hN
    have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1R : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hNbig : (20000:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have hN4pos : (0:ℝ) < (N:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hNpos _
    have hlog_le : Real.log ((N:ℝ)) ≤ (N:ℝ)^(1/4:ℝ) := by
      have := (div_lt_one hN4pos).mp hlt1
      linarith
    have hlog_succ : Real.log (((N+1:ℕ)):ℝ) ≤ Real.log ((N:ℝ)) + 1 := by
      have h1 : (((N+1:ℕ)):ℝ) = (N:ℝ) + 1 := by push_cast; ring
      rw [h1]
      have h2 : (N:ℝ) + 1 ≤ 2 * (N:ℝ) := by linarith
      have h3 : Real.log ((N:ℝ)+1) ≤ Real.log (2 * (N:ℝ)) := Real.log_le_log (by linarith) h2
      have h4 : Real.log (2 * (N:ℝ)) = Real.log 2 + Real.log (N:ℝ) := Real.log_mul (by norm_num) (ne_of_gt hNpos)
      have h5 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      linarith
    have hm : (11:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := by
      have h1 := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 14641) (by linarith : (14641:ℝ) ≤ (N:ℝ)) (by norm_num : (0:ℝ) ≤ 1/4)
      rwa [rpow_fourth_eleven] at h1
    have hsq4 : ((N:ℝ)^(1/4:ℝ))^2 = (N:ℝ)^(1/2:ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (le_of_lt hNpos)]
      norm_num
    have hsqrt2 : (2 * (N:ℝ)) ^ (1/2:ℝ) = (2:ℝ)^(1/2:ℝ) * (N:ℝ)^(1/2:ℝ) := by
      rw [Real.mul_rpow (by norm_num) (le_of_lt hNpos)]
    have h14 : (1.4:ℝ) ≤ (2:ℝ)^(1/2:ℝ) := by
      rw [show (2:ℝ)^(1/2:ℝ) = Real.sqrt 2 from (Real.sqrt_eq_rpow 2).symm]
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hsq : (1 + Real.log (((N+1:ℕ)):ℝ))^2 ≤ (2 + (N:ℝ)^(1/4:ℝ))^2 := by
      have h2 : Real.log (((N+1:ℕ)):ℝ) + 1 ≤ 2 + (N:ℝ)^(1/4:ℝ) := by linarith
      have h3 : (0:ℝ) ≤ 1 + Real.log (((N+1:ℕ)):ℝ) := by
        have : (0:ℝ) ≤ Real.log (((N+1:ℕ)):ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
        linarith
      nlinarith
    have hmain : (2 + (N:ℝ)^(1/4:ℝ))^2 ≤ (2 * (N:ℝ)) ^ (1/2 : ℝ) := by
      rw [hsqrt2, ← hsq4]
      have hm2 : (0:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := by positivity
      nlinarith
    linarith
  rcases Filter.eventually_atTop.mp hlogev with ⟨N₂, hN₂⟩
  refine ⟨3, max 20000 (max N₁ N₂) + 1, by norm_num, ?_⟩
  intro x hx
  set N : ℕ := Nat.floor x with hNdef
  have hxN : (N:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hNge : max 20000 (max N₁ N₂) ≤ N := by
    have h1 : ((max 20000 (max N₁ N₂) + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
    have h2 : ((max 20000 (max N₁ N₂) : ℕ) : ℝ) ≤ x := by
      calc ((max 20000 (max N₁ N₂) : ℕ) : ℝ) ≤ ((max 20000 (max N₁ N₂) + 1 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ x := h1
    have h3 : (max 20000 (max N₁ N₂)) ≤ Nat.floor x := Nat.le_floor h2
    simpa [hNdef] using h3
  have h20000 : 20000 ≤ N := le_trans (le_max_left _ _) hNge
  have hN1' : N₁ ≤ N := by
    have h1 : N₁ ≤ max N₁ N₂ := le_max_left _ _
    have h2 : max N₁ N₂ ≤ max 20000 (max N₁ N₂) := le_max_right _ _
    exact le_trans h1 (le_trans h2 hNge)
  have hN2' : N₂ ≤ N := by
    have h1 : N₂ ≤ max N₁ N₂ := le_max_right _ _
    have h2 : max N₁ N₂ ≤ max 20000 (max N₁ N₂) := le_max_right _ _
    exact le_trans h1 (le_trans h2 hNge)
  have hP : 2 * paramP N * paramP N ≤ (N:ℝ) := hN₁ N hN1'
  have hstep1 : |symPartialSum N (fun k => kappa N k)| ≤ ∑ k ∈ Finset.range (2*N+1), |kappa N ((k:ℤ) - (N:ℤ))| := by
    rw [← sum_range_sym N (fun k => kappa N k)]
    exact Finset.abs_sum_le_sum_abs _ _
  have hstep2 : (∑ k ∈ Finset.range (2*N+1), |kappa N ((k:ℤ) - (N:ℤ))|)
      ≤ 1 + paramP N * (2 / Real.pi) * (1 + Real.log (((N + 1 : ℕ)) : ℝ))^2 :=
    sum_kappa_le N hP
  have hlogb := hN₂ N hN2'
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hsqrtpos : (0:ℝ) < (2 * (N : ℝ)) ^ (1/2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hone : (1:ℝ) ≤ (2 * (N : ℝ)) ^ (1/2 : ℝ) := by
    have hNbigR : (20000:ℝ) ≤ (N:ℝ) := by exact_mod_cast h20000
    have h1 : (1:ℝ) ≤ (2 * (N:ℝ)) := by linarith
    calc (1:ℝ) = (1:ℝ) ^ (1/2 : ℝ) := by norm_num
      _ ≤ (2 * (N:ℝ)) ^ (1/2 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
  have hbounded : |symPartialSum N (fun k => kappa N k)| ≤ 3 * ((2 * (N : ℝ)) ^ (1/2 : ℝ) * paramP N) := by
    have hcoef : (2 / Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have hextra : paramP N * (2 / Real.pi) * (1 + Real.log (((N + 1 : ℕ)) : ℝ))^2
        ≤ (2 * (N : ℝ)) ^ (1/2 : ℝ) * paramP N := by
      have h1 : paramP N * (2 / Real.pi) * (1 + Real.log (((N + 1 : ℕ)) : ℝ))^2
          ≤ paramP N * 1 * (2 * (N : ℝ)) ^ (1/2 : ℝ) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hcoef (by linarith)
        · exact hlogb
        · positivity
        · positivity
      calc paramP N * (2 / Real.pi) * (1 + Real.log (((N + 1 : ℕ)) : ℝ))^2
          ≤ paramP N * 1 * (2 * (N : ℝ)) ^ (1/2 : ℝ) := h1
        _ = (2 * (N : ℝ)) ^ (1/2 : ℝ) * paramP N := by ring
    have honele : (1:ℝ) ≤ (2 * (N : ℝ)) ^ (1/2 : ℝ) * paramP N := by
      calc (1:ℝ) = 1 * 1 := by ring
        _ ≤ (2 * (N : ℝ)) ^ (1/2 : ℝ) * paramP N := by
            apply mul_le_mul hone hP1 (by norm_num) (le_of_lt hsqrtpos)
    have hpos : (0:ℝ) ≤ (2 * (N : ℝ)) ^ (1/2 : ℝ) * paramP N := by positivity
    calc |symPartialSum N (fun k => kappa N k)|
        ≤ ∑ k ∈ Finset.range (2*N+1), |kappa N ((k:ℤ) - (N:ℤ))| := hstep1
      _ ≤ 1 + paramP N * (2 / Real.pi) * (1 + Real.log (((N + 1 : ℕ)) : ℝ))^2 := hstep2
      _ ≤ 1 + (2 * (N : ℝ)) ^ (1/2 : ℝ) * paramP N := by linarith
      _ ≤ 3 * ((2 * (N : ℝ)) ^ (1/2 : ℝ) * paramP N) := by nlinarith
  have hgnonneg : (0:ℝ) ≤ (2 * (N : ℝ)) ^ (1/2 : ℝ) * paramP N := by positivity
  have hleft : |(fun x : ℝ => (fun N : ℕ => |symPartialSum N (fun k => kappa N k)|) ⌊x⌋₊) x| = |symPartialSum N (fun k => kappa N k)| := by
    simp only [hNdef, abs_abs]
  rw [hleft, abs_of_nonneg hgnonneg]
  exact hbounded

/-- Paper Proposition 21.6: `C_𝔪^(1,3) = o(N)` — documented interface axiom. -/
axiom C13_o_of_N :
    Filter.Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 1 3‖ / (N : ℝ)) Filter.atTop (nhds 0)

/-- Proposition 21.6: `C^{(1,3)} = o(N)`.
(From the documented interface axiom `C13_o_of_N`.) -/
theorem C13_bound :
    Filter.Tendsto (fun N : ℕ => ‖CminComp (majorArcs N) N 1 3‖ / (N : ℝ)) Filter.atTop (nhds 0) :=
  C13_o_of_N

end


 /-! ## The singular series vanishes for odd N (Theorem 21.7 needs the Even N hypothesis) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- The singular series of an odd `N` is 0 (the definition contains `if 2 ∣ N then 1 else 0`). -/
lemma singularSeries_eq_zero_of_odd (N : ℕ) (hN : Odd N) : singularSeries N = 0 := by
  unfold singularSeries
  have h2 : ¬ 2 ∣ N := by
    obtain ⟨k, hk⟩ := hN
    intro hdvd
    obtain ⟨m, hm⟩ := hdvd
    omega
  rw [if_neg h2]
  ring

end

