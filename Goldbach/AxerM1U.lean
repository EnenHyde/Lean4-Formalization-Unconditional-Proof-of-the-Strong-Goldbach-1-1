import Goldbach.Chapter15_TypeIEstimate
import Goldbach.Chapter17_Ramanujan
import Mathlib.NumberTheory.Harmonic.Bounds

open scoped BigOperators
open Classical
noncomputable section

/-! ## Axer's lemma: `M1U → 0` (self-contained) -/

/-- `μ(n) = M(n) - M(n-1)` for `n > 0`. -/
lemma axer_mertensM_diff (n : ℕ) (hn : 0 < n) :
    moebius n = mertensM (n : ℝ) - mertensM ((n - 1 : ℕ) : ℝ) := by
  rw [mertensM_natCast n, mertensM_natCast (n - 1)]
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hn)]
  rw [Finset.sum_range_succ]
  ring

/-- `S(D) = ∑_{1≤n≤D} μ(n)/n`. -/
def axerInvSum (D : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (D + 1)).filter (fun n => 0 < n), moebius n / (n : ℝ)

/-- Fractional part `{D/n} = D/n - ⌊D/n⌋`. -/
def axerFrac (D n : ℕ) : ℝ :=
  (D : ℝ) / (n : ℝ) - (Nat.floor ((D : ℝ) / (n : ℝ)) : ℝ)

/-- `T(D) = ∑_{1≤n≤D} μ(n){D/n}`. -/
def axerFracSum (D : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (D + 1)).filter (fun n => 0 < n), moebius n * axerFrac D n

/-- `{n ∈ range(D+1) : 0 < n} = Icc 1 D`. -/
lemma axer_filter_pos_eq_Icc (D : ℕ) :
    (Finset.range (D + 1)).filter (fun n => 0 < n) = Finset.Icc 1 D := by
  ext n
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · intro h; exact ⟨Nat.succ_le_iff.mpr h.2, Nat.lt_succ_iff.mp h.1⟩
  · intro h; exact ⟨Nat.lt_succ_iff.mpr h.2, Nat.succ_le_iff.mp h.1⟩

/-- `Ioc a b = Icc (a+1) b`. -/
lemma axer_Ioc_eq_Icc_succ (a b : ℕ) : Finset.Ioc a b = Finset.Icc (a + 1) b := by
  ext x
  rw [Finset.mem_Ioc, Finset.mem_Icc, Nat.succ_le_iff]

/-- Split `Icc a b` at `c`. -/
lemma axer_Icc_split (a c b : ℕ) (hac : a ≤ c) (hcb : c ≤ b) :
    Finset.Icc a b = Finset.Icc a c ∪ Finset.Icc (c + 1) b := by
  ext x
  rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · intro hx
    by_cases hxc : x ≤ c
    · left; exact ⟨hx.1, hxc⟩
    · right; exact ⟨Nat.succ_le_iff.mpr (lt_of_not_ge hxc), hx.2⟩
  · intro hx
    rcases hx with hx | hx
    · exact ⟨hx.1, le_trans hx.2 hcb⟩
    · exact ⟨le_trans hac (le_of_lt (Nat.succ_le_iff.mp hx.1)), hx.2⟩

/-- Möbius inversion (floor form): `Σ_{n≤D} μ(n)⌊D/n⌋ = 1_{D≠0}`. -/
lemma axer_sum_moebius_floor_eq_ite (D : ℕ) :
    (∑ n ∈ (Finset.range (D + 1)).filter (fun n => 0 < n),
      moebius n * ((Nat.floor ((D : ℝ) / (n : ℝ))) : ℝ)) =
      (if D = 0 then 0 else 1 : ℝ) := by
  have hfloor : (∑ n ∈ (Finset.range (D + 1)).filter (fun n => 0 < n),
      moebius n * ((Nat.floor ((D : ℝ) / (n : ℝ))) : ℝ)) =
      ∑ n ∈ (Finset.range (D + 1)).filter (fun n => 0 < n), moebius n * ((D / n : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Nat.floor_div_eq_div (K := ℝ) D n]
  rw [hfloor]
  have hswap := sum_divisors_swap (M := ℝ) D (fun d _ => moebius d)
  have hlhs : (∑ n ∈ Finset.range (D + 1), ∑ d ∈ n.divisors, moebius d) = (if D = 0 then 0 else 1 : ℝ) := by
    rw [Finset.sum_congr rfl (fun n _ => sum_moebius n)]
    by_cases hD : D = 0
    · subst D; simp
    · simp [Finset.sum_ite_eq, hD]
  have hrhs : (∑ d ∈ (Finset.range (D + 1)).filter (fun d => 0 < d),
      ∑ m ∈ (Finset.range (D / d + 1)).filter (fun m => 0 < m), moebius d) =
      (∑ d ∈ (Finset.range (D + 1)).filter (fun d => 0 < d), moebius d * ((D / d : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [card_range_filter_pos (D / d)]
    ring
  calc
    (∑ n ∈ (Finset.range (D + 1)).filter (fun n => 0 < n), moebius n * ((D / n : ℕ) : ℝ))
        = (∑ d ∈ (Finset.range (D + 1)).filter (fun d => 0 < d),
            ∑ m ∈ (Finset.range (D / d + 1)).filter (fun m => 0 < m), moebius d) := hrhs.symm
    _ = (∑ n ∈ Finset.range (D + 1), ∑ d ∈ n.divisors, moebius d) := hswap.symm
    _ = (if D = 0 then 0 else 1 : ℝ) := hlhs

lemma axer_sum_moebius_floor_eq_one (D : ℕ) (hD : 1 ≤ D) :
    (∑ n ∈ (Finset.range (D + 1)).filter (fun n => 0 < n),
      moebius n * ((Nat.floor ((D : ℝ) / (n : ℝ))) : ℝ)) = 1 := by
  rw [axer_sum_moebius_floor_eq_ite D]
  have hD0 : D ≠ 0 := by omega
  simp [hD0]

/-- `fracDiv D n = D/n - (D/n)` (Nat division). -/
lemma axerFrac_eq (D n : ℕ) : axerFrac D n = (D : ℝ) / (n : ℝ) - ((D / n : ℕ) : ℝ) := by
  unfold axerFrac
  rw [Nat.floor_div_eq_div (K := ℝ) D n]

/-- `fracDiv D n = (D % n) / n`. -/
lemma axerFrac_eq_mod_div (D n : ℕ) (hn : 0 < n) :
    axerFrac D n = ((D % n : ℕ) : ℝ) / (n : ℝ) := by
  rw [axerFrac_eq]
  have hD : (D : ℝ) = (n : ℝ) * ((D / n : ℕ) : ℝ) + ((D % n : ℕ) : ℝ) := by
    have h : (n * (D / n) + D % n : ℕ) = D := Nat.div_add_mod D n
    have h' := congrArg (fun k : ℕ => (k : ℝ)) h
    rw [Nat.cast_add, Nat.cast_mul] at h'
    exact h'.symm
  rw [hD]
  field_simp [ne_of_gt (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))]
  ring

lemma axerFrac_nonneg (D n : ℕ) (hn : 0 < n) : 0 ≤ axerFrac D n := by
  rw [axerFrac_eq_mod_div D n hn]
  exact div_nonneg (by exact_mod_cast (Nat.zero_le (D % n))) (by exact_mod_cast hn.le)

lemma axerFrac_lt_one (D n : ℕ) (hn : 0 < n) : axerFrac D n < 1 := by
  rw [axerFrac_eq_mod_div D n hn]
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [div_lt_iff₀ hnR]
  simp only [one_mul]
  exact_mod_cast (Nat.mod_lt D hn)

lemma axer_abs_frac_le_one (D n : ℕ) (hn : 0 < n) : |axerFrac D n| ≤ 1 := by
  have hnonneg : 0 ≤ axerFrac D n := axerFrac_nonneg D n hn
  have hlt : axerFrac D n < 1 := axerFrac_lt_one D n hn
  rw [abs_of_nonneg hnonneg]
  linarith

lemma axerFrac_self_eq_zero (D : ℕ) (hD : 0 < D) : axerFrac D D = 0 := by
  rw [axerFrac_eq_mod_div D D hD]
  rw [Nat.mod_self]
  simp

lemma axerFrac_diff_bound (D n : ℕ) (hn : 0 < n) :
    |axerFrac D n - axerFrac D (n + 1)| ≤
      (D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) + (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ)) := by
  have hdecomp : axerFrac D n - axerFrac D (n + 1) =
      ((D : ℝ) / (n : ℝ) - (D : ℝ) / ((n + 1 : ℕ) : ℝ)) -
        (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ)) := by
    rw [axerFrac_eq D n, axerFrac_eq D (n + 1)]
    ring
  rw [hdecomp]
  have ha : (D : ℝ) / (n : ℝ) - (D : ℝ) / ((n + 1 : ℕ) : ℝ) = (D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    field_simp [ne_of_gt (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)),
      ne_of_gt (by linarith [((by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)))] : (0 : ℝ) < (n : ℝ) + 1)]
    ring
  rw [ha]
  have ha_nonneg : 0 ≤ (D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
  have hk_nonneg : 0 ≤ ((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ) := by
    have hle : (D / (n + 1) : ℕ) ≤ (D / n : ℕ) :=
      Nat.div_le_div_left (c := n) (b := n + 1) (a := D) (Nat.le_succ n) hn
    exact sub_nonneg.mpr (by exact_mod_cast hle)
  have htri : |(D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) - (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ))| ≤
      |(D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ)| + |((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ)| := by
    calc
      |(D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) - (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ))|
          = |(D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) + (-(((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ)))| := by rw [sub_eq_add_neg]
      _ ≤ |(D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ)| + |-(((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ))| := abs_add_le _ _
      _ = |(D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ)| + |((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ)| := by rw [abs_neg]
  calc
    |(D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) - (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ))|
        ≤ |(D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ)| + |((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ)| := htri
    _ = (D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) + (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ)) := by
          rw [abs_of_nonneg ha_nonneg, abs_of_nonneg hk_nonneg]

/-- Partial harmonic bound: `Σ_{a≤n≤b} 1/n ≤ harmonic b`. -/
lemma axer_sum_inv_Icc_le_harmonic (a b : ℕ) (ha : 0 < a) :
    (∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ)) ≤ (harmonic b : ℝ) := by
  have hharm : (harmonic b : ℝ) = ∑ n ∈ Finset.Icc 1 b, (1 : ℝ) / (n : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  rw [hharm]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => by positivity)
  intro n hn
  rw [Finset.mem_Icc] at hn ⊢
  exact ⟨le_trans (Nat.succ_le_iff.mpr ha) hn.1, hn.2⟩

/-- Partial harmonic bound: `Σ_{a≤n≤b} 1/n ≤ 1 + log b`. -/
lemma axer_sum_inv_Icc_le_log (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    (∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (b : ℝ) := by
  calc
    (∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ)) ≤ (harmonic b : ℝ) := axer_sum_inv_Icc_le_harmonic a b ha
    _ ≤ 1 + Real.log (b : ℝ) := harmonic_le_one_add_log b

/-- Discrete Abel: `Σ_{a≤n≤b} n·(g n − g(n+1)) = a·g a + Σ g − b·g(b+1)`. -/
lemma axer_sum_mul_sub_succ_eq (a b : ℕ) (hab : a ≤ b) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc a b, (n : ℝ) * (g n - g (n + 1))) =
      (a : ℝ) * g a + (∑ n ∈ Finset.Icc (a + 1) b, g n) - (b : ℝ) * g (b + 1) := by
  refine Nat.le_induction (m := a)
    (P := fun k _ => (∑ n ∈ Finset.Icc a k, (n : ℝ) * (g n - g (n + 1))) =
      (a : ℝ) * g a + (∑ n ∈ Finset.Icc (a + 1) k, g n) - (k : ℝ) * g (k + 1)) ?_ ?_ b hab
  · rw [Finset.Icc_self, Finset.Icc_eq_empty (by omega : ¬ a + 1 ≤ a)]
    simp
    ring
  · intro n hn ih
    rw [Finset.sum_Icc_succ_top (by omega : a ≤ n + 1)]
    rw [ih]
    rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ n + 1)]
    push_cast
    ring

/-- Tail Abel (summation by parts) for the Möbius function, `Ioc` form. -/
lemma axer_tail_abel_Ioc (y D : ℕ) (hyD : y < D) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc y D, moebius n * f n) =
      mertensM (D : ℝ) * f D - mertensM (y : ℝ) * f (y + 1)
      - ∑ n ∈ Finset.Ioc y (D - 1), mertensM (n : ℝ) * (f (n + 1) - f n) := by
  have habel := Finset.sum_Ioc_by_parts (R := ℝ) (M := ℝ) (f := f) (g := fun i => moebius i) (m := y) (n := D) hyD
  simpa only [mertensM_natCast, mul_comm, mul_left_comm, mul_assoc, smul_eq_mul] using habel

/-- `D · S(D) = Σ μ(n)·D/n`. -/
lemma axer_invSum_mul_D (D : ℕ) :
    (D : ℝ) * axerInvSum D =
      ∑ n ∈ (Finset.range (D + 1)).filter (fun n => 0 < n), moebius n * ((D : ℝ) / (n : ℝ)) := by
  unfold axerInvSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hn).2
  field_simp [ne_of_gt hnpos]

/-- `S(D) = (1 + T(D)) / D`. -/
lemma axer_invSum_eq_div (D : ℕ) (hD : 1 ≤ D) :
    axerInvSum D = (1 + axerFracSum D) / (D : ℝ) := by
  have h := axer_invSum_mul_D D
  have hsplit : (∑ n ∈ (Finset.range (D + 1)).filter (fun n => 0 < n), moebius n * ((D : ℝ) / (n : ℝ))) =
      (∑ n ∈ (Finset.range (D + 1)).filter (fun n => 0 < n), moebius n * ((Nat.floor ((D : ℝ) / (n : ℝ))) : ℝ)) +
        axerFracSum D := by
    unfold axerFracSum axerFrac
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    ring
  rw [hsplit] at h
  rw [axer_sum_moebius_floor_eq_one D hD] at h
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hD)
  rw [eq_div_iff (ne_of_gt hDpos), mul_comm]
  exact h

/-- `M1U (U : ℝ) = S(U)` for `U : ℕ`. -/
lemma axer_M1U_natCast (U : ℕ) : M1U (U : ℝ) = axerInvSum U := by
  simp only [M1U, axerInvSum, Nat.ceil_natCast]

/-! ## Growth lemmas -/

/-- `(log U)^(-k) → 0` for `k > 0`. -/
lemma axer_tendsto_log_rpow_neg (k : ℝ) (hk : 0 < k) :
    Filter.Tendsto (fun U : ℕ => (Real.log (U : ℝ)) ^ (-k)) Filter.atTop (nhds 0) := by
  exact (tendsto_rpow_neg_atTop hk).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- `(Nat.sqrt U : ℝ) / U → 0`. -/
lemma axer_tendsto_sqrt_div :
    Filter.Tendsto (fun U : ℕ => (Nat.sqrt U : ℝ) / (U : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero' (f := fun U : ℕ => (Nat.sqrt U : ℝ) / (U : ℝ)) (g := fun U : ℕ => (U : ℝ) ^ (-(1 / 2 : ℝ))) ?_ ?_ ?_
  · filter_upwards with U
    exact div_nonneg (by exact_mod_cast (Nat.zero_le (Nat.sqrt U))) (by exact_mod_cast (Nat.zero_le U))
  · filter_upwards [Filter.eventually_gt_atTop 0] with U hU
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
    calc
      (Nat.sqrt U : ℝ) / (U : ℝ) ≤ Real.sqrt (U : ℝ) / (U : ℝ) :=
        div_le_div_of_nonneg_right (Nat_sqrt_le_real_sqrt U) (by exact_mod_cast (Nat.zero_le U))
      _ = (U : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, div_eq_mul_inv]
          rw [show (U : ℝ)⁻¹ = (U : ℝ) ^ (-1 : ℝ) by
            rw [Real.rpow_neg (le_of_lt hUpos)]
            simp]
          rw [← Real.rpow_add hUpos (1 / 2 : ℝ) (-1 : ℝ)]
          norm_num
  · exact (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp (tendsto_natCast_atTop_atTop)

/-- `e^{-c√log U}·(1 + log U) → 0` for `c > 0`. -/
lemma axer_tendsto_exp_neg_c_sqrt_log_mul (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun U : ℕ => Real.exp (-c * Real.sqrt (Real.log (U : ℝ))) * (1 + Real.log (U : ℝ))) Filter.atTop (nhds 0) := by
  have hu : Filter.Tendsto (fun U : ℕ => Real.sqrt (Real.log (U : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hg : Filter.Tendsto (fun u : ℝ => Real.exp (-c * u) * (1 + u ^ 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℝ => Real.exp (-c * u)) Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun u : ℝ => c * u) Filter.atTop Filter.atTop := Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
      have h' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h
      refine h'.congr' ?_
      filter_upwards with u
      simp
    have h2 : Filter.Tendsto (fun u : ℝ => Real.exp (-c * u) * u ^ 2) Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun u : ℝ => c * u) Filter.atTop Filter.atTop := Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
      have h' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h
      have h'u : Filter.Tendsto (fun u : ℝ => (c * u) ^ 2 * Real.exp (-(c * u))) Filter.atTop (nhds 0) := by
        exact h'
      have h'' : Filter.Tendsto (fun u : ℝ => (1 / c ^ 2) * ((c * u) ^ 2 * Real.exp (-(c * u)))) Filter.atTop (nhds 0) := by
        convert h'u.const_mul (1 / c ^ 2) using 1
        ext u
        field_simp
        ring
      simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv, one_mul] using h''.congr' (by filter_upwards with u; field_simp [ne_of_gt (pow_pos hc 2)])
    have hadd : Filter.Tendsto (fun u : ℝ => Real.exp (-c * u) * (1 + u ^ 2)) Filter.atTop (nhds 0) := by
      have hsum : (fun u : ℝ => Real.exp (-c * u) * (1 + u ^ 2)) = fun u => Real.exp (-c * u) + Real.exp (-c * u) * u ^ 2 := by
        funext u; ring
      rw [hsum]
      simpa [mul_comm, mul_left_comm, mul_assoc] using (h1.add h2)
    exact hadd
  have hcomp := hg.comp hu
  refine hcomp.congr' ?_
  filter_upwards with U
  by_cases hU : U = 0
  · subst U; simp
  · have hlog : 0 ≤ Real.log (U : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hU)) : (1 : ℝ) ≤ (U : ℝ))
    simp [Real.sq_sqrt hlog]

/-- `e^{-c√log x}` is antitone on `[1, ∞)`. -/
lemma axer_exp_neg_sqrt_log_antitone (c : ℝ) (hc : 0 < c) :
    ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      Real.exp (-c * Real.sqrt (Real.log b)) ≤ Real.exp (-c * Real.sqrt (Real.log a)) := by
  intro a b ha1 hab
  have hapos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log hapos hab
  have hsqrt : Real.sqrt (Real.log a) ≤ Real.sqrt (Real.log b) := Real.sqrt_le_sqrt hlog
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsqrt (le_of_lt hc)])

/-- Eventually `(log U)/3 ≤ log (Nat.sqrt U)`. -/
lemma axer_log_sqrt_ge_third : ∀ᶠ U : ℕ in Filter.atTop,
    (Real.log (U : ℝ)) / 3 ≤ Real.log (Nat.sqrt U : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 64] with U hU
  have hU64 : (64 : ℕ) ≤ U := hU
  have hUpos : 0 < U := by omega
  have hUreal : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hUpos
  have hsqrt_lower : (Real.sqrt (U : ℝ)) / 2 ≤ (Nat.sqrt U : ℝ) := by
    have h1 : Real.sqrt (U : ℝ) ≤ (Nat.sqrt U : ℝ) + 1 := by
      have hlt : Real.sqrt (U : ℝ) < (Nat.sqrt U : ℝ) + 1 := by
        exact (Real.sqrt_lt (by exact_mod_cast (Nat.zero_le U) : 0 ≤ (U : ℝ)) (by positivity : 0 ≤ ((Nat.sqrt U : ℕ) : ℝ) + 1)).mpr (by
          exact_mod_cast (by simpa [pow_two] using (Nat.sqrt_lt.mp (Nat.lt_succ_self (Nat.sqrt U)))))
      exact hlt.le
    -- sqrt U ≥ 2 since U ≥ 4, so sqrt U - 1 ≥ sqrt U / 2
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (U : ℝ) := by
      have h4U : (4 : ℝ) ≤ (U : ℝ) := by
        have h64 : (64 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU64
        nlinarith
      have h2 : (2 : ℝ) = Real.sqrt (4 : ℝ) := by
        norm_num
      rw [h2]
      exact Real.sqrt_le_sqrt h4U
    nlinarith [h1, hsqrt_ge2]
  -- log(sqrt U / 2) ≤ log (Nat.sqrt U)
  have hlog_le : Real.log ((Real.sqrt (U : ℝ)) / 2) ≤ Real.log (Nat.sqrt U : ℝ) := by
    refine Real.log_le_log ?_ hsqrt_lower
    positivity
  -- log(sqrt U / 2) = (log U)/2 - log 2 ≥ (log U)/3 for U ≥ 64
  have hlog_eq : Real.log ((Real.sqrt (U : ℝ)) / 2) = (Real.log (U : ℝ)) / 2 - Real.log 2 := by
    rw [Real.log_div (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hUpos))) (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Real.log_sqrt (by exact_mod_cast (Nat.zero_le U) : 0 ≤ (U : ℝ))]
  have hmain : (Real.log (U : ℝ)) / 3 ≤ (Real.log (U : ℝ)) / 2 - Real.log 2 := by
    have hlog64 : Real.log (64 : ℝ) ≤ Real.log (U : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hU64)
    have hlog64val : Real.log (64 : ℝ) = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
      norm_num
    nlinarith [hlog64, hlog64val]
  exact le_trans hmain (le_trans hlog_eq.symm.le hlog_le)

/-- `e^{-c√log(Nat.sqrt U)}·(1+log U) → 0` for `c > 0`. -/
lemma axer_tendsto_exp_neg_c_sqrt_log_sqrt_mul (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun U : ℕ => Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ))) Filter.atTop (nhds 0) := by
  let c' : ℝ := c / Real.sqrt 3
  have hc' : 0 < c' := div_pos hc (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ)))
  have hle : ∀ᶠ U : ℕ in Filter.atTop,
      Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ)) ≤
        Real.exp (-c' * Real.sqrt (Real.log (U : ℝ))) * (1 + Real.log (U : ℝ)) := by
    filter_upwards [axer_log_sqrt_ge_third, Filter.eventually_gt_atTop 0] with U hlog hUpos
    have hlogU : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr hUpos) : (1 : ℝ) ≤ (U : ℝ))
    have hsqrt : Real.sqrt (Real.log (U : ℝ) / 3) ≤ Real.sqrt (Real.log (Nat.sqrt U : ℝ)) := Real.sqrt_le_sqrt hlog
    have harg : -c * Real.sqrt (Real.log (Nat.sqrt U : ℝ)) ≤ -c' * Real.sqrt (Real.log (U : ℝ)) := by
      -- √(log U)/√3 ≤ √log(Nat.sqrt U)
      have h1 : Real.sqrt (Real.log (U : ℝ)) / Real.sqrt 3 ≤ Real.sqrt (Real.log (Nat.sqrt U : ℝ)) := by
        rw [← Real.sqrt_div hlogU]
        exact hsqrt
      have h2 : c' * Real.sqrt (Real.log (U : ℝ)) = c * (Real.sqrt (Real.log (U : ℝ)) / Real.sqrt 3) := by
        dsimp [c']
        field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : 0 < (3 : ℝ)))]
      have hle2 : c * (Real.sqrt (Real.log (U : ℝ)) / Real.sqrt 3) ≤ c * Real.sqrt (Real.log (Nat.sqrt U : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
      simpa [h2, mul_comm, mul_left_comm, mul_assoc] using hle2
    have hexp := Real.exp_le_exp.mpr harg
    exact mul_le_mul_of_nonneg_right hexp (add_nonneg zero_le_one hlogU)
  have htarget : Filter.Tendsto (fun U : ℕ => Real.exp (-c' * Real.sqrt (Real.log (U : ℝ))) * (1 + Real.log (U : ℝ))) Filter.atTop (nhds 0) :=
    axer_tendsto_exp_neg_c_sqrt_log_mul c' hc'
  refine squeeze_zero' ?_ ?_ htarget
  · filter_upwards with U
    positivity
  · exact hle

/-! ## The Axer bound -/

/-- Axer's bound: `|T(D)| ≤ √D + C·D·e^{-c√log√D}·(1+log D)`. -/
lemma axer_FracSum_bound (c C : ℝ) (hc : 0 < c) (hC : 0 < C) (x₀ : ℝ)
    (hM : ∀ x : ℝ, x₀ ≤ x → |mertensM x| ≤ C * |x * Real.exp (-c * Real.sqrt (Real.log x))|) :
    ∀ᶠ D : ℕ in Filter.atTop,
      |axerFracSum D| ≤ (Nat.sqrt D : ℝ) +
        8 * (C + 1) * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt D : ℝ))) * (1 + Real.log (D : ℝ)) := by
  let N₀ : ℕ := max 5 ((Nat.ceil (max x₀ 1)) ^ 2 + 1)
  filter_upwards [Filter.eventually_ge_atTop N₀] with D hD
  let y : ℕ := Nat.sqrt D
  have hD5 : 5 ≤ D := le_trans (le_max_left 5 ((Nat.ceil (max x₀ 1)) ^ 2 + 1)) hD
  have hD4 : 4 ≤ D := by omega
  have hDpos : 0 < D := by omega
  have hypos : 0 < y := Nat.sqrt_pos.mpr hDpos
  have hy1 : 1 ≤ y := Nat.succ_le_iff.mpr hypos
  have hyD : y ≤ D := Nat.sqrt_le_self D
  have hyDlt : y < D := Nat.sqrt_lt_self (by omega : 1 < D)
  have hyD2 : y + 2 ≤ D := by
    have hD4R : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
    have hsqrt : (y : ℝ) ≤ Real.sqrt (D : ℝ) := Nat_sqrt_le_real_sqrt D
    have hsqrtD : Real.sqrt (D : ℝ) ≤ (D : ℝ) - 2 := by
      rw [Real.sqrt_le_left (by nlinarith : 0 ≤ (D : ℝ) - 2)]
      nlinarith
    have h : (y : ℝ) + 2 ≤ (D : ℝ) := by nlinarith
    exact_mod_cast h
  have hx0 : x₀ ≤ (y : ℝ) := by
    have hceil : Nat.ceil (max x₀ 1) ≤ y := by
      rw [Nat.le_sqrt']
      have hsq : (Nat.ceil (max x₀ 1)) ^ 2 + 1 ≤ D := le_trans (le_max_right 5 ((Nat.ceil (max x₀ 1)) ^ 2 + 1)) hD
      exact Nat.le_of_succ_le hsq
    have h1 : max x₀ 1 ≤ (Nat.ceil (max x₀ 1) : ℝ) := Nat.le_ceil (max x₀ 1)
    have h2 : (Nat.ceil (max x₀ 1) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hceil
    have h3 : x₀ ≤ max x₀ 1 := le_max_left x₀ 1
    exact le_trans h3 (le_trans h1 h2)
  -- split axerFracSum into the low part (n ≤ y) and the high part (n > y)
  have hsplit : axerFracSum D = (∑ n ∈ Finset.Icc 1 y, moebius n * axerFrac D n) +
      (∑ n ∈ Finset.Ioc y D, moebius n * axerFrac D n) := by
    unfold axerFracSum
    rw [axer_filter_pos_eq_Icc D]
    rw [axer_Icc_split 1 y D hy1 hyD]
    rw [← axer_Ioc_eq_Icc_succ y D]
    rw [Finset.sum_union]
    · rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Finset.mem_Icc] at hn1
      rw [Finset.mem_Ioc] at hn2
      omega
  -- low part bound
  have hfirst : |∑ n ∈ Finset.Icc 1 y, moebius n * axerFrac D n| ≤ (y : ℝ) := by
    calc
      |∑ n ∈ Finset.Icc 1 y, moebius n * axerFrac D n|
          ≤ ∑ n ∈ Finset.Icc 1 y, |moebius n * axerFrac D n| :=
            Finset.abs_sum_le_sum_abs (fun n => moebius n * axerFrac D n) (Finset.Icc 1 y)
      _ = ∑ n ∈ Finset.Icc 1 y, |moebius n| * |axerFrac D n| := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [abs_mul]
      _ ≤ ∑ n ∈ Finset.Icc 1 y, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hnpos : 0 < n := by
            rw [Finset.mem_Icc] at hn
            exact Nat.succ_le_iff.mp hn.1
          nlinarith [moebius_abs_le_one n, axer_abs_frac_le_one D n hnpos, abs_nonneg (axerFrac D n)]
      _ = (y : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (Finset.Icc 1 y).card = y := by
            rw [← axer_filter_pos_eq_Icc y]
            exact card_range_filter_pos y
          exact_mod_cast hcard
  -- high part bound
  have htail : |∑ n ∈ Finset.Ioc y D, moebius n * axerFrac D n| ≤
      7 * C * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (D : ℝ)) := by
    have hMy : |mertensM (y : ℝ)| ≤ C * (y : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) := by
      have hx0y : x₀ ≤ (y : ℝ) := hx0
      have h := hM (y : ℝ) hx0y
      simpa [abs_mul, abs_of_pos (by exact_mod_cast hypos : (0 : ℝ) < (y : ℝ)), abs_of_pos (Real.exp_pos _), mul_assoc] using h
    have hfrac_y : |axerFrac D (y + 1)| ≤ 1 := axer_abs_frac_le_one D (y + 1) (Nat.succ_pos y)
    have htail1 : |mertensM (y : ℝ) * axerFrac D (y + 1)| ≤ C * (y : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) := by
      calc
        |mertensM (y : ℝ) * axerFrac D (y + 1)| = |mertensM (y : ℝ)| * |axerFrac D (y + 1)| := abs_mul _ _
        _ ≤ (C * (y : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ)))) * 1 :=
          mul_le_mul hMy hfrac_y (abs_nonneg _) (by positivity)
        _ = C * (y : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) := by ring
    have htail2 : |∑ n ∈ Finset.Ioc y (D - 1), mertensM (n : ℝ) * (axerFrac D (n + 1) - axerFrac D n)| ≤
        C * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (3 + 2 * Real.log (D : ℝ)) := by
      calc
        |∑ n ∈ Finset.Ioc y (D - 1), mertensM (n : ℝ) * (axerFrac D (n + 1) - axerFrac D n)|
            ≤ ∑ n ∈ Finset.Ioc y (D - 1), |mertensM (n : ℝ) * (axerFrac D (n + 1) - axerFrac D n)| :=
              Finset.abs_sum_le_sum_abs (fun n : ℕ => mertensM (n : ℝ) * (axerFrac D (n + 1) - axerFrac D n)) (Finset.Ioc y (D - 1))
        _ = ∑ n ∈ Finset.Ioc y (D - 1), |mertensM (n : ℝ)| * |axerFrac D (n + 1) - axerFrac D n| := by
            refine Finset.sum_congr rfl (fun n _ => ?_)
            rw [abs_mul]
        _ ≤ ∑ n ∈ Finset.Ioc y (D - 1), (C * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ)))) *
            ((D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) + (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            have hn_Ioc : y < n := (Finset.mem_Ioc.mp hn).1
            have hnpos : 0 < n := by omega
            have hx0n : x₀ ≤ (n : ℝ) := by
              have hyn : (y : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt hn_Ioc)
              linarith
            have hMn : |mertensM (n : ℝ)| ≤ C * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := by
              have h := hM (n : ℝ) hx0n
              simpa [abs_mul, abs_of_pos (by exact_mod_cast hnpos : (0 : ℝ) < (n : ℝ)), abs_of_pos (Real.exp_pos _), mul_assoc] using h
            have h1 : Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) ≤ Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) :=
              axer_exp_neg_sqrt_log_antitone c hc (y : ℝ) (n : ℝ) (by exact_mod_cast hy1) (by exact_mod_cast (le_of_lt hn_Ioc))
            have hMn' : |mertensM (n : ℝ)| ≤ C * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) := by
              calc
                |mertensM (n : ℝ)| ≤ C * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) := hMn
                _ ≤ C * (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
            have hfrac := axerFrac_diff_bound D n hnpos
            have hfrac' : |axerFrac D (n + 1) - axerFrac D n| ≤
                (D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) + (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ)) := by
              rwa [abs_sub_comm] at hfrac
            exact mul_le_mul hMn' hfrac' (abs_nonneg _) (by positivity)
        _ = C * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) *
            ∑ n ∈ Finset.Ioc y (D - 1), (n : ℝ) * ((D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) + (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun n hn => ?_)
            ring
        _ ≤ C * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (D : ℝ) * (3 + 2 * Real.log (D : ℝ)) := by
            have hsum : (∑ n ∈ Finset.Ioc y (D - 1), (n : ℝ) * ((D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) + (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ)))) ≤ (D : ℝ) * (3 + 2 * Real.log (D : ℝ)) := by
              -- decompose into two sums
              have hsum1 : (∑ n ∈ Finset.Ioc y (D - 1), (n : ℝ) * ((D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ))) ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := by
                calc
                  (∑ n ∈ Finset.Ioc y (D - 1), (n : ℝ) * ((D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ)))
                      = ∑ n ∈ Finset.Ioc y (D - 1), (D : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                          refine Finset.sum_congr rfl (fun n hn => ?_)
                          have hnpos : (0 : ℝ) < (n : ℝ) := by
                            have hyn : y < n := (Finset.mem_Ioc.mp hn).1
                            exact_mod_cast (by omega : 0 < n)
                          field_simp [ne_of_gt hnpos]
                  _ = ∑ m ∈ Finset.Icc (y + 2) D, (D : ℝ) / (m : ℝ) := by
                          rw [axer_Ioc_eq_Icc_succ y (D - 1)]
                          refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
                          · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
                          · intro n hn m hm h; omega
                          · intro m hm; refine ⟨m - 1, ?_, ?_⟩
                            · rw [Finset.mem_Icc]
                              rw [Finset.mem_Icc] at hm
                              constructor
                              · omega
                              · exact Nat.sub_le_sub_right hm.2 1
                            · rw [Finset.mem_Icc] at hm
                              omega
                          · intro n hn; rfl
                  _ = (D : ℝ) * ∑ m ∈ Finset.Icc (y + 2) D, (1 : ℝ) / (m : ℝ) := by
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl (fun m _ => ?_)
                          ring
                  _ ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := by
                          exact mul_le_mul_of_nonneg_left (axer_sum_inv_Icc_le_log (y + 2) D (by omega) hyD2) (by exact_mod_cast (Nat.zero_le D))
              have hsum2 : (∑ n ∈ Finset.Ioc y (D - 1), (n : ℝ) * (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ))) ≤ (D : ℝ) * (2 + Real.log (D : ℝ)) := by
                have hteq := axer_sum_mul_sub_succ_eq (y + 1) (D - 1) (by omega : y + 1 ≤ D - 1) (fun n => ((D / n : ℕ) : ℝ))
                rw [axer_Ioc_eq_Icc_succ y (D - 1)] -- convert Ioc to Icc
                -- Σ_{Icc(y+1)(D-1)} n(g n - g(n+1)) = (y+1)g(y+1) + Σ_{Icc(y+2)(D-1)} g - (D-1)g D
                rw [hteq]
                rw [show D - 1 + 1 = D by omega]
                have hDdivD : ((D / D : ℕ) : ℝ) = 1 := by
                  rw [Nat.div_self hDpos]
                  norm_num
                rw [hDdivD]
                simp only [mul_one]
                calc
                  ((y + 1 : ℕ) : ℝ) * ((D / (y + 1) : ℕ) : ℝ) + (∑ n ∈ Finset.Icc (y + 2) (D - 1), ((D / n : ℕ) : ℝ)) - ((D - 1 : ℕ) : ℝ)
                      ≤ (D : ℝ) + (∑ n ∈ Finset.Icc (y + 2) (D - 1), ((D / n : ℕ) : ℝ)) := by
                          have h1 : ((y + 1 : ℕ) : ℝ) * ((D / (y + 1) : ℕ) : ℝ) ≤ (D : ℝ) := by
                            have h : ((D / (y + 1) : ℕ) : ℝ) * ((y + 1 : ℕ) : ℝ) ≤ (D : ℝ) := by
                              exact_mod_cast (Nat.div_mul_le_self D (y + 1))
                            nlinarith
                          nlinarith
                  _ ≤ (D : ℝ) + (D : ℝ) * (1 + Real.log (D : ℝ)) := by
                          have hsum : (∑ n ∈ Finset.Icc (y + 2) (D - 1), ((D / n : ℕ) : ℝ)) ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := by
                            calc
                              (∑ n ∈ Finset.Icc (y + 2) (D - 1), ((D / n : ℕ) : ℝ))
                                  ≤ ∑ n ∈ Finset.Icc (y + 2) (D - 1), (D : ℝ) / (n : ℝ) := by
                                      refine Finset.sum_le_sum (fun n hn => ?_)
                                      exact Nat.cast_div_le
                              _ = (D : ℝ) * ∑ n ∈ Finset.Icc (y + 2) (D - 1), (1 : ℝ) / (n : ℝ) := by
                                      rw [Finset.mul_sum]
                                      refine Finset.sum_congr rfl (fun n hn => ?_)
                                      field_simp
                              _ ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) := by
                                      have hsum_inv : (∑ n ∈ Finset.Icc (y + 2) (D - 1), (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (D : ℝ) := by
                                        have hlog : Real.log (D - 1 : ℕ) ≤ Real.log (D : ℝ) := by
                                          exact Real.log_le_log (by exact_mod_cast (Nat.sub_pos_of_lt (by omega : 1 < D)) : (0 : ℝ) < ((D - 1 : ℕ) : ℝ)) (by exact_mod_cast (Nat.sub_le D 1) : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ))
                                        calc
                                          (∑ n ∈ Finset.Icc (y + 2) (D - 1), (1 : ℝ) / (n : ℝ)) ≤ (harmonic (D - 1) : ℝ) := axer_sum_inv_Icc_le_harmonic (y + 2) (D - 1) (by omega)
                                          _ ≤ 1 + Real.log (D - 1 : ℕ) := harmonic_le_one_add_log (D - 1)
                                          _ ≤ 1 + Real.log (D : ℝ) := by linarith
                                      exact mul_le_mul_of_nonneg_left hsum_inv (by exact_mod_cast (Nat.zero_le D))
                          nlinarith
                  _ ≤ (D : ℝ) * (2 + Real.log (D : ℝ)) := by
                          nlinarith [Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le D)) : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ))]
              have hsum3 : (∑ n ∈ Finset.Ioc y (D - 1), (n : ℝ) * ((D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) + (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ)))) ≤ (D : ℝ) * (3 + 2 * Real.log (D : ℝ)) := by
                calc
                  (∑ n ∈ Finset.Ioc y (D - 1), (n : ℝ) * ((D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ) + (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ))))
                      = (∑ n ∈ Finset.Ioc y (D - 1), (n : ℝ) * ((D : ℝ) / (n : ℝ) / ((n + 1 : ℕ) : ℝ))) +
                          (∑ n ∈ Finset.Ioc y (D - 1), (n : ℝ) * (((D / n : ℕ) : ℝ) - ((D / (n + 1) : ℕ) : ℝ))) := by
                          rw [← Finset.sum_add_distrib]
                          refine Finset.sum_congr rfl (fun n hn => ?_)
                          ring
                  _ ≤ (D : ℝ) * (1 + Real.log (D : ℝ)) + (D : ℝ) * (2 + Real.log (D : ℝ)) := add_le_add hsum1 hsum2
                  _ = (D : ℝ) * (3 + 2 * Real.log (D : ℝ)) := by ring
              exact hsum3
            simpa [mul_assoc] using mul_le_mul_of_nonneg_left hsum (mul_nonneg (le_of_lt hC) (Real.exp_pos _).le)
        _ = C * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (3 + 2 * Real.log (D : ℝ)) := by ring
    -- combine tail1 and tail2
    calc
      |∑ n ∈ Finset.Ioc y D, moebius n * axerFrac D n|
          = |-(mertensM (y : ℝ) * axerFrac D (y + 1)) - ∑ n ∈ Finset.Ioc y (D - 1), mertensM (n : ℝ) * (axerFrac D (n + 1) - axerFrac D n)| := by
              rw [axer_tail_abel_Ioc y D hyDlt (fun n => axerFrac D n)]
              rw [axerFrac_self_eq_zero D hDpos]
              simp only [mul_zero, sub_zero]
              ring_nf
      _ ≤ |mertensM (y : ℝ) * axerFrac D (y + 1)| + |∑ n ∈ Finset.Ioc y (D - 1), mertensM (n : ℝ) * (axerFrac D (n + 1) - axerFrac D n)| := by
              calc
                |-(mertensM (y : ℝ) * axerFrac D (y + 1)) - ∑ n ∈ Finset.Ioc y (D - 1), mertensM (n : ℝ) * (axerFrac D (n + 1) - axerFrac D n)|
                    = |mertensM (y : ℝ) * axerFrac D (y + 1) + ∑ n ∈ Finset.Ioc y (D - 1), mertensM (n : ℝ) * (axerFrac D (n + 1) - axerFrac D n)| := by
                        rw [show -(mertensM (y : ℝ) * axerFrac D (y + 1)) - (∑ n ∈ Finset.Ioc y (D - 1), mertensM (n : ℝ) * (axerFrac D (n + 1) - axerFrac D n)) = -((mertensM (y : ℝ) * axerFrac D (y + 1)) + (∑ n ∈ Finset.Ioc y (D - 1), mertensM (n : ℝ) * (axerFrac D (n + 1) - axerFrac D n))) by ring]
                        rw [abs_neg]
                _ ≤ |mertensM (y : ℝ) * axerFrac D (y + 1)| + |∑ n ∈ Finset.Ioc y (D - 1), mertensM (n : ℝ) * (axerFrac D (n + 1) - axerFrac D n)| := abs_add_le _ _
      _ ≤ C * (y : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) + C * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (3 + 2 * Real.log (D : ℝ)) := add_le_add htail1 htail2
      _ ≤ C * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) + C * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (3 + 2 * Real.log (D : ℝ)) := by
          gcongr
      _ = C * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (4 + 2 * Real.log (D : ℝ)) := by ring
      _ ≤ 7 * C * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (D : ℝ)) := by
          have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr hDpos) : (1 : ℝ) ≤ (D : ℝ))
          have hpos : 0 ≤ C * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) := by positivity
          nlinarith
  -- combine first and tail
  calc
    |axerFracSum D| ≤ |∑ n ∈ Finset.Icc 1 y, moebius n * axerFrac D n| + |∑ n ∈ Finset.Ioc y D, moebius n * axerFrac D n| := by
        rw [hsplit]; exact abs_add_le _ _
    _ ≤ (y : ℝ) + 7 * C * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (y : ℝ))) * (1 + Real.log (D : ℝ)) := add_le_add hfirst htail
    _ = (Nat.sqrt D : ℝ) + 7 * C * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt D : ℝ))) * (1 + Real.log (D : ℝ)) := by rfl
    _ ≤ (Nat.sqrt D : ℝ) + 8 * (C + 1) * (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt D : ℝ))) * (1 + Real.log (D : ℝ)) := by
        have hnonneg : 0 ≤ (D : ℝ) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt D : ℝ))) * (1 + Real.log (D : ℝ)) := by positivity
        nlinarith [le_of_lt hC, hnonneg]

/-- Axer's lemma: `M1U → 0`. -/
lemma M1U_tendsto_zero :
    Filter.Tendsto (fun U : ℕ => M1U (U : ℝ)) Filter.atTop (nhds 0) := by
  rcases pnt_effective with ⟨c, hc, hψ, hθ, hM⟩
  rcases hM with ⟨C, x₀, hC, hM⟩
  have haxer := axer_FracSum_bound c C hc hC x₀ hM
  have hgrowth : Filter.Tendsto (fun U : ℕ => (1 : ℝ) / (U : ℝ) + (Nat.sqrt U : ℝ) / (U : ℝ) +
      8 * (C + 1) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun U : ℕ => (1 : ℝ) / (U : ℝ)) Filter.atTop (nhds 0) := by
      have h : Filter.Tendsto (fun U : ℕ => (Nat.sqrt U : ℝ) / (U : ℝ)) Filter.atTop (nhds 0) := axer_tendsto_sqrt_div
      refine squeeze_zero' ?_ ?_ h
      · filter_upwards with U
        exact div_nonneg zero_le_one (by exact_mod_cast (Nat.zero_le U))
      · filter_upwards [Filter.eventually_gt_atTop 0] with U hU
        have hsqrt : (1 : ℝ) ≤ (Nat.sqrt U : ℝ) := by
          exact_mod_cast (Nat.succ_le_iff.mpr (Nat.sqrt_pos.mpr hU))
        exact div_le_div_of_nonneg_right hsqrt (by exact_mod_cast (Nat.zero_le U))
    have h2 : Filter.Tendsto (fun U : ℕ => (Nat.sqrt U : ℝ) / (U : ℝ)) Filter.atTop (nhds 0) := axer_tendsto_sqrt_div
    have h3 : Filter.Tendsto (fun U : ℕ => 8 * (C + 1) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ))) Filter.atTop (nhds 0) := by
      have h := axer_tendsto_exp_neg_c_sqrt_log_sqrt_mul c hc
      simpa [mul_assoc, mul_comm, mul_left_comm] using (h.const_mul (8 * (C + 1)))
    simpa [add_assoc] using (h1.add h2).add h3
  have hnorm : Filter.Tendsto (fun U : ℕ => |M1U (U : ℝ)|) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hgrowth
    · filter_upwards with U
      exact abs_nonneg (M1U (U : ℝ))
    · filter_upwards [haxer, Filter.eventually_gt_atTop 0] with U hU hUpos
      have hUge : 1 ≤ U := Nat.succ_le_iff.mpr hUpos
      have hbound := hU
      rw [axer_M1U_natCast U]
      rw [axer_invSum_eq_div U hUge]
      have hUreal : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hUpos
      calc
        |(1 + axerFracSum U) / (U : ℝ)| = |1 + axerFracSum U| / |(U : ℝ)| := abs_div _ _
        _ = |1 + axerFracSum U| / (U : ℝ) := by rw [abs_of_pos hUreal]
        _ ≤ (1 + |axerFracSum U|) / (U : ℝ) := by
            exact div_le_div_of_nonneg_right (by simpa using (abs_add_le (1 : ℝ) (axerFracSum U))) (le_of_lt hUreal)
        _ = (1 : ℝ) / (U : ℝ) + |axerFracSum U| / (U : ℝ) := by ring
        _ ≤ (1 : ℝ) / (U : ℝ) + ((Nat.sqrt U : ℝ) + 8 * (C + 1) * (U : ℝ) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ))) / (U : ℝ) := by
            exact add_le_add_right (div_le_div_of_nonneg_right hbound (le_of_lt hUreal)) ((1 : ℝ) / (U : ℝ))
        _ = (1 : ℝ) / (U : ℝ) + (Nat.sqrt U : ℝ) / (U : ℝ) + 8 * (C + 1) * Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt U : ℝ))) * (1 + Real.log (U : ℝ)) := by
            field_simp [ne_of_gt hUreal]
            ring
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm


/-! ## Core exponential sum estimate of (17.7) -/

open scoped BigOperators
open Complex Classical MeasureTheory Filter

noncomputable section
open scoped BigOperators
open Complex Classical MeasureTheory Filter

noncomputable section

/-- Core of (17.7): `Σ_{k<M} k·e^{−c√log k} ≤ 4M²·e^{−(c/2)√log M}` holds eventually. -/
lemma sum_k_mul_exp_bound (c : ℝ) (hc : 0 < c) :
    ∀ᶠ M : ℕ in atTop,
      ∑ k ∈ Finset.range M, (k:ℝ) * Real.exp (-c * Real.sqrt (Real.log (k:ℝ)))
        ≤ 4 * (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
  filter_upwards [axer_log_sqrt_ge_third, eventually_ge_atTop 64,
    (mul_exp_neg_sqrt_log_tendsto c hc).eventually_ge_atTop 1] with M hN₁ hM64 hbig
  have hMpos : (0:ℝ) < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlogM : 0 ≤ Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hexpnn : 0 ≤ Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := (Real.exp_pos _).le
  set y : ℕ := Nat.sqrt M with hy
  have hypos : 0 < y := Nat.sqrt_pos.mpr (by omega)
  have hyM : y ≤ M := Nat.sqrt_le_self M
  have hy1 : (1:ℝ) ≤ (y:ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hysq : (y:ℝ) * (y:ℝ) ≤ (M:ℝ) := by
    have h1 : (y:ℝ) ≤ Real.sqrt (M:ℝ) := Nat_sqrt_le_real_sqrt M
    nlinarith [Real.sq_sqrt hMpos.le, Real.sqrt_nonneg (M:ℝ), h1, sq_nonneg ((y:ℝ) - Real.sqrt (M:ℝ))]
  -- exponential bound for the second half
  have hexp_le : ∀ k : ℕ, y ≤ k →
      Real.exp (-c * Real.sqrt (Real.log (k:ℝ)))
        ≤ Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
    intro k hk
    have hkR : (y:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
    have h1 : Real.exp (-c * Real.sqrt (Real.log (k:ℝ)))
        ≤ Real.exp (-c * Real.sqrt (Real.log (y:ℝ))) :=
      axer_exp_neg_sqrt_log_antitone c hc (y:ℝ) (k:ℝ) hy1 hkR
    have h2 : Real.exp (-c * Real.sqrt (Real.log (y:ℝ)))
        ≤ Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hlogy : (Real.log (M:ℝ))/3 ≤ Real.log (y:ℝ) := hN₁
      have hsqrt3 : (1:ℝ)/2 ≤ 1/Real.sqrt 3 := by
        have hpos : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        field_simp
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg (3:ℝ)]
      have h5 : Real.sqrt (Real.log (M:ℝ))/2 ≤ Real.sqrt (Real.log (M:ℝ))/Real.sqrt 3 := by
        have ha : 0 ≤ Real.sqrt (Real.log (M:ℝ)) := Real.sqrt_nonneg _
        calc Real.sqrt (Real.log (M:ℝ))/2 = Real.sqrt (Real.log (M:ℝ)) * (1/2) := by ring
          _ ≤ Real.sqrt (Real.log (M:ℝ)) * (1/Real.sqrt 3) := mul_le_mul_of_nonneg_left hsqrt3 ha
          _ = Real.sqrt (Real.log (M:ℝ))/Real.sqrt 3 := by ring
      have h4 : Real.sqrt (Real.log (M:ℝ))/2 ≤ Real.sqrt (Real.log (y:ℝ)) := by
        have h1 : Real.sqrt (Real.log (M:ℝ)/3) ≤ Real.sqrt (Real.log (y:ℝ)) := Real.sqrt_le_sqrt hlogy
        have h2 : Real.sqrt (Real.log (M:ℝ)/3) = Real.sqrt (Real.log (M:ℝ)) / Real.sqrt 3 :=
          Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 3)
        linarith [h1, h2, h5]
      nlinarith [h4, Real.sqrt_nonneg (Real.log (y:ℝ))]
    linarith [h1, h2]
  -- split (modifying only the left side)
  have hsplit : ∑ k ∈ Finset.range M, (k:ℝ) * Real.exp (-c * Real.sqrt (Real.log (k:ℝ)))
      = ∑ k ∈ Finset.range y, (k:ℝ) * Real.exp (-c * Real.sqrt (Real.log (k:ℝ)))
        + ∑ k ∈ Finset.range (M - y), ((y+k:ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((y+k:ℕ):ℝ))) := by
    rw [show M = y + (M - y) from by omega]
    rw [Finset.sum_range_add]
    rw [show y + (M - y) - y = M - y from by omega]
  rw [hsplit]
  -- first half
  have hfront : ∑ k ∈ Finset.range y, (k:ℝ) * Real.exp (-c * Real.sqrt (Real.log (k:ℝ))) ≤ (M:ℝ) := by
    have hb : ∀ k ∈ Finset.range y, (k:ℝ) * Real.exp (-c * Real.sqrt (Real.log (k:ℝ))) ≤ (y:ℝ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h1 : Real.exp (-c * Real.sqrt (Real.log (k:ℝ))) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have : 0 ≤ Real.sqrt (Real.log (k:ℝ)) := Real.sqrt_nonneg _
        nlinarith [hc]
      have h2 : (k:ℝ) ≤ (y:ℝ) := by exact_mod_cast le_of_lt hk
      have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      nlinarith [hk0, h1, h2]
    calc ∑ k ∈ Finset.range y, (k:ℝ) * Real.exp (-c * Real.sqrt (Real.log (k:ℝ)))
        ≤ ∑ k ∈ Finset.range y, (y:ℝ) := Finset.sum_le_sum hb
      _ = (y:ℝ) * (y:ℝ) := by rw [Finset.sum_const, Finset.card_range]; ring
      _ ≤ (M:ℝ) := hysq
  -- second half
  have hback : ∑ k ∈ Finset.range (M - y),
        ((y+k:ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((y+k:ℕ):ℝ)))
      ≤ (M:ℝ) * (M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
    have hb : ∀ k ∈ Finset.range (M - y),
        ((y+k:ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((y+k:ℕ):ℝ)))
          ≤ ((y+k:ℕ):ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
      intro k _
      exact mul_le_mul_of_nonneg_left (hexp_le (y+k) (by omega)) (Nat.cast_nonneg _)
    calc ∑ k ∈ Finset.range (M - y), ((y+k:ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((y+k:ℕ):ℝ)))
        ≤ ∑ k ∈ Finset.range (M - y), ((y+k:ℕ):ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) :=
          Finset.sum_le_sum hb
      _ = (∑ k ∈ Finset.range (M - y), ((y+k:ℕ):ℝ)) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
          rw [Finset.sum_mul]
      _ ≤ (M:ℝ) * (M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
          have h1 : ∑ k ∈ Finset.range (M - y), ((y+k:ℕ):ℝ) ≤ (M:ℝ) * (M:ℝ) := by
            have h2 : ∀ k ∈ Finset.range (M - y), ((y+k:ℕ):ℝ) ≤ (M:ℝ) := by
              intro k hk
              rw [Finset.mem_range] at hk
              have : y + k < M := by omega
              exact_mod_cast le_of_lt this
            calc ∑ k ∈ Finset.range (M - y), ((y+k:ℕ):ℝ) ≤ ∑ _k ∈ Finset.range (M - y), (M:ℝ) :=
                  Finset.sum_le_sum h2
              _ = ((M - y : ℕ):ℝ) * (M:ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              _ ≤ (M:ℝ) * (M:ℝ) := by
                  apply mul_le_mul_of_nonneg_right _ hMpos.le
                  exact_mod_cast Nat.sub_le M y
          exact mul_le_mul_of_nonneg_right h1 hexpnn
  -- total
  have hMle : (M:ℝ) ≤ (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
    have h1 : (M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) ≥ 1 := hbig
    nlinarith [hbig, hMpos, hexpnn]
  calc ∑ k ∈ Finset.range y, (k:ℝ) * Real.exp (-c * Real.sqrt (Real.log (k:ℝ)))
        + ∑ k ∈ Finset.range (M - y), ((y+k:ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((y+k:ℕ):ℝ)))
      ≤ (M:ℝ) + (M:ℝ) * (M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
        linarith [hfront, hback]
    _ ≤ 4 * (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
        nlinarith [hMle, hexpnn, hMpos]

end


/-! ## Original (17.7): bound for the Mertens weighted sum -/

open scoped BigOperators
open Complex Classical MeasureTheory Filter

noncomputable section

/-- Original (17.7): `Σ_{m≤M} μ(m)m ≪ M²·e^{−c√log M}`. -/
lemma moebius_mul_sum_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ M : ℕ in atTop,
      |∑ m ∈ Finset.range (M+1), (m:ℝ) * moebius m|
        ≤ C * (M:ℝ)^2 * Real.exp (-c * Real.sqrt (Real.log (M:ℝ))) := by
  obtain ⟨c, C₀, x₀, hc, hC₀, hx₀, hB⟩ := mertens_bigo_extract
  set X : ℕ := Nat.ceil x₀ with hX
  set C : ℝ := 5 * C₀ + ((X:ℝ)+1)^2 + 1 with hCdef
  have hCpos : 0 < C := by positivity
  refine ⟨c/2, C, by linarith, hCpos, ?_⟩
  filter_upwards [sum_k_mul_exp_bound c hc, eventually_ge_atTop (max 64 X),
    (mul_exp_neg_sqrt_log_tendsto c hc).eventually_ge_atTop 1] with M hsum hM64 hbig
  have hMX : X ≤ M := le_trans (le_max_right 64 X) hM64
  have hMpos : (0:ℝ) < (M:ℝ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hx₀M : x₀ ≤ (M:ℝ) := by
    have h1 : x₀ ≤ (X:ℝ) := Nat.le_ceil x₀
    have h2 : (X:ℝ) ≤ (M:ℝ) := by exact_mod_cast hMX
    linarith
  have hexpnn : 0 ≤ Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := (Real.exp_pos _).le
  rw [moebius_mul_abel M]
  -- (1) main term M·|M(M)|
  have h1 : (M:ℝ) * |mertensM (M:ℝ)| ≤ C₀ * (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
    have hM := hB (M:ℝ) hx₀M
    have h2 : |(M:ℝ) * Real.exp (-c * Real.sqrt (Real.log (M:ℝ)))| = (M:ℝ) * Real.exp (-c * Real.sqrt (Real.log (M:ℝ))) := by
      rw [abs_of_nonneg]
      apply mul_nonneg hMpos.le
      exact (Real.exp_pos _).le
    rw [h2] at hM
    have h3 : Real.exp (-c * Real.sqrt (Real.log (M:ℝ))) ≤ Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ Real.sqrt (Real.log (M:ℝ)) := Real.sqrt_nonneg _
      nlinarith [hc]
    calc (M:ℝ) * |mertensM (M:ℝ)| ≤ (M:ℝ) * (C₀ * ((M:ℝ) * Real.exp (-c * Real.sqrt (Real.log (M:ℝ))))) :=
          mul_le_mul_of_nonneg_left hM hMpos.le
      _ ≤ (M:ℝ) * (C₀ * ((M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))))) := by
          apply mul_le_mul_of_nonneg_left _ hMpos.le
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hMpos.le) hC₀.le
      _ = C₀ * (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by ring
  -- (2) tail Σ_{k<M}|M(k)|
  have h2 : ∑ k ∈ Finset.range M, |mertensM (k:ℝ)|
      ≤ ((X:ℝ)+1)^2 + 4 * C₀ * (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
    have hsplit : ∑ k ∈ Finset.range M, |mertensM (k:ℝ)|
        = ∑ k ∈ Finset.range X, |mertensM (k:ℝ)|
          + ∑ k ∈ Finset.range (M - X), |mertensM ((X+k:ℕ):ℝ)| := by
      rw [show M = X + (M - X) from by omega]
      rw [Finset.sum_range_add]
      rw [show X + (M - X) - X = M - X from by omega]
    rw [hsplit]
    have hfront : ∑ k ∈ Finset.range X, |mertensM (k:ℝ)| ≤ ((X:ℝ)+1)^2 := by
      have hb : ∀ k ∈ Finset.range X, |mertensM (k:ℝ)| ≤ (X:ℝ)+1 := by
        intro k hk
        rw [Finset.mem_range] at hk
        have h1 := mertensM_abs_le k
        have h2 : (k:ℝ) + 1 ≤ (X:ℝ) + 1 := by
          have : (k:ℝ) ≤ (X:ℝ) := by exact_mod_cast le_of_lt hk
          linarith
        linarith
      calc ∑ k ∈ Finset.range X, |mertensM (k:ℝ)| ≤ ∑ _k ∈ Finset.range X, ((X:ℝ)+1) :=
            Finset.sum_le_sum hb
        _ = (X:ℝ) * ((X:ℝ)+1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((X:ℝ)+1)^2 := by nlinarith [(Nat.cast_nonneg X : (0:ℝ) ≤ (X:ℝ))]
    have hback : ∑ k ∈ Finset.range (M - X), |mertensM ((X+k:ℕ):ℝ)|
        ≤ 4 * C₀ * (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
      have hb : ∀ k ∈ Finset.range (M - X),
          |mertensM ((X+k:ℕ):ℝ)| ≤ C₀ * ((X+k:ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((X+k:ℕ):ℝ))) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hXk : x₀ ≤ ((X+k:ℕ):ℝ) := by
          have h1 : x₀ ≤ (X:ℝ) := Nat.le_ceil x₀
          have h2 : (X:ℝ) ≤ ((X+k:ℕ):ℝ) := by push_cast; exact_mod_cast Nat.le_add_right X k
          linarith
        have hM' := hB ((X+k:ℕ):ℝ) hXk
        have hnn : (0:ℝ) ≤ ((X+k:ℕ):ℝ) := Nat.cast_nonneg _
        rw [abs_of_nonneg (mul_nonneg hnn (Real.exp_pos _).le)] at hM'
        simpa [mul_assoc] using hM'
      calc ∑ k ∈ Finset.range (M - X), |mertensM ((X+k:ℕ):ℝ)|
          ≤ ∑ k ∈ Finset.range (M - X), C₀ * ((X+k:ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((X+k:ℕ):ℝ))) :=
            Finset.sum_le_sum hb
        _ = C₀ * ∑ k ∈ Finset.range (M - X), ((X+k:ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((X+k:ℕ):ℝ))) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring

        _ ≤ C₀ * (4 * (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ)))) := by
            apply mul_le_mul_of_nonneg_left _ hC₀.le
            have hineq : ∑ k ∈ Finset.range (M - X), ((X+k:ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((X+k:ℕ):ℝ)))
                ≤ ∑ k ∈ Finset.range M, (k:ℝ) * Real.exp (-c * Real.sqrt (Real.log (k:ℝ))) := by
              have h1 : ∑ k ∈ Finset.range (M - X), ((X+k:ℕ):ℝ) * Real.exp (-c * Real.sqrt (Real.log ((X+k:ℕ):ℝ)))
                  = ∑ j ∈ Finset.Ico X M, (j:ℝ) * Real.exp (-c * Real.sqrt (Real.log (j:ℝ))) := by
                rw [Finset.sum_Ico_eq_sum_range]
              rw [h1]
              exact Finset.sum_le_sum_of_subset_of_nonneg (by
                intro x hx
                rw [Finset.mem_Ico] at hx
                exact Finset.mem_range.mpr hx.2) (by intro x _ _; positivity)
            linarith [hineq, hsum]
        _ = 4 * C₀ * (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by ring
    linarith [hfront, hback]
  -- (3) total
  have hMbig : (1:ℝ) ≤ (M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := hbig
  have hfin : ((X:ℝ)+1)^2 ≤ ((X:ℝ)+1)^2 * ((M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ)))) := by
    calc ((X:ℝ)+1)^2 = ((X:ℝ)+1)^2 * 1 := by ring
      _ ≤ ((X:ℝ)+1)^2 * ((M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ)))) :=
          mul_le_mul_of_nonneg_left hMbig (by positivity)
  calc |(M:ℝ) * mertensM (M:ℝ) - ∑ k ∈ Finset.range M, mertensM (k:ℝ)|
      ≤ (M:ℝ) * |mertensM (M:ℝ)| + ∑ k ∈ Finset.range M, |mertensM (k:ℝ)| := by
        have h1 : |(M:ℝ) * mertensM (M:ℝ) - ∑ k ∈ Finset.range M, mertensM (k:ℝ)|
            ≤ |(M:ℝ) * mertensM (M:ℝ)| + |∑ k ∈ Finset.range M, mertensM (k:ℝ)| := abs_sub _ _
        have h2 : |(M:ℝ) * mertensM (M:ℝ)| = (M:ℝ) * |mertensM (M:ℝ)| := by
          rw [abs_mul, abs_of_nonneg hMpos.le]
        have h3 : |∑ k ∈ Finset.range M, mertensM (k:ℝ)| ≤ ∑ k ∈ Finset.range M, |mertensM (k:ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        rw [h2] at h1
        linarith
    _ ≤ C₀ * (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ)))
        + (((X:ℝ)+1)^2 + 4 * C₀ * (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ)))) := by
        linarith [h1, h2]
    _ ≤ C * (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
        have hCX : ((X:ℝ)+1)^2 ≤ C := by
          simp only [hCdef]; nlinarith [(Nat.cast_nonneg X : (0:ℝ) ≤ (X:ℝ))]
        have hkey : ((X:ℝ)+1)^2 ≤ ((X:ℝ)+1)^2 * ((M:ℝ) * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ)))) := hfin
        have hMle : (M:ℝ) ≤ (M:ℝ)^2 * Real.exp (-(c/2) * Real.sqrt (Real.log (M:ℝ))) := by
          nlinarith [hMbig, hMpos, hexpnn]
        nlinarith [hCX, hkey, hMle, hexpnn, hMpos]

end

/-! ## Theorem 3.19: exponential decay of `M₁(U)` -/

/-- At natural numbers, Axer's fractional-sum estimate and the elementary
exponential bounds give the full exponential decay rate. -/
lemma M1U_exp_decay_nat :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ x₀ ∧
      ∀ D : ℕ, x₀ ≤ (D : ℝ) →
        |M1U (D : ℝ)| ≤ C * Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) := by
  obtain ⟨c, C, x₀, hc, hC, hx₀, hM⟩ := mertens_bigo_extract
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (axer_FracSum_bound c C hc hC x₀ hM)
  obtain ⟨Nlog, hlog⟩ := Filter.eventually_atTop.mp
    ((axer_tendsto_exp_neg_c_sqrt_log_mul c hc).eventually (Iio_mem_nhds zero_lt_one))
  let c' : ℝ := c / Real.sqrt 3 - c / 2
  have hsqrt3 : Real.sqrt (3 : ℝ) < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hc' : 0 < c' := by
    have hrec : (1 : ℝ) / 2 < 1 / Real.sqrt 3 :=
      one_div_lt_one_div_of_lt (by norm_num) hsqrt3
    have hlt : c / 2 < c / Real.sqrt 3 := by
      calc
        c / 2 = c * (1 / 2) := by ring
        _ < c * (1 / Real.sqrt 3) := mul_lt_mul_of_pos_left hrec hc
        _ = c / Real.sqrt 3 := by ring
    dsimp [c']
    linarith
  obtain ⟨Nlog2, hlog2⟩ := Filter.eventually_atTop.mp
    ((axer_tendsto_exp_neg_c_sqrt_log_mul c' hc').eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨Nsqrt, hsqrtlog⟩ := Filter.eventually_atTop.mp axer_log_sqrt_ge_third
  obtain ⟨Nexp, hexpbound⟩ := Filter.eventually_atTop.mp (by
    have h₁ : ∀ᶠ D : ℕ in Filter.atTop, c ≤ Real.sqrt (Real.log (D : ℝ)) :=
      sqrt_log_tendsto.eventually_ge_atTop c
    filter_upwards [h₁, Filter.eventually_ge_atTop 1] with D hD hD1
    have hlog0 : 0 ≤ Real.log (D : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hD1)
    have hsq := Real.mul_self_sqrt hlog0
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    have hm := mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg (Real.log (D : ℝ)))
    calc
      (c / 2) * Real.sqrt (Real.log (D : ℝ)) * 2 =
          c * Real.sqrt (Real.log (D : ℝ)) := by ring
      _ ≤ Real.sqrt (Real.log (D : ℝ)) * Real.sqrt (Real.log (D : ℝ)) := hm
      _ = Real.log (D : ℝ) := hsq)
  obtain ⟨Nbig, hbig⟩ := Filter.eventually_atTop.mp
    ((mul_exp_neg_sqrt_log_tendsto c hc).eventually_ge_atTop 1)
  refine ⟨c, 8 * (C + 1) + 2,
    (max (max (max N₀ (max Nlog (max Nlog2 (max Nsqrt Nexp))))
      (max (Nat.ceil x₀) (Nbig ^ 2))) 1 : ℕ), hc,
    by positivity, by exact_mod_cast (show (1 : ℕ) ≤
      max (max (max N₀ (max Nlog (max Nlog2 (max Nsqrt Nexp))))
        (max (Nat.ceil x₀) (Nbig ^ 2))) 1 from le_max_right _ _), ?_⟩
  intro D hD
  have hDmax : max (max (max N₀ (max Nlog (max Nlog2 (max Nsqrt Nexp))))
      (max (Nat.ceil x₀) (Nbig ^ 2))) 1 ≤ D := by exact_mod_cast hD
  have hparts := hDmax
  simp only [max_le_iff] at hparts
  have hN : N₀ ≤ D := by omega
  have hNlog : Nlog ≤ D := by omega
  have hNlog2 : Nlog2 ≤ D := by omega
  have hNsqrt : Nsqrt ≤ D := by omega
  have hNexp : Nexp ≤ D := by omega
  have hX : Nat.ceil x₀ ≤ D := by omega
  have hNbig : Nbig ^ 2 ≤ D := by omega
  have hNbigD : Nbig ≤ D := by
    calc
      Nbig ≤ Nbig ^ 2 := by nlinarith [Nat.zero_le Nbig]
      _ ≤ D := hNbig
  have hNbigy : Nbig ≤ Nat.sqrt D := Nat.le_sqrt.mpr (by simpa [pow_two] using hNbig)
  have hD1 : 1 ≤ D := by omega
  have hDposN : 0 < D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDposN
  have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hx₀D : x₀ ≤ (D : ℝ) := le_trans (Nat.le_ceil x₀) (by exact_mod_cast hX)
  have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1R
  have hsmall : Real.exp (-c * Real.sqrt (Real.log (D : ℝ))) * (1 + Real.log (D : ℝ)) < 1 := hlog D hNlog
  have hlarge : 1 ≤ (D : ℝ) * Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) :=
    hbig D hNbigD
  have hexpD : Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt D : ℝ))) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hlogy : Real.log (D : ℝ) / 3 ≤ Real.log (Nat.sqrt D : ℝ) :=
      hsqrtlog D hNsqrt
    have hs : Real.sqrt (Real.log (D : ℝ)) / 2 ≤
        Real.sqrt (Real.log (Nat.sqrt D : ℝ)) := by
      have hquarter : Real.sqrt (Real.log (D : ℝ) / 4) ≤
          Real.sqrt (Real.log (Nat.sqrt D : ℝ)) := by
        apply Real.sqrt_le_sqrt
        exact (div_le_div_of_nonneg_left hlogD (by norm_num) (by norm_num)).trans hlogy
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)] at hquarter
      norm_num at hquarter
      exact hquarter
    have hm := mul_le_mul_of_nonneg_left hs hc.le
    calc
      -c * Real.sqrt (Real.log (Nat.sqrt D : ℝ)) ≤
          -(c * (Real.sqrt (Real.log (D : ℝ)) / 2)) := by
        simpa only [neg_mul] using neg_le_neg hm
      _ = -(c / 2) * Real.sqrt (Real.log (D : ℝ)) := by ring
  have hprod : (1 + Real.log (D : ℝ)) *
      Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt D : ℝ))) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) := by
    have hlogy : Real.log (D : ℝ) / 3 ≤ Real.log (Nat.sqrt D : ℝ) :=
      hsqrtlog D hNsqrt
    have hs3 : Real.sqrt (Real.log (D : ℝ)) / Real.sqrt 3 ≤
        Real.sqrt (Real.log (Nat.sqrt D : ℝ)) := by
      rw [← Real.sqrt_div hlogD]
      exact Real.sqrt_le_sqrt hlogy
    have hexp1 : Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt D : ℝ))) ≤
        Real.exp (-(c / Real.sqrt 3) * Real.sqrt (Real.log (D : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left hs3 hc.le
      calc
        -c * Real.sqrt (Real.log (Nat.sqrt D : ℝ)) ≤
            -(c * (Real.sqrt (Real.log (D : ℝ)) / Real.sqrt 3)) := by
          simpa only [neg_mul] using neg_le_neg hm
        _ = -(c / Real.sqrt 3) * Real.sqrt (Real.log (D : ℝ)) := by ring
    have hsmall2 : (1 + Real.log (D : ℝ)) *
        Real.exp (-c' * Real.sqrt (Real.log (D : ℝ))) < 1 := by
      simpa only [mul_comm] using hlog2 D hNlog2
    calc
      _ ≤ (1 + Real.log (D : ℝ)) *
          Real.exp (-(c / Real.sqrt 3) * Real.sqrt (Real.log (D : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp1 (by linarith [Real.log_nonneg hD1R])
      _ = ((1 + Real.log (D : ℝ)) *
          Real.exp (-c' * Real.sqrt (Real.log (D : ℝ)))) *
          Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 1
        dsimp [c']
        ring
      _ ≤ 1 * Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_of_lt hsmall2) (Real.exp_pos _).le
      _ = _ := one_mul _
  have hE : 0 ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) := (Real.exp_pos _).le
  have hone : (1 : ℝ) / (D : ℝ) ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) := by
    apply (div_le_iff₀ hDpos).2
    nlinarith [hlarge]
  have hsqrt : (Nat.sqrt D : ℝ) / (D : ℝ) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) := by
    have hEge : (1 : ℝ) / Real.sqrt (D : ℝ) ≤
        Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) := by
      have hb := hexpbound D hNexp
      have he := Real.exp_le_exp.mpr (neg_le_neg hb)
      rw [← Real.log_sqrt hDpos.le, Real.exp_neg,
        Real.exp_log (Real.sqrt_pos.mpr hDpos)] at he
      simpa only [one_div, neg_mul] using he
    apply le_trans ?_ hEge
    apply (div_le_div_iff₀ hDpos (Real.sqrt_pos.mpr hDpos)).2
    have hle : (Nat.sqrt D : ℝ) ≤ Real.sqrt (D : ℝ) := Nat_sqrt_le_real_sqrt D
    have hmul := mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg (D : ℝ))
    rw [Real.mul_self_sqrt hDpos.le] at hmul
    simpa only [one_mul] using hmul
  have hax := hN₀ D hN
  rw [axer_M1U_natCast D, axer_invSum_eq_div D hD1]
  calc
    |(1 + axerFracSum D) / (D : ℝ)| = |1 + axerFracSum D| / (D : ℝ) := by
      rw [abs_div, abs_of_pos hDpos]
    _ ≤ (1 + |axerFracSum D|) / (D : ℝ) := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      simpa using abs_add_le (1 : ℝ) (axerFracSum D)
    _ = (1 : ℝ) / (D : ℝ) + |axerFracSum D| / (D : ℝ) := by ring
    _ ≤ (1 : ℝ) / (D : ℝ) +
        ((Nat.sqrt D : ℝ) + 8 * (C + 1) * (D : ℝ) *
          Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt D : ℝ))) * (1 + Real.log (D : ℝ))) /
          (D : ℝ) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hax hDpos.le)
    _ = (1 : ℝ) / (D : ℝ) + (Nat.sqrt D : ℝ) / (D : ℝ) +
        8 * (C + 1) * ((1 + Real.log (D : ℝ)) *
          Real.exp (-c * Real.sqrt (Real.log (Nat.sqrt D : ℝ)))) := by
      field_simp [ne_of_gt hDpos]
      ring
    _ ≤ Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) +
        Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) +
        8 * (C + 1) * Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) := by
      gcongr
    _ = (8 * (C + 1) + 2) * Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) := by ring

/-- **Theorem 3.19**: the Möbius reciprocal sum has exponential decay in `√log U`. -/
lemma M1U_exp_decay :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ x₀ ∧
      ∀ U : ℝ, x₀ ≤ U →
        |M1U U| ≤ C * Real.exp (-c * Real.sqrt (Real.log U)) := by
  obtain ⟨c, C, x₀, hc, hC, hx₀, hbound⟩ := M1U_exp_decay_nat
  refine ⟨c * Real.sqrt 2 / 4, C, max x₀ 2, by positivity, hC,
    le_trans hx₀ (le_max_left _ _), ?_⟩
  intro U hU
  have hU2 : (2 : ℝ) ≤ U := le_trans (le_max_right _ _) hU
  have hUpos : (0 : ℝ) < U := by linarith
  have hU1 : (1 : ℝ) ≤ U := by linarith
  have hlogU : 0 ≤ Real.log U := Real.log_nonneg hU1
  let D : ℕ := Nat.ceil U
  have hUD : U ≤ (D : ℝ) := Nat.le_ceil U
  have hx₀D : x₀ ≤ (D : ℝ) := le_trans (le_trans (le_max_left _ _) hU) hUD
  have harg : -(c / 2) * Real.sqrt (Real.log (D : ℝ)) ≤
      -(c * Real.sqrt 2 / 4) * Real.sqrt (Real.log U) := by
    have hsqrt2 : Real.sqrt 2 ≤ (2 : ℝ) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    have hcoef : c * Real.sqrt 2 / 4 ≤ c / 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hsqrt2 hc.le]
    have hlog : Real.log U ≤ Real.log (D : ℝ) := Real.log_le_log hUpos hUD
    have hsqrt : Real.sqrt (Real.log U) ≤ Real.sqrt (Real.log (D : ℝ)) := Real.sqrt_le_sqrt hlog
    have hmul := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ c / 2 by positivity)
    simpa only [neg_mul] using
      neg_le_neg ((mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)).trans hmul)
  have hexp : Real.exp (-(c / 2) * Real.sqrt (Real.log (D : ℝ))) ≤
      Real.exp (-(c * Real.sqrt 2 / 4) * Real.sqrt (Real.log U)) := Real.exp_le_exp.mpr harg
  rw [show M1U U = M1U (D : ℝ) by simp [M1U, D]]
  exact (hbound D hx₀D).trans (mul_le_mul_of_nonneg_left hexp hC.le)
