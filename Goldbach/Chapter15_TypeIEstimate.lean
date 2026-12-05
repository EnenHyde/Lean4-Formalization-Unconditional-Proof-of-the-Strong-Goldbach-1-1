import Goldbach.Definitions
import Goldbach.Chapter14_Vaughan

/-!
# Chapter 15: The E₂ Component and the Type I Bounds (§15.1–15.4)

§15.1 Stripping off the E₂ component (Lemma 15.1, Propositions 15.2, 15.4)
§15.2 Type I smooth decay (Lemma 15.5)
§15.3 Type I bounds (Theorem 15.7)
§15.4 Type I (short sum) bounds (Theorem 15.9)
-/

open scoped BigOperators
open Complex
open Classical
open MeasureTheory

noncomputable section

/-- Parseval for F1: `‖F₁‖₂² = ∑_{n≤N} Λ₁(n)²`. -/
lemma L2normSq_F1 (N : ℕ) :
    L2normSq (F1 N) = ∑ n ∈ Finset.range (N + 1), (vaughanLambda1 N n) ^ 2 := by
  unfold F1
  rw [L2normSq_sum (Finset.range (N + 1)) (fun n => (vaughanLambda1 N n : ℂ))]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_ofReal]
  rw [pow_two]

/-- Pointwise bound: `|Λ₁(n)| ≤ τ(n) log(n+1)`. -/
lemma vaughanLambda1_bound (N n : ℕ) :
    |vaughanLambda1 N n| ≤ (n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
  by_cases hn0 : n = 0
  · subst n
    unfold vaughanLambda1
    simp
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    calc
      |vaughanLambda1 N n|
          ≤ ∑ d ∈ (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ (d : ℝ) ≤ vaughanU N), |moebius d * Real.log ((n / d : ℕ) : ℝ)| := by
              unfold vaughanLambda1
              exact Finset.abs_sum_le_sum_abs (s := (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ (d : ℝ) ≤ vaughanU N)) (f := fun d => (moebius d * Real.log ((n / d : ℕ) : ℝ) : ℝ))
      _ ≤ ∑ d ∈ (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ (d : ℝ) ≤ vaughanU N), Real.log ((n + 1 : ℕ) : ℝ) := by
              apply Finset.sum_le_sum
              intro d hd
              have hdvd : d ∣ n := (Finset.mem_filter.mp hd).2.1
              have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
              have hge : 1 ≤ n / d := one_le_div_of_dvd hdpos hdvd hn
              calc
                |moebius d * Real.log ((n / d : ℕ) : ℝ)|
                    = |moebius d| * |Real.log ((n / d : ℕ) : ℝ)| := abs_mul (moebius d) (Real.log ((n / d : ℕ) : ℝ))
                _ ≤ 1 * |Real.log ((n / d : ℕ) : ℝ)| := by
                      exact mul_le_mul_of_nonneg_right (moebius_abs_le_one d) (abs_nonneg (Real.log ((n / d : ℕ) : ℝ)))
                _ = |Real.log ((n / d : ℕ) : ℝ)| := one_mul _
                _ = Real.log ((n / d : ℕ) : ℝ) := by
                      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hge))]
                _ ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
                      exact Real.log_le_log (by exact_mod_cast (div_pos_of_dvd hdpos hdvd hn)) (by exact_mod_cast (le_trans (Nat.div_le_self n d) (Nat.le_succ n)))
      _ = ((Finset.range (n + 1)).filter (fun d => d ∣ n ∧ (d : ℝ) ≤ vaughanU N)).card * Real.log ((n + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
              exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_card (by
                  intro d hd
                  exact (Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2.1, ne_of_gt hn⟩))))
                (Real.log_nonneg (by exact_mod_cast (Nat.succ_pos n)))

/-- Lemma 15.3 (first step): `‖F₁‖₂² ≤ ∑_{n≤N} τ(n)² log²(n+1)`. -/
lemma L2normSq_F1_le (N : ℕ) :
    L2normSq (F1 N) ≤ ∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by
  rw [L2normSq_F1]
  apply Finset.sum_le_sum
  intro n hn
  have hsq : (vaughanLambda1 N n) ^ 2 ≤ ((n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [sq_le_sq, abs_mul]
    have hτ : |(n.divisors.card : ℝ)| = (n.divisors.card : ℝ) := abs_of_nonneg (Nat.cast_nonneg (n.divisors.card))
    have hlog : |Real.log ((n + 1 : ℕ) : ℝ)| = Real.log ((n + 1 : ℕ) : ℝ) :=
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))))
    rw [hτ, hlog]
    exact vaughanLambda1_bound N n
  calc
    (vaughanLambda1 N n) ^ 2 ≤ ((n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := hsq
    _ = ((n.divisors.card : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by ring

/-- Lemma 15.3 (F₁ case): `‖F₁‖₂² ≤ N(1+log(N+1))³·log²(N+1)`. -/
lemma L2normSq_F1_le_N (N : ℕ) :
    L2normSq (F1 N) ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
  have hlog_le (n : ℕ) (hn : n ≤ N) : (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    have hmono : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (Nat.succ_pos n)) (by exact_mod_cast (Nat.succ_le_succ hn))
    have hn1 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
    have hN1 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N)))
    rw [sq_le_sq]
    rwa [abs_of_nonneg hn1, abs_of_nonneg hN1]
  calc
    L2normSq (F1 N)
        ≤ ∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := L2normSq_F1_le N
    _ ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * ∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro n hn
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hlog_le n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (sq_nonneg ((n.divisors.card : ℕ) : ℝ))
    _ ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
            exact (mul_le_mul_of_nonneg_left (sum_tau_sq_le N) (sq_nonneg (Real.log ((N + 1 : ℕ) : ℝ)))).trans_eq (by ring)

/-- Generic Lemma 15.3: `‖∑ a(n)e(nα)‖₂² ≤ N(1+log(N+1))³log²(N+1)` for `|a(n)| ≤ τ(n)log(n+1)`. -/
lemma L2normSq_sum_le_N (N : ℕ) (a : ℕ → ℝ)
    (ha : ∀ n, |a n| ≤ (n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) :
    L2normSq (fun α => ∑ n ∈ Finset.range (N + 1), (a n : ℂ) * e (α * (n : ℝ))) ≤
      (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
  have hlog_le (n : ℕ) (hn : n ≤ N) : (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    have hmono : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (Nat.succ_pos n)) (by exact_mod_cast (Nat.succ_le_succ hn))
    have hn1 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
    have hN1 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N)))
    rw [sq_le_sq]
    rwa [abs_of_nonneg hn1, abs_of_nonneg hN1]
  calc
    L2normSq (fun α => ∑ n ∈ Finset.range (N + 1), (a n : ℂ) * e (α * (n : ℝ)))
        = ∑ n ∈ Finset.range (N + 1), (a n) ^ 2 := by
            rw [L2normSq_sum (Finset.range (N + 1)) (fun n => (a n : ℂ))]
            apply Finset.sum_congr rfl
            intro n hn
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_ofReal, pow_two]
    _ ≤ ∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum
            intro n hn
            have hsq : (a n) ^ 2 ≤ ((n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by
              rw [sq_le_sq, abs_mul]
              have hτ : |(n.divisors.card : ℝ)| = (n.divisors.card : ℝ) := abs_of_nonneg (Nat.cast_nonneg (n.divisors.card))
              have hlog : |Real.log ((n + 1 : ℕ) : ℝ)| = Real.log ((n + 1 : ℕ) : ℝ) :=
                abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))))
              rw [hτ, hlog]
              exact ha n
            calc
              (a n) ^ 2 ≤ ((n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := hsq
              _ = ((n.divisors.card : ℕ) : ℝ) ^ 2 * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by ring
    _ ≤ (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * ∑ n ∈ Finset.range (N + 1), ((n.divisors.card : ℕ) : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro n hn
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hlog_le n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (sq_nonneg ((n.divisors.card : ℕ) : ℝ))
    _ ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
            exact (mul_le_mul_of_nonneg_left (sum_tau_sq_le N) (sq_nonneg (Real.log ((N + 1 : ℕ) : ℝ)))).trans_eq (by ring)

/-- `|∑_{d|n, P d} μ(d)·f(d)| ≤ τ(n)·log(n+1)` when `|f(d)| ≤ log(n+1)`. -/
lemma abs_sum_moebius_mul_le (n : ℕ) (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℝ) (hf : ∀ d, d ∈ (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ P d) → |f d| ≤ Real.log ((n + 1 : ℕ) : ℝ)) :
    |∑ d ∈ (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ P d), moebius d * f d| ≤
      (n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
  calc
    |∑ d ∈ (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ P d), moebius d * f d|
        ≤ ∑ d ∈ (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ P d), |moebius d * f d| := by
            exact Finset.abs_sum_le_sum_abs (s := (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ P d)) (f := fun d => (moebius d * f d : ℝ))
    _ ≤ ∑ d ∈ (Finset.range (n + 1)).filter (fun d => d ∣ n ∧ P d), Real.log ((n + 1 : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro d hd
            calc
              |moebius d * f d| = |moebius d| * |f d| := abs_mul (moebius d) (f d)
              _ ≤ 1 * |f d| := mul_le_mul_of_nonneg_right (moebius_abs_le_one d) (abs_nonneg (f d))
              _ = |f d| := one_mul _
              _ ≤ Real.log ((n + 1 : ℕ) : ℝ) := hf d hd
    _ = ((Finset.range (n + 1)).filter (fun d => d ∣ n ∧ P d)).card * Real.log ((n + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (by
                intro d hd
                exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2.1, ne_of_gt hn⟩)))
              (Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))))

/-- Pointwise bound for Λ₂: `|Λ₂(n)| ≤ τ(n)·log(n+1)`. -/
lemma vaughanLambda2_bound (N n : ℕ) :
    |vaughanLambda2 N n| ≤ (n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
  by_cases hn0 : n = 0
  · subst n
    unfold vaughanLambda2
    have hU : (0 : ℝ) ≤ vaughanU N := by unfold vaughanU; exact Real.sqrt_nonneg (arcCutoff N)
    have hV : (0 : ℝ) ≤ vaughanV N := by unfold vaughanV; exact Real.sqrt_nonneg (arcCutoff N)
    simp [vonMangoldt, Finset.filter_singleton, Finset.range_one, Nat.dvd_zero, hU, hV, not_lt.mpr hU, not_lt.mpr hV]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    unfold vaughanLambda2
    rw [abs_neg]
    exact abs_sum_moebius_mul_le n hn (fun d => (d : ℝ) ≤ vaughanU N)
      (fun d => ∑ e ∈ (Finset.range (n / d + 1)).filter (fun e => e ∣ (n / d) ∧ (e : ℝ) ≤ vaughanV N), vonMangoldt e)
      (by
        intro d hd
        have hdvd : d ∣ n := (Finset.mem_filter.mp hd).2.1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
        have hmdvd : 0 < n / d := div_pos_of_dvd hdpos hdvd hn
        calc
          |∑ e ∈ (Finset.range (n / d + 1)).filter (fun e => e ∣ (n / d) ∧ (e : ℝ) ≤ vaughanV N), vonMangoldt e|
              = ∑ e ∈ (Finset.range (n / d + 1)).filter (fun e => e ∣ (n / d) ∧ (e : ℝ) ≤ vaughanV N), vonMangoldt e := by
                  rw [abs_of_nonneg (Finset.sum_nonneg (fun e _ => vonMangoldt_nonneg e))]
          _ ≤ ∑ e ∈ (n / d).divisors, vonMangoldt e := by
                  exact Finset.sum_le_sum_of_subset_of_nonneg
                    (by intro e he; exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp he).2.1, ne_of_gt hmdvd⟩)
                    (fun e _ _ => vonMangoldt_nonneg e)
          _ = Real.log ((n / d : ℕ) : ℝ) := (log_eq_sum_vonMangoldt (n / d)).symm
          _ ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
                  exact Real.log_le_log (by exact_mod_cast hmdvd) (by exact_mod_cast (le_trans (Nat.div_le_self n d) (Nat.le_succ n))))

/-- Pointwise bound for Λ₃: `|Λ₃(n)| ≤ τ(n)·log(n+1)`. -/
lemma vaughanLambda3_bound (N n : ℕ) :
    |vaughanLambda3 N n| ≤ (n.divisors.card : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
  by_cases hn0 : n = 0
  · subst n
    unfold vaughanLambda3
    have hU : (0 : ℝ) ≤ vaughanU N := by unfold vaughanU; exact Real.sqrt_nonneg (arcCutoff N)
    have hV : (0 : ℝ) ≤ vaughanV N := by unfold vaughanV; exact Real.sqrt_nonneg (arcCutoff N)
    simp [vonMangoldt, Finset.filter_singleton, Finset.range_one, Nat.dvd_zero, hU, hV, not_lt.mpr hU, not_lt.mpr hV]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    unfold vaughanLambda3
    exact abs_sum_moebius_mul_le n hn (fun d => vaughanU N < (d : ℝ))
      (fun d => ∑ e ∈ (Finset.range (n / d + 1)).filter (fun e => e ∣ (n / d) ∧ vaughanV N < (e : ℝ)), vonMangoldt e)
      (by
        intro d hd
        have hdvd : d ∣ n := (Finset.mem_filter.mp hd).2.1
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
        have hmdvd : 0 < n / d := div_pos_of_dvd hdpos hdvd hn
        calc
          |∑ e ∈ (Finset.range (n / d + 1)).filter (fun e => e ∣ (n / d) ∧ vaughanV N < (e : ℝ)), vonMangoldt e|
              = ∑ e ∈ (Finset.range (n / d + 1)).filter (fun e => e ∣ (n / d) ∧ vaughanV N < (e : ℝ)), vonMangoldt e := by
                  rw [abs_of_nonneg (Finset.sum_nonneg (fun e _ => vonMangoldt_nonneg e))]
          _ ≤ ∑ e ∈ (n / d).divisors, vonMangoldt e := by
                  exact Finset.sum_le_sum_of_subset_of_nonneg
                    (by intro e he; exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp he).2.1, ne_of_gt hmdvd⟩)
                    (fun e _ _ => vonMangoldt_nonneg e)
          _ = Real.log ((n / d : ℕ) : ℝ) := (log_eq_sum_vonMangoldt (n / d)).symm
          _ ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
                  exact Real.log_le_log (by exact_mod_cast hmdvd) (by exact_mod_cast (le_trans (Nat.div_le_self n d) (Nat.le_succ n))))

/-- Lemma 15.3 (F₂ case): `‖F₂‖₂² ≤ N(1+log(N+1))³log²(N+1)`. -/
lemma L2normSq_F2_le_N (N : ℕ) :
    L2normSq (F2 N) ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
  unfold F2
  exact L2normSq_sum_le_N N (vaughanLambda2 N) (vaughanLambda2_bound N)

/-- Lemma 15.3 (F₃ case): `‖F₃‖₂² ≤ N(1+log(N+1))³log²(N+1)`. -/
lemma L2normSq_F3_le_N (N : ℕ) :
    L2normSq (F3 N) ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
  unfold F3
  exact L2normSq_sum_le_N N (vaughanLambda3 N) (vaughanLambda3_bound N)

/-- `Φ_d(α) = ∑_{m≤N/d} log m · e(dmα)` (Lemma 15.5, §14.3). -/
def Phi_d (N d : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (N / d + 1), (Real.log (m : ℝ) : ℂ) * e (α * ((d * m : ℕ) : ℝ))

/-- `(d·i − d·j = 0) ↔ (i = j)` over `ℤ` when `d > 0`. -/
lemma scaled_sub_eq_zero_iff (d i j : ℕ) (hd : 0 < d) :
    (d : ℤ) * (i : ℤ) - (d : ℤ) * (j : ℤ) = 0 ↔ i = j := by
  constructor
  · intro h
    have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
    have h2 : (i : ℤ) = (j : ℤ) := mul_left_cancel₀ hdZ (sub_eq_zero.mp h)
    omega
  · intro h
    subst j
    simp

/-- Parseval with frequency scaled by `d`: `∫₀¹ (Σ aᵢe(diα))(Σ bⱼe(−djα)) = Σ aᵢbᵢ` for `d > 0`. -/
lemma integral01_parseval_scaled (s : Finset ℕ) (d : ℕ) (hd : 0 < d) (a b : ℕ → ℂ) :
    integral01 (fun x => (∑ i ∈ s, a i * e (x * ((d * i : ℕ) : ℝ))) *
        (∑ j ∈ s, b j * e (-(x * ((d * j : ℕ) : ℝ))))) = ∑ i ∈ s, a i * b i := by
  unfold integral01
  simp_rw [Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finset_sum (fun i hi => by
    have hcont : Continuous (fun x : ℝ => ∑ j ∈ s, a i * e (x * ((d * i : ℕ) : ℝ)) * (b j * e (-(x * ((d * j : ℕ) : ℝ))))) := by
      unfold e
      fun_prop
    exact hcont.intervalIntegrable 0 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finset_sum (fun j hj => by
    have hcont : Continuous (fun x : ℝ => a i * e (x * ((d * i : ℕ) : ℝ)) * (b j * e (-(x * ((d * j : ℕ) : ℝ))))) := by
      unfold e
      fun_prop
    exact hcont.intervalIntegrable 0 1)]
  have hdiag : (∑ j ∈ s, (a i * b j * if i = j then (1 : ℂ) else 0)) = a i * b i := by
    simp only [mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq', hi]
  rw [show (∑ j ∈ s, ∫ (x : ℝ) in (0 : ℝ)..1, a i * e (x * ((d * i : ℕ) : ℝ)) * (b j * e (-(x * ((d * j : ℕ) : ℝ))))) = ∑ j ∈ s, (a i * b j * if i = j then (1 : ℂ) else 0) from by
    apply Finset.sum_congr rfl
    intro j hj
    have hrewrite : ∀ x, a i * e (x * ((d * i : ℕ) : ℝ)) * (b j * e (-(x * ((d * j : ℕ) : ℝ)))) = a i * b j * e (x * (((d * i : ℕ) : ℤ) - ((d * j : ℕ) : ℤ))) := by
      intro x
      calc
        a i * e (x * ((d * i : ℕ) : ℝ)) * (b j * e (-(x * ((d * j : ℕ) : ℝ)))) = a i * (b j * (e (x * ((d * i : ℕ) : ℝ)) * e (-(x * ((d * j : ℕ) : ℝ))))) := by ring
        _ = a i * b j * e (x * (((d * i : ℕ) : ℤ) - ((d * j : ℕ) : ℤ))) := by rw [e_mul_e_sub x (d * i) (d * j)]; ring
    rw [intervalIntegral.integral_congr (fun x hx => hrewrite x)]
    rw [intervalIntegral.integral_const_mul]
    have horth : (∫ x in (0 : ℝ)..1, e (x * (((d * i : ℕ) : ℤ) - ((d * j : ℕ) : ℤ)))) = if ((d * i : ℕ) : ℤ) - ((d * j : ℕ) : ℤ) = 0 then 1 else 0 := by
      simpa [integral01, mul_comm] using integral01_orthogonality (((d * i : ℕ) : ℤ) - ((d * j : ℕ) : ℤ))
    rw [horth]
    by_cases hij : i = j <;> simp [scaled_sub_eq_zero_iff d i j hd, hij]]
  exact hdiag

/-- Parseval with frequency `d·m`: `‖Σ aₘe(dmα)‖₂² = Σ ‖aₘ‖²` (`d > 0`). -/
lemma L2normSq_sum_scaled (s : Finset ℕ) (d : ℕ) (hd : 0 < d) (a : ℕ → ℂ) :
    L2normSq (fun α => ∑ m ∈ s, a m * e (α * ((d * m : ℕ) : ℝ))) = ∑ m ∈ s, ‖a m‖ ^ 2 := by
  unfold L2normSq
  have hnorm : ∀ α, (‖(∑ m ∈ s, a m * e (α * ((d * m : ℕ) : ℝ)))‖ ^ 2 : ℂ) = (∑ m ∈ s, a m * e (α * ((d * m : ℕ) : ℝ))) * star (∑ n ∈ s, a n * e (α * ((d * n : ℕ) : ℝ))) := by
    intro α
    rw [← Complex.ofReal_pow]
    rw [← Complex.normSq_eq_norm_sq (∑ m ∈ s, a m * e (α * ((d * m : ℕ) : ℝ)))]
    rw [Complex.normSq_eq_conj_mul_self]
    rw [mul_comm]
    rfl
  have hstar : ∀ α, star (∑ n ∈ s, a n * e (α * ((d * n : ℕ) : ℝ))) = ∑ n ∈ s, star (a n) * e (-(α * ((d * n : ℕ) : ℝ))) := by
    intro α
    simp [map_sum, map_mul, conj_e]
  have hmain : (∫ x in (0:ℝ)..1, (‖(∑ m ∈ s, a m * e (x * ((d * m : ℕ) : ℝ)))‖ ^ 2 : ℂ)) = ∑ m ∈ s, (a m * star (a m)) := by
    rw [show (∫ x in (0:ℝ)..1, (‖(∑ m ∈ s, a m * e (x * ((d * m : ℕ) : ℝ)))‖ ^ 2 : ℂ)) = integral01 (fun x => (∑ m ∈ s, a m * e (x * ((d * m : ℕ) : ℝ))) * (∑ n ∈ s, star (a n) * e (-(x * ((d * n : ℕ) : ℝ))))) from by
      rw [integral01]
      apply intervalIntegral.integral_congr (fun x hx => by rw [hnorm x, hstar x])]
    rw [integral01_parseval_scaled s d hd a (fun n => star (a n))]
  rw [show (∫ x in (0:ℝ)..1, (‖(∑ m ∈ s, a m * e (x * ((d * m : ℕ) : ℝ)))‖ ^ 2 : ℂ)).re = ∑ m ∈ s, ‖a m‖ ^ 2 from by
    rw [hmain]
    rw [show (∑ m ∈ s, (a m * star (a m))).re = ∑ m ∈ s, (a m * star (a m)).re from by simp]
    apply Finset.sum_congr rfl
    intro m hm
    simp [Complex.normSq_eq_conj_mul_self]
    rw [show ‖a m‖ ^ 2 = (a m).re * (a m).re + (a m).im * (a m).im from by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]]]

/-- `‖Φ_d‖₂² = ∑_{m≤N/d} log²m` (Parseval, Lemma 15.5 Step 2 prelude). -/
lemma L2normSq_Phi_d_eq (N d : ℕ) :
    L2normSq (Phi_d N d) = ∑ m ∈ Finset.range (N / d + 1), (Real.log (m : ℝ)) ^ 2 := by
  by_cases hd : d = 0
  · subst d
    have hPhi0 : Phi_d N 0 = fun _ => (0 : ℂ) := by
      funext α
      unfold Phi_d
      simp [Nat.div_zero]
    rw [hPhi0]
    simp [L2normSq, Nat.div_zero]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    unfold Phi_d
    rw [L2normSq_sum_scaled (Finset.range (N / d + 1)) d hdpos (fun m => (Real.log (m : ℝ) : ℂ))]
    apply Finset.sum_congr rfl
    intro m hm
    rw [← Complex.normSq_eq_norm_sq]
    rw [Complex.normSq_ofReal]
    rw [pow_two]

/-- Lemma 15.5 (crude L² bound): `‖Φ_d‖₂² ≤ N(1+log(N+1))²`. -/
lemma L2normSq_Phi_d_le (N d : ℕ) :
    L2normSq (Phi_d N d) ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
  rw [L2normSq_Phi_d_eq]
  let L := 1 + Real.log ((N + 1 : ℕ) : ℝ)
  have hlogNN : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N)))
  have hL_nonneg : 0 ≤ L := by dsimp [L]; linarith [hlogNN]
  rw [Finset.sum_range_succ' (fun m => (Real.log (m : ℝ)) ^ 2) (N / d)]
  have h0 : (Real.log ((0 : ℕ) : ℝ)) ^ 2 = 0 := by simp
  rw [h0, add_zero]
  calc
    ∑ m ∈ Finset.range (N / d), (Real.log ((m + 1 : ℕ) : ℝ)) ^ 2
        ≤ ∑ m ∈ Finset.range (N / d), L ^ 2 := by
            apply Finset.sum_le_sum
            intro m hm
            have hmM : m < N / d := Finset.mem_range.mp hm
            have hmN : m < N := lt_of_lt_of_le hmM (Nat.div_le_self N d)
            have hlog_nonneg : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m)))
            have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by exact_mod_cast (Nat.succ_pos m)) (by exact_mod_cast (Nat.succ_le_succ (Nat.le_of_lt hmN)))
            have hlog_leL : Real.log ((m + 1 : ℕ) : ℝ) ≤ L := by
              dsimp [L]
              linarith [hlog_le, hlogNN]
            rw [sq_le_sq]
            rwa [abs_of_nonneg hlog_nonneg, abs_of_nonneg hL_nonneg]
    _ = ((N / d : ℕ) : ℝ) * L ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    _ ≤ (N : ℝ) * L ^ 2 := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.div_le_self N d)) (sq_nonneg L)
    _ = (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by rfl

/-- Cauchy-Schwarz (first step): `‖V_m^{(i,2)}‖ ≤ ∫_𝔪 ‖F_i‖·‖E₂‖`. -/
lemma VminComp_norm_le_integral (N i : ℕ) :
    ‖VminComp (majorArcs N) N i 2‖ ≤ ∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), ‖vaughanF_component i N x‖ * ‖E2 N x‖ := by
  unfold VminComp minorArcIntegral
  calc
    ‖∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), vaughanF_component i N x * E2 N x * e (-(N : ℝ) * x)‖
        ≤ ∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), ‖vaughanF_component i N x * E2 N x * e (-(N : ℝ) * x)‖ := by
            exact MeasureTheory.norm_integral_le_integral_norm (f := fun x => vaughanF_component i N x * E2 N x * e (-(N : ℝ) * x))
    _ = ∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), ‖vaughanF_component i N x‖ * ‖E2 N x‖ := by
            congr 1
            funext x
            rw [Complex.norm_mul, Complex.norm_mul, norm_e_eq_one]
            ring

/-- `MemLp f 2` on `[0,1]` for a continuous function. -/
lemma memLp_two_of_continuous_Icc (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp f (ENNReal.ofReal 2) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hbdd : ∃ C, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let C := Classical.choose hbdd
  have hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ C := Classical.choose_spec hbdd
  refine MeasureTheory.MemLp.of_bound (hf.aestronglyMeasurable.restrict (s := Set.Icc (0 : ℝ) 1)) C ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall (fun x hx => hC x hx)

/-- Cauchy-Schwarz on `[0,1]`: `∫‖f‖‖g‖ ≤ √(∫‖f‖²)√(∫‖g‖²)`. -/
lemma cauchy_schwarz_Icc (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) :
    ∫ x in Set.Icc (0 : ℝ) 1, ‖f x‖ * ‖g x‖ ≤
      Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖f x‖ ^ 2) * Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖g x‖ ^ 2) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have hf_nonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun x => ‖f x‖) :=
    Filter.Eventually.of_forall (fun x => norm_nonneg (f x))
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun x => ‖g x‖) :=
    Filter.Eventually.of_forall (fun x => norm_nonneg (g x))
  have hf_mem : MemLp (fun x => ‖f x‖) (ENNReal.ofReal 2) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (memLp_two_of_continuous_Icc f hf).norm
  have hg_mem : MemLp (fun x => ‖g x‖) (ENNReal.ofReal 2) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (memLp_two_of_continuous_Icc g hg).norm
  have hmain := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) hpq hf_nonneg hg_nonneg hf_mem hg_mem
  simpa [Real.sqrt_eq_rpow] using hmain

/-- Bridge: `L2normSq f = ∫_{[0,1]} ‖f‖²` (MeasureTheory set integral). -/
lemma L2normSq_eq_setIntegral_Icc (f : ℝ → ℂ) :
    L2normSq f = ∫ x in Set.Icc (0 : ℝ) 1, ‖f x‖ ^ 2 := by
  rw [L2normSq_eq_integral_normSq]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- `∑ a(n)e(αn)` is continuous. -/
lemma continuous_exp_sum (s : Finset ℕ) (a : ℕ → ℂ) : Continuous (fun α => ∑ n ∈ s, a n * e (α * (n : ℝ))) := by
  exact continuous_finsetSum s (fun n hn => continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const)))

/-- `E₂` is continuous. -/
lemma continuous_E2 (N : ℕ) : Continuous (fun α => E2 N α) := by
  unfold E2
  exact continuous_const.mul (continuous_exp_sum ((Finset.range (N + 1)).filter isPrimePowerGE2) (fun n => (Real.log (Nat.minFac n : ℝ) : ℂ)))

/-- `F_i` is continuous. -/
lemma continuous_vaughanF_component (i N : ℕ) : Continuous (fun α => vaughanF_component i N α) := by
  unfold vaughanF_component F1 F2 F3
  by_cases h1 : i = 1
  · subst i; simp; exact continuous_exp_sum (Finset.range (N + 1)) (fun n => (vaughanLambda1 N n : ℂ))
  · by_cases h2 : i = 2
    · subst i; simp; exact continuous_exp_sum (Finset.range (N + 1)) (fun n => (vaughanLambda2 N n : ℂ))
    · simp [h1, h2]; exact continuous_exp_sum (Finset.range (N + 1)) (fun n => (vaughanLambda3 N n : ℂ))

/-- Cauchy-Schwarz (full): `‖V_m^{(i,2)}‖ ≤ √‖F_i‖₂·√‖E₂‖₂`. -/
lemma VminComp_norm_le (N i : ℕ) :
    ‖VminComp (majorArcs N) N i 2‖ ≤ Real.sqrt (L2normSq (vaughanF_component i N)) * Real.sqrt (L2normSq (E2 N)) := by
  calc
    ‖VminComp (majorArcs N) N i 2‖
        ≤ ∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), ‖vaughanF_component i N x‖ * ‖E2 N x‖ := VminComp_norm_le_integral N i
    _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖vaughanF_component i N x‖ * ‖E2 N x‖ := by
            apply MeasureTheory.setIntegral_mono_set
            · exact (continuous_vaughanF_component i N).norm.mul (continuous_E2 N).norm |>.continuousOn.integrableOn_Icc
            · exact Filter.Eventually.of_forall (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            · exact Filter.Eventually.of_forall (fun x hx => hx.1)
    _ ≤ Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖vaughanF_component i N x‖ ^ 2) * Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖E2 N x‖ ^ 2) := by
            exact cauchy_schwarz_Icc (vaughanF_component i N) (E2 N) (continuous_vaughanF_component i N) (continuous_E2 N)
    _ = Real.sqrt (L2normSq (vaughanF_component i N)) * Real.sqrt (L2normSq (E2 N)) := by
            rw [L2normSq_eq_setIntegral_Icc, L2normSq_eq_setIntegral_Icc]

/-- Lemma 15.3 (all i): `‖F_i‖₂² ≤ N(1+log(N+1))³log²(N+1)`. -/
lemma L2normSq_vaughanF_component_le_N (i N : ℕ) :
    L2normSq (vaughanF_component i N) ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
  by_cases h1 : i = 1
  · subst i; change L2normSq (F1 N) ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2; exact L2normSq_F1_le_N N
  · by_cases h2 : i = 2
    · subst i; change L2normSq (F2 N) ≤ (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2; exact L2normSq_F2_le_N N
    · have hcomp : vaughanF_component i N = F3 N := by
        funext α
        unfold vaughanF_component
        simp [if_neg h1, if_neg h2]
      rw [hcomp]
      exact L2normSq_F3_le_N N

/-- Pointwise bound: `‖V_m^{(i,2)}‖ ≤ √(N(1+log)³log²)·√((√N+1)(log₂N+1))`. -/
lemma VminComp_bound (N i : ℕ) (hN : 1 < N) :
    ‖VminComp (majorArcs N) N i 2‖ ≤
      Real.sqrt ((N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
      Real.sqrt (((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) := by
  calc
    ‖VminComp (majorArcs N) N i 2‖
        ≤ Real.sqrt (L2normSq (vaughanF_component i N)) * Real.sqrt (L2normSq (E2 N)) := VminComp_norm_le N i
    _ ≤ Real.sqrt ((N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          Real.sqrt (((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) := by
            exact mul_le_mul
              (Real.sqrt_le_sqrt (L2normSq_vaughanF_component_le_N i N))
              (Real.sqrt_le_sqrt (by exact_mod_cast (L2normSq_E2_le N hN)))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- `(log N)^c / N^ε → 0` for `ε > 0`. -/
lemma tendsto_log_pow_div_rpow (c ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto (fun N : ℕ => (Real.log ((N : ℕ) : ℝ)) ^ c / ((N : ℕ) : ℝ) ^ ε) Filter.atTop (nhds 0) := by
  have h : (fun x : ℝ => (Real.log x) ^ c) =o[Filter.atTop] (fun x : ℝ => x ^ ε) :=
    isLittleO_log_rpow_rpow_atTop c hε
  have htend : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ c / x ^ ε) Filter.atTop (nhds 0) :=
    h.tendsto_div_nhds_zero
  exact htend.comp tendsto_natCast_atTop_atTop

/-- `(Nat.sqrt N : ℝ) ≤ √N`. -/
lemma Nat_sqrt_le_real_sqrt (N : ℕ) : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
  have hsq : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast (Nat.sqrt_le' N)
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by exact_mod_cast (Nat.zero_le (Nat.sqrt N)))] at h

/-- `(Nat.log 2 N : ℝ) ≤ 2(1+log(N+1))`. -/
lemma Nat_log_two_le_log (N : ℕ) : (Nat.log 2 N : ℝ) ≤ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
  by_cases hN : N = 0
  · subst N; norm_num
  · have hpow : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN
    have hpow' : (((2 : ℕ) ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpow
    have hlog_le : Real.log (((2 : ℕ) ^ Nat.log 2 N : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      exact Real.log_le_log (by positivity) (le_trans hpow' (by exact_mod_cast (Nat.le_of_lt (Nat.lt_succ_self N))))
    have hlog_eq : Real.log (((2 : ℕ) ^ Nat.log 2 N : ℕ) : ℝ) = (Nat.log 2 N : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
      simp [Nat.cast_pow]
    have hmain : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      rwa [hlog_eq] at hlog_le
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
    have hlog2pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog2
    have hlogNN : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N)))
    calc
      (Nat.log 2 N : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) / Real.log 2 := by
        rwa [le_div_iff₀ hlog2pos]
      _ ≤ 2 * Real.log ((N + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hlog2pos]
        nlinarith [hlog2, hlogNN]
      _ ≤ 2 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (by linarith : Real.log ((N + 1 : ℕ) : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ)) (by norm_num)

/-- `(1+log(N+1))^c / N^ε → 0` for `c ≥ 0`, `ε > 0`. -/
lemma tendsto_one_add_log_pow_div (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) :
    Filter.Tendsto (fun N : ℕ => (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ c / (N : ℝ) ^ ε) Filter.atTop (nhds 0) := by
  have hsucc : Filter.Tendsto (fun N : ℕ => N + 1) Filter.atTop Filter.atTop := Filter.tendsto_add_atTop_nat 1
  have hlog : Filter.Tendsto (fun N : ℕ => (Real.log ((N + 1 : ℕ) : ℝ)) ^ c / ((N + 1 : ℕ) : ℝ) ^ ε) Filter.atTop (nhds 0) :=
    (tendsto_log_pow_div_rpow c ε hε).comp hsucc
  have hconst : Filter.Tendsto (fun N : ℕ => ((2 : ℝ) ^ c * (2 : ℝ) ^ ε) * ((Real.log ((N + 1 : ℕ) : ℝ)) ^ c / ((N + 1 : ℕ) : ℝ) ^ ε)) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (hlog.const_mul ((2 : ℝ) ^ c * (2 : ℝ) ^ ε))
  refine squeeze_zero' ?_ ?_ hconst
  · exact Filter.Eventually.of_forall (fun N => div_nonneg
      (Real.rpow_nonneg (add_nonneg zero_le_one (Real.log_nonneg (show (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) from by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N))))) c)
      (Real.rpow_nonneg (show (0 : ℝ) ≤ (N : ℝ) from by exact_mod_cast (Nat.zero_le N)) ε))
  · filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hlog1 : 1 ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      have h3 : (3 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : (3 : ℕ) ≤ N + 1)
      have hlog3 : 1 < Real.log 3 := by nlinarith [Real.log_three_gt_d9]
      exact le_trans hlog3.le (Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3)
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlogNN : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N)))
    have h2log : 0 ≤ 2 * Real.log ((N + 1 : ℕ) : ℝ) := by nlinarith [hlogNN]
    have hNhalf : ((N + 1 : ℕ) : ℝ) / 2 ≤ (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith [hN2]
    calc
      (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ c / (N : ℝ) ^ ε
          ≤ (2 * Real.log ((N + 1 : ℕ) : ℝ)) ^ c / (N : ℝ) ^ ε := by
              apply div_le_div_of_nonneg_right
              · exact Real.rpow_le_rpow (by nlinarith [hlogNN]) (by nlinarith [hlog1]) hc
              · exact Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le N)) ε
      _ ≤ (2 * Real.log ((N + 1 : ℕ) : ℝ)) ^ c / (((N + 1 : ℕ) : ℝ) / 2) ^ ε := by
              apply div_le_div_of_nonneg_left
              · exact Real.rpow_nonneg h2log c
              · exact Real.rpow_pos_of_pos (by positivity : 0 < ((N + 1 : ℕ) : ℝ) / 2) ε
              · exact Real.rpow_le_rpow (le_of_lt (by positivity : 0 < ((N + 1 : ℕ) : ℝ) / 2)) hNhalf (le_of_lt hε)
      _ = ((2 : ℝ) ^ c * (2 : ℝ) ^ ε) * ((Real.log ((N + 1 : ℕ) : ℝ)) ^ c / ((N + 1 : ℕ) : ℝ) ^ ε) := by
              rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hlogNN]
              rw [Real.div_rpow (show 0 ≤ ((N + 1 : ℕ) : ℝ) from by exact_mod_cast (Nat.zero_le (N + 1))) (by norm_num : 0 ≤ (2 : ℝ)) ε]
              field_simp

/-- `√((√N+1)(log₂N+1)) ≤ 4·N^{1/4}·√L` for `L = 1+log(N+1)`. -/
lemma sqrt_second_le (N : ℕ) (hN : 1 < N) (L : ℝ) (hL1 : 1 ≤ L) (hlogN : (Nat.log 2 N : ℝ) ≤ 2 * L) :
    Real.sqrt (((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt L := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hN)
  have hsqrtN : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := Nat_sqrt_le_real_sqrt N
  have h1 : ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    have hsq1 : 1 ≤ Real.sqrt (N : ℝ) := by
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (Nat.cast_le.mpr (le_of_lt hN))
    nlinarith [hsqrtN, hsq1]
  have h2 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 4 * L := by
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith [hlogN, hL1]
  rw [Real.sqrt_le_left (by positivity : 0 ≤ 4 * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt L)]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hL1] : 0 ≤ L)]
  rw [show ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 2 : ℝ) from by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hNpos)]
    norm_num]
  have hsqrtle : Real.sqrt (N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    nlinarith [Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le N) : 0 ≤ (N : ℝ)) (1 / 2 : ℝ)]
  have hprod : ((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ (2 * Real.sqrt (N : ℝ)) * (4 * L) :=
    mul_le_mul h1 h2 (by positivity : 0 ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ)) (by positivity : 0 ≤ 2 * Real.sqrt (N : ℝ))
  have hsqrtL : Real.sqrt (N : ℝ) * L ≤ (2 * (N : ℝ) ^ (1 / 2 : ℝ)) * L :=
    mul_le_mul_of_nonneg_right hsqrtle (by linarith [hL1] : 0 ≤ L)
  calc
    ((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)
        ≤ (2 * Real.sqrt (N : ℝ)) * (4 * L) := hprod
    _ = 8 * (Real.sqrt (N : ℝ) * L) := by ring
    _ ≤ 8 * ((2 * (N : ℝ) ^ (1 / 2 : ℝ)) * L) := by
        exact mul_le_mul_of_nonneg_left hsqrtL (by norm_num : 0 ≤ (8 : ℝ))
    _ = 4 ^ 2 * (N : ℝ) ^ (1 / 2 : ℝ) * L := by ring_nf

/-- `√(N·L³·log²) ≤ √N·L³` for `L ≥ 1` and `log ≤ L`. -/
lemma sqrt_first_le (N : ℕ) (L : ℝ) (hL1 : 1 ≤ L) (hlogNN : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ)) (hlogL : Real.log ((N + 1 : ℕ) : ℝ) ≤ L) :
    Real.sqrt ((N : ℝ) * L ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) ≤ Real.sqrt (N : ℝ) * L ^ 3 := by
  have hlogsq : (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ L ^ 2 := by
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hlogNN, abs_of_nonneg (by linarith [hL1])]; exact hlogL)
  rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (by nlinarith [hL1] : 0 ≤ L ^ 3))]
  rw [mul_pow, Real.sq_sqrt (by exact_mod_cast (Nat.zero_le N) : 0 ≤ (N : ℝ))]
  have hL3nonneg : 0 ≤ L ^ 3 := by positivity
  have h1 : L ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ L ^ 3 * L ^ 2 := mul_le_mul_of_nonneg_left hlogsq hL3nonneg
  have h2 : L ^ 3 * L ^ 2 ≤ L ^ 6 := by
    rw [show L ^ 3 * L ^ 2 = L ^ 5 from by ring]
    have hL5 : 0 ≤ L ^ 5 := by positivity
    nlinarith [hL1, hL5]
  have h3 : L ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ L ^ 6 := le_trans h1 h2
  calc
    (N : ℝ) * L ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
        = (N : ℝ) * (L ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by ring
    _ ≤ (N : ℝ) * L ^ 6 := mul_le_mul_of_nonneg_left h3 (by exact_mod_cast (Nat.zero_le N) : 0 ≤ (N : ℝ))
    _ = (N : ℝ) * (L ^ 3) ^ 2 := by ring

/-- `N^(1/2)·N^(1/4)/N = N^(-1/4)`. -/
lemma rpow_half_quarter_div (N : ℕ) (hN : 1 < N) :
    (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hN)
  rw [div_eq_iff (ne_of_gt hNpos)]
  rw [show (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) from by
    rw [← Real.rpow_add hNpos]
    norm_num]
  rw [show (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) from by
    nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNpos]
    norm_num]

/-- `‖V_m^{(i,2)}‖/(N/logN) ≤ 8·(1+log(N+1))^5/N^{1/4}`. -/
lemma VminComp_div_le (N i : ℕ) (hN : 1 < N) :
    ‖VminComp (majorArcs N) N i 2‖ / ((N : ℝ) / logN N) ≤ 8 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 5 / (N : ℝ) ^ (1 / 4 : ℝ) := by
  let L := 1 + Real.log ((N + 1 : ℕ) : ℝ)
  have hlogNN : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (show (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) from by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le N)))
  have hL1 : 1 ≤ L := by dsimp [L]; linarith [hlogNN]
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hN)
  have hlogpos : 0 < logN N := Real.log_pos (show (1 : ℝ) < (N : ℝ) from by exact_mod_cast hN)
  have hlogNle : logN N ≤ L := by
    dsimp [logN, L]
    linarith [Real.log_le_log hNpos (show (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) from by exact_mod_cast (Nat.le_succ N))]
  have hlogN : (Nat.log 2 N : ℝ) ≤ 2 * L := by dsimp [L]; exact Nat_log_two_le_log N
  have hlogL : Real.log ((N + 1 : ℕ) : ℝ) ≤ L := by dsimp [L]; linarith
  have hs1 := sqrt_first_le N L hL1 hlogNN hlogL
  have hs2 := sqrt_second_le N hN L hL1 hlogN
  have hrpow := rpow_half_quarter_div N hN
  calc
    ‖VminComp (majorArcs N) N i 2‖ / ((N : ℝ) / logN N)
        = ‖VminComp (majorArcs N) N i 2‖ * logN N / (N : ℝ) := by
            field_simp [ne_of_gt hNpos, ne_of_gt hlogpos]
    _ ≤ Real.sqrt ((N : ℝ) * L ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
          Real.sqrt (((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * logN N / (N : ℝ) := by
            gcongr
            exact VminComp_bound N i hN
    _ ≤ (Real.sqrt (N : ℝ) * L ^ 3) * (4 * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt L) * L / (N : ℝ) := by
            have hprod1 : Real.sqrt ((N : ℝ) * L ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
                Real.sqrt (((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) ≤
                (Real.sqrt (N : ℝ) * L ^ 3) * (4 * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt L) :=
              mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity : 0 ≤ Real.sqrt (N : ℝ) * L ^ 3)
            have hprod2 : Real.sqrt ((N : ℝ) * L ^ 3 * (Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) *
                Real.sqrt (((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * logN N ≤
                (Real.sqrt (N : ℝ) * L ^ 3) * (4 * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt L) * L :=
              mul_le_mul hprod1 hlogNle (le_of_lt hlogpos) (by positivity : 0 ≤ (Real.sqrt (N : ℝ) * L ^ 3) * (4 * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt L))
            exact div_le_div_of_nonneg_right hprod2 (le_of_lt hNpos)
    _ = 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * (L ^ 3 * Real.sqrt L * L) := by
            rw [Real.sqrt_eq_rpow]
            rw [show (N : ℝ) ^ (1 / 2 : ℝ) * L ^ 3 * (4 * (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt L) * L / (N : ℝ) =
                4 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) * (L ^ 3 * Real.sqrt L * L) from by ring]
            rw [hrpow]
    _ ≤ 8 * L ^ 5 / (N : ℝ) ^ (1 / 4 : ℝ) := by
            have hLsq : Real.sqrt L ≤ L := by
              rw [Real.sqrt_le_left (le_of_lt hLpos)]
              nlinarith [hL1, (le_of_lt hLpos)]
            have hprod : L ^ 3 * Real.sqrt L * L ≤ L ^ 5 := by
              have hL4 : 0 ≤ L ^ 4 := by positivity
              have h1 : L ^ 4 * Real.sqrt L ≤ L ^ 4 * L := mul_le_mul_of_nonneg_left hLsq hL4
              calc
                L ^ 3 * Real.sqrt L * L = L ^ 4 * Real.sqrt L := by ring
                _ ≤ L ^ 4 * L := h1
                _ = L ^ 5 := by ring
            rw [show 8 * L ^ 5 / (N : ℝ) ^ (1 / 4 : ℝ) = 8 * (N : ℝ) ^ (-(1 / 4 : ℝ)) * L ^ 5 from by
              rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hNpos) (1 / 4 : ℝ)]
              ring]
            have hNneg : 0 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (le_of_lt hNpos) (-(1 / 4 : ℝ))
            have h4le8 : 4 * (L ^ 3 * Real.sqrt L * L) ≤ 8 * L ^ 5 := by
              have h4 : 4 * (L ^ 3 * Real.sqrt L * L) ≤ 4 * L ^ 5 := mul_le_mul_of_nonneg_left hprod (by norm_num : 0 ≤ (4 : ℝ))
              have hL5 : 0 ≤ L ^ 5 := by positivity
              nlinarith [h4, hL5]
            simpa [mul_assoc, mul_left_comm, mul_comm] using (mul_le_mul_of_nonneg_left h4le8 hNneg)

/-- Proposition 15.4: |V_m^{(i,2)}| = o(N/L) (i=1,2,3). -/
theorem Vmin_i2_target (i : ℕ) :
    Filter.Tendsto (fun N : ℕ => (‖VminComp (majorArcs N) N i 2‖ : ℝ) / ((N : ℝ) / logN N)) Filter.atTop (nhds 0) := by
  have hB : Filter.Tendsto (fun N : ℕ => 8 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 5 / (N : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop (nhds 0) := by
    have h := Filter.Tendsto.const_mul (8 : ℝ) (tendsto_one_add_log_pow_div 5 (1 / 4) (by norm_num) (by norm_num))
    have h' : Filter.Tendsto (fun N : ℕ => 8 * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 5 / (N : ℝ) ^ (1 / 4 : ℝ)) Filter.atTop (nhds (8 * 0)) := by
      exact h.congr' (by filter_upwards with N; simp [mul_div_assoc])
    simpa [mul_zero] using h'
  refine squeeze_zero' ?_ ?_ hB
  · filter_upwards [Filter.eventually_gt_atTop 1] with N hN
    exact div_nonneg (norm_nonneg _) (div_nonneg (by exact_mod_cast (Nat.zero_le N)) (le_of_lt (Real.log_pos (show (1 : ℝ) < (N : ℝ) from by exact_mod_cast hN))))
  · filter_upwards [Filter.eventually_gt_atTop 1] with N hN
    exact VminComp_div_le N i hN

/-- `mertensM (n : ℝ)` for natural `n` is the plain prefix sum. -/
lemma mertensM_natCast (n : ℕ) : mertensM (n : ℝ) = ∑ k ∈ Finset.range (n + 1), moebius k := by
  unfold mertensM
  simp

/-- `μ(0) = 0`. -/
lemma moebius_zero : moebius 0 = 0 := by
  unfold moebius
  simp [ArithmeticFunction.moebius]


/-! ## Lambda_2 = -Lambda on n <= V -/

/-- When `n ≤ V`, `Λ₂(n) = -Λ(n)` (the inner condition `e ≤ V` holds automatically) -/
lemma vaughanLambda2_eq_neg_of_le (N n : ℕ) (hn : (n:ℝ) ≤ vaughanV N) :
    vaughanLambda2 N n = - vonMangoldt n := by
  rcases Nat.eq_zero_or_pos n with h0 | hnpos
  · subst h0
    unfold vaughanLambda2
    have hsum : (∑ d ∈ (Finset.range (0+1)).filter (fun d : ℕ => d ∣ 0 ∧ (d:ℝ) ≤ vaughanU N),
        moebius d * (∑ e ∈ (Finset.range ((0 / d) + 1)).filter (fun e => e ∣ (0 / d) ∧ (e:ℝ) ≤ vaughanV N), vonMangoldt e)) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd
      have hd0 : d = 0 := by omega
      rw [hd0, moebius_zero, zero_mul]
    rw [hsum, neg_zero, vonMangoldt_zero, neg_zero]
  have hVU : vaughanV N = vaughanU N := rfl
  have hnU : (n:ℝ) ≤ vaughanU N := by rw [← hVU]; exact hn
  have hfilt : (Finset.range (n+1)).filter (fun d : ℕ => d ∣ n ∧ (d:ℝ) ≤ vaughanU N)
      = (Finset.range (n+1)).filter (fun d => d ∣ n) := by
    apply Finset.filter_congr
    intro d hd
    rw [Finset.mem_range] at hd
    constructor
    · rintro ⟨h1, _⟩; exact h1
    · intro h1
      refine ⟨h1, ?_⟩
      have hdn : d ≤ n := Nat.le_of_dvd hnpos h1
      have hdn' : (d:ℝ) ≤ (n:ℝ) := by exact_mod_cast hdn
      calc (d:ℝ) ≤ (n:ℝ) := hdn'
        _ ≤ vaughanU N := hnU
  have hinner : ∀ d ∈ (Finset.range (n+1)).filter (fun d : ℕ => d ∣ n),
      (∑ e ∈ (Finset.range ((n / d) + 1)).filter (fun e => e ∣ (n / d) ∧ (e:ℝ) ≤ vaughanV N), vonMangoldt e)
      = Real.log (((n / d : ℕ)) : ℝ) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_range] at hd
    obtain ⟨-, hdvd⟩ := hd
    have hdne : d ≠ 0 := by
      intro h; subst h; simp at hdvd; omega
    have hdpos : 0 < d := Nat.pos_of_ne_zero hdne
    have hdle : d ≤ n := Nat.le_of_dvd hnpos hdvd
    have hndpos : 0 < n / d := Nat.div_pos hdle hdpos
    have hndne : n / d ≠ 0 := Nat.pos_iff_ne_zero.mp hndpos
    have hset : (Finset.range ((n / d) + 1)).filter (fun e => e ∣ (n / d) ∧ (e:ℝ) ≤ vaughanV N) = (n / d).divisors := by
      rw [← Nat.filter_dvd_eq_divisors hndne]
      apply Finset.filter_congr
      intro e he
      rw [Finset.mem_range] at he
      constructor
      · rintro ⟨h1, _⟩; exact h1
      · intro h1
        refine ⟨h1, ?_⟩
        have hele : e ≤ n / d := Nat.le_of_dvd hndpos h1
        have helen : e ≤ n := le_trans hele (Nat.div_le_self n d)
        have he' : (e:ℝ) ≤ (n:ℝ) := by exact_mod_cast helen
        calc (e:ℝ) ≤ (n:ℝ) := he'
          _ ≤ vaughanV N := hn
    rw [hset, ← log_eq_sum_vonMangoldt (n / d)]
  unfold vaughanLambda2
  rw [hfilt]
  have hsum : (∑ d ∈ (Finset.range (n+1)).filter (fun d => d ∣ n),
      moebius d * (∑ e ∈ (Finset.range ((n / d) + 1)).filter (fun e => e ∣ (n / d) ∧ (e:ℝ) ≤ vaughanV N), vonMangoldt e))
      = ∑ d ∈ (Finset.range (n+1)).filter (fun d => d ∣ n), moebius d * Real.log (((n / d : ℕ)) : ℝ) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [hinner d hd]
  rw [hsum, ← moebius_inversion n]

/-- Discrete Abel summation: `Σ μ(n)·g(n) = mertensM(N)·g(N) + Σ mertensM(n)·(g(n) − g(n+1))`. -/
lemma moebius_sum_abel (N : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ Finset.range (N + 1), moebius n * g n) =
      mertensM (N : ℝ) * g N + ∑ n ∈ Finset.range N, mertensM (n : ℝ) * (g n - g (n + 1)) := by
  induction N with
  | zero => rw [mertensM_natCast]; simp
  | succ N ih =>
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [ih]
      have hM : mertensM (((N + 1) : ℕ) : ℝ) = mertensM ((N : ℕ) : ℝ) + moebius (N + 1) := by
        rw [mertensM_natCast (N + 1)]
        rw [Finset.sum_range_succ]
        rw [← mertensM_natCast N]
      rw [hM]
      ring

/-- Abel summation: `|∑_{j=1}^{M} sin(jθ)/j| ≤ 2/|sin(θ/2)|` for `0 < θ < 2π`, `M ≥ 1`
    (input to the sawtooth / `kappa` total-sum analysis of Lemma 21.2b). -/
lemma abs_sum_sin_div_le (M : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ2 : θ < 2 * Real.pi) (hM : 0 < M) :
    |∑ j ∈ Finset.range M, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ)|
      ≤ 2 / |Real.sin (θ / 2)| := by
  have hsin_pos : 0 < |Real.sin (θ / 2)| := by
    have h1 : 0 < θ / 2 := by linarith
    have h2 : θ / 2 < Real.pi := by nlinarith [Real.pi_pos]
    exact abs_pos.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h1 h2))
  set g : ℕ → ℝ := fun i => Real.sin (((i + 1 : ℕ) : ℝ) * θ) with hg
  set f : ℕ → ℝ := fun i => 1 / ((i + 1 : ℕ) : ℝ) with hf
  have hgoal : (∑ j ∈ Finset.range M, Real.sin (((j + 1 : ℕ) : ℝ) * θ) / ((j + 1 : ℕ) : ℝ))
      = (∑ i ∈ Finset.range M, f i * g i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [f, g]
    rw [div_eq_mul_inv, one_div]
    ring
  rw [hgoal]
  have hparts := Finset.sum_range_by_parts (f := f) (g := g) (n := M)
  simp only [smul_eq_mul] at hparts
  rw [hparts]
  have hG : ∀ j : ℕ, |∑ i ∈ Finset.range j, g i| ≤ 1 / |Real.sin (θ / 2)| := by
    intro j; exact abs_sum_sin_le j θ hθ hθ2
  have hfM : f (M - 1) = 1 / (M : ℝ) := by
    simp only [f]; rw [Nat.sub_add_cancel hM]
  have hfM1 : |f (M - 1)| = 1 / (M : ℝ) := by
    rw [hfM, abs_of_pos (by positivity : (0:ℝ) < 1 / (M : ℝ))]
  have h1 : |f (M - 1) * (∑ i ∈ Finset.range M, g i)| ≤ (1 / |Real.sin (θ / 2)|) * (1 / (M : ℝ)) := by
    rw [abs_mul, hfM1]
    calc (1 / (M : ℝ)) * |∑ i ∈ Finset.range M, g i|
        ≤ (1 / (M : ℝ)) * (1 / |Real.sin (θ / 2)|) :=
          mul_le_mul_of_nonneg_left (hG M) (by positivity)
      _ = (1 / |Real.sin (θ / 2)|) * (1 / (M : ℝ)) := by ring
  have h2 : |∑ i ∈ Finset.range (M - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.range (i + 1), g j)| ≤ (1 / |Real.sin (θ / 2)|) * 1 := by
    calc |∑ i ∈ Finset.range (M - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.range (i + 1), g j)|
        ≤ ∑ i ∈ Finset.range (M - 1), |(f (i + 1) - f i) * (∑ j ∈ Finset.range (i + 1), g j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (M - 1), |f (i + 1) - f i| * (1 / |Real.sin (θ / 2)|) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hG (i + 1)) (abs_nonneg _)
      _ = (1 / |Real.sin (θ / 2)|) * (∑ i ∈ Finset.range (M - 1), |f (i + 1) - f i|) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi; ring
      _ ≤ (1 / |Real.sin (θ / 2)|) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have habs : ∀ i : ℕ, |f (i + 1) - f i| = f i - f (i + 1) := by
            intro i
            simp only [f]
            have hpos1 : (0:ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
            have hle : 1 / ((i + 2 : ℕ) : ℝ) ≤ 1 / ((i + 1 : ℕ) : ℝ) := by
              apply one_div_le_one_div_of_le hpos1
              push_cast; linarith
            rw [abs_of_nonpos (by linarith : 1 / ((i + 2 : ℕ) : ℝ) - 1 / ((i + 1 : ℕ) : ℝ) ≤ 0)]
            ring
          have htel : (∑ i ∈ Finset.range (M - 1), |f (i + 1) - f i|) = f 0 - f (M - 1) := by
            simp_rw [habs]
            have hneg := Finset.sum_range_sub (fun i : ℕ => -f i) (M - 1)
            have hstep : (∑ i ∈ Finset.range (M - 1), (f i - f (i + 1)))
                = (∑ i ∈ Finset.range (M - 1), (-f (i + 1) - -f i)) := by
              apply Finset.sum_congr rfl
              intro i hi; ring
            rw [hstep, hneg]
            ring
          rw [htel, hfM]
          simp only [f]
          rw [show (1 / ((0 + 1 : ℕ) : ℝ) : ℝ) = 1 from by norm_num]
          have : 0 < 1 / (M : ℝ) := by positivity
          linarith
  calc |f (M - 1) * (∑ i ∈ Finset.range M, g i) - ∑ i ∈ Finset.range (M - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.range (i + 1), g j)|
      ≤ |f (M - 1) * (∑ i ∈ Finset.range M, g i)| + |∑ i ∈ Finset.range (M - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.range (i + 1), g j)| := by
          simpa using abs_sub_le (f (M - 1) * (∑ i ∈ Finset.range M, g i)) 0 (∑ i ∈ Finset.range (M - 1), (f (i + 1) - f i) * (∑ j ∈ Finset.range (i + 1), g j))
    _ ≤ (1 / |Real.sin (θ / 2)|) * (1 / (M : ℝ)) + (1 / |Real.sin (θ / 2)|) * 1 := by linarith [h1, h2]
    _ ≤ 2 / |Real.sin (θ / 2)| := by
        have hpos : 0 < 1 / |Real.sin (θ / 2)| := by positivity
        rw [show (2 : ℝ) / |Real.sin (θ / 2)| = (1 / |Real.sin (θ / 2)|) * 2 from by ring]
        have hM1 : (1 : ℝ) / (M : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hM)]; exact_mod_cast hM
        nlinarith [hpos, hM1]

/-! ## §15.3 Step 1: the spectral-representation object for `V^{(1,1)}` (original L1929-1931)

From the paper:
$$\mathcal V^{(1,1)}=\sum_k\kappa(k)c_k^{(1,1)},\qquad c_k^{(1,1)}=\sum_{n+p=N+k}\Lambda_1(n)\rho_p.$$
-/

/-- Additive convolution coefficients of `V^{(1,1)}`: `c_k^{(1,1)} = Σ_{n+p=N+k} Λ₁(n)·ρ_p`
    (original §15.3 Step 1). Indexed to match `exp_sum_convolution` / `rConv`. -/
noncomputable def rConvV11 (N : ℕ) (k : ℤ) : ℂ :=
  ∑ m ∈ (Finset.range (N + 1)).filter
      (fun m => m ≤ ((N : ℤ) + k).toNat ∧ ((N : ℤ) + k).toNat - m ≤ N),
    (vaughanLambda1 N m : ℂ) *
      (if Nat.Prime (((N : ℤ) + k).toNat - m)
        then (weight N (((N : ℤ) + k).toNat - m) : ℂ) else 0)

/-- Additive convolution coefficients of `V^{(2,1)}`: `c_k^{(2,1)} = Σ_{n+p=N+k} Λ₂(n)·ρ_p`
    (original §15.4). -/
noncomputable def rConvV21 (N : ℕ) (k : ℤ) : ℂ :=
  ∑ m ∈ (Finset.range (N + 1)).filter
      (fun m => m ≤ ((N : ℤ) + k).toNat ∧ ((N : ℤ) + k).toNat - m ≤ N),
    (vaughanLambda2 N m : ℂ) *
      (if Nat.Prime (((N : ℤ) + k).toNat - m)
        then (weight N (((N : ℤ) + k).toNat - m) : ℂ) else 0)

end

/-! ## F = F1 + F2 + F3 + small -/

/-- `F = F₁ + F₂ + F₃ + (the V part of Λ)` (using Λ₁+Λ₂+Λ₃ = 0 on n ≤ V) -/
lemma F_eq_F1_add_F2_add_F3_add_small (N : ℕ) (α : ℝ) :
    F N α = F1 N α + F2 N α + F3 N α
      + ∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), (vonMangoldt n : ℂ) * e (α * (n:ℝ)) := by
  have hpt : ∀ n : ℕ, (n:ℝ) ≤ vaughanV N → vaughanLambda1 N n + vaughanLambda2 N n + vaughanLambda3 N n = 0 := by
    intro n hnV
    have hnU : (n:ℝ) ≤ vaughanU N := hnV
    rw [vaughanLambda1_eq_vonMangoldt_of_le N n hnU,
        vaughanLambda2_eq_neg_of_le N n hnV,
        vaughanLambda3_eq_zero_of_le N n hnV]
    ring
  have hsm : (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), (vaughanLambda1 N n : ℂ) * e (α * (n:ℝ)))
      + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), (vaughanLambda2 N n : ℂ) * e (α * (n:ℝ)))
      + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), (vaughanLambda3 N n : ℂ) * e (α * (n:ℝ))) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨-, hnsmall⟩ := hn
    rw [← add_mul, ← add_mul]
    rw [show ((vaughanLambda1 N n : ℂ) + (vaughanLambda2 N n : ℂ) + (vaughanLambda3 N n : ℂ))
        = ((vaughanLambda1 N n + vaughanLambda2 N n + vaughanLambda3 N n : ℝ) : ℂ) from by push_cast; ring]
    rw [hpt n (not_lt.mp hnsmall)]
    simp
  have hF1 : F1 N α = (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)), (vaughanLambda1 N n : ℂ) * e (α * (n:ℝ)))
      + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), (vaughanLambda1 N n : ℂ) * e (α * (n:ℝ))) := by
    unfold F1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N+1)) (fun n : ℕ => vaughanV N < (n:ℝ))]
  have hF2 : F2 N α = (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)), (vaughanLambda2 N n : ℂ) * e (α * (n:ℝ)))
      + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), (vaughanLambda2 N n : ℂ) * e (α * (n:ℝ))) := by
    unfold F2
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N+1)) (fun n : ℕ => vaughanV N < (n:ℝ))]
  have hF3 : F3 N α = (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => vaughanV N < (n:ℝ)), (vaughanLambda3 N n : ℂ) * e (α * (n:ℝ)))
      + (∑ n ∈ (Finset.range (N+1)).filter (fun n : ℕ => ¬ vaughanV N < (n:ℝ)), (vaughanLambda3 N n : ℂ) * e (α * (n:ℝ))) := by
    unfold F3
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N+1)) (fun n : ℕ => vaughanV N < (n:ℝ))]
  rw [F_eq_components_add_small, hF1, hF2, hF3]
  linear_combination -hsm



/-! ## L2 bound for E1 and the j=1 Cauchy–Schwarz (the E₁ part of the original Lemma 15.1) -/

open scoped BigOperators
open Complex Classical MeasureTheory

noncomputable section

/-- `E1` is continuous (available in Ch6, but Ch15 does not import it). -/
lemma continuous_E1' (N : ℕ) : Continuous (fun α : ℝ => E1 N α) := by
  unfold E1
  apply continuous_finset_sum
  intro p hp
  have : Continuous (fun α : ℝ => e (α * (p : ℝ))) := continuous_e.comp (by continuity)
  exact continuous_const.mul this

/-- `‖VminComp ... i 1‖ ≤ ∫_𝔪 ‖F_i‖‖E1‖` -/
lemma VminComp_norm_le_integral_1 (N i : ℕ) :
    ‖VminComp (majorArcs N) N i 1‖ ≤
      ∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), ‖vaughanF_component i N x‖ * ‖E1 N x‖ := by
  unfold VminComp minorArcIntegral
  calc
    ‖∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), vaughanF_component i N x * E1 N x * e (-(N : ℝ) * x)‖
        ≤ ∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), ‖vaughanF_component i N x * E1 N x * e (-(N : ℝ) * x)‖ :=
            MeasureTheory.norm_integral_le_integral_norm (f := fun x => vaughanF_component i N x * E1 N x * e (-(N : ℝ) * x))
    _ = ∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), ‖vaughanF_component i N x‖ * ‖E1 N x‖ := by
            congr 1
            funext x
            rw [Complex.norm_mul, Complex.norm_mul, norm_e_eq_one]
            ring

/-- j=1 Cauchy–Schwarz bound (the `E₁` part of the original Lemma 15.1). -/
lemma VminComp_norm_le_1 (N i : ℕ) :
    ‖VminComp (majorArcs N) N i 1‖ ≤
      Real.sqrt (L2normSq (vaughanF_component i N)) * Real.sqrt (L2normSq (E1 N)) := by
  calc
    ‖VminComp (majorArcs N) N i 1‖
        ≤ ∫ x in (Set.Icc (0 : ℝ) 1 \ majorArcs N), ‖vaughanF_component i N x‖ * ‖E1 N x‖ :=
            VminComp_norm_le_integral_1 N i
    _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖vaughanF_component i N x‖ * ‖E1 N x‖ := by
            apply MeasureTheory.setIntegral_mono_set
            · exact (continuous_vaughanF_component i N).norm.mul (continuous_E1' N).norm |>.continuousOn.integrableOn_Icc
            · exact Filter.Eventually.of_forall (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            · exact Filter.Eventually.of_forall (fun x hx => hx.1)
    _ ≤ Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖vaughanF_component i N x‖ ^ 2) *
          Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖E1 N x‖ ^ 2) :=
            cauchy_schwarz_Icc (vaughanF_component i N) (E1 N) (continuous_vaughanF_component i N) (continuous_E1' N)
    _ = Real.sqrt (L2normSq (vaughanF_component i N)) * Real.sqrt (L2normSq (E1 N)) := by
            rw [L2normSq_eq_setIntegral_Icc, L2normSq_eq_setIntegral_Icc]

/-- `‖E1‖₂² ≤ N+1` (the coefficients of `E1` satisfy `ρ_p ≤ 1`). -/
lemma L2normSq_E1_le (N : ℕ) (hN : 1 < N) : L2normSq (E1 N) ≤ (N : ℝ) + 1 := by
  rw [L2normSq_E1]
  calc ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), (weight N p) ^ 2
      ≤ ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p.Prime), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter, Finset.mem_range] at hp
        have hp0 : 0 < p := hp.2.pos
        have hpN : p ≤ N := by omega
        have h1 : weight N p ≤ 1 := weight_le_one N p hN hp0
        have h0 : 0 ≤ weight N p := weight_nonneg N p hN hp0 hpN
        nlinarith
    _ = (((Finset.range (N + 1)).filter (fun p => p.Prime))).card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((N + 1 : ℕ) : ℝ) := by
        have h1 : ((Finset.range (N + 1)).filter (fun p => p.Prime)).card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (Finset.range (N + 1)).card = N + 1 := Finset.card_range (N + 1)
        calc ((((Finset.range (N + 1)).filter (fun p => p.Prime))).card : ℝ)
            ≤ ((Finset.range (N + 1)).card : ℝ) := by exact_mod_cast h1
          _ = ((N + 1 : ℕ) : ℝ) := by rw [h2]
    _ = (N : ℝ) + 1 := by push_cast; ring

/-- `Σ_{k=1}^{N} log k = log(N!)`. -/
lemma log_factorial_eq_sum : ∀ N : ℕ,
    Real.log (Nat.factorial N : ℝ) = ∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ)
  | 0 => by simp
  | (n + 1) => by
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)
        (by positivity : ((Nat.factorial n : ℕ) : ℝ) ≠ 0)]
    rw [log_factorial_eq_sum n]
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

/-- `Σ_{k=1}^{N} log(N/k) = N log N − log(N!) ≤ N`. -/
lemma sum_log_div_int_le (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.Icc 1 N, (logN N - Real.log (k : ℝ))) ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcard : (Finset.Icc 1 N).card = N := by
    rw [Nat.card_Icc]; omega
  have hsum : (∑ k ∈ Finset.Icc 1 N, (logN N - Real.log (k : ℝ)))
      = (N : ℝ) * logN N - Real.log (Nat.factorial N : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, log_factorial_eq_sum]
  have hstirling : (N : ℝ) * logN N - (N : ℝ) ≤ Real.log (Nat.factorial N : ℝ) := by
    have h := Stirling.le_log_factorial_stirling (show N ≠ 0 by omega)
    have hnonneg : 0 ≤ Real.log (N : ℝ) / 2 + Real.log (2 * Real.pi) / 2 := by
      have h1 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
      have h2 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      linarith
    unfold logN
    linarith
  rw [hsum]
  linarith

/-- The total `ρ`-mass is `≤ N/log N`: `Σ_{p≤N} log(N/p) ≤ N`. -/
lemma sum_weight_prime_le (N : ℕ) (hN : 1 < N) :
    (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime), weight N p)
      ≤ (N : ℝ) / logN N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by
    unfold logN
    apply Real.log_pos
    exact_mod_cast hN
  have hterm : ∀ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime),
      weight N p = (logN N - Real.log (p : ℝ)) / logN N := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
    unfold weight logN
    rw [Real.log_div (ne_of_gt hNpos) (ne_of_gt hp0)]
  have hsub : (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime) ⊆ Finset.Icc 1 N := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hp2 : 2 ≤ p := hp.2.two_le
    rw [Finset.mem_Icc]
    omega
  have hnonneg : ∀ k ∈ Finset.Icc 1 N, 0 ≤ logN N - Real.log (k : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    unfold logN
    apply sub_nonneg.mpr
    apply Real.log_le_log (by exact_mod_cast hk.1)
    exact_mod_cast hk.2
  have hle : (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime),
        (logN N - Real.log (p : ℝ)))
      ≤ ∑ k ∈ Finset.Icc 1 N, (logN N - Real.log (k : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnonneg k hk)
  have hmain : (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime),
        (logN N - Real.log (p : ℝ))) ≤ (N : ℝ) :=
    le_trans hle (sum_log_div_int_le N (by omega))
  calc (∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime), weight N p)
      = (1 / logN N) * ∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime),
          (logN N - Real.log (p : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        rw [hterm p hp]
        ring
    _ ≤ (1 / logN N) * (N : ℝ) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (N : ℝ) / logN N := by ring

/-- Sharpened `L²` bound for `E1`: `‖E1‖₂² = Σ_p ρ_p² ≤ Σ_p ρ_p ≤ N/log N`. -/
lemma L2normSq_E1_le_N_div_L (N : ℕ) (hN : 1 < N) : L2normSq (E1 N) ≤ (N : ℝ) / logN N := by
  rw [L2normSq_E1]
  have hpoint : ∀ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime),
      (weight N p) ^ 2 ≤ weight N p := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    have hp0 : 0 < p := hp.2.pos
    have hpN : p ≤ N := by omega
    have h1 : weight N p ≤ 1 := weight_le_one N p hN hp0
    have h0 : 0 ≤ weight N p := weight_nonneg N p hN hp0 hpN
    nlinarith
  calc ∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime), (weight N p) ^ 2
      ≤ ∑ p ∈ (Finset.range (N + 1)).filter (fun p : ℕ => p.Prime), weight N p :=
        Finset.sum_le_sum hpoint
    _ ≤ (N : ℝ) / logN N := sum_weight_prime_le N hN


/-- **Sharp second moment of the `ρ`-weights** (Theorem 5.7 core): for large `N`,
`Σ_p ρ_p² = ‖E1‖₂² ≤ 3·N/L³`.  Extracted from `E1_norm_expansion_BigO`
(`Σ_pρ_p² = 2N/L³ + O(N/L⁴)`). -/
lemma eventually_L2normSq_E1_le_three_div_L3 :
    ∀ᶠ N : ℕ in Filter.atTop, L2normSq (E1 N) ≤ 3 * (N : ℝ) / (logN N) ^ 3 := by
  rcases E1_norm_expansion_BigO with ⟨C, x₀, hC, hmain⟩
  have hlog_tendsto : Filter.Tendsto (fun N : ℕ => logN N) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun x : ℝ => Real.log x) Filter.atTop Filter.atTop := Real.tendsto_log_atTop
    have h3 : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop := h2.comp h1
    simpa [logN] using h3
  filter_upwards [Filter.eventually_ge_atTop (max (Nat.ceil x₀) 3),
    Filter.eventually_gt_atTop 1,
    (hlog_tendsto.eventually (Filter.eventually_ge_atTop (max C 2)))] with N hNx hN1 hlog
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := Real.log_pos (by exact_mod_cast hN1)
  have hxN : x₀ ≤ (N : ℝ) := by
    have hc : ((Nat.ceil x₀ : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) hNx)
    exact le_trans (Nat.le_ceil x₀) hc
  -- rewrite the BigO expression as `L2normSq (E1 N) - 2N/L³`
  have hE1id : L2normSq (E1 N) - 2 * (N : ℝ) / (logN N) ^ 3
      = (primeCount (N : ℝ) - 2 * chebyshevTheta (N : ℝ) / Real.log (N : ℝ)
          + (∑ p ∈ (Finset.range (⌈(N : ℝ)⌉₊ + 1)).filter (fun p => p.Prime),
              (Real.log (p : ℝ)) ^ 2) / (Real.log (N : ℝ)) ^ 2)
        - 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by
    rw [L2normSq_E1 N, sum_weight_sq_expansion N hN1]
    simp [logN, Nat.ceil_natCast]
  have h := hmain (N : ℝ) hxN
  beta_reduce at h
  rw [← hE1id] at h
  have hNR : (0 : ℝ) ≤ (N : ℝ) / (logN N) ^ 4 := by positivity
  have hNR' : |(N : ℝ) / Real.log (N : ℝ) ^ 4| = (N : ℝ) / Real.log (N : ℝ) ^ 4 := by
    unfold logN at hNR
    exact abs_of_nonneg hNR
  rw [hNR'] at h
  -- `L2 ≤ 2N/L³ + C·N/L⁴ ≤ 3N/L³` since `C ≤ L`
  have h1 : L2normSq (E1 N) - 2 * (N : ℝ) / (logN N) ^ 3
      ≤ C * ((N : ℝ) / (logN N) ^ 4) := (abs_le.mp h).2
  have h2 : C * ((N : ℝ) / (logN N) ^ 4) ≤ (N : ℝ) / (logN N) ^ 3 := by
    rw [show C * ((N : ℝ) / (logN N) ^ 4) = (C / logN N) * ((N : ℝ) / (logN N) ^ 3) from by
      field_simp]
    apply mul_le_of_le_one_left (by positivity)
    exact (div_le_one hLpos).mpr (le_trans (le_max_left C 2) hlog)
  have h1' : L2normSq (E1 N) - 2 * (N : ℝ) / (logN N) ^ 3
      ≤ C * ((N : ℝ) / (logN N) ^ 4) := by
    simpa [logN] using h1
  have hkey : L2normSq (E1 N) - 2 * (N : ℝ) / (logN N) ^ 3 ≤ (N : ℝ) / (logN N) ^ 3 :=
    le_trans h1' h2
  have hsub : L2normSq (E1 N) - 3 * (N : ℝ) / (logN N) ^ 3
      = (L2normSq (E1 N) - 2 * (N : ℝ) / (logN N) ^ 3) - (N : ℝ) / (logN N) ^ 3 := by ring
  linarith [hkey, hsub]

end
