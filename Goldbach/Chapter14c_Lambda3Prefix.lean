/-
Chapter 14c: Prefix sums of `Λ₃` — counting lemmas for Lemma 14.10.

Backbone of the analytic core behind Prop. 18.1/18.2 and the difference-term dictionary
(Prop. 18.4b): the prefix sum of `Λ₃` is rewritten as a double sum
`Σ_{d>U} Σ_{e>V} μ(d)Λ(e)⌊X/(de)⌋`.  This file contains the elementary multiplicity counts; the
asymptotic evaluation (Lemma 14.10, `= −M₁(U)X log X + O(X)`) is built on top of them.
-/
import Goldbach.Chapter17_Ramanujan

open Finset
open scoped BigOperators

noncomputable section

namespace Goldbach

/-! ## Counting lemmas for the `Λ₃` prefix sum (Lemma 14.10 backbone)

These are the elementary multiplicity counts needed to rewrite the prefix sum of `Λ₃` as a double sum
`Σ_{d>U} Σ_{e>V} μ(d)Λ(e)⌊X/(de)⌋`; they are independent of any analytic input. -/

/-- Indicator form over `m ∈ {0, …, Y}`: `Σ_{m=0}^{Y} [e ∣ m]·c = (Y/e + 1)·c`. -/
lemma sum_ite_dvd_range_succ_cast (Y e : ℕ) (he : 0 < e) (c : ℝ) :
    (∑ m ∈ Finset.range (Y + 1), (if e ∣ m then c else 0)) = (((Y / e + 1 : ℕ)) : ℝ) * c := by
  rw [Finset.sum_range_succ']
  have h := Goldbach.EvenMoment.sum_ite_dvd_succ Y e he c
  rw [h, if_pos (Nat.dvd_zero e)]
  push_cast
  ring

/-- Indicator form over `m ∈ {1, …, Y}`: `Σ_{m=1}^{Y} [e ∣ m]·c = ⌊Y/e⌋·c`. -/
lemma sum_ite_dvd_range_one_cast (Y e : ℕ) (he : 0 < e) (c : ℝ) :
    (∑ m ∈ (Finset.range (Y + 1)).filter (fun m => 0 < m), (if e ∣ m then c else 0))
      = (((Y / e : ℕ)) : ℝ) * c := by
  have hsplit : (Finset.range (Y + 1)).filter (fun m => 0 < m)
      = (Finset.range (Y + 1)).erase 0 := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    omega
  rw [hsplit]
  have hsplit2 : (∑ a ∈ (Finset.range (Y + 1)).erase 0, (if e ∣ a then c else 0))
      = (∑ a ∈ Finset.range (Y + 1), (if e ∣ a then c else 0))
        - (if e ∣ 0 then c else 0) := by
    rw [Finset.sum_erase_eq_sub (by simp : (0:ℕ) ∈ Finset.range (Y + 1))]
  rw [hsplit2, sum_ite_dvd_range_succ_cast Y e he c, if_pos (Nat.dvd_zero e)]
  have hcast : ((Y / e + 1 : ℕ) : ℝ) = ((Y / e : ℕ) : ℝ) + 1 := by
    push_cast
    ring
  rw [hcast]
  ring

/-- `⌊⌊Y/d⌋/e⌋ = ⌊Y/(de)⌋` in indicator-sum form. -/
lemma sum_ite_dvd_range_div_cast (Y d e : ℕ) (_hd : 0 < d) (he : 0 < e) (c : ℝ) :
    (∑ m ∈ (Finset.range (Y / d + 1)).filter (fun m => 0 < m), (if e ∣ m then c else 0))
      = (((Y / (d * e) : ℕ)) : ℝ) * c := by
  rw [sum_ite_dvd_range_one_cast (Y / d) e he c, Nat.div_div_eq_div_mul]

/-- Counting: `#{r < X : d ∣ r+1 ∧ e ∣ (r+1)/d} = ⌊X/(de)⌋` for `d, e ≥ 1`. -/
lemma sum_ite_dvd_div_succ_cast (X d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    (∑ r ∈ Finset.range X,
        (if d ∣ r + 1 ∧ e ∣ (r + 1) / d then (1:ℝ) else 0)) = ((X / (d * e) : ℕ) : ℝ) := by
  have hiff : ∀ r : ℕ, (d ∣ r + 1 ∧ e ∣ (r + 1) / d) ↔ (d * e ∣ r + 1) := by
    intro r
    constructor
    · rintro ⟨hd1, he1⟩
      obtain ⟨k, hk⟩ := hd1
      have hk' : (r + 1) / d = k := by
        rw [hk, Nat.mul_div_right k hd]
      rw [hk'] at he1
      obtain ⟨j, hj⟩ := he1
      exact ⟨j, by rw [hk, hj]; ring⟩
    · intro h
      obtain ⟨k, hk⟩ := h
      have hdvd : d ∣ r + 1 := ⟨e * k, by rw [hk]; ring⟩
      have hdiv : (r + 1) / d = e * k := by
        rw [hk, show d * e * k = d * (e * k) by ring, Nat.mul_div_right (e * k) hd]
      exact ⟨hdvd, by rw [hdiv]; exact ⟨k, rfl⟩⟩
  have hcongr : ∀ r ∈ Finset.range X,
      (if d ∣ r + 1 ∧ e ∣ (r + 1) / d then (1:ℝ) else 0)
        = (if d * e ∣ r + 1 then (1:ℝ) else 0) := by
    intro r _
    exact if_congr (hiff r) rfl rfl
  rw [Finset.sum_congr rfl hcongr]
  have := Goldbach.EvenMoment.sum_ite_dvd_succ X (d * e) (Nat.mul_pos hd he) 1
  simpa using this

/-- Pointwise expansion of `Λ₃(n)` as a double indicator sum over the full cube `range(X+1)²`
(for `1 ≤ n ≤ X`). -/
lemma vaughanLambda3_eq_double_sum (N X n : ℕ) (hn : 1 ≤ n) (hnX : n ≤ X) :
    vaughanLambda3 N n
      = ∑ d ∈ Finset.range (X + 1), ∑ e ∈ Finset.range (X + 1),
          (if d ∣ n ∧ vaughanU N < (d:ℝ) ∧ e ∣ n / d ∧ vaughanV N < (e:ℝ)
            then moebius d * vonMangoldt e else 0) := by
  classical
  have houter : (∑ d ∈ (Finset.range (n + 1)).filter
        (fun d => d ∣ n ∧ vaughanU N < (d:ℝ)),
        moebius d * ∑ e ∈ (Finset.range (n / d + 1)).filter
          (fun e => e ∣ n / d ∧ vaughanV N < (e:ℝ)), vonMangoldt e)
      = ∑ d ∈ Finset.range (X + 1),
          (if d ∣ n ∧ vaughanU N < (d:ℝ) then
            moebius d * ∑ e ∈ Finset.range (X + 1),
              (if e ∣ n / d ∧ vaughanV N < (e:ℝ) then vonMangoldt e else 0) else 0) := by
    rw [Finset.sum_filter]
    rw [Finset.sum_subset (show Finset.range (n + 1) ⊆ Finset.range (X + 1) from by
      intro d hd
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))]
    · refine Finset.sum_congr rfl ?_
      intro d hd
      by_cases hp : d ∣ n ∧ vaughanU N < (d:ℝ)
      · rw [if_pos hp, if_pos hp]
        congr 1
        rw [Finset.sum_filter]
        rw [Finset.sum_subset (show Finset.range (n / d + 1) ⊆ Finset.range (X + 1) from by
          intro e he
          have hle : e ≤ n / d := by have := Finset.mem_range.mp he; omega
          have hnd : n / d ≤ n := Nat.div_le_self n d
          exact Finset.mem_range.mpr (by omega))]
        · intro e he hnot
          rw [if_neg]
          intro hq
          have hdpos : 0 < d := by
            have h1 : (0:ℝ) < (d:ℝ) := by linarith [vaughanU_nonneg N, hp.2]
            exact_mod_cast h1
          have hepos : 0 < e := by
            have h1 : (0:ℝ) < (e:ℝ) := by linarith [vaughanV_nonneg N, hq.2]
            exact_mod_cast h1
          have hdle : d ≤ n := Nat.le_of_dvd (by omega) hp.1
          have hndpos : 0 < n / d := Nat.div_pos hdle hdpos
          have hele : e ≤ n / d := Nat.le_of_dvd hndpos hq.1
          exact hnot (Finset.mem_range.mpr (by omega))
      · rw [if_neg hp, if_neg hp]
    · intro d hd hnot
      rw [if_neg]
      intro hp
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hp.1
      exact hnot (Finset.mem_range.mpr (by omega))
  rw [vaughanLambda3, houter]
  refine Finset.sum_congr rfl ?_
  intro d hd
  by_cases hp : d ∣ n ∧ vaughanU N < (d:ℝ)
  · rw [if_pos hp]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    by_cases hq : e ∣ n / d ∧ vaughanV N < (e:ℝ)
    · rw [if_pos hq, if_pos (show d ∣ n ∧ vaughanU N < (d:ℝ) ∧ e ∣ n / d
          ∧ vaughanV N < (e:ℝ) from ⟨hp.1, hp.2, hq.1, hq.2⟩)]
    · have hnp : ¬ (d ∣ n ∧ vaughanU N < (d:ℝ) ∧ e ∣ n / d ∧ vaughanV N < (e:ℝ)) :=
        fun h => hq ⟨h.2.2.1, h.2.2.2⟩
      simp only [if_neg hq, if_neg hnp, mul_zero]
  · rw [if_neg hp, Finset.sum_eq_zero]
    intro e he
    have hnp : ¬ (d ∣ n ∧ vaughanU N < (d:ℝ) ∧ e ∣ n / d ∧ vaughanV N < (e:ℝ)) :=
      fun h => hp ⟨h.1, h.2.1⟩
    simp only [if_neg hnp]

/-- `Λ₃(0) = 0`. -/
lemma vaughanLambda3_zero' (N : ℕ) : vaughanLambda3 N 0 = 0 := by
  unfold vaughanLambda3
  apply Finset.sum_eq_zero
  intro d hd
  rw [Finset.mem_filter] at hd
  exfalso
  have hd0 : d = 0 := by simpa using hd.1
  subst hd0
  have h1 : (0:ℝ) ≤ vaughanU N := vaughanU_nonneg N
  have h2 : vaughanU N < (0:ℝ) := by simpa using hd.2.2
  linarith

/-- **Prefix-sum backbone of Lemma 14.10**: `Σ_{n≤X} Λ₃(n) = Σ_{d>U} Σ_{e>V} μ(d)Λ(e)·⌊X/(de)⌋`. -/
theorem sum_Lambda3_eq (N X : ℕ) :
    (∑ n ∈ Finset.range (X + 1), vaughanLambda3 N n)
      = ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ)),
          moebius d *
            ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => vaughanV N < (e : ℝ)),
              vonMangoldt e * ((X / (d * e) : ℕ) : ℝ) := by
  classical
  rw [Finset.sum_range_succ']
  rw [vaughanLambda3_zero' N, add_zero]
  have hpt : ∀ r ∈ Finset.range X, vaughanLambda3 N (r + 1)
      = ∑ d ∈ Finset.range (X + 1), ∑ e ∈ Finset.range (X + 1),
          (if d ∣ (r + 1) ∧ vaughanU N < (d:ℝ) ∧ e ∣ (r + 1) / d ∧ vaughanV N < (e:ℝ)
            then moebius d * vonMangoldt e else 0) := by
    intro r hr
    exact vaughanLambda3_eq_double_sum N X (r + 1) (by omega)
      (by have := Finset.mem_range.mp hr; omega)
  rw [Finset.sum_congr rfl hpt]
  -- swap `r` with `d`, then with `e`
  rw [show (∑ r ∈ Finset.range X, ∑ d ∈ Finset.range (X + 1),
        ∑ e ∈ Finset.range (X + 1),
          (if d ∣ (r + 1) ∧ vaughanU N < (d:ℝ) ∧ e ∣ (r + 1) / d
              ∧ vaughanV N < (e:ℝ) then moebius d * vonMangoldt e else 0))
      = ∑ d ∈ Finset.range (X + 1), ∑ e ∈ Finset.range (X + 1), ∑ r ∈ Finset.range X,
          (if d ∣ (r + 1) ∧ vaughanU N < (d:ℝ) ∧ e ∣ (r + 1) / d
              ∧ vaughanV N < (e:ℝ) then moebius d * vonMangoldt e else 0) from by
    rw [Finset.sum_comm (s := Finset.range X) (t := Finset.range (X + 1))]
    exact Finset.sum_congr rfl (fun d _ =>
      Finset.sum_comm (s := Finset.range X) (t := Finset.range (X + 1)))]
  -- count the `r`-sum for each pair `(d,e)`
  have hcount : ∀ d e : ℕ,
      (∑ r ∈ Finset.range X,
          (if d ∣ (r + 1) ∧ vaughanU N < (d:ℝ) ∧ e ∣ (r + 1) / d
              ∧ vaughanV N < (e:ℝ) then moebius d * vonMangoldt e else 0))
        = (if vaughanU N < (d:ℝ) ∧ vaughanV N < (e:ℝ) then
            moebius d * (vonMangoldt e * ((X / (d * e) : ℕ) : ℝ)) else 0) := by
    intro d e
    by_cases hU : vaughanU N < (d:ℝ)
    · by_cases hV : vaughanV N < (e:ℝ)
      · have hdpos : 0 < d := by
          have h1 : (0:ℝ) < (d:ℝ) := by linarith [vaughanU_nonneg N, hU]
          exact_mod_cast h1
        have hepos : 0 < e := by
          have h1 : (0:ℝ) < (e:ℝ) := by linarith [vaughanV_nonneg N, hV]
          exact_mod_cast h1
        rw [if_pos ⟨hU, hV⟩]
        have hkey : ∀ r : ℕ,
            (if d ∣ (r + 1) ∧ vaughanU N < (d:ℝ) ∧ e ∣ (r + 1) / d
                ∧ vaughanV N < (e:ℝ) then moebius d * vonMangoldt e else 0)
              = (if d ∣ (r + 1) ∧ e ∣ (r + 1) / d then moebius d * vonMangoldt e else 0) := by
          intro r
          by_cases hde : d ∣ (r + 1) ∧ e ∣ (r + 1) / d
          · rw [if_pos (show d ∣ (r + 1) ∧ vaughanU N < (d:ℝ) ∧ e ∣ (r + 1) / d
                ∧ vaughanV N < (e:ℝ) from ⟨hde.1, hU, hde.2, hV⟩), if_pos hde]
          · rw [if_neg (fun h => hde ⟨h.1, h.2.2.1⟩), if_neg hde]
        rw [Finset.sum_congr rfl (fun r _ => hkey r)]
        have hfact : ∀ r : ℕ,
            (if d ∣ (r + 1) ∧ e ∣ (r + 1) / d then moebius d * vonMangoldt e else 0)
              = moebius d * vonMangoldt e
                * (if d ∣ (r + 1) ∧ e ∣ (r + 1) / d then (1:ℝ) else 0) := by
          intro r
          by_cases h : d ∣ (r + 1) ∧ e ∣ (r + 1) / d <;> simp [h]
        rw [Finset.sum_congr rfl (fun r _ => hfact r), ← Finset.mul_sum]
        rw [sum_ite_dvd_div_succ_cast X d e hdpos hepos]
        ring
      · rw [if_neg (fun h => hV h.2), Finset.sum_eq_zero]
        intro r hr
        have : ¬ (d ∣ (r + 1) ∧ vaughanU N < (d:ℝ) ∧ e ∣ (r + 1) / d
            ∧ vaughanV N < (e:ℝ)) := by tauto
        simp only [if_neg this]
    · rw [if_neg (fun h => hU h.1), Finset.sum_eq_zero]
      intro r hr
      have : ¬ (d ∣ (r + 1) ∧ vaughanU N < (d:ℝ) ∧ e ∣ (r + 1) / d
          ∧ vaughanV N < (e:ℝ)) := by tauto
      simp only [if_neg this]
  rw [Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => hcount d e))]
  have hV : ∀ d : ℕ,
      (∑ e ∈ Finset.range (X + 1),
          (if vaughanU N < (d:ℝ) ∧ vaughanV N < (e:ℝ)
            then moebius d * (vonMangoldt e * ((X / (d * e) : ℕ) : ℝ)) else 0))
        = ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => vaughanV N < (e:ℝ)),
            (if vaughanU N < (d:ℝ)
              then moebius d * (vonMangoldt e * ((X / (d * e) : ℕ) : ℝ)) else 0) := by
    intro d
    rw [show (∑ e ∈ Finset.range (X + 1),
          (if vaughanU N < (d:ℝ) ∧ vaughanV N < (e:ℝ)
            then moebius d * (vonMangoldt e * ((X / (d * e) : ℕ) : ℝ)) else 0))
        = (∑ e ∈ Finset.range (X + 1),
          (if vaughanV N < (e:ℝ) then
            (if vaughanU N < (d:ℝ)
              then moebius d * (vonMangoldt e * ((X / (d * e) : ℕ) : ℝ)) else 0) else 0)) from by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hU : vaughanU N < (d:ℝ) <;>
        by_cases hV : vaughanV N < (e:ℝ) <;> simp [hU, hV]]
    rw [← Finset.sum_filter (p := fun e : ℕ => vaughanV N < (e:ℝ))]
  rw [Finset.sum_congr rfl (fun d _ => hV d)]
  have hU : ∀ d : ℕ,
      (∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => vaughanV N < (e:ℝ)),
          (if vaughanU N < (d:ℝ)
            then moebius d * (vonMangoldt e * ((X / (d * e) : ℕ) : ℝ)) else 0))
        = (if vaughanU N < (d:ℝ) then
            moebius d * ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => vaughanV N < (e:ℝ)),
              vonMangoldt e * ((X / (d * e) : ℕ) : ℝ) else 0) := by
    intro d
    by_cases hUd : vaughanU N < (d:ℝ)
    · rw [if_pos hUd, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [if_pos hUd]
    · rw [if_neg hUd, Finset.sum_eq_zero]
      intro e he
      simp only [if_neg hUd]
  rw [Finset.sum_congr rfl (fun d _ => hU d)]
  rw [← Finset.sum_filter (s := Finset.range (X + 1)) (p := fun d : ℕ => vaughanU N < (d:ℝ))]

/-- `log (m!)` as a sum of logs. -/
lemma log_factorial_cast (m : ℕ) :
    Real.log ((m.factorial : ℕ) : ℝ) = ∑ n ∈ Finset.range m, Real.log ((n : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hfac : ((k + 1).factorial : ℕ) = (k + 1) * k.factorial := rfl
    have hkpos : (0:ℝ) < (k.factorial : ℝ) := by
      have : 0 < k.factorial := Nat.factorial_pos k
      exact_mod_cast this
    have hk1 : (0:ℝ) < (k : ℝ) + 1 := by positivity
    rw [hfac, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.log_mul (ne_of_gt hk1) (ne_of_gt hkpos)]
    rw [Finset.sum_range_succ]
    linarith [ih]

/-- **`log(m!)` as a von-Mangoldt sum** (the `Λ * 1 = log` identity summed):
`log(m!) = Σ_{e≤m} Λ(e)·⌊m/e⌋`. -/
lemma log_factorial_eq_sum_vonMangoldt (m : ℕ) :
    Real.log ((m.factorial : ℕ) : ℝ)
      = ∑ e ∈ Finset.range (m + 1), vonMangoldt e * ((m / e : ℕ) : ℝ) := by
  classical
  rw [log_factorial_cast m]
  -- rewrite each `log(n+1)` as a sum over `e ≤ m` with the divisibility indicator
  have hpt : ∀ n ∈ Finset.range m,
      Real.log ((n : ℝ) + 1) = ∑ e ∈ Finset.range (m + 1),
        (if e ∣ n + 1 then vonMangoldt e else 0) := by
    intro n hn
    have hn1 : 0 < n + 1 := by omega
    have hnle : n + 1 ≤ m := by have := Finset.mem_range.mp hn; omega
    rw [show Real.log ((n : ℝ) + 1) = Real.log ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    rw [log_eq_sum_vonMangoldt (n + 1)]
    have hset : (n + 1).divisors
        = (Finset.range (m + 1)).filter (fun e => e ∣ n + 1) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · rintro ⟨hdvd, hne⟩
        exact ⟨by have := Nat.le_of_dvd hn1 hdvd; omega, hdvd⟩
      · rintro ⟨hemem, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [hset, Finset.sum_filter]
  rw [Finset.sum_congr rfl hpt]
  -- swap the two sums
  rw [Finset.sum_comm]
  -- count the multiples of `e` in `{1, …, m}`
  have hcount : ∀ e ∈ Finset.range (m + 1),
      (∑ n ∈ Finset.range m, (if e ∣ n + 1 then vonMangoldt e else 0))
        = vonMangoldt e * ((m / e : ℕ) : ℝ) := by
    intro e he
    by_cases he0 : e = 0
    · subst he0
      have hzero : ∀ n : ℕ, ¬ (0 ∣ n + 1) := by
        intro n h
        have : n + 1 = 0 := Nat.eq_zero_of_zero_dvd h
        omega
      rw [Finset.sum_eq_zero (fun n _ => by rw [if_neg (hzero n)])]
      rw [show ((m / 0 : ℕ) : ℝ) = 0 by simp]
      ring
    · have hepos : 0 < e := Nat.pos_of_ne_zero he0
      rcases Goldbach.EvenMoment.sum_ite_dvd_succ m e hepos (vonMangoldt e) with h
      rw [h]
      ring
  rw [Finset.sum_congr rfl hcount]

/-- **Factorial form of the `Λ₃` prefix sum**: the prefix sum equals a single Möbius-weighted sum of
log-factorials minus the small `V`-truncation sum.  (Reduction step towards Lemma 14.10, (14.12).) -/
theorem sum_Lambda3_eq_factorial (N X : ℕ) :
    (∑ n ∈ Finset.range (X + 1), vaughanLambda3 N n)
      = ∑ d ∈ (Finset.range (X + 1)).filter (fun d : ℕ => vaughanU N < (d : ℝ)),
          moebius d *
            (Real.log (((X / d).factorial : ℕ) : ℝ)
              - ∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e : ℝ) ≤ vaughanV N),
                  vonMangoldt e * (((X / d) / e : ℕ) : ℝ)) := by
  classical
  rw [sum_Lambda3_eq]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  -- `X/(d·e) = (X/d)/e`
  have hdiv : ∀ e : ℕ, ((X / (d * e) : ℕ) : ℝ) = (((X / d) / e : ℕ) : ℝ) := by
    intro e
    congr 1
    rw [Nat.div_div_eq_div_mul]
  simp_rw [hdiv]
  -- extend the log-factorial sum from `range(X/d+1)` to `range(X+1)` (terms beyond vanish)
  have hext : (∑ e ∈ Finset.range (X + 1), vonMangoldt e * (((X / d) / e : ℕ) : ℝ))
      = ∑ e ∈ Finset.range (X / d + 1), vonMangoldt e * (((X / d) / e : ℕ) : ℝ) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro e he
      rw [Finset.mem_range] at he ⊢
      have hxd : X / d ≤ X := Nat.div_le_self X d
      omega
    · intro e he hnot
      rw [Finset.mem_range] at he
      have hex : X / d < e := by
        by_contra h
        exact hnot (Finset.mem_range.mpr (by omega))
      rw [show ((X / d) / e : ℕ) = 0 by
        exact Nat.div_eq_of_lt hex]
      simp
  -- split the full `e`-sum into the `V < e` and `e ≤ V` parts
  have hnot : (Finset.range (X + 1)).filter (fun e : ℕ => ¬ vaughanV N < (e:ℝ))
      = (Finset.range (X + 1)).filter (fun e : ℕ => (e:ℝ) ≤ vaughanV N) := by
    apply Finset.filter_congr
    intro e he
    exact not_lt
  have hsplit : (∑ e ∈ Finset.range (X + 1), vonMangoldt e * (((X / d) / e : ℕ) : ℝ))
      = (∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => vaughanV N < (e:ℝ)),
            vonMangoldt e * (((X / d) / e : ℕ) : ℝ))
        + (∑ e ∈ (Finset.range (X + 1)).filter (fun e : ℕ => (e:ℝ) ≤ vaughanV N),
            vonMangoldt e * (((X / d) / e : ℕ) : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (X + 1))
      (fun e : ℕ => vaughanV N < (e:ℝ)), hnot]
  have hlog := log_factorial_eq_sum_vonMangoldt (X / d)
  rw [hlog]
  rw [← hext]
  rw [hsplit]
  ring

end Goldbach
