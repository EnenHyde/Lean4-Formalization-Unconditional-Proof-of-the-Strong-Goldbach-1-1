import Goldbach.Chapter12k_AuxBounds
import Goldbach.AxerM1U

/-!
# Chapter 12 (§12.4): Conditional-convergence sums for the Fejér truncation remainder

This file formalizes the classical facts needed for the original Lemma 12.5 / Corollary 12.6:
`Σ_{q≤Y,(q,N)=1} μ(q)q/φ(q)² = O((log N)^{O(1)})` (the original states `O(1)`; see the note).

Route (making the classical fact rigorous):
1. `(q/φ(q))² = Σ_{d|q} c(d)`, with `c` supported on squarefree numbers;
2. Hence `S_cop(Y) = Σ_{d≤Y,(d,N)=1} c(d)μ(d)/d · M1_{dN}(Y/d)`,
   where `M1_e(Z) = Σ_{m≤Z,(m,e)=1} μ(m)/m`;
3. `|M1_e(Z)| ≤ C₀·∏_{p|e}(1+2/p)` (induction on `e`; the base case is the already-proven `M1U → 0`).
-/

open scoped BigOperators
open Complex Classical MeasureTheory Filter
open scoped Topology

set_option maxHeartbeats 1600000

noncomputable section

namespace Goldbach.FejerSum

/-- Partial sums of `M1U` are bounded (from the already-proven `M1U → 0`). -/
lemma M1U_bounded : ∃ C : ℝ, 0 < C ∧ ∀ U : ℕ, |M1U (U : ℝ)| ≤ C := by
  rcases Metric.tendsto_atTop.mp M1U_tendsto_zero 1 (by norm_num) with ⟨N₀, hN₀⟩
  refine ⟨1 + ∑ U ∈ Finset.range (N₀ + 1), |M1U (U : ℝ)|, by positivity, ?_⟩
  intro U
  by_cases hU : N₀ ≤ U
  · have h := hN₀ U hU
    rw [Real.dist_eq, sub_zero] at h
    have hnn : (0:ℝ) ≤ ∑ U ∈ Finset.range (N₀ + 1), |M1U (U : ℝ)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have habs : |M1U (U:ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [abs_lt.mp h |>.1, abs_lt.mp h |>.2]
    linarith
  · have hmem : U ∈ Finset.range (N₀ + 1) := Finset.mem_range.mpr (by omega)
    have hle : |M1U (U : ℝ)| ≤ ∑ V ∈ Finset.range (N₀ + 1), |M1U (V : ℝ)| := by
      have h := Finset.single_le_sum (s := Finset.range (N₀ + 1))
        (f := fun V : ℕ => |M1U (V : ℝ)|) (fun i _ => abs_nonneg _) hmem
      simpa using h
    have hnn : (0:ℝ) ≤ ∑ U ∈ Finset.range (N₀ + 1), |M1U (U : ℝ)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith

/-- `M1_e(Y) = Σ_{m≤Y, (m,e)=1} μ(m)/m`. -/
def M1e (e Y : ℕ) : ℝ :=
  ∑ m ∈ (Finset.range (Y + 1)).filter (fun m => 0 < m ∧ Nat.Coprime m e), (moebius m : ℝ) / (m : ℝ)

/-- `M1_1(Y) = M1U(Y)`. -/
lemma M1e_one (Y : ℕ) : M1e 1 Y = M1U (Y : ℝ) := by
  unfold M1e M1U
  rw [Nat.ceil_natCast]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, Nat.coprime_one_right m⟩

/-- Boundedness of `M1_e` when `e = 1`. -/
lemma M1e_one_bounded : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, |M1e 1 Y| ≤ C := by
  rcases M1U_bounded with ⟨C, hC, hb⟩
  exact ⟨C, hC, fun Y => by rw [M1e_one]; exact hb Y⟩


/-- Inner sum: `Σ_{m≤Y, d|m} μ(m)/m = (μ(d)/d)·M1_d(Y/d)`. -/
lemma sum_moebius_div_filter_dvd (d Y : ℕ) (hd : 0 < d) :
    (∑ m ∈ (Finset.Icc 1 Y).filter (fun m => d ∣ m), (moebius m : ℝ)/(m:ℝ))
      = (moebius d)/(d:ℝ) * M1e d (Y / d) := by
  have hreindex : (∑ m ∈ (Finset.Icc 1 Y).filter (fun m => d ∣ m), (moebius m : ℝ)/(m:ℝ))
      = ∑ h ∈ Finset.Icc 1 (Y / d), (moebius (d * h) : ℝ)/((d * h : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun m _ => m / d) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hm2⟩, hdvd⟩ := hm
      rw [Finset.mem_Icc]
      constructor
      · rw [Nat.le_div_iff_mul_le hd]
        have hle : d ≤ m := Nat.le_of_dvd (by omega) hdvd
        simpa using hle
      · rw [Nat.le_div_iff_mul_le hd]
        simpa [Nat.div_mul_cancel hdvd] using hm2
    · intro a ha b hb hab
      rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
      have ha' : d * (a / d) = a := Nat.mul_div_cancel' ha.2
      have hb' : d * (b / d) = b := Nat.mul_div_cancel' hb.2
      rw [← ha', ← hb', hab]
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨d * b, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        have hb1 : 1 ≤ b := hb.1
        refine ⟨⟨?_, ?_⟩, ⟨b, rfl⟩⟩
        · have : 0 < d * b := Nat.mul_pos hd (by omega)
          omega
        · rw [Nat.le_div_iff_mul_le hd] at hb
          simpa [Nat.mul_comm] using hb.2
      · rw [Nat.mul_comm]
        exact Nat.mul_div_cancel b hd
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hmm : d * (m / d) = m := Nat.mul_div_cancel' hm.2
      rw [hmm]
  have hpt : ∀ h, (moebius (d * h) : ℝ)/((d * h : ℕ) : ℝ)
      = (moebius d)/(d:ℝ) * ((moebius h : ℝ)/(h:ℝ) * (if Nat.Coprime h d then (1:ℝ) else 0)) := by
    intro h
    by_cases hc : Nat.Coprime h d
    · have hcd : Nat.Coprime d h := hc.symm
      rw [moebius_mul d h hcd, if_pos hc]
      have hcast : ((d * h : ℕ) : ℝ) = (d:ℝ) * (h:ℝ) := by push_cast; ring
      rw [hcast]
      field_simp
    · have hnsq : ¬ Squarefree (d * h) := by
        intro hsq
        rw [Nat.squarefree_iff_prime_squarefree] at hsq
        rw [Nat.Prime.not_coprime_iff_dvd] at hc
        obtain ⟨p, hp, hpd, hph⟩ := hc
        have hp2 : p * p ∣ d * h := by
          obtain ⟨d', rfl⟩ := hpd
          obtain ⟨h', rfl⟩ := hph
          exact ⟨d' * h', by ring⟩
        exact hsq p hp hp2
      rw [moebius_eq_zero_of_not_squarefree hnsq, if_neg hc]
      simp
  calc (∑ m ∈ (Finset.Icc 1 Y).filter (fun m => d ∣ m), (moebius m : ℝ)/(m:ℝ))
      = ∑ h ∈ Finset.Icc 1 (Y / d),
          (moebius d)/(d:ℝ) * ((moebius h : ℝ)/(h:ℝ) * (if Nat.Coprime h d then (1:ℝ) else 0)) := by
        rw [hreindex]
        exact Finset.sum_congr rfl (fun h _ => hpt h)
    _ = (moebius d)/(d:ℝ) * ∑ h ∈ Finset.Icc 1 (Y / d),
          (moebius h : ℝ)/(h:ℝ) * (if Nat.Coprime h d then (1:ℝ) else 0) := by
        rw [Finset.mul_sum]
    _ = (moebius d)/(d:ℝ) * M1e d (Y / d) := by
        congr 1
        unfold M1e
        rw [show (Finset.range (Y / d + 1)).filter (fun m => 0 < m ∧ Nat.Coprime m d)
            = (Finset.Icc 1 (Y / d)).filter (fun m => Nat.Coprime m d) from by
              rw [← Finset.filter_filter, axer_filter_pos_eq_Icc]]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hc : Nat.Coprime m d <;> simp [hc]


/-- Real-valued Möbius divisor sum: `Σ_{d|n} μ(d) = if n = 1 then 1 else 0` (take the real part of the complex-valued version). -/
lemma moebius_sum_eq_indicator_real (n : ℕ) :
    (∑ d ∈ n.divisors, moebius d) = if n = 1 then (1:ℝ) else 0 := by
  have h := moebius_sum_eq_indicator n
  have hre := congrArg Complex.re h
  simp only [Complex.re_sum, apply_ite] at hre
  by_cases h1 : n = 1
  · rw [if_pos h1] at hre ⊢
    simpa [moebius] using hre
  · rw [if_neg h1] at hre ⊢
    simpa [moebius] using hre


/-- Recursion for `M1_e`: `M1_e(Y) = Σ_{d|e, d squarefree} (1/d)·M1_d(⌊Y/d⌋)`. -/
lemma M1e_rec (e Y : ℕ) (he : 0 < e) :
    M1e e Y = ∑ d ∈ e.divisors.filter (fun d => Squarefree d), (1/(d:ℝ)) * M1e d (Y / d) := by
  have hM1 : M1e e Y
      = ∑ m ∈ Finset.Icc 1 Y, (moebius m : ℝ)/(m:ℝ) * (if Nat.Coprime m e then (1:ℝ) else 0) := by
    unfold M1e
    rw [show (Finset.range (Y + 1)).filter (fun m => 0 < m ∧ Nat.Coprime m e)
        = (Finset.Icc 1 Y).filter (fun m => Nat.Coprime m e) from by
          rw [← Finset.filter_filter, axer_filter_pos_eq_Icc]]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hc : Nat.Coprime m e <;> simp [hc]
  have hdiv : ∀ m, (Nat.gcd m e).divisors = e.divisors.filter (fun d => d ∣ m) := by
    intro m
    ext d
    rw [Nat.mem_divisors, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hdvd, -⟩
      exact ⟨⟨hdvd.trans (Nat.gcd_dvd_right m e), by omega⟩,
        hdvd.trans (Nat.gcd_dvd_left m e)⟩
    · rintro ⟨⟨hdvd, -⟩, hdm⟩
      refine ⟨Nat.dvd_gcd hdm hdvd, ?_⟩
      intro h0
      rw [Nat.gcd_eq_zero_iff] at h0
      omega
  have hstep : M1e e Y
      = ∑ d ∈ e.divisors, (moebius d : ℝ) *
          (∑ m ∈ (Finset.Icc 1 Y).filter (fun m => d ∣ m), (moebius m : ℝ)/(m:ℝ)) := by
    rw [hM1]
    have h1 : ∀ m ∈ Finset.Icc 1 Y, (if Nat.Coprime m e then (1:ℝ) else 0)
        = ∑ d ∈ e.divisors, (if d ∣ m then (moebius d : ℝ) else 0) := by
      intro m hm
      have hsum : (∑ d ∈ e.divisors, (if d ∣ m then (moebius d : ℝ) else 0))
          = ∑ d ∈ (Nat.gcd m e).divisors, (moebius d : ℝ) := by
        rw [hdiv m, Finset.sum_filter]
      rw [hsum]
      have hreal : (∑ d ∈ (Nat.gcd m e).divisors, moebius d)
          = (if Nat.gcd m e = 1 then (1:ℝ) else 0) :=
        moebius_sum_eq_indicator_real (Nat.gcd m e)
      rw [hreal]
    calc ∑ m ∈ Finset.Icc 1 Y, (moebius m : ℝ)/(m:ℝ) * (if Nat.Coprime m e then (1:ℝ) else 0)
        = ∑ m ∈ Finset.Icc 1 Y, (moebius m : ℝ)/(m:ℝ) *
            ∑ d ∈ e.divisors, (if d ∣ m then (moebius d : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun m hm => ?_)
          rw [h1 m hm]
      _ = ∑ m ∈ Finset.Icc 1 Y, ∑ d ∈ e.divisors,
            (moebius m : ℝ)/(m:ℝ) * (if d ∣ m then (moebius d : ℝ) else 0) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ d ∈ e.divisors, ∑ m ∈ Finset.Icc 1 Y,
            (moebius m : ℝ)/(m:ℝ) * (if d ∣ m then (moebius d : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ d ∈ e.divisors, (moebius d : ℝ) *
            ∑ m ∈ (Finset.Icc 1 Y).filter (fun m => d ∣ m), (moebius m : ℝ)/(m:ℝ) := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          by_cases hd : d ∣ m
          · simp only [hd, if_true]; ring
          · simp only [hd, if_false, mul_zero]
  calc M1e e Y
      = ∑ d ∈ e.divisors, (moebius d : ℝ) * ((moebius d : ℝ)/(d:ℝ) * M1e d (Y / d)) := by
        rw [hstep]
        refine Finset.sum_congr rfl (fun d hd => ?_)
        rw [sum_moebius_div_filter_dvd d Y
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 he)]
    _ = ∑ d ∈ e.divisors, ((moebius d : ℝ)^2/(d:ℝ)) * M1e d (Y / d) := by
        refine Finset.sum_congr rfl (fun d _ => ?_)
        ring
    _ = ∑ d ∈ e.divisors.filter (fun d => Squarefree d), (1/(d:ℝ)) * M1e d (Y / d) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        by_cases hsq : Squarefree d
        · have hμ : (moebius d : ℝ)^2 = 1 := (moebius_sq_eq_one_iff_squarefree d).mpr hsq
          rw [if_pos hsq, hμ]
        · rw [if_neg hsq]
          have hμ0 : moebius d = 0 := moebius_eq_zero_of_not_squarefree hsq
          rw [hμ0]; simp


/-! ## §12.4 auxiliary: multiplicativity of `B(e) = ∏_{p|e}(1+2/p)` -/

/-- `B(e) = ∏_{p|e}(1+2/p)`. -/
noncomputable def B (e : ℕ) : ℝ := ∏ p ∈ e.primeFactors, (1 + 2/(p:ℝ))

lemma B_one : B 1 = 1 := by
  simp [B]

lemma B_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    B (p ^ k) = 1 + 2/(p:ℝ) := by
  unfold B
  rw [Nat.primeFactors_prime_pow (by omega : k ≠ 0) hp]
  simp

lemma B_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    B (m * n) = B m * B n := by
  unfold B
  have hdis : Disjoint m.primeFactors n.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Nat.mem_primeFactors] at hp1 hp2
    obtain ⟨hp, hpm, -⟩ := hp1
    obtain ⟨-, hpn, -⟩ := hp2
    have hpg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
    rw [hcop] at hpg
    exact hp.not_dvd_one hpg
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union hdis]



/-! ## §12.4 auxiliary: `G(e) = Σ_{d|e,squarefree} B(d)/d ≤ B(e)` -/


/-- `B ≥ 0`. -/
lemma B_nonneg (e : ℕ) : 0 ≤ B e := by
  unfold B
  apply Finset.prod_nonneg
  intro p _
  positivity

/-- `G(e) = Σ_{d|e, d squarefree} B(d)/d`. -/
noncomputable def G (e : ℕ) : ℝ :=
  ∑ d ∈ e.divisors.filter (fun d => Squarefree d), B d / (d:ℝ)

lemma G_sum_if (e : ℕ) :
    G e = ∑ d ∈ e.divisors, (if Squarefree d then B d / (d:ℝ) else 0) := by
  unfold G
  rw [Finset.sum_filter]

/-- `G ≥ 0`. -/
lemma G_nonneg (e : ℕ) : 0 ≤ G e := by
  rw [G_sum_if]
  apply Finset.sum_nonneg
  intro d hd
  by_cases h : Squarefree d
  · rw [if_pos h]
    exact div_nonneg (B_nonneg d) (by positivity)
  · rw [if_neg h]

lemma G_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    G (m * n) = G m * G n := by
  rw [G_sum_if, G_sum_if, G_sum_if]
  have hL : (∑ d ∈ (m * n).divisors, (if Squarefree d then B d / (d:ℝ) else 0))
      = ∑ p ∈ m.divisors ×ˢ n.divisors,
          (if Squarefree (p.1 * p.2) then B (p.1 * p.2) / ((p.1 * p.2 : ℕ) : ℝ) else 0) := by
    rw [hcop.divisors_mul, Finset.sum_map]
    change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
        (fun p : ℕ × ℕ => (if Squarefree (p.1 * p.2) then B (p.1 * p.2) / ((p.1 * p.2 : ℕ) : ℝ) else 0)) ↑x)
      = ∑ x ∈ m.divisors ×ˢ n.divisors,
        (if Squarefree (x.1 * x.2) then B (x.1 * x.2) / ((x.1 * x.2 : ℕ) : ℝ) else 0)
    rw [Finset.sum_attach (m.divisors ×ˢ n.divisors)
      (fun p : ℕ × ℕ => (if Squarefree (p.1 * p.2) then B (p.1 * p.2) / ((p.1 * p.2 : ℕ) : ℝ) else 0))]
  rw [hL, Finset.sum_product]
  have hpt : ∀ a ∈ m.divisors, ∀ b ∈ n.divisors,
      (if Squarefree (a * b) then B (a * b) / ((a * b : ℕ) : ℝ) else 0)
        = (if Squarefree a then B a / (a:ℝ) else 0)
          * (if Squarefree b then B b / (b:ℝ) else 0) := by
    intro a ha b hb
    have ham : a ∣ m := (Nat.mem_divisors.mp ha).1
    have hbn : b ∣ n := (Nat.mem_divisors.mp hb).1
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos ham (Nat.pos_of_ne_zero hm)
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hbn (Nat.pos_of_ne_zero hn)
    have hab : Nat.Coprime a b := (hcop.coprime_dvd_left ham).coprime_dvd_right hbn
    have hsq : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := Nat.squarefree_mul hab
    have hB : B (a * b) = B a * B b := B_mul (ne_of_gt hapos) (ne_of_gt hbpos) hab
    have hcast : ((a * b : ℕ) : ℝ) = (a:ℝ) * (b:ℝ) := by push_cast; ring
    have han : (a:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hapos)
    have hbn' : (b:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hbpos)
    by_cases hqa : Squarefree a <;> by_cases hqb : Squarefree b
    · rw [if_pos (hsq.mpr ⟨hqa, hqb⟩), hB, hcast, if_pos hqa, if_pos hqb]
      field_simp
    · rw [if_neg (fun h => hqb (hsq.mp h).2), if_pos hqa, if_neg hqb]; ring
    · rw [if_neg (fun h => hqa (hsq.mp h).1), if_neg hqa, if_pos hqb]; ring
    · rw [if_neg (fun h => hqa (hsq.mp h).1), if_neg hqa, if_neg hqb]; ring
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hpt a ha b hb))]
  rw [Finset.sum_mul_sum]

lemma G_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    G (p ^ k) = 1 + (1 + 2/(p:ℝ))/(p:ℝ) := by
  rw [G_sum_if, Nat.divisors_prime_pow hp k, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (if Squarefree (p ^ j) then B (p ^ j) / ((p ^ j : ℕ) : ℝ) else 0)
        = (if j = 0 then (1:ℝ) else if j = 1 then (1 + 2/(p:ℝ))/(p:ℝ) else 0) := by
    intro j hj
    rcases j with _ | _ | j
    · simp [B]
    · have hsp : Squarefree p := natSquarefreePrime hp
      rw [if_pos (by simpa using hsp), B_prime_pow hp (by norm_num : 0 < 1)]
      have hp1 : ((p ^ 1 : ℕ) : ℝ) = (p:ℝ) := by push_cast; ring
      rw [hp1]
      simp
    · have hnsq : ¬ Squarefree (p ^ (j + 2)) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        push Not
        refine ⟨p, hp, ?_⟩
        rw [show p * p = p ^ 2 from by ring]
        have hpd : p ^ 2 ∣ p ^ (j + 2) := pow_dvd_pow p (by omega)
        simpa [show j + 2 = 2 + j from by omega, pow_add] using hpd
      rw [if_neg hnsq]
      simp
  rw [Finset.sum_congr rfl hterm]
  have hpne : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcval : (1 + 2/(p:ℝ))/(p:ℝ) = 1/(p:ℝ) + 2/(p:ℝ)^2 := by
    field_simp
  rw [hcval]
  rw [show k = (k - 1) + 1 from (Nat.succ_pred_eq_of_pos hk).symm]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : (∑ x ∈ Finset.range (k - 1),
      (if x + 1 + 1 = 0 then (1:ℝ) else if x + 1 + 1 = 1 then (1/(p:ℝ) + 2/(p:ℝ)^2) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have h1 : x + 1 + 1 ≠ 0 := by omega
    have h2 : x + 1 + 1 ≠ 1 := by omega
    simp [h1, h2]
  rw [hzero]
  simp
  ring

lemma G_le_B (e : ℕ) : G e ≤ B e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0
      rw [show G 0 = 0 from by rw [G_sum_if, Nat.divisors_zero]; simp,
        show B 0 = 1 from by rw [B]; simp]
      norm_num
    · rcases Nat.eq_or_lt_of_le hpos with h1 | hgt
      · subst h1
        have hg : G 1 = 1 := by rw [G_sum_if, Nat.divisors_one]; simp [B]
        rw [hg, B_one]
      · have he0 : e ≠ 0 := by omega
        set p := e.minFac with hpdef
        have hp : p.Prime := Nat.minFac_prime (by omega : e ≠ 1)
        have hpdvd : p ∣ e := Nat.minFac_dvd e
        have hk : 0 < e.factorization p := hp.factorization_pos_of_dvd he0 hpdvd
        set m := e / p ^ e.factorization p with hmdef
        have heq : e = p ^ e.factorization p * m := by
          rw [hmdef]
          exact (Nat.ordProj_mul_ordCompl_eq_self e p).symm
        have hcop : Nat.Coprime (p ^ e.factorization p) m := by
          rw [Nat.coprime_pow_left_iff hk]
          rw [hmdef]
          exact Nat.coprime_ordCompl hp he0
        have hmpos : 0 < m := by
          rw [hmdef]
          exact Nat.ordCompl_pos p he0
        have hmlt : m < e := by
          rw [hmdef]
          exact Nat.div_lt_self hpos (one_lt_pow₀ hp.one_lt hk.ne')
        have hGe : G e = G (p ^ e.factorization p) * G m := by
          conv_lhs => rw [heq]
          exact G_mul (pow_ne_zero _ hp.ne_zero) (by omega) hcop
        have hBe : B e = B (p ^ e.factorization p) * B m := by
          conv_lhs => rw [heq]
          exact B_mul (pow_ne_zero _ hp.ne_zero) (by omega) hcop
        rw [hGe, hBe, G_prime_pow hp hk, B_prime_pow hp hk]
        have hIH : G m ≤ B m := ih m hmlt
        have hp2 : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp.pos
        have hstep : (1:ℝ) + (1 + 2/(p:ℝ))/(p:ℝ) ≤ 1 + 2/(p:ℝ) := by
          have h2p : (2:ℝ)/(p:ℝ) ≤ 1 := by
            rw [div_le_one hp2]
            exact_mod_cast hp.two_le
          have hle : (1 + 2/(p:ℝ))/(p:ℝ) ≤ 2/(p:ℝ) := by
            rw [div_le_div_iff_of_pos_right hp2]
            linarith
          linarith
        have h1p : (0:ℝ) ≤ 1 + 2/(p:ℝ) := by positivity
        exact mul_le_mul hstep hIH (G_nonneg m) h1p



/-! ## §12.4 core quantitative bound `|M1_e(Y)| ≤ C₀·B(e)` -/


/-- **§12.4 core quantitative bound**: `|M1_e(Y)| ≤ C₀·B(e)`. -/
lemma M1e_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ e : ℕ, 0 < e → ∀ Y : ℕ, |M1e e Y| ≤ C₀ * B e := by
  rcases M1U_bounded with ⟨C, hCpos, hC⟩
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  have key : ∀ e : ℕ, 0 < e → ∀ Y : ℕ, |M1e e Y| ≤ max C 1 * B e := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      intro he Y
      rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ e) with h1 | hgt
      · subst h1
        rw [M1e_one]
        have h1 : |M1U (Y : ℝ)| ≤ C := hC Y
        rw [B_one, mul_one]
        exact le_trans h1 (le_max_left _ _)
      · have hY : ∀ Y : ℕ, |M1e e Y| ≤ max C 1 * B e := by
          intro Y
          induction Y using Nat.strong_induction_on with
          | _ Y ihY =>
            rcases Nat.eq_zero_or_pos Y with h0 | hpos
            · subst h0
              have hz : M1e e 0 = 0 := by
                unfold M1e
                rw [show (Finset.range (0 + 1)).filter (fun m => 0 < m ∧ Nat.Coprime m e) = ∅ from by simp]
                simp
              rw [hz, abs_zero]
              exact mul_nonneg (le_of_lt (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
                (B_nonneg e)
            · rw [M1e_rec e Y he]
              set S := e.divisors.filter (fun d => Squarefree d) with hS
              have hbound : |∑ d ∈ S, (1/(d:ℝ)) * M1e d (Y / d)|
                  ≤ ∑ d ∈ S, (1/(d:ℝ)) * |M1e d (Y / d)| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                apply Finset.sum_le_sum
                intro d hd
                rw [abs_mul, abs_of_nonneg (by positivity)]
              have hterm : ∀ d ∈ S, (1/(d:ℝ)) * |M1e d (Y / d)|
                  ≤ max C 1 * (B d / (d:ℝ)) := by
                intro d hd
                rw [hS, Finset.mem_filter] at hd
                obtain ⟨hddiv, hdsq⟩ := hd
                have hdvd : d ∣ e := (Nat.mem_divisors.mp hddiv).1
                have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd he
                have hle : d ≤ e := Nat.le_of_dvd he hdvd
                rcases Nat.eq_or_lt_of_le hle with hde | hdlt
                · rw [hde]
                  have hthis := ihY (Y / e) (Nat.div_lt_self hpos hgt)
                  calc (1/(e:ℝ)) * |M1e e (Y / e)|
                      ≤ (1/(e:ℝ)) * (max C 1 * B e) :=
                        mul_le_mul_of_nonneg_left hthis (by positivity)
                    _ = max C 1 * (B e / (e:ℝ)) := by ring
                · have hthis := ih d hdlt hdpos (Y / d)
                  calc (1/(d:ℝ)) * |M1e d (Y / d)|
                      ≤ (1/(d:ℝ)) * (max C 1 * B d) :=
                        mul_le_mul_of_nonneg_left hthis (by positivity)
                    _ = max C 1 * (B d / (d:ℝ)) := by ring
              have hC₀nn : (0:ℝ) ≤ max C 1 :=
                le_of_lt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
              calc |∑ d ∈ S, (1/(d:ℝ)) * M1e d (Y / d)|
                  ≤ ∑ d ∈ S, (1/(d:ℝ)) * |M1e d (Y / d)| := hbound
                _ ≤ ∑ d ∈ S, max C 1 * (B d / (d:ℝ)) := Finset.sum_le_sum hterm
                _ = max C 1 * ∑ d ∈ S, B d / (d:ℝ) := by rw [Finset.mul_sum]
                _ = max C 1 * G e := by rw [G, hS]
                _ ≤ max C 1 * B e :=
                    mul_le_mul_of_nonneg_left (G_le_B e) hC₀nn
        exact hY Y
  exact key



/-! ## §12.4 auxiliary: `(q/φ(q))² = Σ_{d|q} c(d)` (`c` has squarefree support) -/

/-- `c(d) = ∏_{p|d}(2p−1)/(p−1)²` (squarefree support). -/
noncomputable def cfun (d : ℕ) : ℝ :=
  if Squarefree d then ∏ p ∈ d.primeFactors, ((2*(p:ℝ) - 1) / ((p:ℝ) - 1)^2) else 0

lemma cfun_one : cfun 1 = 1 := by simp [cfun]

lemma cfun_zero : cfun 0 = 0 := by
  rw [cfun, if_neg not_squarefree_zero]

lemma cfun_prime {p : ℕ} (hp : p.Prime) :
    cfun p = (2*(p:ℝ) - 1) / ((p:ℝ) - 1)^2 := by
  rw [cfun, if_pos (natSquarefreePrime hp), hp.primeFactors]
  simp

lemma pfactors_disjoint {m n : ℕ} (hcop : Nat.Coprime m n) :
    Disjoint m.primeFactors n.primeFactors := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [Nat.mem_primeFactors] at hp1 hp2
  obtain ⟨hp, hpm, -⟩ := hp1
  obtain ⟨-, hpn, -⟩ := hp2
  have hpg : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
  rw [hcop] at hpg
  exact hp.not_dvd_one hpg

lemma cfun_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    cfun (m * n) = cfun m * cfun n := by
  unfold cfun
  by_cases hsq : Squarefree (m * n)
  · obtain ⟨hsm, hsn⟩ := (Nat.squarefree_mul hcop).mp hsq
    rw [if_pos hsq, if_pos hsm, if_pos hsn]
    rw [Nat.primeFactors_mul hm hn, Finset.prod_union (pfactors_disjoint hcop)]
  · have hns : ¬ Squarefree m ∨ ¬ Squarefree n := by
      by_contra h
      push Not at h
      exact hsq ((Nat.squarefree_mul hcop).mpr ⟨h.1, h.2⟩)
    rw [if_neg hsq]
    rcases hns with h | h
    · rw [if_neg h]; ring
    · rw [if_neg h]; ring

/-- `H(q) = Σ_{d|q} c(d)`. -/
noncomputable def H (q : ℕ) : ℝ := ∑ d ∈ q.divisors, cfun d

lemma H_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    H (m * n) = H m * H n := by
  unfold H
  have hL : (∑ d ∈ (m * n).divisors, cfun d)
      = ∑ p ∈ m.divisors ×ˢ n.divisors, cfun (p.1 * p.2) := by
    rw [hcop.divisors_mul, Finset.sum_map]
    change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
        (fun p : ℕ × ℕ => cfun (p.1 * p.2)) ↑x)
      = ∑ x ∈ m.divisors ×ˢ n.divisors, cfun (x.1 * x.2)
    rw [Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun p : ℕ × ℕ => cfun (p.1 * p.2))]
  rw [hL, Finset.sum_product]
  have hpt : ∀ a ∈ m.divisors, ∀ b ∈ n.divisors, cfun (a * b) = cfun a * cfun b := by
    intro a ha b hb
    have ham : a ∣ m := (Nat.mem_divisors.mp ha).1
    have hbn : b ∣ n := (Nat.mem_divisors.mp hb).1
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos ham (Nat.pos_of_ne_zero hm)
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hbn (Nat.pos_of_ne_zero hn)
    have hab : Nat.Coprime a b := (hcop.coprime_dvd_left ham).coprime_dvd_right hbn
    exact cfun_mul (ne_of_gt hapos) (ne_of_gt hbpos) hab
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hpt a ha b hb))]
  rw [Finset.sum_mul_sum]

lemma H_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    H (p ^ k) = 1 + cfun p := by
  unfold H
  rw [Nat.divisors_prime_pow hp k, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      cfun (p ^ j) = (if j = 0 then (1:ℝ) else if j = 1 then cfun p else 0) := by
    intro j hj
    rcases j with _ | _ | j
    · simp [cfun_one]
    · simp
    · have hnsq : ¬ Squarefree (p ^ (j + 2)) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        push Not
        refine ⟨p, hp, ?_⟩
        rw [show p * p = p ^ 2 from by ring]
        have hpd : p ^ 2 ∣ p ^ (j + 2) := pow_dvd_pow p (by omega)
        simpa [show j + 2 = 2 + j from by omega, pow_add] using hpd
      rw [cfun, if_neg hnsq]
      simp
  rw [Finset.sum_congr rfl hterm]
  rw [show k = (k - 1) + 1 from (Nat.succ_pred_eq_of_pos hk).symm]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : (∑ x ∈ Finset.range (k - 1),
      (if x + 1 + 1 = 0 then (1:ℝ) else if x + 1 + 1 = 1 then cfun p else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have h1 : x + 1 + 1 ≠ 0 := by omega
    have h2 : x + 1 + 1 ≠ 1 := by omega
    simp [h1, h2]
  rw [hzero]
  simp
  ring

lemma H_eq_prod (q : ℕ) (hq : 0 < q) :
    H q = ∏ p ∈ q.primeFactors, (1 + cfun p) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ q) with h1 | hgt
    · subst h1
      rw [H, Nat.divisors_one]
      simp [cfun_one]
    · have hq0 : q ≠ 0 := by omega
      set p := q.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime (by omega : q ≠ 1)
      have hpdvd : p ∣ q := Nat.minFac_dvd q
      have hk : 0 < q.factorization p := hp.factorization_pos_of_dvd hq0 hpdvd
      set m := q / p ^ q.factorization p with hmdef
      have heq : q = p ^ q.factorization p * m := by
        rw [hmdef]
        exact (Nat.ordProj_mul_ordCompl_eq_self q p).symm
      have hcop : Nat.Coprime (p ^ q.factorization p) m := by
        rw [Nat.coprime_pow_left_iff hk]
        rw [hmdef]
        exact Nat.coprime_ordCompl hp hq0
      have hmpos : 0 < m := by
        rw [hmdef]
        exact Nat.ordCompl_pos p hq0
      have hmlt : m < q := by
        rw [hmdef]
        exact Nat.div_lt_self hq (one_lt_pow₀ hp.one_lt hk.ne')
      have hHq : H q = H (p ^ q.factorization p) * H m := by
        conv_lhs => rw [heq]
        exact H_mul (pow_ne_zero _ hp.ne_zero) (by omega) hcop
      have hPq : (∏ r ∈ q.primeFactors, (1 + cfun r))
          = (∏ r ∈ (p ^ q.factorization p).primeFactors, (1 + cfun r))
            * (∏ r ∈ m.primeFactors, (1 + cfun r)) := by
        conv_lhs => rw [heq]
        rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (by omega),
          Finset.prod_union (pfactors_disjoint hcop)]
      rw [hHq, H_prime_pow hp hk, ih m hmlt hmpos, hPq]
      rw [Nat.primeFactors_prime_pow hk.ne' hp]
      simp

/-- **Core identity**: `(q/φ(q))² = Σ_{d|q} c(d)`. -/
theorem sq_div_phi_sq_eq_sum_cfun (q : ℕ) (hq : 0 < q) :
    ((q:ℝ) / eulerPhi q)^2 = ∑ d ∈ q.divisors, cfun d := by
  have hprod := self_div_eulerPhi_eq_prod q hq
  have hfilter : (Finset.range (q + 1)).filter (fun p => Nat.Prime p ∧ p ∣ q) = q.primeFactors := by
    ext p
    rw [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨-, hp, hdvd⟩
      exact ⟨hp, hdvd, by omega⟩
    · rintro ⟨hp, hdvd, -⟩
      exact ⟨Nat.lt_succ_iff.mpr (Nat.le_of_dvd hq hdvd), hp, hdvd⟩
  rw [hprod, hfilter]
  have hsq : (∏ p ∈ q.primeFactors, (p:ℝ)/((p:ℝ)-1))^2
      = ∏ p ∈ q.primeFactors, (1 + cfun p) := by
    rw [sq, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    have h1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
    rw [cfun_prime hpp]
    rw [sq]
    field_simp
    ring
  rw [hsq, ← H_eq_prod q hq, H]



/-! ## §12.4 auxiliary: general "divisor sum = prime product" lemma (arbitrary per-prime weight) -/


/-- General squarefree-supported function with per-prime weights. -/
noncomputable def cfunW (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  if Squarefree d then ∏ p ∈ d.primeFactors, w p else 0

lemma cfunW_one (w : ℕ → ℝ) : cfunW w 1 = 1 := by simp [cfunW]

lemma cfunW_mul {w : ℕ → ℝ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    cfunW w (m * n) = cfunW w m * cfunW w n := by
  unfold cfunW
  by_cases hsq : Squarefree (m * n)
  · obtain ⟨hsm, hsn⟩ := (Nat.squarefree_mul hcop).mp hsq
    rw [if_pos hsq, if_pos hsm, if_pos hsn]
    rw [Nat.primeFactors_mul hm hn, Finset.prod_union (pfactors_disjoint hcop)]
  · have hns : ¬ Squarefree m ∨ ¬ Squarefree n := by
      by_contra h
      push Not at h
      exact hsq ((Nat.squarefree_mul hcop).mpr ⟨h.1, h.2⟩)
    rw [if_neg hsq]
    rcases hns with h | h
    · rw [if_neg h]; ring
    · rw [if_neg h]; ring

/-- General divisor sum. -/
noncomputable def HW (w : ℕ → ℝ) (q : ℕ) : ℝ := ∑ d ∈ q.divisors, cfunW w d

lemma HW_mul {w : ℕ → ℝ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    HW w (m * n) = HW w m * HW w n := by
  unfold HW
  have hL : (∑ d ∈ (m * n).divisors, cfunW w d)
      = ∑ p ∈ m.divisors ×ˢ n.divisors, cfunW w (p.1 * p.2) := by
    rw [hcop.divisors_mul, Finset.sum_map]
    change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
        (fun p : ℕ × ℕ => cfunW w (p.1 * p.2)) ↑x)
      = ∑ x ∈ m.divisors ×ˢ n.divisors, cfunW w (x.1 * x.2)
    rw [Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun p : ℕ × ℕ => cfunW w (p.1 * p.2))]
  rw [hL, Finset.sum_product]
  have hpt : ∀ a ∈ m.divisors, ∀ b ∈ n.divisors, cfunW w (a * b) = cfunW w a * cfunW w b := by
    intro a ha b hb
    have ham : a ∣ m := (Nat.mem_divisors.mp ha).1
    have hbn : b ∣ n := (Nat.mem_divisors.mp hb).1
    have hapos : 0 < a := Nat.pos_of_dvd_of_pos ham (Nat.pos_of_ne_zero hm)
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hbn (Nat.pos_of_ne_zero hn)
    have hab : Nat.Coprime a b := (hcop.coprime_dvd_left ham).coprime_dvd_right hbn
    exact cfunW_mul (ne_of_gt hapos) (ne_of_gt hbpos) hab
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hpt a ha b hb))]
  rw [Finset.sum_mul_sum]

lemma HW_prime_pow {w : ℕ → ℝ} {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    HW w (p ^ k) = 1 + w p := by
  unfold HW
  rw [Nat.divisors_prime_pow hp k, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      cfunW w (p ^ j) = (if j = 0 then (1:ℝ) else if j = 1 then w p else 0) := by
    intro j hj
    rcases j with _ | _ | j
    · simp [cfunW_one]
    · have h1 : p ^ (0 + 1) = p := by rw [Nat.zero_add, pow_one]
      rw [h1, cfunW, if_pos (natSquarefreePrime hp), hp.primeFactors,
        if_neg (by norm_num : ¬((0:ℕ) + 1 = 0)), if_pos (by norm_num : (0:ℕ) + 1 = 1)]
      simp
    · have hnsq : ¬ Squarefree (p ^ (j + 2)) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        push Not
        refine ⟨p, hp, ?_⟩
        rw [show p * p = p ^ 2 from by ring]
        have hpd : p ^ 2 ∣ p ^ (j + 2) := pow_dvd_pow p (by omega)
        simpa [show j + 2 = 2 + j from by omega, pow_add] using hpd
      rw [cfunW, if_neg hnsq]
      simp
  rw [Finset.sum_congr rfl hterm]
  rw [show k = (k - 1) + 1 from (Nat.succ_pred_eq_of_pos hk).symm]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : (∑ x ∈ Finset.range (k - 1),
      (if x + 1 + 1 = 0 then (1:ℝ) else if x + 1 + 1 = 1 then w p else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have h1 : x + 1 + 1 ≠ 0 := by omega
    have h2 : x + 1 + 1 ≠ 1 := by omega
    simp [h1, h2]
  rw [hzero]
  simp
  ring

lemma HW_eq_prod (w : ℕ → ℝ) (q : ℕ) (hq : 0 < q) :
    HW w q = ∏ p ∈ q.primeFactors, (1 + w p) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ q) with h1 | hgt
    · subst h1
      rw [HW, Nat.divisors_one]
      simp [cfunW_one]
    · have hq0 : q ≠ 0 := by omega
      set p := q.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime (by omega : q ≠ 1)
      have hpdvd : p ∣ q := Nat.minFac_dvd q
      have hk : 0 < q.factorization p := hp.factorization_pos_of_dvd hq0 hpdvd
      set m := q / p ^ q.factorization p with hmdef
      have heq : q = p ^ q.factorization p * m := by
        rw [hmdef]
        exact (Nat.ordProj_mul_ordCompl_eq_self q p).symm
      have hcop : Nat.Coprime (p ^ q.factorization p) m := by
        rw [Nat.coprime_pow_left_iff hk]
        rw [hmdef]
        exact Nat.coprime_ordCompl hp hq0
      have hmpos : 0 < m := by
        rw [hmdef]
        exact Nat.ordCompl_pos p hq0
      have hmlt : m < q := by
        rw [hmdef]
        exact Nat.div_lt_self hq (one_lt_pow₀ hp.one_lt hk.ne')
      have hHq : HW w q = HW w (p ^ q.factorization p) * HW w m := by
        conv_lhs => rw [heq]
        exact HW_mul (pow_ne_zero _ hp.ne_zero) (by omega) hcop
      have hPq : (∏ r ∈ q.primeFactors, (1 + w r))
          = (∏ r ∈ (p ^ q.factorization p).primeFactors, (1 + w r))
            * (∏ r ∈ m.primeFactors, (1 + w r)) := by
        conv_lhs => rw [heq]
        rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (by omega),
          Finset.prod_union (pfactors_disjoint hcop)]
      rw [hHq, HW_prime_pow hp hk, ih m hmlt hmpos, hPq]
      rw [Nat.primeFactors_prime_pow hk.ne' hp]
      simp



/-! ## §12.4 auxiliary: exponential/convergence estimates (product bound for exp, Σ1/n²≤2, per-prime c·B bound) -/


/-- `∏(1+f) ≤ exp(Σf)` (`f ≥ 0`). -/
lemma prod_one_add_le_exp {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∏ x ∈ s, (1 + f x)) ≤ Real.exp (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 : 1 + f a ≤ Real.exp (f a) := by
      have := Real.add_one_le_exp (f a); linarith
    have h2 : (∏ x ∈ s, (1 + f x)) ≤ Real.exp (∑ x ∈ s, f x) := ih hfs
    have h3 : 0 < Real.exp (f a) := Real.exp_pos _
    have h4 : 0 ≤ (∏ x ∈ s, (1 + f x)) :=
      Finset.prod_nonneg (fun x hx => by have := hfs x hx; linarith)
    calc (1 + f a) * ∏ x ∈ s, (1 + f x)
        ≤ Real.exp (f a) * Real.exp (∑ x ∈ s, f x) := mul_le_mul h1 h2 h4 (le_of_lt h3)
      _ = Real.exp (f a + ∑ x ∈ s, f x) := (Real.exp_add _ _).symm

/-- `Σ_{1≤n≤Y} 1/n² ≤ 2`. -/
lemma sum_inv_sq_le_two (Y : ℕ) :
    (∑ n ∈ (Finset.range (Y + 1)).filter (fun n => 0 < n), 1/(n:ℝ)^2) ≤ 2 := by
  have key : ∀ Y, 1 ≤ Y →
      (∑ n ∈ (Finset.range (Y + 1)).filter (fun n => 0 < n), 1/(n:ℝ)^2) ≤ 2 - 1/(Y:ℝ) := by
    intro Y
    induction Y with
    | zero => intro hY; omega
    | succ k ih =>
      intro hY
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        have hset : (Finset.range (0 + 1 + 1)).filter (fun n => 0 < n) = {1} := by decide
        rw [hset]
        norm_num
      · have ihk := ih (by omega : 1 ≤ k)
        have hS : (∑ n ∈ (Finset.range (k + 1 + 1)).filter (fun n => 0 < n), 1/(n:ℝ)^2)
            = (∑ n ∈ (Finset.range (k + 1)).filter (fun n => 0 < n), 1/(n:ℝ)^2)
              + 1/((k+1:ℕ):ℝ)^2 := by
          rw [show (Finset.range (k + 1 + 1)).filter (fun n => 0 < n)
              = insert (k + 1) ((Finset.range (k + 1)).filter (fun n => 0 < n)) from by
                ext n
                simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
                constructor
                · rintro ⟨hn, hpos'⟩
                  by_cases h : n < k + 1
                  · exact Or.inr ⟨h, hpos'⟩
                  · exact Or.inl (by omega)
                · rintro (rfl | ⟨hn, hpos'⟩)
                  · exact ⟨by omega, by omega⟩
                  · exact ⟨by omega, hpos'⟩,
            Finset.sum_insert (by simp)]
          ring
        rw [hS]
        have hkey2 : 1/((k+1:ℕ):ℝ)^2 ≤ 1/(k:ℝ) - 1/((k+1:ℕ):ℝ) := by
          have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hkpos
          have hk1R : (0:ℝ) < ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
          have hcast : ((k+1:ℕ):ℝ) = (k:ℝ) + 1 := by push_cast; ring
          have hkR2 : (0:ℝ) < ((k+1:ℕ):ℝ)^2 := by positivity
          have hden : (0:ℝ) < (k:ℝ) * ((k+1:ℕ):ℝ) := mul_pos hkR hk1R
          have hle_den : (k:ℝ) * ((k+1:ℕ):ℝ) ≤ ((k+1:ℕ):ℝ)^2 := by
            rw [hcast]; nlinarith
          have h1 : 1/((k+1:ℕ):ℝ)^2 ≤ 1/((k:ℝ) * ((k+1:ℕ):ℝ)) :=
            one_div_le_one_div_of_le hden hle_den
          have hsplit : 1/((k:ℝ) * ((k+1:ℕ):ℝ)) = 1/(k:ℝ) - 1/((k+1:ℕ):ℝ) := by
            rw [hcast]
            field_simp
            ring
          rw [hsplit] at h1
          exact h1
        linarith [ihk, hkey2]
  rcases Nat.eq_zero_or_pos Y with h0 | hpos
  · subst h0
    have hset0 : (Finset.range (0 + 1)).filter (fun n => 0 < n) = ∅ := by decide
    rw [hset0]
    simp
  · have := key Y hpos
    have hYR : (0:ℝ) < (Y:ℝ) := by exact_mod_cast hpos
    have h1d : (0:ℝ) < 1/(Y:ℝ) := by positivity
    linarith

/-- Per-prime bound: `|c(p)|·B(p)/p ≤ 12/p²`. -/
lemma abscfun_B_div_prime_le (p : ℕ) (hp : p.Prime) :
    |cfun p| * B p / (p:ℝ) ≤ 12/(p:ℝ)^2 := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith
  have h1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have hnum : 0 < (2*(p:ℝ) - 1) := by linarith
  have hcf : cfun p = (2*(p:ℝ) - 1)/((p:ℝ)-1)^2 := cfun_prime hp
  have hpos : 0 < (2*(p:ℝ)-1)/((p:ℝ)-1)^2 := div_pos hnum (by positivity)
  rw [hcf, abs_of_pos hpos]
  have hBp : B p = 1 + 2/(p:ℝ) := by
    unfold B
    rw [hp.primeFactors]
    simp
  rw [hBp]
  have hpne : (p:ℝ) ≠ 0 := ne_of_gt hp0
  have h1ne : (p:ℝ) - 1 ≠ 0 := ne_of_gt h1
  field_simp
  nlinarith [sq_nonneg ((p:ℝ) - 2), sq_nonneg (10*(p:ℝ) - 7), hp2]



/-! ## §12.4 core: upper bound for S_cop `Σ|c(d)|B(d)/d ≤ e²⁴` -/


/-- `cfun` is positive on squarefree positive numbers. -/
lemma cfun_pos_of_squarefree {d : ℕ} (hd : Squarefree d) (hdpos : 0 < d) : 0 < cfun d := by
  rw [cfun, if_pos hd]
  apply Finset.prod_pos
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
  have hnum : 0 < 2*(p:ℝ) - 1 := by linarith
  have hden : (0:ℝ) < ((p:ℝ)-1)^2 := by
    have : (0:ℝ) < (p:ℝ) - 1 := by linarith
    positivity
  exact div_pos hnum hden

/-- Per-term bound: for squarefree `d`, `|c(d)|·B(d)/d ≤ ∏_{p|d} 12/p²`. -/
lemma abscfun_B_div_le (d : ℕ) (hd : Squarefree d) (hdpos : 0 < d) :
    |cfun d| * B d / (d:ℝ) ≤ ∏ p ∈ d.primeFactors, 12/(p:ℝ)^2 := by
  have hc : cfun d = ∏ p ∈ d.primeFactors, (2*(p:ℝ) - 1)/((p:ℝ)-1)^2 := by
    rw [cfun, if_pos hd]
  have hdcast : ((d:ℕ):ℝ) = ∏ p ∈ d.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  have hB : B d = ∏ p ∈ d.primeFactors, (1 + 2/(p:ℝ)) := rfl
  rw [abs_of_pos (cfun_pos_of_squarefree hd hdpos), hc, hB, hdcast]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    have hnum : 0 ≤ 2*(p:ℝ) - 1 := by linarith
    have hden : (0:ℝ) < ((p:ℝ)-1)^2 := by
      have : (0:ℝ) < (p:ℝ) - 1 := by linarith
      positivity
    have hBnn : (0:ℝ) ≤ 1 + 2/(p:ℝ) := by positivity
    exact div_nonneg (mul_nonneg (div_nonneg hnum hden.le) hBnn) (by positivity)
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have key := abscfun_B_div_prime_le p hpp
    have hBp : B p = 1 + 2/(p:ℝ) := by
      unfold B
      rw [hpp.primeFactors]
      simp
    have hcf : cfun p = (2*(p:ℝ)-1)/((p:ℝ)-1)^2 := cfun_prime hpp
    rw [hBp, hcf] at key
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    have hpos : (0:ℝ) < (2*(p:ℝ)-1)/((p:ℝ)-1)^2 := by
      apply div_pos
      · linarith
      · have : (0:ℝ) < (p:ℝ) - 1 := by linarith
        positivity
    simpa [abs_of_pos hpos] using key

/-- A squarefree `d ≤ Y` divides `Q_Y = ∏_{p≤Y prime} p`. -/
lemma dvd_prod_primes (Y d : ℕ)
    (hdmem : d ∈ (Finset.range (Y + 1)).filter (fun d => 0 < d ∧ Squarefree d)) :
    d ∣ ∏ p ∈ (Finset.range (Y + 1)).filter Nat.Prime, p := by
  rw [Finset.mem_filter, Finset.mem_range] at hdmem
  obtain ⟨hdlt, hdpos, hdsq⟩ := hdmem
  set S := (Finset.range (Y + 1)).filter Nat.Prime with hSdef
  have hTsub : d.primeFactors ⊆ S := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hpp, hpdvd, -⟩ := hp
    rw [hSdef, Finset.mem_filter, Finset.mem_range]
    have hple : p ≤ d := Nat.le_of_dvd hdpos hpdvd
    exact ⟨by omega, hpp⟩
  have hdprod : (∏ p ∈ d.primeFactors, p) = d := Nat.prod_primeFactors_of_squarefree hdsq
  have hsdiff := Finset.prod_sdiff hTsub (f := fun p : ℕ => p)
  refine ⟨∏ x ∈ S \ d.primeFactors, x, ?_⟩
  calc (∏ p ∈ S, p)
      = (∏ x ∈ S \ d.primeFactors, x) * (∏ p ∈ d.primeFactors, p) := hsdiff.symm
    _ = (∏ x ∈ S \ d.primeFactors, x) * d := by rw [hdprod]
    _ = d * (∏ x ∈ S \ d.primeFactors, x) := by ring

/-- **Core upper bound for S_cop**: `Σ_{d≤Y, sqfree} |c(d)|·B(d)/d ≤ e^{24}`. -/
lemma sum_abscfun_B_div_le (Y : ℕ) :
    (∑ d ∈ (Finset.range (Y + 1)).filter (fun d => 0 < d ∧ Squarefree d),
        |cfun d| * B d / (d:ℝ)) ≤ Real.exp 24 := by
  set S := (Finset.range (Y + 1)).filter Nat.Prime with hSdef
  set Q := ∏ p ∈ S, p with hQdef
  have hQpos : 0 < Q := by
    rw [hQdef]
    apply Finset.prod_pos
    intro p hp
    exact (Finset.mem_filter.mp hp).2.pos
  have hsub : (Finset.range (Y + 1)).filter (fun d => 0 < d ∧ Squarefree d)
      ⊆ Q.divisors.filter (fun d => Squarefree d) := by
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_prod_primes Y d (by rw [Finset.mem_filter]; exact hd),
      hQpos.ne'⟩, hd.2.2⟩
  have hsum : (∑ d ∈ (Finset.range (Y + 1)).filter (fun d => 0 < d ∧ Squarefree d),
        |cfun d| * B d / (d:ℝ))
      ≤ ∑ d ∈ Q.divisors.filter (fun d => Squarefree d),
          ∏ p ∈ d.primeFactors, (12:ℝ)/(p:ℝ)^2 := by
    have hsum1 : (∑ d ∈ (Finset.range (Y + 1)).filter (fun d => 0 < d ∧ Squarefree d),
          |cfun d| * B d / (d:ℝ))
        ≤ ∑ d ∈ Q.divisors.filter (fun d => Squarefree d), |cfun d| * B d / (d:ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => |cfun d| * B d / (d:ℝ)) hsub ?_
      intro i hi hnot
      exact div_nonneg (mul_nonneg (abs_nonneg _) (B_nonneg i)) (by positivity)
    have hsum2 : (∑ d ∈ Q.divisors.filter (fun d => Squarefree d), |cfun d| * B d / (d:ℝ))
        ≤ ∑ d ∈ Q.divisors.filter (fun d => Squarefree d),
            ∏ p ∈ d.primeFactors, (12:ℝ)/(p:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro d hd
      rw [Finset.mem_filter] at hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd.1).1 hQpos
      exact abscfun_B_div_le d hd.2 hdpos
    exact hsum1.trans hsum2
  have hmiddle : (∑ d ∈ Q.divisors.filter (fun d => Squarefree d),
          ∏ p ∈ d.primeFactors, (12:ℝ)/(p:ℝ)^2)
      = ∏ p ∈ S, (1 + (12:ℝ)/(p:ℝ)^2) := by
    have hHW : (∑ d ∈ Q.divisors.filter (fun d => Squarefree d),
          ∏ p ∈ d.primeFactors, (12:ℝ)/(p:ℝ)^2) = HW (fun p => (12:ℝ)/(p:ℝ)^2) Q := by
      unfold HW cfunW
      rw [← Finset.sum_filter]
    have hpf : Q.primeFactors = S := by
      rw [hQdef]
      exact Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [hHW, HW_eq_prod (fun p => (12:ℝ)/(p:ℝ)^2) Q hQpos, hpf]
  have hexp : (∏ p ∈ S, (1 + (12:ℝ)/(p:ℝ)^2)) ≤ Real.exp (∑ p ∈ S, (12:ℝ)/(p:ℝ)^2) := by
    apply prod_one_add_le_exp
    intro p hp
    positivity
  have hsumS : (∑ p ∈ S, (12:ℝ)/(p:ℝ)^2) ≤ 24 := by
    have hsub2 : S ⊆ (Finset.range (Y + 1)).filter (fun n => 0 < n) := by
      intro p hp
      rw [hSdef, Finset.mem_filter] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      obtain ⟨hplt, hpprime⟩ := hp
      rw [Finset.mem_range] at hplt
      exact ⟨hplt, hpprime.pos⟩
    have h1 : (∑ p ∈ S, (12:ℝ)/(p:ℝ)^2)
        ≤ ∑ n ∈ (Finset.range (Y + 1)).filter (fun n => 0 < n), (12:ℝ)/(n:ℝ)^2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub2 ?_
      intro i hi hnot
      positivity
    have h2 : (∑ n ∈ (Finset.range (Y + 1)).filter (fun n => 0 < n), (12:ℝ)/(n:ℝ)^2)
        = 12 * (∑ n ∈ (Finset.range (Y + 1)).filter (fun n => 0 < n), 1/(n:ℝ)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      ring
    rw [h2] at h1
    have h3 := sum_inv_sq_le_two Y
    nlinarith
  calc (∑ d ∈ (Finset.range (Y + 1)).filter (fun d => 0 < d ∧ Squarefree d),
          |cfun d| * B d / (d:ℝ))
      ≤ ∑ d ∈ Q.divisors.filter (fun d => Squarefree d),
          ∏ p ∈ d.primeFactors, (12:ℝ)/(p:ℝ)^2 := hsum
    _ = ∏ p ∈ S, (1 + (12:ℝ)/(p:ℝ)^2) := hmiddle
    _ ≤ Real.exp (∑ p ∈ S, (12:ℝ)/(p:ℝ)^2) := hexp
    _ ≤ Real.exp 24 := Real.exp_le_exp.mpr hsumS



/-! ## §12.4: two auxiliary lemmas for the S_cop decomposition -/


/-- `q/φ(q)² = (Σ_{d|q}c(d))/q`. -/
lemma sq_div_phi_sq_eq_sum_cfun_div (q : ℕ) (hq : 0 < q) :
    (q:ℝ) / (eulerPhi q)^2 = (∑ d ∈ q.divisors, cfun d) / (q:ℝ) := by
  have hsq := sq_div_phi_sq_eq_sum_cfun q hq
  have hqne : (q:ℝ) ≠ 0 := by positivity
  have hφne : eulerPhi q ≠ 0 := ne_of_gt (eulerPhi_pos q hq)
  rw [← hsq]
  field_simp

/-- `μ(dm)/m = μ(d)·(μ(m)/m·[gcd(m,dN)=1])` (under `(m,N)=1`). -/
lemma moebius_mul_div_pointwise (d N m : ℕ) (hmN : Nat.Coprime m N) :
    (moebius (d*m) : ℝ)/(m:ℝ)
      = (moebius d : ℝ) * ((moebius m : ℝ)/(m:ℝ)
          * (if Nat.Coprime m (d*N) then (1:ℝ) else 0)) := by
  by_cases hcd : Nat.Coprime m d
  · have hdm : Nat.Coprime d m := hcd.symm
    have hcdN : Nat.Coprime m (d*N) := Nat.Coprime.mul_right hcd hmN
    rw [if_pos hcdN, moebius_mul d m hdm]
    ring
  · have hnsq : ¬ Squarefree (d*m) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      push Not
      rw [Nat.Prime.not_coprime_iff_dvd] at hcd
      obtain ⟨p, hp, hpm, hpd⟩ := hcd
      refine ⟨p, hp, ?_⟩
      obtain ⟨m', rfl⟩ := hpm
      obtain ⟨d', rfl⟩ := hpd
      exact ⟨d' * m', by ring⟩
    have hcdN : ¬ Nat.Coprime m (d*N) := by
      intro h
      exact hcd (Nat.Coprime.coprime_dvd_right (dvd_mul_right d N) h)
    rw [if_neg hcdN, moebius_eq_zero_of_not_squarefree hnsq]
    ring



/-! ## §12.4: fixed-`d` reduction lemma for the S_cop decomposition -/


/-- Division-free pointwise identity: when `(m,N)=1`, `μ(dm) = μ(d)μ(m)[gcd(m,dN)=1]`. -/
lemma moebius_mul_eq_pointwise (d N m : ℕ) (hmN : Nat.Coprime m N) :
    (moebius (d*m) : ℝ)
      = (moebius d : ℝ) * (moebius m : ℝ)
          * (if Nat.Coprime m (d*N) then (1:ℝ) else 0) := by
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    simp [moebius_zero]
  · have h := moebius_mul_div_pointwise d N m hmN
    have hmne : (m:ℝ) ≠ 0 := by positivity
    have h2 := congrArg (fun t => t * (m:ℝ)) h
    field_simp at h2
    linarith [h2]

/-- Reduction for fixed `d` (`d>0`, `(d,N)=1`):
`Σ_{q≤Y,(q,N)=1,d|q} μ(q)/q = (μ(d)/d)·M1_{dN}(Y/d)`. -/
lemma sum_moebius_div_filter_dvd_coprimeN (N Y d : ℕ) (hd : 0 < d) (hdN : Nat.Coprime d N) :
    (∑ q ∈ (((Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q N)).filter (fun q => d ∣ q)),
        (moebius q : ℝ)/(q:ℝ))
      = (moebius d : ℝ)/(d:ℝ) * M1e (d*N) (Y/d) := by
  set Qs := ((Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q N)).filter (fun q => d ∣ q) with hQs
  set M : Finset ℕ := (Finset.range (Y/d+1)).filter (fun m => 0 < m ∧ Nat.Coprime (d*m) N) with hM
  have hreindex : (∑ q ∈ Qs, (moebius q : ℝ)/(q:ℝ))
      = ∑ m ∈ M, (moebius (d*m) : ℝ)/((d*m:ℕ):ℝ) := by
    refine Finset.sum_bij (fun q _ => q / d) ?_ ?_ ?_ ?_
    · intro q hq
      rw [hQs, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨⟨hqlt, hqpos, hqcop⟩, hdq⟩ := hq
      rw [hM, Finset.mem_filter, Finset.mem_range]
      have hqle : q ≤ Y := by omega
      refine ⟨?_, ?_, ?_⟩
      · exact lt_of_le_of_lt (Nat.div_le_div_right hqle) (Nat.lt_succ_self _)
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd
      · rw [show d * (q / d) = q from Nat.mul_div_cancel' hdq]
        exact hqcop
    · intro a ha b hb hab
      rw [hQs, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at ha hb
      obtain ⟨⟨-, -, -⟩, hda⟩ := ha
      obtain ⟨⟨-, -, -⟩, hdb⟩ := hb
      have ha' : d * (a / d) = a := Nat.mul_div_cancel' hda
      have hb' : d * (b / d) = b := Nat.mul_div_cancel' hdb
      rw [← ha', ← hb', hab]
    · intro m hm
      rw [hM, Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨hmle, hmpos, hmcop⟩ := hm
      have hmle2 : m ≤ Y / d := by omega
      have hmle3 : m * d ≤ Y := (Nat.le_div_iff_mul_le hd).mp hmle2
      refine ⟨d * m, ?_, ?_⟩
      · rw [hQs, Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨m, rfl⟩⟩
        · rw [Nat.mul_comm d m]
          omega
        · positivity
        · exact hmcop
      · rw [Nat.mul_comm d m]
        exact Nat.mul_div_cancel m hd
    · intro q hq
      rw [hQs, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨⟨-, -, -⟩, hdq⟩ := hq
      rw [show d * (q / d) = q from Nat.mul_div_cancel' hdq]
  rw [hreindex]
  have hpt : ∀ m ∈ M, (moebius (d*m) : ℝ)/((d*m:ℕ):ℝ)
      = (moebius d : ℝ)/(d:ℝ) * ((moebius m : ℝ)/(m:ℝ)
          * (if Nat.Coprime m (d*N) then (1:ℝ) else 0)) := by
    intro m hm
    rw [hM, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨-, hmpos, hmcop⟩ := hm
    have hmN : Nat.Coprime m N := hmcop.coprime_dvd_left (dvd_mul_left m d)
    have h := moebius_mul_eq_pointwise d N m hmN
    have hdne : (d:ℝ) ≠ 0 := by positivity
    have hmne : (m:ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul]
    by_cases hind : Nat.Coprime m (d*N)
    · rw [h, if_pos hind]
      field_simp
      -- already closed by field_simp
    · rw [h, if_neg hind]
      simp
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
  congr 1
  have hset : (∑ m ∈ M, (moebius m : ℝ)/(m:ℝ) * (if Nat.Coprime m (d*N) then (1:ℝ) else 0))
      = M1e (d*N) (Y/d) := by
    rw [hM, Finset.sum_filter]
    unfold M1e
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases hB : 0 < m ∧ Nat.Coprime m (d*N)
    · have hmd : Nat.Coprime m d := hB.2.coprime_dvd_right (dvd_mul_right d N)
      have hmN : Nat.Coprime m N := hB.2.coprime_dvd_right (dvd_mul_left N d)
      have hA : 0 < m ∧ Nat.Coprime (d*m) N := by
        refine ⟨hB.1, ?_⟩
        have h1 : Nat.Coprime N (d*m) := Nat.Coprime.mul_right hdN.symm hmN.symm
        exact h1.symm
      rw [if_pos hA, if_pos hB.2, if_pos hB]
      ring
    · rw [if_neg hB]
      by_cases hA : 0 < m ∧ Nat.Coprime (d*m) N
      · rw [if_pos hA]
        have hcB : ¬ Nat.Coprime m (d*N) := fun hc => hB ⟨hA.1, hc⟩
        rw [if_neg hcB]
        ring
      · rw [if_neg hA]
  exact hset



/-! ## §12.4: main lemma for the S_cop decomposition -/


/-- **S_cop decomposition**:
`Σ_{q≤Y,(q,N)=1} μ(q)q/φ(q)² = Σ_{d≤Y,(d,N)=1} c(d)μ(d)/d·M1_{dN}(Y/d)`. -/
lemma S_cop_decompose (N Y : ℕ) :
    (∑ q ∈ (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q N),
        (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2)
      = ∑ d ∈ (Finset.range (Y+1)).filter (fun d => 0 < d ∧ Nat.Coprime d N),
          cfun d * (moebius d : ℝ) / (d:ℝ) * M1e (d*N) (Y/d) := by
  set F := (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q N) with hF
  have hstepA : (∑ q ∈ F, (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2)
      = ∑ q ∈ F, ∑ d ∈ q.divisors, (moebius q : ℝ) * cfun d / (q:ℝ) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hF, Finset.mem_filter] at hq
    obtain ⟨-, hqpos, -⟩ := hq
    have hdiv := sq_div_phi_sq_eq_sum_cfun_div q hqpos
    calc (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2
        = (moebius q : ℝ) * ((q:ℝ) / (eulerPhi q)^2) := by ring
      _ = (moebius q : ℝ) * ((∑ d ∈ q.divisors, cfun d) / (q:ℝ)) := by rw [hdiv]
      _ = ((moebius q : ℝ) * ∑ d ∈ q.divisors, cfun d) / (q:ℝ) := by ring
      _ = ∑ d ∈ q.divisors, (moebius q : ℝ) * cfun d / (q:ℝ) := by
          rw [Finset.mul_sum, Finset.sum_div]
  have hstepB : (∑ q ∈ F, ∑ d ∈ q.divisors, (moebius q : ℝ) * cfun d / (q:ℝ))
      = ∑ q ∈ F, ∑ d ∈ Finset.range (Y+1),
          (if d ∣ q then (moebius q : ℝ) * cfun d / (q:ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hF, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨hqlt, hqpos, -⟩ := hq
    have hset : q.divisors = (Finset.range (Y+1)).filter (fun d => d ∣ q) := by
      ext d
      rw [Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hdvd, -⟩
        exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hqpos hdvd) hqlt, hdvd⟩
      · rintro ⟨-, hdvd⟩
        exact ⟨hdvd, by omega⟩
    rw [hset, Finset.sum_filter]
  have hsubF : F ⊆ Finset.range (Y+1) := by
    intro d hd
    rw [hF, Finset.mem_filter] at hd
    exact hd.1
  have hstepD : (∑ d ∈ Finset.range (Y+1), ∑ q ∈ F,
        (if d ∣ q then (moebius q : ℝ) * cfun d / (q:ℝ) else 0))
      = ∑ d ∈ F, ∑ q ∈ F, (if d ∣ q then (moebius q : ℝ) * cfun d / (q:ℝ) else 0) := by
    refine (Finset.sum_subset hsubF ?_).symm
    intro d hd hdnot
    apply Finset.sum_eq_zero
    intro q hq
    rw [hF, Finset.mem_filter] at hq
    obtain ⟨-, hqpos, hqcop⟩ := hq
    have hnot : ¬ (0 < d ∧ Nat.Coprime d N) := by
      intro hc
      exact hdnot (by rw [hF, Finset.mem_filter]; exact ⟨hd, hc⟩)
    by_cases hdq : d ∣ q
    · rw [if_pos hdq]
      exfalso
      exact hnot ⟨Nat.pos_of_dvd_of_pos hdq hqpos, hqcop.coprime_dvd_left hdq⟩
    · rw [if_neg hdq]
  have hstepE : ∀ d ∈ F, (∑ q ∈ F, (if d ∣ q then (moebius q : ℝ) * cfun d / (q:ℝ) else 0))
      = cfun d * (moebius d : ℝ) / (d:ℝ) * M1e (d*N) (Y/d) := by
    intro d hd
    rw [hF, Finset.mem_filter] at hd
    obtain ⟨-, hdpos, hdcop⟩ := hd
    rw [hF]
    rw [← Finset.sum_filter]
    rw [show (∑ q ∈ F.filter (fun q => d ∣ q), (moebius q : ℝ) * cfun d / (q:ℝ))
        = cfun d * ∑ q ∈ F.filter (fun q => d ∣ q), (moebius q : ℝ)/(q:ℝ) from by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring]
    rw [sum_moebius_div_filter_dvd_coprimeN N Y d hdpos hdcop]
    ring
  calc (∑ q ∈ F, (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2)
      = ∑ q ∈ F, ∑ d ∈ q.divisors, (moebius q : ℝ) * cfun d / (q:ℝ) := hstepA
    _ = ∑ q ∈ F, ∑ d ∈ Finset.range (Y+1),
          (if d ∣ q then (moebius q : ℝ) * cfun d / (q:ℝ) else 0) := hstepB
    _ = ∑ d ∈ Finset.range (Y+1), ∑ q ∈ F,
          (if d ∣ q then (moebius q : ℝ) * cfun d / (q:ℝ) else 0) := Finset.sum_comm
    _ = ∑ d ∈ F, ∑ q ∈ F,
          (if d ∣ q then (moebius q : ℝ) * cfun d / (q:ℝ) else 0) := hstepD
    _ = ∑ d ∈ F, cfun d * (moebius d : ℝ) / (d:ℝ) * M1e (d*N) (Y/d) :=
        Finset.sum_congr rfl hstepE



/-! ## §12.4: exponential-type bound for S_cop -/


/-- **Exponential-type bound for S_cop**: `|S_cop(Y,N)| ≤ C₀·e²⁴·B(N)`. -/
lemma S_cop_abs_le_exp (C₀ : ℝ) (hC₀ : 0 < C₀)
    (hM : ∀ e : ℕ, 0 < e → ∀ Z : ℕ, |M1e e Z| ≤ C₀ * B e) :
    ∀ N : ℕ, 0 < N → ∀ Y : ℕ,
      |∑ q ∈ (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q N),
          (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2|
        ≤ C₀ * Real.exp 24 * B N := by
  intro N hN Y
  set F := (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q N) with hF
  rw [S_cop_decompose]
  have hbound : |∑ d ∈ F, cfun d * (moebius d : ℝ) / (d:ℝ) * M1e (d*N) (Y/d)|
      ≤ ∑ d ∈ F, (C₀ * B N) * (|cfun d| * B d / (d:ℝ)) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro d hd
    rw [hF, Finset.mem_filter] at hd
    obtain ⟨-, hdpos, hdcop⟩ := hd
    have hdNpos : 0 < d*N := Nat.mul_pos hdpos hN
    have hme := hM (d*N) hdNpos (Y/d)
    have hBmul : B (d*N) = B d * B N := B_mul (by omega) (by omega) hdcop
    rw [hBmul] at hme
    have hdm : (0:ℝ) < (d:ℝ) := by exact_mod_cast hdpos
    have h1 : |cfun d * (moebius d : ℝ) / (d:ℝ) * M1e (d*N) (Y/d)|
        = |cfun d| * |(moebius d : ℝ)| / (d:ℝ) * |M1e (d*N) (Y/d)| := by
      rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (le_of_lt hdm)]
    rw [h1]
    have h2 : |(moebius d : ℝ)| ≤ 1 := by simpa using moebius_abs_le_one d
    have ha : (0:ℝ) ≤ |cfun d| := abs_nonneg _
    have h3 : |M1e (d*N) (Y/d)| ≤ C₀ * (B d * B N) := hme
    have step1 : |cfun d| * |(moebius d : ℝ)| / (d:ℝ) * |M1e (d*N) (Y/d)|
        ≤ |cfun d| * 1 / (d:ℝ) * |M1e (d*N) (Y/d)| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply div_le_div_of_nonneg_right _ hdm.le
      exact mul_le_mul_of_nonneg_left h2 ha
    have step2 : |cfun d| * 1 / (d:ℝ) * |M1e (d*N) (Y/d)|
        ≤ |cfun d| * 1 / (d:ℝ) * (C₀ * (B d * B N)) := by
      apply mul_le_mul_of_nonneg_left h3
      positivity
    have fin : |cfun d| * 1 / (d:ℝ) * (C₀ * (B d * B N))
        = (C₀ * B N) * (|cfun d| * B d / (d:ℝ)) := by ring
    exact step1.trans (step2.trans (le_of_eq fin))
  have hg : (∑ d ∈ F, |cfun d| * B d / (d:ℝ)) ≤ Real.exp 24 := by
    have h1 : (∑ d ∈ F, |cfun d| * B d / (d:ℝ))
        = ∑ d ∈ F.filter (fun d => Squarefree d), |cfun d| * B d / (d:ℝ) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro d hd hdnot
      have hnsq : ¬ Squarefree d := by
        intro hsq
        exact hdnot (Finset.mem_filter.mpr ⟨hd, hsq⟩)
      rw [cfun, if_neg hnsq]
      simp
    rw [h1]
    have hsub : F.filter (fun d => Squarefree d)
        ⊆ (Finset.range (Y+1)).filter (fun d => 0 < d ∧ Squarefree d) := by
      intro d hd
      rw [Finset.mem_filter] at hd ⊢
      obtain ⟨hdF, hdsq⟩ := hd
      rw [hF, Finset.mem_filter] at hdF
      exact ⟨hdF.1, hdF.2.1, hdsq⟩
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (sum_abscfun_B_div_le Y)
    intro i hi hnot
    exact div_nonneg (mul_nonneg (abs_nonneg _) (B_nonneg i)) (by positivity)
  calc |∑ d ∈ F, cfun d * (moebius d : ℝ) / (d:ℝ) * M1e (d*N) (Y/d)|
      ≤ ∑ d ∈ F, (C₀ * B N) * (|cfun d| * B d / (d:ℝ)) := hbound
    _ = (C₀ * B N) * ∑ d ∈ F, |cfun d| * B d / (d:ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (C₀ * B N) * Real.exp 24 := by
        apply mul_le_mul_of_nonneg_left hg
        exact mul_nonneg (le_of_lt hC₀) (B_nonneg N)
    _ = C₀ * Real.exp 24 * B N := by ring



/-! ## §12.4: Lemma 12.5 made rigorous (polylog bound for S_cop) -/


/-- `B > 0`. -/
lemma B_pos (N : ℕ) : 0 < B N := by
  unfold B
  apply Finset.prod_pos
  intro p _
  have hpp : (0:ℝ) ≤ 2/(p:ℝ) := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp
    · positivity
  linarith

/-- `log B(N) ≤ (2/log 2)·Σ_{p|N} log p/p`. -/
lemma B_log_le (N : ℕ) :
    Real.log (B N) ≤ (2/Real.log 2) * (∑ p ∈ N.primeFactors, Real.log (p:ℝ) / (p:ℝ)) := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfac : ∀ p ∈ N.primeFactors, (1 + 2/(p:ℝ)) ≠ 0 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    positivity
  unfold B
  rw [Real.log_prod hfac]
  have hstep : ∀ p ∈ N.primeFactors, Real.log (1 + 2/(p:ℝ)) ≤ 2/(p:ℝ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    have hpos : (0:ℝ) < 1 + 2/(p:ℝ) := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hstep2 : ∀ p ∈ N.primeFactors, 2/(p:ℝ) ≤ (2/Real.log 2) * (Real.log (p:ℝ)/(p:ℝ)) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hpp.two_le
    have hp0 : (0:ℝ) < (p:ℝ) := by linarith
    have hlogp : Real.log 2 ≤ Real.log (p:ℝ) := Real.log_le_log (by norm_num) hp2
    rw [div_le_iff₀ hp0]
    have hrhs : (2/Real.log 2) * (Real.log (p:ℝ)/(p:ℝ)) * (p:ℝ) = (2/Real.log 2) * Real.log (p:ℝ) := by
      field_simp
    rw [hrhs]
    rw [div_mul_eq_mul_div]
    rw [le_div_iff₀ hlog2pos]
    nlinarith
  calc (∑ p ∈ N.primeFactors, Real.log (1 + 2/(p:ℝ)))
      ≤ ∑ p ∈ N.primeFactors, 2/(p:ℝ) := Finset.sum_le_sum hstep
    _ ≤ ∑ p ∈ N.primeFactors, (2/Real.log 2) * (Real.log (p:ℝ)/(p:ℝ)) := Finset.sum_le_sum hstep2
    _ = (2/Real.log 2) * ∑ p ∈ N.primeFactors, Real.log (p:ℝ)/(p:ℝ) := by
        rw [Finset.mul_sum]


/-- For sufficiently large `N`: `B(N) ≤ (log N)^K`. -/
lemma B_le_rpow_log : ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    B N ≤ (Real.log (N:ℝ))^K := by
  rcases sum_log_div_p_primeFactors_le with ⟨C₁, hC₁pos, N₁, hC₁⟩
  refine ⟨(2/Real.log 2) * C₁, ?_, max N₁ 3, ?_⟩
  · have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · intro N hN
    have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
    have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hlogN1 : (1:ℝ) ≤ Real.log (N:ℝ) := by
      have hlog3 : (1:ℝ) ≤ Real.log 3 := by
        have h := Real.log_le_log (Real.exp_pos 1) (le_of_lt Real.exp_one_lt_three)
        rwa [Real.log_exp] at h
      exact le_trans hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
    have hloglog0 : 0 ≤ Real.log (Real.log (N:ℝ)) := Real.log_nonneg hlogN1
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmain : Real.log (B N) ≤ (2/Real.log 2) * C₁ * Real.log (Real.log (N:ℝ)) := by
      have h1 := B_log_le N
      have h2 := hC₁ N hN1
      have hcoef : (0:ℝ) ≤ 2/Real.log 2 := by positivity
      calc Real.log (B N)
          ≤ (2/Real.log 2) * ∑ p ∈ N.primeFactors, Real.log (p:ℝ)/(p:ℝ) := h1
        _ ≤ (2/Real.log 2) * (C₁ * Real.log (Real.log (N:ℝ))) := by
            apply mul_le_mul_of_nonneg_left h2 hcoef
        _ = (2/Real.log 2) * C₁ * Real.log (Real.log (N:ℝ)) := by ring
    have hBexp : B N = Real.exp (Real.log (B N)) := (Real.exp_log (B_pos N)).symm
    rw [hBexp]
    calc Real.exp (Real.log (B N))
        ≤ Real.exp ((2/Real.log 2) * C₁ * Real.log (Real.log (N:ℝ))) := Real.exp_le_exp.mpr hmain
      _ = (Real.log (N:ℝ)) ^ ((2/Real.log 2) * C₁) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log (N:ℝ))]
          congr 1
          ring

/-- **Lemma 12.5 made rigorous (final form)**: `|S_cop(Y,N)| ≤ C·(log N)^K`. -/
lemma S_cop_polylog :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Y : ℕ,
      |∑ q ∈ (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q N),
          (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2|
        ≤ C * (Real.log (N:ℝ))^K := by
  rcases M1e_bound with ⟨C₀, hC₀pos, hC₀⟩
  rcases B_le_rpow_log with ⟨K, hKpos, N₀, hN₀⟩
  refine ⟨C₀ * Real.exp 24, K, by positivity, hKpos, max N₀ 1, ?_⟩
  intro N hN Y
  have hN0 : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
  have h1 := S_cop_abs_le_exp C₀ hC₀pos hC₀ N hN0 Y
  have h2 := hN₀ N (le_trans (le_max_left _ _) hN)
  calc |∑ q ∈ (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q N),
          (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2|
      ≤ C₀ * Real.exp 24 * B N := h1
    _ ≤ C₀ * Real.exp 24 * (Real.log (N:ℝ))^K := by
        apply mul_le_mul_of_nonneg_left h2
        positivity



/-! ## §12.4: compatibility of the squarefree filter with S_cop -/


/-- The squarefree filter does not change the value of `S_cop` (non-squarefree terms have `μ=0`). -/
lemma S_cop_sqfree_eq (N Y : ℕ) :
    (∑ q ∈ ((Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q N)).filter
        (fun q => Squarefree q), (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2)
      = ∑ q ∈ (Finset.range (Y+1)).filter (fun q => 0 < q ∧ Nat.Coprime q N),
          (moebius q : ℝ) * (q:ℝ) / (eulerPhi q)^2 := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_filter, Finset.mem_range] at hq
  obtain ⟨-, hpos, hcop⟩ := hq
  by_cases hsq : Squarefree q
  · rw [if_pos hsq]
  · rw [if_neg hsq]
    have hμ0 : moebius q = 0 := moebius_eq_zero_of_not_squarefree hsq
    rw [hμ0]
    ring


end Goldbach.FejerSum
