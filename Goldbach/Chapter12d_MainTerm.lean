import Goldbach.Chapter16b_MajorArcDecomp
import Goldbach.Chapter12b_MajorArcF
import Goldbach.Chapter10_SingularSeries
import Goldbach.Chapter12c_KernelL1

/-!
# Chapter 12d: Computation of the main term of `C_𝔐` (original (12.4))

By the decomposition (12.2), the main term (the part without `E_F`) is
`∫_{−Δ₁}^{Δ₁}v²e + Σ_{1<q≤P}c_q(−N)(μ/φ)²∫_{−Δ_q}^{Δ_q}v²e`.
This file proves it equals `Σ_{0<q≤P} c_q(−N)(μ/φ)²∫v²e` (the double sum reduces to a single sum).
-/


open scoped BigOperators
open Complex Classical MeasureTheory
open Filter

noncomputable section

namespace Goldbach.MainTerm

/-- `c_1(m) = 1`. -/
lemma ramanujanSum_one_eq_one (m : ℕ) : ramanujanSum 1 m = 1 := by
  unfold ramanujanSum
  have hfilter : (Finset.range (1 + 1)).filter (fun d => d ∣ 1 ∧ d ∣ m) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hd2, hd1, -⟩
      have hd1' : d = 1 := Nat.dvd_one.mp hd1
      subst hd1'
      simp
    · intro h; subst h
      exact ⟨by norm_num, one_dvd 1, one_dvd m⟩
  rw [hfilter, Finset.sum_singleton]
  norm_num [moebius_one]

/-- `(μ(1)/φ(1))² = 1`. -/
lemma moebius_one_div_phi_one_sq : ((moebius 1 : ℂ) / (eulerPhi 1 : ℂ))^2 = 1 := by
  rw [moebius_one]
  unfold eulerPhi
  norm_num

/-- **Main term (the a-sum becomes a Ramanujan sum)**: first step of (12.4). -/
lemma Cmin_main_a_sum (N : ℕ) :
    (∫ β in (-(paramDelta N 1))..(paramDelta N 1), v N β * v N β * e (-(N:ℝ)*β))
      + (∑ p ∈ (majorArcIndex N).filter (fun p => 1 ≤ p.2),
          e (-(N:ℝ) * ((p.2:ℝ)/(p.1:ℝ))) * (((moebius p.1 : ℂ)/(eulerPhi p.1 : ℂ))^2
            * (∫ β in (-(paramDelta N p.1))..(paramDelta N p.1), v N β * v N β * e (-(N:ℝ)*β))))
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (ramanujanSum q N : ℂ) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2
            * (∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β))) := by
  rw [sum_arc_main_term]
  -- split filter(0<q) = {1} ∪ filter(1<q)
  have hset : (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q)
      = insert 1 ((Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_eq_of_le (show 1 ≤ q from h2) with h | h
      · right; exact ⟨h1, h⟩
      · left; exact h.symm
    · rintro (rfl | ⟨h1, h2⟩)
      · refine ⟨?_, by norm_num⟩
        have hP1 : (1:ℝ) ≤ paramP N := paramP_ge_one N
        have h2 : (1:ℕ) ≤ Nat.floor (paramP N) := Nat.le_floor (by exact_mod_cast hP1)
        omega
      · exact ⟨h1, by omega⟩
  have hnotmem : (1:ℕ) ∉ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 1 < q) := by
    rw [Finset.mem_filter]
    rintro ⟨-, h⟩
    omega
  rw [hset, Finset.sum_insert hnotmem]
  -- simplify the q=1 term
  have hq1 : (ramanujanSum 1 N : ℂ) * (((moebius 1 : ℂ)/(eulerPhi 1 : ℂ))^2
        * (∫ β in (-(paramDelta N 1))..(paramDelta N 1), v N β * v N β * e (-(N:ℝ)*β)))
      = ∫ β in (-(paramDelta N 1))..(paramDelta N 1), v N β * v N β * e (-(N:ℝ)*β) := by
    rw [ramanujanSum_one_eq_one, moebius_one_div_phi_one_sq]
    push_cast
    ring
  rw [hq1]
/-- Notation: `J_q = ∫_{−Δ_q}^{Δ_q} v²e(−Nβ)dβ` (kernel integral). -/
noncomputable def Jq (N q : ℕ) : ℂ :=
  ∫ β in (-(paramDelta N q))..(paramDelta N q), v N β * v N β * e (-(N:ℝ)*β)

/-- Notation: main-term sum `M = Σ_{0<q≤P} c_q(−N)(μ/φ)²·J_q`. -/
noncomputable def MainSum (N : ℕ) : ℂ :=
  ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
    (ramanujanSum q N : ℂ) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * Jq N q)

/-- Notation: `Σ_{0<q≤P} c_q(−N)(μ/φ)²` (the `N`-coefficient of the main term). -/
noncomputable def CoeffSum (N : ℕ) : ℂ :=
  ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
    (ramanujanSum q N : ℂ) * ((moebius q : ℂ)/(eulerPhi q : ℂ))^2

/-- **Error separation for the main term** (structure of the original (12.4)):
`MainSum = N·CoeffSum + (error)`, and
`‖MainSum − N·CoeffSum‖ ≤ Σ_q |c_q|·(μ²/φ²)·(2qQ/π²)` (using the kernel integral error `‖J_q − N‖ ≤ 2qQ/π²`). -/
lemma Cmin_main_error_le (N : ℕ) (hN : 2 * paramP N * paramP N ≤ (N:ℝ)) :
    ‖MainSum N - (N : ℂ) * CoeffSum N‖
      ≤ ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2) * (2 * ((q:ℝ) * paramQ N) / Real.pi^2) := by
  unfold MainSum CoeffSum
  -- term by term: c_q(μ/φ)²J_q − N·c_q(μ/φ)² = c_q(μ/φ)²(J_q − N)
  have hterm : ∀ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
      (ramanujanSum q N : ℂ) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * Jq N q)
        - (N : ℂ) * ((ramanujanSum q N : ℂ) * ((moebius q : ℂ)/(eulerPhi q : ℂ))^2)
      = (ramanujanSum q N : ℂ) * ((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (Jq N q - (N : ℂ)) := by
    intro q _
    ring
  have hsplit : (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        (ramanujanSum q N : ℂ) * (((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * Jq N q))
      - (N : ℂ) * (∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
        (ramanujanSum q N : ℂ) * ((moebius q : ℂ)/(eulerPhi q : ℂ))^2)
      = ∑ q ∈ (Finset.range (Nat.floor (paramP N) + 1)).filter (fun q => 0 < q),
          (ramanujanSum q N : ℂ) * ((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (Jq N q - (N : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  rw [hsplit]
  -- triangle inequality + term-by-term bounds
  refine le_trans (norm_sum_le _ _) ?_
  apply Finset.sum_le_sum
  intro q hq
  rw [Finset.mem_filter, Finset.mem_range] at hq
  have hqpos : 1 ≤ q := by omega
  have hJ := integral_v_sq_e_interval_error' N q hN hqpos
  -- norm factor
  have hnorm : ‖(ramanujanSum q N : ℂ) * ((moebius q : ℂ)/(eulerPhi q : ℂ))^2 * (Jq N q - (N : ℂ))‖
      = |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2) * ‖Jq N q - (N : ℂ)‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    rw [div_pow, sq_abs]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hφ2 : (0:ℝ) ≤ (moebius q)^2 / (eulerPhi q)^2 := by
    apply div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmq : (0:ℝ) ≤ |ramanujanSum q N| := abs_nonneg _
  calc |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2) * ‖Jq N q - (N : ℂ)‖
      ≤ |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2)
          * (2 * ((q:ℝ) * paramQ N) / Real.pi^2) := by
        apply mul_le_mul_of_nonneg_left hJ
        positivity
    _ = |ramanujanSum q N| * ((moebius q)^2 / (eulerPhi q)^2) * (2 * ((q:ℝ) * paramQ N) / Real.pi^2) := rfl

end Goldbach.MainTerm
