import Goldbach.PerronD31
import Goldbach.Chapter18b_TypeIPoles

/-!
# Truncated Perron representation of `D_{1,1}` (paper §15.3 Step 1, kernel level)

`D11 N s = ∑_{m,n ≤ N} Λ₁(m) ρ_n (m+n)^{-s}` is the finite Dirichlet polynomial of the Type I
(long-sum) component (Chapter16_LaplaceMellin).  Perron's truncated formula applied to it, with the
inversion kernel of §15.3, gives the contour representation of the spectral sum
`V^(1,1) = ∑_k κ(k) c_k`.

Because the physical coefficient point `m+n = N+k` is an *integer*, the `y = 1` endpoint of the
Perron indicator must be avoided.  We therefore use the **half-integer difference kernel**

`K(s) = ∑_k κ(k) · ((N+k+1/2)^s − (N+k−1/2)^s) / s`,

whose indicator limit is `2πi·[m+n = N+k]` (no endpoint), and whose values at the two poles are
`K(1) = Φ(1) = ∑κ(k)` and `K(2) = Φ(2) = ∑κ(k)(N+k)` — exactly the finite-truncation data used in
Step 3 of Theorem 15.7.
-/

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

/-- The index set of `D11`: pairs `(m,n)` with `1 ≤ m, n ≤ N`. -/
abbrev D11Idx (N : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 1 N).product (Finset.Icc 1 N)

/-- The coefficient of the pair `(m,n)` in `D11`: `Λ₁(m)·ρ_n`. -/
abbrev D11Coeff (N : ℕ) (p : ℕ × ℕ) : ℂ := (vaughanLambda1 N p.1 : ℂ) * rhoWeight N p.2

/-- Every `D11` base `m+n` is positive (`m,n ≥ 1`). -/
lemma D11_index_pos (N : ℕ) (p : ℕ × ℕ) (hp : p ∈ D11Idx N) : (0 : ℝ) < (p.1 + p.2 : ℕ) := by
  have hp' := Finset.mem_product.mp hp
  have h1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp'.1).1
  have h2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp'.2).1
  have hsum : 0 < p.1 + p.2 := by omega
  exact_mod_cast hsum

/-- **Dirichlet ↔ Perron bridge for `D11`**: `D11 N s · M^s = ∑ Λ₁(m)ρ_n · (M/(m+n))^s`. -/
lemma D11_mul_perronNum (N : ℕ) (M : ℝ) (hM : 0 < M) (s : ℂ) :
    D11 N s * perronNum M s
      = ∑ p ∈ D11Idx N, D11Coeff N p * perronNum (M / (p.1 + p.2 : ℕ)) s := by
  simp only [D11, D11Idx, D11Coeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hb := perronNum_mul_cpow_neg M ((p.1 + p.2 : ℕ) : ℝ) hM (D11_index_pos N p hp) s
  have hcast : (((p.1 + p.2 : ℕ) : ℝ) : ℂ) = ((p.1 + p.2 : ℕ) : ℂ) := by simp
  rw [hcast] at hb
  rw [show (vaughanLambda1 N p.1 * rhoWeight N p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)) * perronNum M s
      = (vaughanLambda1 N p.1 * rhoWeight N p.2) *
        (perronNum M s * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)) by ring]
  rw [hb]

/-- **Truncated Perron representation of `D11`** (Theorem 18.5, contour form):
`I·∫_{-T}^{T} D11(c+it)·M^{c+it}/(c+it) dt = ∑ Λ₁(m)ρ_n · perronVert (M/(m+n)) c T`. -/
theorem D11_perronVert_sum (N : ℕ) (M : ℝ) (hM : 0 < M) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    I • ∫ t : ℝ in (-T)..T, D11 N (c + t * I) * perronNum M (c + t * I) / (c + t * I)
      = ∑ p ∈ D11Idx N, D11Coeff N p * perronVert (M / (p.1 + p.2 : ℕ)) c T := by
  have hint : (∫ t : ℝ in (-T)..T, D11 N (c + t * I) * perronNum M (c + t * I) / (c + t * I))
      = ∫ t : ℝ in (-T)..T,
        (∑ p ∈ D11Idx N, D11Coeff N p * perronNum (M / (p.1 + p.2 : ℕ)) (c + t * I))
          / (c + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [D11_mul_perronNum N M hM]
  rw [hint]
  exact perronVert_sum (D11Idx N) (D11Coeff N) (fun p => M / (p.1 + p.2 : ℕ)) hc T

/-- **Truncation error for the `D11` Perron representation**, valid when `M` avoids every base
`m+n` (the standard Perron non-endpoint condition `M/(m+n) ≠ 1`). -/
theorem D11_perron_truncation (N : ℕ) (M : ℝ) (hM : 0 < M)
    (hMne : ∀ p ∈ D11Idx N, M ≠ ((p.1 + p.2 : ℕ) : ℝ))
    {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖∑ p ∈ D11Idx N, D11Coeff N p * perronVert (M / (p.1 + p.2 : ℕ)) c T
      - (2 * π * I : ℂ) * ∑ p ∈ (D11Idx N).filter (fun p => 1 < M / (p.1 + p.2 : ℕ)),
          D11Coeff N p‖
      ≤ ∑ p ∈ D11Idx N, ‖D11Coeff N p‖ *
        (2 * (Real.exp (c * Real.log (M / (p.1 + p.2 : ℕ))) /
          |Real.log (M / (p.1 + p.2 : ℕ))| / T)) := by
  apply perronVert_sum_truncation (D11Idx N) (D11Coeff N) (fun p => M / (p.1 + p.2 : ℕ))
  · intro p hp
    exact div_pos hM (D11_index_pos N p hp)
  · intro p hp
    intro h
    apply hMne p hp
    have h_eq := (div_eq_one_iff_eq (D11_index_pos N p hp).ne').mp h
    exact_mod_cast h_eq
  · exact hc
  · exact hT

/-- **Weighted Perron superposition for `D11`**: for any finite family of Perron numerators
`Σ_i w_i (x_i)^s`, the vertical integral of `D11 · Σ_i w_i (x_i)^s / s` is the `w`-weighted sum of
the coefficient-level Perron sums `Σ_i w_i Σ_{m,n} Λ₁(m)ρ_n perronVert (x_i/(m+n))`. -/
theorem D11_kernel_perronVert_sum (N : ℕ) {ι : Type*} (K : Finset ι) (x : ι → ℝ) (w : ι → ℂ)
    (hx : ∀ i ∈ K, 0 < x i) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    I • ∫ t : ℝ in (-T)..T,
        D11 N (c + t * I) * (∑ i ∈ K, w i * perronNum (x i) (c + t * I)) / (c + t * I)
      = ∑ i ∈ K, w i * ∑ q ∈ D11Idx N,
          D11Coeff N q * perronVert (x i / (q.1 + q.2 : ℕ)) c T := by
  have hbridge : ∀ s : ℂ, D11 N s * (∑ i ∈ K, w i * perronNum (x i) s)
      = ∑ iq ∈ K.product (D11Idx N),
          (w iq.1 * D11Coeff N iq.2) *
            perronNum (x iq.1 / (iq.2.1 + iq.2.2 : ℕ)) s := by
    intro s
    rw [Finset.product_eq_sprod, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show D11 N s * (w i * perronNum (x i) s)
        = w i * (D11 N s * perronNum (x i) s) by ring]
    rw [D11_mul_perronNum N (x i) (hx i hi) s, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  have hint : (∫ t : ℝ in (-T)..T,
        D11 N (c + t * I) * (∑ i ∈ K, w i * perronNum (x i) (c + t * I)) / (c + t * I))
      = ∫ t : ℝ in (-T)..T,
        (∑ iq ∈ K.product (D11Idx N),
            (w iq.1 * D11Coeff N iq.2) *
              perronNum (x iq.1 / (iq.2.1 + iq.2.2 : ℕ)) (c + t * I)) / (c + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hbridge]
  rw [hint]
  rw [perronVert_sum (K.product (D11Idx N))
    (fun iq => w iq.1 * D11Coeff N iq.2)
    (fun iq => x iq.1 / (iq.2.1 + iq.2.2 : ℕ)) hc T]
  rw [Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  ring

/-- The index set of the half-integer difference kernel: integers `k` in the support of `Φ`
together with the two shifts `±1/2`. -/
abbrev phiHalfIdx (N : ℕ) : Finset (ℤ × Bool) :=
  (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (Finset.univ : Finset Bool)

/-- The base `N + k ± 1/2` of the half-integer difference kernel (`true` = plus `1/2`). -/
noncomputable def phiHalfBase (N : ℕ) (p : ℤ × Bool) : ℝ :=
  (N : ℝ) + (p.1 : ℝ) + (if p.2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))

/-- The weight `±κ(k)` of the half-integer difference kernel (`true` = plus). -/
noncomputable def phiHalfWeight (N : ℕ) (p : ℤ × Bool) : ℂ :=
  if p.2 then (kappa N p.1 : ℂ) else -((kappa N p.1 : ℂ))

/-- The half-integer bases are positive: `N + k − 1/2 ≥ 3/2`. -/
lemma phiHalfBase_pos (N : ℕ) (p : ℤ × Bool) (hp : p ∈ phiHalfIdx N) : 0 < phiHalfBase N p := by
  have hk : p.1 ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) := (Finset.mem_product.mp hp).1
  have h1 : (2 : ℤ) - (N : ℤ) ≤ p.1 := (Finset.mem_Icc.mp hk).1
  have h2 : (2 : ℝ) ≤ (N : ℝ) + (p.1 : ℝ) := by
    have : (2 : ℤ) ≤ (N : ℤ) + p.1 := by omega
    exact_mod_cast this
  unfold phiHalfBase
  split <;> linarith

/-- **Half-integer difference kernel: the truncated Perron representation of the weighted `D11`
spectral sum.**  This is the rigorous form of paper §15.3 Step 1: the `y = 1` endpoint of the
Perron indicator is avoided by differencing the two half-integer shifts, so that the indicator
limit picks out exactly `m+n = N+k`. -/
theorem D11_phiHalf_perronVert_sum (N : ℕ) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    I • ∫ t : ℝ in (-T)..T,
        D11 N (c + t * I) *
          (∑ p ∈ phiHalfIdx N, phiHalfWeight N p * perronNum (phiHalfBase N p) (c + t * I))
          / (c + t * I)
      = ∑ p ∈ phiHalfIdx N, phiHalfWeight N p * ∑ q ∈ D11Idx N,
          D11Coeff N q * perronVert (phiHalfBase N p / (q.1 + q.2 : ℕ)) c T :=
  D11_kernel_perronVert_sum N (phiHalfIdx N) (phiHalfBase N) (phiHalfWeight N)
    (fun p hp => phiHalfBase_pos N p hp) hc T


/-- Split a sum over the half-integer index set into its two shifts (`true` = `+1/2`). -/
lemma phiHalfIdx_sum_pair {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℤ × Bool → M) :
    (∑ p ∈ phiHalfIdx N, f p)
      = (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), f (k, true))
        + (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), f (k, false)) := by
  rw [phiHalfIdx, Finset.product_eq_sprod, Finset.sum_product]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_add_distrib]

/-- `perronNum x 1 = x` for `x > 0`. -/
lemma perronNum_one (x : ℝ) (hx : 0 < x) : perronNum x 1 = (x : ℂ) := by
  unfold perronNum
  rw [one_mul, Complex.ofReal_log hx.le, Complex.exp_log (by exact_mod_cast hx.ne')]

/-- `perronNum x 2 = x^2` for `x > 0`. -/
lemma perronNum_two (x : ℝ) (hx : 0 < x) : perronNum x 2 = (x : ℂ) ^ 2 := by
  unfold perronNum
  rw [show (2 : ℂ) * (Real.log x : ℂ) = (Real.log x : ℂ) + (Real.log x : ℂ) by ring,
    Complex.exp_add, Complex.ofReal_log hx.le, Complex.exp_log (by exact_mod_cast hx.ne')]
  ring

/-- `Φ(1) = Σ_k κ(k)`: the zeroth moment of the inversion kernel. -/
lemma residuePhi_one_eq_kappa_sum (N : ℕ) :
    residuePhi N 1 = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N k : ℂ) := by
  unfold residuePhi
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (1 : ℂ) - 1 = 0 by ring, Complex.cpow_zero, mul_one]

/-- `Φ(2) = Σ_k κ(k)(N+k)`: the first moment of the inversion kernel. -/
lemma residuePhi_two_eq_kappa_sum (N : ℕ) :
    residuePhi N 2
      = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N k : ℂ) * ((N : ℂ) + (k : ℂ)) := by
  unfold residuePhi
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (2 : ℂ) - 1 = 1 by ring, Complex.cpow_one]

/-- The **half-integer difference kernel** `K(s)` of paper §15.3 Step 1:
`K(s) = Σ_k κ(k)·((N+k+1/2)^s − (N+k−1/2)^s)/s`.  The two half-integer shifts avoid the `y = 1`
endpoint of the Perron indicator, so the indicator limit picks out exactly `m+n = N+k`; at the two
poles, `K(1) = Φ(1)` and `K(2) = Φ(2)` (the finite-truncation data of Step 3). -/
noncomputable def phiHalfKernel (N : ℕ) (s : ℂ) : ℂ :=
  (∑ p ∈ phiHalfIdx N, phiHalfWeight N p * perronNum (phiHalfBase N p) s) / s

/-- Membership of the two shifts in the half-integer index set. -/
lemma phiHalfIdx_mem_true (N : ℕ) (k : ℤ)
    (hk : k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) : (k, true) ∈ phiHalfIdx N := by
  rw [phiHalfIdx, Finset.product_eq_sprod, Finset.mem_product]
  exact ⟨hk, Finset.mem_univ _⟩

/-- Membership of the two shifts in the half-integer index set. -/
lemma phiHalfIdx_mem_false (N : ℕ) (k : ℤ)
    (hk : k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) : (k, false) ∈ phiHalfIdx N := by
  rw [phiHalfIdx, Finset.product_eq_sprod, Finset.mem_product]
  exact ⟨hk, Finset.mem_univ _⟩

/-- **Kernel value at the mean pole `s = 1`**: `K(1) = Φ(1) = Σ_k κ(k)`. -/
lemma phiHalfKernel_one (N : ℕ) : phiHalfKernel N 1 = residuePhi N 1 := by
  rw [phiHalfKernel, div_one, residuePhi_one_eq_kappa_sum,
    phiHalfIdx_sum_pair N (fun p => phiHalfWeight N p * perronNum (phiHalfBase N p) 1)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hx : 0 < phiHalfBase N (k, true) := phiHalfBase_pos N _ (phiHalfIdx_mem_true N k hk)
  have hy : 0 < phiHalfBase N (k, false) := phiHalfBase_pos N _ (phiHalfIdx_mem_false N k hk)
  rw [perronNum_one _ hx, perronNum_one _ hy]
  simp only [phiHalfWeight, phiHalfBase]
  push_cast
  ring

/-- **Kernel value at the pole `s = 2`**: `K(2) = Φ(2) = Σ_k κ(k)(N+k)`. -/
lemma phiHalfKernel_two (N : ℕ) : phiHalfKernel N 2 = residuePhi N 2 := by
  rw [phiHalfKernel, residuePhi_two_eq_kappa_sum,
    phiHalfIdx_sum_pair N (fun p => phiHalfWeight N p * perronNum (phiHalfBase N p) 2)]
  rw [← Finset.sum_add_distrib]
  rw [div_eq_mul_inv, show ((2 : ℂ))⁻¹ = 1 / 2 by norm_num, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hx : 0 < phiHalfBase N (k, true) := phiHalfBase_pos N _ (phiHalfIdx_mem_true N k hk)
  have hy : 0 < phiHalfBase N (k, false) := phiHalfBase_pos N _ (phiHalfIdx_mem_false N k hk)
  rw [perronNum_two _ hx, perronNum_two _ hy]
  simp only [phiHalfWeight, phiHalfBase]
  push_cast
  ring


/-- **Half-integer kernel form of the truncated Perron representation**: the vertical integral of
`D11·K` is the kernel-weighted sum of coefficient-level Perron sums. -/
theorem D11_phiHalfKernel_perronVert_sum (N : ℕ) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    I • ∫ t : ℝ in (-T)..T, D11 N (c + t * I) * phiHalfKernel N (c + t * I)
      = ∑ p ∈ phiHalfIdx N, phiHalfWeight N p * ∑ q ∈ D11Idx N,
          D11Coeff N q * perronVert (phiHalfBase N p / (q.1 + q.2 : ℕ)) c T := by
  have hfun : (fun t : ℝ => D11 N (c + t * I) * phiHalfKernel N (c + t * I))
      = (fun t : ℝ => D11 N (c + t * I) *
          (∑ p ∈ phiHalfIdx N, phiHalfWeight N p * perronNum (phiHalfBase N p) (c + t * I))
          / (c + t * I)) := by
    funext t
    rw [phiHalfKernel, mul_div_assoc]
  rw [hfun]
  exact D11_phiHalf_perronVert_sum N hc T


/-- Diagonal `D11` coefficient sum: `c(M) = Σ_{m+n=M} Λ₁(m)ρ_n` (the coefficient `c_M^{(1,1)}`). -/
noncomputable def D11Diag (N M : ℕ) : ℂ :=
  ∑ q ∈ D11Idx N, if q.1 + q.2 = M then D11Coeff N q else 0

/-- Cumulative `D11` coefficient sum: `C(M) = Σ_{m+n<M} Λ₁(m)ρ_n`. -/
noncomputable def D11Cum (N M : ℕ) : ℂ :=
  ∑ q ∈ D11Idx N, if q.1 + q.2 < M then D11Coeff N q else 0

/-- Diagonal sums are differences of consecutive cumulative sums. -/
lemma D11Diag_eq_sub (N M : ℕ) : D11Diag N M = D11Cum N (M + 1) - D11Cum N M := by
  unfold D11Diag D11Cum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : q.1 + q.2 = M
  · have hlt : q.1 + q.2 < M + 1 := by omega
    simp [h]
  · by_cases hlt : q.1 + q.2 < M
    · have hlt' : q.1 + q.2 < M + 1 := by omega
      simp [h, hlt, hlt']
    · have hlt' : ¬ q.1 + q.2 < M + 1 := by omega
      simp [h, hlt, hlt']

/-- Half-integer form of the cumulative sum:
`C(M) = Σ_q c_q·[1 < (M−1/2)/(m+n)]` — the non-endpoint form used by the Perron inversion. -/
lemma D11Cum_eq_half (N M : ℕ) (hM : 1 ≤ M) :
    D11Cum N M = ∑ q ∈ D11Idx N,
      D11Coeff N q *
        (if (1 : ℝ) < ((M : ℝ) - 1 / 2) / ((q.1 + q.2 : ℕ) : ℝ) then 1 else 0) := by
  unfold D11Cum
  apply Finset.sum_congr rfl
  intro q hq
  have hpos : (0 : ℝ) < ((q.1 + q.2 : ℕ) : ℝ) := D11_index_pos N q hq
  have hcond : (1 : ℝ) < ((M : ℝ) - 1 / 2) / ((q.1 + q.2 : ℕ) : ℝ) ↔ q.1 + q.2 < M := by
    rw [one_lt_div hpos]
    constructor
    · intro h
      by_contra hge
      push Not at hge
      have hcast : (M : ℝ) ≤ ((q.1 + q.2 : ℕ) : ℝ) := by exact_mod_cast hge
      linarith
    · intro h
      have hle : q.1 + q.2 ≤ M - 1 := by omega
      have hcastM : (M : ℝ) - 1 = ((M - 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_sub hM]
      have hcast : ((q.1 + q.2 : ℕ) : ℝ) ≤ (M : ℝ) - 1 := by
        rw [hcastM]; exact_mod_cast hle
      linarith
  by_cases h : q.1 + q.2 < M
  · rw [if_pos (hcond.mpr h), if_pos h]; ring
  · rw [if_neg (fun hc => h (hcond.mp hc)), if_neg h]; ring

/-- The `+1/2` shift base. -/
lemma phiHalfBase_true (N : ℕ) (k : ℤ) :
    phiHalfBase N (k, true) = (N : ℝ) + (k : ℝ) + 1 / 2 := by
  simp [phiHalfBase]

/-- The `−1/2` shift base. -/
lemma phiHalfBase_false (N : ℕ) (k : ℤ) :
    phiHalfBase N (k, false) = (N : ℝ) + (k : ℝ) - 1 / 2 := by
  simp [phiHalfBase]
  ring

/-- The two half-integer shifts adjacent to `N+k` pick out exactly the diagonal `D11` coefficient
`c_{N+k}`: `κ·(C(N+k+1) − C(N+k)) = κ·c_{N+k}`. -/
lemma D11_half_pair_eq_diag (N : ℕ) (k : ℤ)
    (hk : k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) :
    (kappa N k : ℂ) *
        (∑ q ∈ D11Idx N, D11Coeff N q *
          (if (1 : ℝ) < phiHalfBase N (k, true) / ((q.1 + q.2 : ℕ) : ℝ) then 1 else 0))
      - (kappa N k : ℂ) *
        (∑ q ∈ D11Idx N, D11Coeff N q *
          (if (1 : ℝ) < phiHalfBase N (k, false) / ((q.1 + q.2 : ℕ) : ℝ) then 1 else 0))
      = (kappa N k : ℂ) * D11Diag N (((N : ℤ) + k).toNat) := by
  have hnonneg : (0 : ℤ) ≤ (N : ℤ) + k := by
    have h1 : (2 : ℤ) - (N : ℤ) ≤ k := (Finset.mem_Icc.mp hk).1
    omega
  have hto : ((((N : ℤ) + k).toNat : ℕ) : ℤ) = (N : ℤ) + k := Int.toNat_of_nonneg hnonneg
  have htoR : ((((N : ℤ) + k).toNat : ℕ) : ℝ) = (N : ℝ) + (k : ℝ) := by
    calc (((((N : ℤ) + k).toNat : ℕ)) : ℝ) = ((((N : ℤ) + k).toNat : ℤ) : ℝ) := by push_cast; ring
      _ = (((N : ℤ) + k : ℤ) : ℝ) := by rw [hto]
      _ = (N : ℝ) + (k : ℝ) := by push_cast; ring
  have hM1 : 1 ≤ ((N : ℤ) + k).toNat := by
    have h1 : (1 : ℤ) ≤ (N : ℤ) + k := by
      have h0 : (2 : ℤ) - (N : ℤ) ≤ k := (Finset.mem_Icc.mp hk).1
      omega
    omega
  have hbaseT : phiHalfBase N (k, true)
      = ((((N : ℤ) + k).toNat : ℕ) : ℝ) + 1 - 1 / 2 := by
    rw [phiHalfBase_true, htoR]; ring
  have hbaseF : phiHalfBase N (k, false)
      = ((((N : ℤ) + k).toNat : ℕ) : ℝ) - 1 / 2 := by
    rw [phiHalfBase_false, htoR]
  have hplus : (∑ q ∈ D11Idx N, D11Coeff N q *
        (if (1 : ℝ) < phiHalfBase N (k, true) / ((q.1 + q.2 : ℕ) : ℝ) then 1 else 0))
      = D11Cum N ((((N : ℤ) + k).toNat) + 1) := by
    rw [hbaseT]
    rw [show (((((N : ℤ) + k).toNat : ℕ) : ℝ) + 1 - 1 / 2)
        = ((((((N : ℤ) + k).toNat) + 1 : ℕ) : ℝ) - 1 / 2) by push_cast; ring]
    rw [← D11Cum_eq_half N ((((N : ℤ) + k).toNat) + 1) (by omega)]
  have hminus : (∑ q ∈ D11Idx N, D11Coeff N q *
        (if (1 : ℝ) < phiHalfBase N (k, false) / ((q.1 + q.2 : ℕ) : ℝ) then 1 else 0))
      = D11Cum N ((((N : ℤ) + k).toNat)) := by
    rw [hbaseF, ← D11Cum_eq_half N ((((N : ℤ) + k).toNat)) hM1]
  have hdiag := D11Diag_eq_sub N (((N : ℤ) + k).toNat)
  rw [hplus, hminus, hdiag]
  ring

/-- **Half-integer indicator identity for §15.3 Step 1**: the weighted indicator sum produced by the
half-integer difference kernel equals the `κ`-weighted diagonal coefficient sum `Σ_k κ(k)c_{N+k}`
(the spectral sum of `V^{(1,1)}`). -/
theorem D11_phiHalf_indicator_eq (N : ℕ) :
    (∑ p ∈ phiHalfIdx N, phiHalfWeight N p *
      ∑ q ∈ D11Idx N, D11Coeff N q *
        (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0))
      = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N k : ℂ) * D11Diag N (((N : ℤ) + k).toNat) := by
  rw [phiHalfIdx_sum_pair N (fun p =>
    phiHalfWeight N p * ∑ q ∈ D11Idx N, D11Coeff N q *
      (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hpair := D11_half_pair_eq_diag N k hk
  have hw : phiHalfWeight N (k, true) = (kappa N k : ℂ) := by
    simp [phiHalfWeight]
  have hw' : phiHalfWeight N (k, false) = -((kappa N k : ℂ)) := by
    simp [phiHalfWeight]
  rw [hw, hw', neg_mul]
  simpa [sub_eq_add_neg] using hpair


/-- The half-integer kernel base is never an integer: `N+k ± 1/2` is a half-integer. -/
lemma phiHalfBase_not_int (N : ℕ) (p : ℤ × Bool) (S : ℕ) :
    phiHalfBase N p ≠ (S : ℝ) := by
  rcases p with ⟨k, b⟩
  intro h
  cases b
  · rw [phiHalfBase_false] at h
    have h2 : (2 : ℝ) * (S : ℝ) = 2 * ((N : ℝ) + (k : ℝ)) - 1 := by
      linarith [h]
    have h2i : (2 : ℤ) * (S : ℤ) = 2 * ((N : ℤ) + k) - 1 := by exact_mod_cast h2
    omega
  · rw [phiHalfBase_true] at h
    have h2 : (2 : ℝ) * (S : ℝ) = 2 * ((N : ℝ) + (k : ℝ)) + 1 := by
      linarith [h]
    have h2i : (2 : ℤ) * (S : ℤ) = 2 * ((N : ℤ) + k) + 1 := by exact_mod_cast h2
    omega

/-- The Perron argument `x/(m+n)` of the half-integer kernel is never `1`. -/
lemma phiHalfBase_div_ne_one (N : ℕ) (p : ℤ × Bool) (q : ℕ × ℕ) (hq : q ∈ D11Idx N) :
    phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) ≠ 1 := by
  intro h
  have hpos : (0 : ℝ) < ((q.1 + q.2 : ℕ) : ℝ) := D11_index_pos N q hq
  have hx : phiHalfBase N p = ((q.1 + q.2 : ℕ) : ℝ) := by
    rw [div_eq_one_iff_eq hpos.ne'] at h
    linarith [h]
  exact phiHalfBase_not_int N p (q.1 + q.2) hx

/-- The Perron argument `x/(m+n)` of the half-integer kernel is positive. -/
lemma phiHalfBase_div_pos (N : ℕ) (p : ℤ × Bool) (q : ℕ × ℕ) (hp : p ∈ phiHalfIdx N)
    (hq : q ∈ D11Idx N) : 0 < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) :=
  div_pos (phiHalfBase_pos N p hp) (D11_index_pos N q hq)

/-- **Quantitative Step-1 bound for `V^{(1,1)}`** (paper §15.3 Step 1, truncated Perron form):
the half-integer-kernel contour integral of `D₁₁` differs from the `κ`-weighted diagonal coefficient
sum `Σ_k κ(k)c_{N+k}` by at most the explicit `O(y^c/(T|log y|))` Perron truncation error. -/
theorem D11_phiHalf_approx (N : ℕ) {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖I • (∫ t : ℝ in (-T)..T, D11 N (c + t * I) * phiHalfKernel N (c + t * I))
      - (2 * π * I : ℂ) * ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
          (kappa N k : ℂ) * D11Diag N (((N : ℤ) + k).toNat)‖
      ≤ ∑ p ∈ phiHalfIdx N, ∑ q ∈ D11Idx N,
          ‖phiHalfWeight N p‖ * ‖D11Coeff N q‖ *
            (2 * (Real.exp (c * Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))) /
              |Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))| / T)) := by
  have hq0 : ∀ p ∈ phiHalfIdx N, ∀ q ∈ D11Idx N,
      phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) ≠ 1 :=
    fun p _ q hq => phiHalfBase_div_ne_one N p q hq
  have hqpos : ∀ p ∈ phiHalfIdx N, ∀ q ∈ D11Idx N,
      0 < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) :=
    fun p hp q hq => phiHalfBase_div_pos N p q hp hq
  have hpoint : ∀ p ∈ phiHalfIdx N, ∀ q ∈ D11Idx N,
      ‖perronVert (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ)) c T
        - (2 * π * I : ℂ) *
          (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0)‖
        ≤ 2 * (Real.exp (c * Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))) /
            |Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))| / T) :=
    fun p hp q hq =>
      perronVert_truncation_unified _ (hqpos p hp q hq) (hq0 p hp q hq) hc hT
  rw [D11_phiHalfKernel_perronVert_sum N (ne_of_gt hc) T, ← D11_phiHalf_indicator_eq N]
  have hsplit : (∑ p ∈ phiHalfIdx N, phiHalfWeight N p *
        ∑ q ∈ D11Idx N, D11Coeff N q *
          perronVert (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ)) c T)
      - (2 * π * I : ℂ) * (∑ p ∈ phiHalfIdx N, phiHalfWeight N p *
        ∑ q ∈ D11Idx N, D11Coeff N q *
          (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0))
      = ∑ p ∈ phiHalfIdx N, phiHalfWeight N p *
          ((∑ q ∈ D11Idx N, D11Coeff N q *
              perronVert (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ)) c T)
            - (2 * π * I : ℂ) * (∑ q ∈ D11Idx N, D11Coeff N q *
              (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  rw [hsplit]
  have hpair : ∀ p ∈ phiHalfIdx N,
      ‖(∑ q ∈ D11Idx N, D11Coeff N q *
          perronVert (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ)) c T)
        - (2 * π * I : ℂ) * (∑ q ∈ D11Idx N, D11Coeff N q *
          (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0))‖
      ≤ ∑ q ∈ D11Idx N, ‖D11Coeff N q‖ *
          (2 * (Real.exp (c * Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))) /
            |Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))| / T)) := by
    intro p hp
    have hEq : (∑ q ∈ D11Idx N, D11Coeff N q *
          perronVert (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ)) c T)
        - (2 * π * I : ℂ) * (∑ q ∈ D11Idx N, D11Coeff N q *
          (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0))
        = ∑ q ∈ D11Idx N, D11Coeff N q *
          (perronVert (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ)) c T
            - (2 * π * I : ℂ) *
              (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    rw [hEq]
    calc ‖∑ q ∈ D11Idx N, D11Coeff N q *
          (perronVert (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ)) c T
            - (2 * π * I : ℂ) *
              (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0))‖
        ≤ ∑ q ∈ D11Idx N, ‖D11Coeff N q *
            (perronVert (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ)) c T
              - (2 * π * I : ℂ) *
                (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0))‖ :=
          norm_sum_le _ _
      _ = ∑ q ∈ D11Idx N, ‖D11Coeff N q‖ *
            ‖perronVert (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ)) c T
              - (2 * π * I : ℂ) *
                (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0)‖ := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [norm_mul]
      _ ≤ ∑ q ∈ D11Idx N, ‖D11Coeff N q‖ *
            (2 * (Real.exp (c * Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))) /
              |Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))| / T)) := by
          apply Finset.sum_le_sum
          intro q hq
          exact mul_le_mul_of_nonneg_left (hpoint p hp q hq) (norm_nonneg _)
  calc ‖∑ p ∈ phiHalfIdx N, phiHalfWeight N p *
        ((∑ q ∈ D11Idx N, D11Coeff N q *
            perronVert (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ)) c T)
          - (2 * π * I : ℂ) * (∑ q ∈ D11Idx N, D11Coeff N q *
            (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0)))‖
      ≤ ∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p *
          ((∑ q ∈ D11Idx N, D11Coeff N q *
              perronVert (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ)) c T)
            - (2 * π * I : ℂ) * (∑ q ∈ D11Idx N, D11Coeff N q *
              (if (1 : ℝ) < phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ) then (1 : ℂ) else 0)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ *
          ∑ q ∈ D11Idx N, ‖D11Coeff N q‖ *
            (2 * (Real.exp (c * Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))) /
              |Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))| / T)) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hpair p hp) (norm_nonneg _)
    _ = ∑ p ∈ phiHalfIdx N, ∑ q ∈ D11Idx N,
          ‖phiHalfWeight N p‖ * ‖D11Coeff N q‖ *
            (2 * (Real.exp (c * Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))) /
              |Real.log (phiHalfBase N p / ((q.1 + q.2 : ℕ) : ℝ))| / T)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        ring


/-- `D11Diag` as a nested sum. -/
lemma D11Diag_eq_nested_sum (N M : ℕ) :
    D11Diag N M = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      (if m + n = M then D11Coeff N (m, n) else 0) := by
  unfold D11Diag
  exact Finset.sum_product (Finset.Icc 1 N) (Finset.Icc 1 N)
    (fun p : ℕ × ℕ => if p.1 + p.2 = M then D11Coeff N p else 0)

/-- The inner sum of the diagonal: a single endpoint term. -/
lemma D11_inner_sum_ite (N M m : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, (if m + n = M then f n else (0 : ℂ)))
      = if 1 ≤ M - m ∧ M - m ≤ N then f (M - m) else 0 := by
  have hterm : ∀ n : ℕ, 1 ≤ n →
      (if m + n = M then f n else (0 : ℂ)) = (if n = M - m then f n else 0) := by
    intro n hn1
    by_cases hn : m + n = M
    · have hmle : m ≤ M := by
        rw [← hn]; exact Nat.le_add_right m n
      have hsum : m + (M - m) = M := Nat.add_sub_of_le hmle
      have hnm : n = M - m := by
        have h' : n + m = M := by rw [Nat.add_comm]; exact hn
        exact Nat.eq_sub_of_add_eq h'
      rw [if_pos hn, if_pos hnm]
    · have hnm : n ≠ M - m := by
        intro he
        have hmle : m ≤ M := by omega
        have hsum : m + (M - m) = M := Nat.add_sub_of_le hmle
        apply hn
        rw [he, hsum]
      rw [if_neg hn, if_neg hnm]
  have hsum_eq : ∀ n ∈ Finset.Icc 1 N,
      (if m + n = M then f n else (0 : ℂ)) = (if n = M - m then f n else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact hterm n hn.1
  rw [Finset.sum_congr rfl hsum_eq, Finset.sum_ite_eq']
  by_cases h : M - m ∈ Finset.Icc 1 N
  · rw [if_pos h, if_pos (Finset.mem_Icc.mp h)]
  · rw [if_neg h]
    have hc : ¬ (1 ≤ M - m ∧ M - m ≤ N) := fun hc => h (Finset.mem_Icc.mpr hc)
    rw [if_neg hc]

/-- `D11Diag` as a single sum over the first index. -/
lemma D11Diag_eq_single_sum (N M : ℕ) :
    D11Diag N M = ∑ m ∈ Finset.Icc 1 N,
      (if 1 ≤ M - m ∧ M - m ≤ N then D11Coeff N (m, M - m) else 0) := by
  rw [D11Diag_eq_nested_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact D11_inner_sum_ite N M m (fun n => D11Coeff N (m, n))

/-- `rhoWeight` vanishes on non-primes. -/
lemma rhoWeight_zero_of_not_prime (N n : ℕ) (h : ¬ n.Prime) : rhoWeight N n = 0 := by
  unfold rhoWeight
  simp [h]

/-- **Coefficient match**: the spectral convolution coefficient `c_{M-N}^{(1,1)}` is the diagonal
`D11` coefficient sum at `M` (the `D11` analogue of `rConv_eq_convDiag`). -/
lemma rConvV11_eq_D11Diag (N M : ℕ) :
    rConvV11 N ((M : ℤ) - (N : ℤ)) = D11Diag N M := by
  unfold rConvV11
  rw [show ((N : ℤ) + ((M : ℤ) - (N : ℤ))).toNat = M from by
    rw [show (N : ℤ) + ((M : ℤ) - (N : ℤ)) = (M : ℤ) by ring]; simp]
  rw [D11Diag_eq_single_sum, ← Finset.sum_filter]
  change (∑ m ∈ (Finset.range (N + 1)).filter (fun m : ℕ => m ≤ M ∧ M - m ≤ N),
      (vaughanLambda1 N m : ℂ) *
        (if Nat.Prime (M - m) then (weight N (M - m) : ℂ) else 0))
    = ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => 1 ≤ M - m ∧ M - m ≤ N),
        D11Coeff N (m, M - m)
  have hstep1 : (∑ m ∈ (Finset.range (N + 1)).filter (fun m : ℕ =>
          m ≤ M ∧ M - m ≤ N ∧ 1 ≤ m ∧ 1 ≤ M - m ∧ (M - m).Prime),
          (vaughanLambda1 N m : ℂ) *
            (if Nat.Prime (M - m) then (weight N (M - m) : ℂ) else 0))
      = ∑ m ∈ (Finset.range (N + 1)).filter (fun m : ℕ => m ≤ M ∧ M - m ≤ N),
          (vaughanLambda1 N m : ℂ) *
            (if Nat.Prime (M - m) then (weight N (M - m) : ℂ) else 0) := by
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      obtain ⟨hrm, hmm, hmN, -, -, -⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hrm, hmm, hmN⟩
    · intro m hmA hmT
      obtain ⟨hrm, hmm, hmN⟩ := Finset.mem_filter.mp hmA
      rw [Finset.mem_range] at hrm
      by_cases hm0 : m = 0
      · rw [hm0, vaughanLambda1_zero]; simp
      have hm1 : 1 ≤ m := by omega
      by_cases hM0 : M - m = 0
      · have hnp : ¬ Nat.Prime (M - m) := by rw [hM0]; exact Nat.not_prime_zero
        rw [if_neg hnp, mul_zero]
      · have hMm1 : 1 ≤ M - m := by omega
        have hnp : ¬ Nat.Prime (M - m) := by
          intro hc
          refine hmT (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrm, hmm, hmN, hm1, hMm1, hc⟩)
        rw [if_neg hnp, mul_zero]
  have hstep2 : (∑ m ∈ (Finset.range (N + 1)).filter (fun m : ℕ =>
          m ≤ M ∧ M - m ≤ N ∧ 1 ≤ m ∧ 1 ≤ M - m ∧ (M - m).Prime),
          (vaughanLambda1 N m : ℂ) *
            (if Nat.Prime (M - m) then (weight N (M - m) : ℂ) else 0))
      = ∑ m ∈ (Finset.range (N + 1)).filter (fun m : ℕ =>
          m ≤ M ∧ M - m ≤ N ∧ 1 ≤ m ∧ 1 ≤ M - m ∧ (M - m).Prime),
          D11Coeff N (m, M - m) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hprim : (M - m).Prime := (Finset.mem_filter.mp hm).2.2.2.2.2
    unfold D11Coeff rhoWeight
    rw [if_pos hprim]
  have hstep3 : (∑ m ∈ (Finset.range (N + 1)).filter (fun m : ℕ =>
          m ≤ M ∧ M - m ≤ N ∧ 1 ≤ m ∧ 1 ≤ M - m ∧ (M - m).Prime),
          D11Coeff N (m, M - m))
      = ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ => 1 ≤ M - m ∧ M - m ≤ N),
          D11Coeff N (m, M - m) := by
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      obtain ⟨hrm, hmm, hmN, hm1, hMm1, hprim⟩ := Finset.mem_filter.mp hm
      rw [Finset.mem_range] at hrm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩, hMm1, hmN⟩
    · intro m hmB hmT
      obtain ⟨hmIcc, hMm1, hmN⟩ := Finset.mem_filter.mp hmB
      rw [Finset.mem_Icc] at hmIcc
      have hnp : ¬ (M - m).Prime := by
        intro hc
        refine hmT (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hmN, hmIcc.1, hMm1, hc⟩⟩)
      unfold D11Coeff
      rw [rhoWeight_zero_of_not_prime N (M - m) hnp, mul_zero]
  exact (hstep1.symm).trans (hstep2.trans hstep3)
/-- Diagonal sums vanish for `M < 2` (every `D11` index has `m + n ≥ 2`). -/
lemma D11Diag_eq_zero_of_lt_two (N M : ℕ) (h : M < 2) : D11Diag N M = 0 := by
  unfold D11Diag
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.mem_product.mp hp
  have h1 := (Finset.mem_Icc.mp hp'.1).1
  have h2 := (Finset.mem_Icc.mp hp'.2).1
  have hne : p.1 + p.2 ≠ M := by omega
  simp [hne]


/-- The difference quotient `s ↦ (y^s − 1)/s` is entire (removable singularity at `0`):
`dslope (perronNum y) 0` is complex differentiable everywhere. -/
lemma differentiable_dslope_perronNum (y : ℝ) :
    Differentiable ℂ (dslope (perronNum y) 0) := by
  have h := (Complex.differentiableOn_dslope (f := perronNum y) (s := Set.univ) (c := 0)
    (by simp : (Set.univ : Set ℂ) ∈ 𝓝 (0 : ℂ))).mpr
    (differentiable_perronNum y).differentiableOn
  exact differentiableOn_univ.mp h

/-- The **entire regularization** of the half-integer difference kernel:
`K̃(s) = Σ_p w_p·(y_p^s − 1)/s`, where the `1/s` poles cancel because `Σ_p w_p = 0`. -/
noncomputable def phiHalfKernelE (N : ℕ) (s : ℂ) : ℂ :=
  ∑ p ∈ phiHalfIdx N, phiHalfWeight N p * dslope (perronNum (phiHalfBase N p)) 0 s

/-- `K̃` is entire. -/
lemma differentiable_phiHalfKernelE (N : ℕ) : Differentiable ℂ (phiHalfKernelE N) := by
  unfold phiHalfKernelE
  have hsum : Differentiable ℂ (∑ p ∈ phiHalfIdx N,
      fun s => phiHalfWeight N p * dslope (perronNum (phiHalfBase N p)) 0 s) := by
    exact Differentiable.sum (u := phiHalfIdx N)
      (A := fun p s => phiHalfWeight N p * dslope (perronNum (phiHalfBase N p)) 0 s)
      (fun p _ => (differentiable_dslope_perronNum (phiHalfBase N p)).const_mul (phiHalfWeight N p))
  have hfun : (∑ p ∈ phiHalfIdx N,
        fun s => phiHalfWeight N p * dslope (perronNum (phiHalfBase N p)) 0 s)
      = fun s => ∑ p ∈ phiHalfIdx N, phiHalfWeight N p * dslope (perronNum (phiHalfBase N p)) 0 s := by
    funext s
    rw [Finset.sum_apply]
  rw [← hfun]
  exact hsum

/-- The kernel weights sum to zero: `Σ_p w_p = Σ_k κ(k) − Σ_k κ(k) = 0`. -/
lemma phiHalfWeight_sum_zero (N : ℕ) : ∑ p ∈ phiHalfIdx N, phiHalfWeight N p = 0 := by
  rw [phiHalfIdx_sum_pair N (fun p => phiHalfWeight N p)]
  have h1 : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), phiHalfWeight N (k, true))
      = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N k : ℂ) := by
    apply Finset.sum_congr rfl
    intro k _
    simp [phiHalfWeight]
  have h2 : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), phiHalfWeight N (k, false))
      = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), -((kappa N k : ℂ)) := by
    apply Finset.sum_congr rfl
    intro k _
    simp [phiHalfWeight]
  rw [h1, h2, Finset.sum_neg_distrib]
  ring

/-- Away from the removable singularity, the regularized kernel agrees with `K(s) = Σ w y^s/s`. -/
lemma phiHalfKernelE_eq_phiHalfKernel (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    phiHalfKernelE N s = phiHalfKernel N s := by
  unfold phiHalfKernelE phiHalfKernel
  rw [Finset.sum_div]
  rw [show (∑ p ∈ phiHalfIdx N, phiHalfWeight N p * perronNum (phiHalfBase N p) s / s)
      = ∑ p ∈ phiHalfIdx N, (phiHalfWeight N p * dslope (perronNum (phiHalfBase N p)) 0 s
          + phiHalfWeight N p * (1 / s)) from by
    apply Finset.sum_congr rfl
    intro p _
    have h := perronKernel_eq_dslope_add_inv (phiHalfBase N p) hs
    unfold perronKernel at h
    rw [show phiHalfWeight N p * perronNum (phiHalfBase N p) s / s
        = phiHalfWeight N p * (perronNum (phiHalfBase N p) s / s) by ring, h]
    ring]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, phiHalfWeight_sum_zero, zero_mul, add_zero]

/-- **Kernel value at the pole `s = 1`**: `K̃(1) = Φ(1) = Σ_k κ(k)`. -/
lemma phiHalfKernelE_one (N : ℕ) : phiHalfKernelE N 1 = residuePhi N 1 := by
  rw [phiHalfKernelE_eq_phiHalfKernel N one_ne_zero, phiHalfKernel_one]

/-- **Kernel value at the pole `s = 2`**: `K̃(2) = Φ(2) = Σ_k κ(k)(N+k)`. -/
lemma phiHalfKernelE_two (N : ℕ) : phiHalfKernelE N 2 = residuePhi N 2 := by
  rw [phiHalfKernelE_eq_phiHalfKernel N two_ne_zero, phiHalfKernel_two]


/-- **Vertical/rectangle decomposition of the truncated contour integral** (pure algebra):
the vertical integral at `Re s = b` equals the rectangle boundary integral plus the two horizontal
edge integrals minus the vertical integral at `Re s = a`. -/
theorem vert_eq_rectBoundary (f : ℂ → ℂ) (a b T : ℝ) :
    I • (∫ t : ℝ in (-T)..T, f ((b : ℂ) + t * I))
      = rectBoundary f a b T
        + (∫ x : ℝ in a..b, f ((x : ℂ) + T * I))
        - (∫ x : ℝ in a..b, f ((x : ℂ) + (-T) * I))
        + I • (∫ t : ℝ in (-T)..T, f ((a : ℂ) + t * I)) := by
  simp only [rectBoundary, smul_eq_mul]
  ring

/-- **Rectangle residue identity for `tildeD11·K̃`** (paper §15.3 Step 3/4, residue side):
for a rectangle straddling the poles `s = 1` and `s = 2` (`a < 1 < 2 < b`), the boundary integral of
`tildeD11·K̃` equals `2πi` times the residue sum `−(1/L)·Φ(2) + c₃·Φ(1)`. -/
theorem rectBoundary_tildeD11_kernelE (N : ℕ) {a b T : ℝ}
    (ha : a < 1) (hb : 2 < b) (hT : 0 < T) :
    rectBoundary (fun s => tildeD11 N s * phiHalfKernelE N s) a b T
      = (2 * π * I : ℂ) *
          (-((1 : ℂ) / (logN N : ℂ)) * residuePhi N 2 + (constC3 : ℂ) * residuePhi N 1) := by
  have hK : Differentiable ℂ (phiHalfKernelE N) := differentiable_phiHalfKernelE N
  have hb2 : ∀ w : ℝ, IntervalIntegrable (fun x : ℝ =>
      phiHalfKernelE N ((x : ℂ) + (-T) * I) / (((x : ℂ) + (-T) * I) - (w : ℂ))) volume a b := by
    intro w
    apply Continuous.intervalIntegrable
    refine Continuous.div (hK.continuous.comp (by fun_prop)) (by fun_prop) ?_
    intro x h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have ht2 : ∀ w : ℝ, IntervalIntegrable (fun x : ℝ =>
      phiHalfKernelE N ((x : ℂ) + T * I) / (((x : ℂ) + T * I) - (w : ℂ))) volume a b := by
    intro w
    apply Continuous.intervalIntegrable
    refine Continuous.div (hK.continuous.comp (by fun_prop)) (by fun_prop) ?_
    intro x h
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hr2 : ∀ w : ℝ, w ≠ b → IntervalIntegrable (fun t : ℝ =>
      phiHalfKernelE N ((b : ℂ) + t * I) / (((b : ℂ) + t * I) - (w : ℂ))) volume (-T) T := by
    intro w hw
    apply Continuous.intervalIntegrable
    refine Continuous.div (hK.continuous.comp (by fun_prop)) (by fun_prop) ?_
    intro t h
    have hre := congrArg Complex.re h
    simp at hre
    exact hw (by linarith)
  have hl2 : ∀ w : ℝ, w ≠ a → IntervalIntegrable (fun t : ℝ =>
      phiHalfKernelE N ((a : ℂ) + t * I) / (((a : ℂ) + t * I) - (w : ℂ))) volume (-T) T := by
    intro w hw
    apply Continuous.intervalIntegrable
    refine Continuous.div (hK.continuous.comp (by fun_prop)) (by fun_prop) ?_
    intro t h
    have hre := congrArg Complex.re h
    simp at hre
    exact hw (by linarith)
  have hcong : rectBoundary (fun s => tildeD11 N s * phiHalfKernelE N s) a b T
      = rectBoundary (fun s => (-((1 : ℂ) / (logN N : ℂ))) * (phiHalfKernelE N s / (s - 2))
          + (constC3 : ℂ) * (phiHalfKernelE N s / (s - 1))) a b T := by
    apply rectBoundary_congr
    · intro x _
      have hs : ((x : ℂ) + (-T) * I) ≠ 2 := by
        intro h
        have him := congrArg Complex.im h
        simp at him
        linarith
      have hs1 : ((x : ℂ) + (-T) * I) ≠ 1 := by
        intro h
        have him := congrArg Complex.im h
        simp at him
        linarith
      unfold tildeD11
      field_simp
    · intro x _
      have hs : ((x : ℂ) + T * I) ≠ 2 := by
        intro h
        have him := congrArg Complex.im h
        simp at him
        linarith
      have hs1 : ((x : ℂ) + T * I) ≠ 1 := by
        intro h
        have him := congrArg Complex.im h
        simp at him
        linarith
      unfold tildeD11
      field_simp
    · intro t _
      have hs : ((b : ℂ) + t * I) ≠ 2 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      have hs1 : ((b : ℂ) + t * I) ≠ 1 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      unfold tildeD11
      field_simp
    · intro t _
      have hs : ((a : ℂ) + t * I) ≠ 2 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      have hs1 : ((a : ℂ) + t * I) ≠ 1 := by
        intro h
        have hre := congrArg Complex.re h
        simp at hre
        linarith
      unfold tildeD11
      field_simp
  have ha2 : a < (2 : ℂ).re := by simpa using (show a < (2 : ℝ) by linarith)
  have hb2' : (2 : ℂ).re < b := by simpa using (show (2 : ℝ) < b by linarith)
  have hT1' : -T < (2 : ℂ).im := by simpa using (show (-T : ℝ) < 0 by linarith)
  have hT2' : (2 : ℂ).im < T := by simpa using hT
  have ha1 : a < (1 : ℂ).re := by simpa using (show a < (1 : ℝ) by linarith)
  have hb1' : (1 : ℂ).re < b := by simpa using (show (1 : ℝ) < b by linarith)
  have hT1'' : -T < (1 : ℂ).im := by simpa using (show (-T : ℝ) < 0 by linarith)
  have hT2'' : (1 : ℂ).im < T := by simpa using hT
  have h2 := rectBoundary_div_sub_eq_two_pi_I_mul (f := phiHalfKernelE N) (w := 2)
    (a := a) (b := b) (T := T) ha2 hb2' hT1' hT2' hK
  have h1 := rectBoundary_div_sub_eq_two_pi_I_mul (f := phiHalfKernelE N) (w := 1)
    (a := a) (b := b) (T := T) ha1 hb1' hT1'' hT2'' hK
  rw [hcong]
  have hsm1 : (fun s : ℂ => (-((1 : ℂ) / (logN N : ℂ))) * (phiHalfKernelE N s / (s - 2)))
      = (fun s : ℂ => (-((1 : ℂ) / (logN N : ℂ))) • (phiHalfKernelE N s / (s - 2))) := by
    funext s
    rw [smul_eq_mul]
  have hsm2 : (fun s : ℂ => (constC3 : ℂ) * (phiHalfKernelE N s / (s - 1)))
      = (fun s : ℂ => (constC3 : ℂ) • (phiHalfKernelE N s / (s - 1))) := by
    funext s
    rw [smul_eq_mul]
  have hsum : (fun s : ℂ => (-((1 : ℂ) / (logN N : ℂ))) * (phiHalfKernelE N s / (s - 2))
        + (constC3 : ℂ) * (phiHalfKernelE N s / (s - 1)))
      = ((fun s : ℂ => (-((1 : ℂ) / (logN N : ℂ))) • (phiHalfKernelE N s / (s - 2)))
          + (fun s : ℂ => (constC3 : ℂ) • (phiHalfKernelE N s / (s - 1)))) := by
    funext s
    simp only [Pi.add_apply]
    rw [smul_eq_mul, smul_eq_mul]
  rw [hsum]
  rw [rectBoundary_add
    (fun s : ℂ => (-((1 : ℂ) / (logN N : ℂ))) • (phiHalfKernelE N s / (s - 2)))
    (fun s : ℂ => (constC3 : ℂ) • (phiHalfKernelE N s / (s - 1))) a b T
    ((hb2 2).const_mul (-((1 : ℂ) / (logN N : ℂ)))) ((ht2 2).const_mul (-((1 : ℂ) / (logN N : ℂ))))
    ((hr2 2 (by linarith : (2 : ℝ) ≠ b)).const_mul (-((1 : ℂ) / (logN N : ℂ))))
    ((hl2 2 (by linarith : (2 : ℝ) ≠ a)).const_mul (-((1 : ℂ) / (logN N : ℂ))))
    ((hb2 1).const_mul (constC3 : ℂ)) ((ht2 1).const_mul (constC3 : ℂ))
    ((hr2 1 (by linarith : (1 : ℝ) ≠ b)).const_mul (constC3 : ℂ))
    ((hl2 1 (by linarith : (1 : ℝ) ≠ a)).const_mul (constC3 : ℂ))]
  rw [rectBoundary_smul, rectBoundary_smul, h2, h1, phiHalfKernelE_two, phiHalfKernelE_one]
  simp only [smul_eq_mul]
  ring


/-- Every half-integer kernel base is at most `3N` (for `N ≥ 1`): `N+k+1/2 ≤ 2N+1/2 ≤ 3N`. -/
lemma phiHalfBase_le_three_mul (N : ℕ) (p : ℤ × Bool) (hp : p ∈ phiHalfIdx N) (hN : 1 ≤ N) :
    phiHalfBase N p ≤ 3 * (N : ℝ) := by
  have hk : p.1 ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) := (Finset.mem_product.mp hp).1
  have h2 : p.1 ≤ (N : ℤ) := (Finset.mem_Icc.mp hk).2
  have h2' : (p.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold phiHalfBase
  split <;> nlinarith

/-- Every half-integer kernel base is at least `3/2`: `N+k−1/2 ≥ 3/2`. -/
lemma one_le_phiHalfBase (N : ℕ) (p : ℤ × Bool) (hp : p ∈ phiHalfIdx N) :
    (1 : ℝ) ≤ phiHalfBase N p := by
  have hk : p.1 ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ) := (Finset.mem_product.mp hp).1
  have h1 : (2 : ℤ) - (N : ℤ) ≤ p.1 := (Finset.mem_Icc.mp hk).1
  have h2 : (2 : ℝ) ≤ (N : ℝ) + (p.1 : ℝ) := by
    have : (2 : ℤ) ≤ (N : ℤ) + p.1 := by omega
    exact_mod_cast this
  unfold phiHalfBase
  split <;> linarith

/-- The `κ`-sum over the `Icc` support is bounded by the `range` sum of `sum_kappa_le`. -/
lemma sum_abs_kappa_Icc_le (N : ℕ) (hM : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
      ≤ 1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
  refine le_trans ?_ (sum_kappa_le N hM)
  set s : Finset ℕ := (Finset.range (2 * N + 1)).filter (fun j : ℕ => 2 ≤ j) with hs
  have h1 : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k|)
      = ∑ j ∈ s, |kappa N (((j : ℤ) - (N : ℤ)))| := by
    refine Finset.sum_bij (fun k _ => (k + (N : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [hs, Finset.mem_filter, Finset.mem_range]
      have hnonneg : (0 : ℤ) ≤ k + (N : ℤ) := by omega
      have hcast : ((((k + (N : ℤ)).toNat : ℤ))) = k + (N : ℤ) := Int.toNat_of_nonneg hnonneg
      constructor
      · have h1' : (k + (N : ℤ)) ≤ 2 * (N : ℤ) := by omega
        have h2' : (((k + (N : ℤ)).toNat : ℤ)) < (2 * N + 1 : ℕ) := by omega
        exact_mod_cast h2'
      · have h2' : (2 : ℤ) ≤ k + (N : ℤ) := by omega
        exact (Int.le_toNat hnonneg).mpr h2'
    · intro k1 hk1 k2 hk2 h
      rw [Finset.mem_Icc] at hk1 hk2
      have h1' : (0 : ℤ) ≤ k1 + (N : ℤ) := by omega
      have h2' : (0 : ℤ) ≤ k2 + (N : ℤ) := by omega
      have c1 : ((((k1 + (N : ℤ)).toNat : ℤ))) = k1 + (N : ℤ) := Int.toNat_of_nonneg h1'
      have c2 : ((((k2 + (N : ℤ)).toNat : ℤ))) = k2 + (N : ℤ) := Int.toNat_of_nonneg h2'
      omega
    · intro j hj
      rw [hs, Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hjrange, hj2⟩ := hj
      refine ⟨(j : ℤ) - (N : ℤ), ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · have hkey : ((j : ℤ) - (N : ℤ)) + (N : ℤ) = (j : ℤ) := by ring
        show (((j : ℤ) - (N : ℤ)) + (N : ℤ)).toNat = j
        rw [hkey]
        simp
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hnonneg : (0 : ℤ) ≤ k + (N : ℤ) := by omega
      have hcast : ((((k + (N : ℤ)).toNat : ℤ))) = k + (N : ℤ) := Int.toNat_of_nonneg hnonneg
      show |kappa N k| = |kappa N (((((k + (N : ℤ)).toNat : ℤ)) - (N : ℤ)))|
      rw [hcast]; ring_nf
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro j hj
    exact (Finset.mem_filter.mp hj).1
  · intro j _ _; exact abs_nonneg _

/-- The norm-sum of the half-integer kernel weights: `Σ_p ‖w_p‖ ≤ 2·Σ_k |κ(k)|`. -/
lemma sum_norm_phiHalfWeight_le (N : ℕ) (hM : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖) ≤
      2 * (1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
  rw [phiHalfIdx_sum_pair N (fun p => ‖phiHalfWeight N p‖)]
  have h1 : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖phiHalfWeight N (k, true)‖)
      = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by
    apply Finset.sum_congr rfl
    intro k _
    simp [phiHalfWeight]
  have h2 : (∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ‖phiHalfWeight N (k, false)‖)
      = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), |kappa N k| := by
    apply Finset.sum_congr rfl
    intro k _
    simp [phiHalfWeight]
  rw [h1, h2]
  have h := sum_abs_kappa_Icc_le N hM
  linarith

/-- The entire kernel equals the `1/s`-form sum away from `0`: `K̃(s) = (Σ_p w_p y_p^s)/s`. -/
lemma phiHalfKernelE_eq_sum_div (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    phiHalfKernelE N s
      = (∑ p ∈ phiHalfIdx N, phiHalfWeight N p * perronNum (phiHalfBase N p) s) / s := by
  rw [phiHalfKernelE_eq_phiHalfKernel N hs]
  unfold phiHalfKernel
  rfl

/-- **Pointwise norm bound for the half-integer kernel**:
`‖K̃(s)‖ ≤ (Σ_p ‖w_p‖·y_p^{Re s})/‖s‖` for `s ≠ 0`. -/
lemma norm_phiHalfKernelE_le (N : ℕ) {s : ℂ} (hs : s ≠ 0) :
    ‖phiHalfKernelE N s‖ ≤
      (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (phiHalfBase N p) ^ (s.re)) / ‖s‖ := by
  rw [phiHalfKernelE_eq_sum_div N hs, norm_div]
  apply div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖∑ p ∈ phiHalfIdx N, phiHalfWeight N p * perronNum (phiHalfBase N p) s‖
      ≤ ∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p * perronNum (phiHalfBase N p) s‖ :=
        norm_sum_le _ _
    _ = ∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ *
          (phiHalfBase N p) ^ (s.re) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [norm_mul]
        congr 1
        rw [perronNum_eq_cpow (phiHalfBase N p) (phiHalfBase_pos N p hp) s,
          Complex.norm_cpow_eq_rpow_re_of_pos (phiHalfBase_pos N p hp)]


/-- Pointwise bound for the mean-pole model off its two poles. -/
lemma norm_tildeD11_le (N : ℕ) (hN : 1 < N) (s : ℂ) :
    ‖tildeD11 N s‖ ≤ (1 / logN N) / ‖s - 2‖ + |constC3| / ‖s - 1‖ := by
  have h1 : ‖-((1 : ℂ) / (logN N : ℂ)) / (s - 2)‖ = (1 / logN N) / ‖s - 2‖ := by
    rw [norm_div, norm_neg, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (logN_pos N hN)]
  have h2 : ‖(constC3 : ℂ) / (s - 1)‖ = |constC3| / ‖s - 1‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  calc ‖tildeD11 N s‖
      = ‖-((1 : ℂ) / (logN N : ℂ)) / (s - 2) + (constC3 : ℂ) / (s - 1)‖ := by
        unfold tildeD11
        rw [show -((1 : ℂ) / (logN N : ℂ)) / (s - 2) = -((1 : ℂ) / (logN N : ℂ) / (s - 2)) by ring]
    _ ≤ ‖-((1 : ℂ) / (logN N : ℂ)) / (s - 2)‖ + ‖(constC3 : ℂ) / (s - 1)‖ := norm_add_le _ _
    _ = (1 / logN N) / ‖s - 2‖ + |constC3| / ‖s - 1‖ := by rw [h1, h2]

/-- On a horizontal line `Im s = T` (`T > 0`) the mean-pole model is `O(1/T)`. -/
lemma norm_tildeD11_horizontal_le (N : ℕ) (x : ℝ) {T : ℝ} (hT : 0 < T) (hN : 2 ≤ N) (hL1 : 1 ≤ logN N) :
    ‖tildeD11 N (x + T * I)‖ ≤ (1 + |constC3|) / T := by
  have h2 : T ≤ ‖(x : ℂ) + T * I - 2‖ := by
    have h := Complex.abs_im_le_norm ((x : ℂ) + T * I - 2)
    rw [show ((x : ℂ) + T * I - 2).im = T by simp] at h
    rwa [abs_of_pos hT] at h
  have h1 : T ≤ ‖(x : ℂ) + T * I - 1‖ := by
    have h := Complex.abs_im_le_norm ((x : ℂ) + T * I - 1)
    rw [show ((x : ℂ) + T * I - 1).im = T by simp] at h
    rwa [abs_of_pos hT] at h
  have hLpos : 0 < logN N := by linarith
  have h := norm_tildeD11_le N (by omega) (x + T * I)
  have h1' : (1 / logN N) / ‖(x : ℂ) + T * I - 2‖ ≤ 1 / T := by
    rw [div_div]
    have hnorm : (0 : ℝ) ≤ ‖(x : ℂ) + T * I - 2‖ := norm_nonneg _
    have hprod : T ≤ logN N * ‖(x : ℂ) + T * I - 2‖ := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) hT hprod
  have h2' : |constC3| / ‖(x : ℂ) + T * I - 1‖ ≤ |constC3| / T := by
    exact div_le_div_of_nonneg_left (abs_nonneg _) hT h1
  calc ‖tildeD11 N (x + T * I)‖
      ≤ (1 / logN N) / ‖(x : ℂ) + T * I - 2‖ + |constC3| / ‖(x : ℂ) + T * I - 1‖ := h
    _ ≤ 1 / T + |constC3| / T := by linarith
    _ = (1 + |constC3|) / T := by ring

/-- On a horizontal line `Im s = T` (`T > 0`, `x ≤ 3`) the entire half-integer kernel is `O(1/T)`. -/
lemma norm_phiHalfKernelE_horizontal_le (N : ℕ) (x : ℝ) {T : ℝ} (hT : 0 < T) (hN : 1 ≤ N)
    (hx3 : x ≤ 3) :
    ‖phiHalfKernelE N (x + T * I)‖ ≤
      (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (3 * (N : ℝ)) ^ (3 : ℝ)) / T := by
  have hs0 : ((x : ℂ) + T * I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have hle := norm_phiHalfKernelE_le N hs0
  have hsum_le : (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (phiHalfBase N p) ^ ((x + T * I).re))
      ≤ ∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (3 * (N : ℝ)) ^ (3 : ℝ) := by
    apply Finset.sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hbase : phiHalfBase N p ≤ 3 * (N : ℝ) := phiHalfBase_le_three_mul N p hp hN
    have hbase1 : (1 : ℝ) ≤ phiHalfBase N p := one_le_phiHalfBase N p hp
    have h3N : (1 : ℝ) ≤ 3 * (N : ℝ) := by
      have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hxre : ((x : ℂ) + T * I).re = x := by simp
    rw [hxre]
    have h33 : (3 * (N : ℝ)) ^ (3 : ℝ) = 27 * (N : ℝ) ^ 3 := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      norm_num
    rw [h33]
    have hbig : (1 : ℝ) ≤ 27 * (N : ℝ) ^ 3 := by
      have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hcube : (1 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hN' 3
      nlinarith
    by_cases hx0 : x ≤ 0
    · calc (phiHalfBase N p) ^ x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase1 hx0
        _ ≤ 27 * (N : ℝ) ^ 3 := hbig
    · push Not at hx0
      calc (phiHalfBase N p) ^ x ≤ (3 * (N : ℝ)) ^ x :=
            Real.rpow_le_rpow (by linarith) hbase hx0.le
        _ ≤ (3 * (N : ℝ)) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le h3N hx3
        _ = 27 * (N : ℝ) ^ 3 := h33
  have hnorm : ‖(x : ℂ) + T * I‖ = Real.sqrt (x ^ 2 + T ^ 2) := by
    simpa using Complex.norm_add_mul_I x T
  have hTle : T ≤ ‖(x : ℂ) + T * I‖ := by
    rw [hnorm]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg x])
  refine hle.trans ?_
  calc (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (phiHalfBase N p) ^ ((x + T * I).re))
        / ‖(x : ℂ) + T * I‖
      ≤ (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (3 * (N : ℝ)) ^ (3 : ℝ)) / ‖(x : ℂ) + T * I‖ :=
        div_le_div_of_nonneg_right hsum_le (norm_nonneg _)
    _ ≤ (∑ p ∈ phiHalfIdx N, ‖phiHalfWeight N p‖ * (3 * (N : ℝ)) ^ (3 : ℝ)) / T :=
        div_le_div_of_nonneg_left
          (Finset.sum_nonneg (fun p _ => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _)))
          hT hTle


/-- The real `ρ`-sequence: `ρ_n = weight N n` on primes and `= 0` elsewhere. -/
noncomputable def rhoSeq (N n : ℕ) : ℝ := if n.Prime then weight N n else 0

/-- `rhoWeight` is the complexification of `rhoSeq`. -/
lemma rhoWeight_eq_ofReal_rhoSeq (N n : ℕ) : rhoWeight N n = ((rhoSeq N n : ℝ) : ℂ) := by
  unfold rhoSeq rhoWeight
  split_ifs <;> simp

/-- `ρ_1 = 0` (`1` is not prime). -/
lemma rhoSeq_one (N : ℕ) : rhoSeq N 1 = 0 := by
  unfold rhoSeq
  rw [if_neg Nat.not_prime_one]

/-- `ρ_N = 0` (the weight vanishes at `N`). -/
lemma rhoSeq_self (N : ℕ) (hN : 1 < N) : rhoSeq N N = 0 := by
  unfold rhoSeq
  split_ifs with hp
  · exact weight_self N hN
  · rfl

/-- The partial sums of `Λ₁` telescope: `A(u) − A(u−1) = Λ₁(u)`. -/
lemma Lambda1Sum_sub (N u : ℕ) :
    Lambda1Sum N u - Lambda1Sum N (u - 1) = vaughanLambda1 N u := by
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu
    simp [Lambda1Sum, vaughanLambda1_zero]
  · have hu1 : u - 1 + 1 = u := Nat.succ_pred_eq_of_pos hu
    unfold Lambda1Sum
    rw [show u + 1 = (u - 1 + 1) + 1 by omega, Finset.sum_range_succ, hu1]
    ring

/-- Real version of the inner-sum collapse. -/
lemma D11_inner_sum_ite_real (N M m : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, (if m + n = M then f n else (0 : ℝ)))
      = if 1 ≤ M - m ∧ M - m ≤ N then f (M - m) else 0 := by
  have hterm : ∀ n : ℕ, 1 ≤ n →
      (if m + n = M then f n else (0 : ℝ)) = (if n = M - m then f n else 0) := by
    intro n hn1
    by_cases hn : m + n = M
    · have hmle : m ≤ M := by
        rw [← hn]; exact Nat.le_add_right m n
      have hsum : m + (M - m) = M := Nat.add_sub_of_le hmle
      have hnm : n = M - m := by
        have h' : n + m = M := by rw [Nat.add_comm]; exact hn
        exact Nat.eq_sub_of_add_eq h'
      rw [if_pos hn, if_pos hnm]
    · have hnm : n ≠ M - m := by
        intro he
        have hmle : m ≤ M := by omega
        have hsum : m + (M - m) = M := Nat.add_sub_of_le hmle
        apply hn
        rw [he, hsum]
      rw [if_neg hn, if_neg hnm]
  have hsum_eq : ∀ n ∈ Finset.Icc 1 N,
      (if m + n = M then f n else (0 : ℝ)) = (if n = M - m then f n else 0) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact hterm n hn.1
  rw [Finset.sum_congr rfl hsum_eq, Finset.sum_ite_eq']
  by_cases h : M - m ∈ Finset.Icc 1 N
  · rw [if_pos h, if_pos (Finset.mem_Icc.mp h)]
  · rw [if_neg h]
    have hc : ¬ (1 ≤ M - m ∧ M - m ≤ N) := fun hc => h (Finset.mem_Icc.mpr hc)
    rw [if_neg hc]

/-- The diagonal `D11` coefficient as a single real sum over `ρ`, in the orientation where the
`Λ₁` argument varies as `M − n` (the orientation used by the Abel/mean-form decomposition). -/
lemma D11Diag_eq_sum_rhoSeq (N M : ℕ) :
    D11Diag N M
      = ((∑ n ∈ Finset.Icc 1 N,
          (if 1 ≤ M - n ∧ M - n ≤ N then vaughanLambda1 N (M - n) * rhoSeq N n else 0) : ℝ) : ℂ) := by
  rw [D11Diag_eq_nested_sum]
  have hcomplex : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (if m + n = M then D11Coeff N (m, n) else 0))
      = ((∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if m + n = M then vaughanLambda1 N m * rhoSeq N n else 0)) : ℝ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases h : m + n = M
    · rw [if_pos h, if_pos h, D11Coeff, rhoWeight_eq_ofReal_rhoSeq, Complex.ofReal_mul]
    · rw [if_neg h, if_neg h]
      simp
  rw [hcomplex]
  congr 1
  have hswap : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (if m + n = M then vaughanLambda1 N m * rhoSeq N n else 0))
      = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          (if m + n = M then vaughanLambda1 N m * rhoSeq N n else 0) := Finset.sum_comm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro n hn
  have hcomm : (∑ m ∈ Finset.Icc 1 N,
        (if m + n = M then vaughanLambda1 N m * rhoSeq N n else 0))
      = ∑ m ∈ Finset.Icc 1 N,
          (if n + m = M then (fun m => vaughanLambda1 N m * rhoSeq N n) m else 0) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.add_comm]
  rw [hcomm]
  exact D11_inner_sum_ite_real N M n (fun m => vaughanLambda1 N m * rhoSeq N n)


/-- The explicit main term of the `Λ₁` partial sum at scale `u` (from Lemma 15.7a):
`A_main(u) = u·(log u·M₁(U) − B(U) − M₁(U))`. -/
noncomputable def A_main (N : ℕ) (u : ℕ) : ℝ :=
  (u : ℝ) * (Real.log (u : ℝ) * M1Nat ⌊vaughanU N⌋₊ - BNat ⌊vaughanU N⌋₊ - M1Nat ⌊vaughanU N⌋₊)

/-- The main-term difference `Λ₁^main(u) = A_main(u) − A_main(u−1)` (the mean main term of `Λ₁`). -/
noncomputable def lam1_main (N u : ℕ) : ℝ := A_main N u - A_main N (u - 1)

/-- For `u ≥ ⌊U⌋` the filtered `M₁`-sum of the main form is the full `M₁(U)`. -/
lemma lambda1_Msum_eq (N u : ℕ) (hu : ⌊vaughanU N⌋₊ ≤ u) :
    (∑ d ∈ (Finset.range (u + 1)).filter
        (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))
      = M1Nat ⌊vaughanU N⌋₊ := by
  unfold M1Nat
  have hset : (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)
      = (Finset.range (⌊vaughanU N⌋₊ + 1)).filter (fun d : ℕ => 0 < d) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hdu, hd0, hdU⟩
      exact ⟨by have := Nat.le_floor hdU; omega, hd0⟩
    · rintro ⟨hdU, hd0⟩
      refine ⟨by omega, hd0, ?_⟩
      have hle : d ≤ ⌊vaughanU N⌋₊ := by omega
      exact le_trans (by exact_mod_cast hle) (Nat.floor_le (vaughanU_nonneg N))
  rw [hset]

/-- For `u ≥ ⌊U⌋` the filtered `B`-sum of the main form is the full `B(U)`. -/
lemma lambda1_Bsum_eq (N u : ℕ) (hu : ⌊vaughanU N⌋₊ ≤ u) :
    (∑ d ∈ (Finset.range (u + 1)).filter
        (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ))
      = BNat ⌊vaughanU N⌋₊ := by
  unfold BNat
  have hset : (Finset.range (u + 1)).filter (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N)
      = Finset.Icc 1 ⌊vaughanU N⌋₊ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hdu, hd0, hdU⟩
      exact ⟨hd0, Nat.le_floor hdU⟩
    · rintro ⟨hd1, hdU⟩
      refine ⟨by omega, hd1, ?_⟩
      exact le_trans (by exact_mod_cast hdU) (Nat.floor_le (vaughanU_nonneg N))
  rw [hset]

/-- **Pointwise main-term decomposition of `Λ₁`** (uniform for large `N`, for `u` above the
threshold `⌈X₀U⌉`): `Λ₁(u) = Λ₁^main(u) + (E(u) − E(u−1))` with both error terms bounded by
`12·U·(1+log(u+2))`. -/
lemma eventually_vaughanLambda1_main_decomp :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ T : ℕ, ∀ u : ℕ, T + 1 ≤ u → u ≤ N →
      ∃ E₁ E₂ : ℝ,
        |E₁| ≤ 12 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) ∧
        |E₂| ≤ 12 * vaughanU N * (1 + Real.log ((u : ℝ) + 1)) ∧
        vaughanLambda1 N u = lam1_main N u + (E₁ - E₂) := by
  rcases Filter.eventually_atTop.mp sum_log_factorial_estimate_real with ⟨X₀, hX₀⟩
  set X₁ : ℝ := max X₀ 1 with hX₁
  have hX₁1 : (1 : ℝ) ≤ X₁ := le_max_right _ _
  have hX₁' : ∀ x : ℝ, X₁ ≤ x →
      |(∑ m ∈ Finset.range (⌊x⌋₊ + 1), Real.log (m : ℝ)) - (x * Real.log x - x)| ≤
        6 * (1 + Real.log x) :=
    fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  filter_upwards [sum_vaughanLambda1_partial_main_form X₁ hX₁1 hX₁'] with N hN
  have hfloor_le : ⌊vaughanU N⌋₊ ≤ ⌈X₁ * vaughanU N⌉₊ := by
    have h1 : (⌊vaughanU N⌋₊ : ℝ) ≤ vaughanU N := Nat.floor_le (vaughanU_nonneg N)
    have h2 : vaughanU N ≤ X₁ * vaughanU N := by
      have hU : (0 : ℝ) ≤ vaughanU N := vaughanU_nonneg N
      nlinarith
    have h3 : (⌊vaughanU N⌋₊ : ℝ) ≤ X₁ * vaughanU N := le_trans h1 h2
    have h4 : (⌊vaughanU N⌋₊ : ℝ) ≤ (⌈X₁ * vaughanU N⌉₊ : ℝ) := le_trans h3 (Nat.le_ceil _)
    exact_mod_cast h4
  refine ⟨⌈X₁ * vaughanU N⌉₊, ?_⟩
  intro u hu huN
  have huT : ⌈X₁ * vaughanU N⌉₊ ≤ u := by omega
  have huT' : ⌈X₁ * vaughanU N⌉₊ ≤ u - 1 := by omega
  have huN' : u - 1 ≤ N := by omega
  obtain ⟨E₁, hE₁, hA₁⟩ := hN u huT huN
  obtain ⟨E₂, hE₂, hA₂⟩ := hN (u - 1) huT' huN'
  have hu1' : 1 ≤ u := by omega
  have hlog1 : Real.log (((u - 1 : ℕ) : ℝ) + 2) = Real.log ((u : ℝ) + 1) := by
    congr 1
    rw [Nat.cast_sub hu1']
    ring
  rw [hlog1] at hE₂
  refine ⟨E₁, E₂, hE₁, hE₂, ?_⟩
  have hM₁ := lambda1_Msum_eq N u (le_trans hfloor_le huT)
  have hB₁ := lambda1_Bsum_eq N u (le_trans hfloor_le huT)
  have hu1 : 1 ≤ u := by omega
  have hfl1 : ⌊vaughanU N⌋₊ ≤ u - 1 := by omega
  have hM₂ : (∑ d ∈ (Finset.range (u - 1 + 1)).filter
      (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d / (d : ℝ))
      = M1Nat ⌊vaughanU N⌋₊ :=
    lambda1_Msum_eq N (u - 1) hfl1
  have hB₂ : (∑ d ∈ (Finset.range (u - 1 + 1)).filter
      (fun d : ℕ => 0 < d ∧ (d : ℝ) ≤ vaughanU N), moebius d * Real.log (d : ℝ) / (d : ℝ))
      = BNat ⌊vaughanU N⌋₊ :=
    lambda1_Bsum_eq N (u - 1) hfl1
  rw [hM₁, hB₁] at hA₁
  rw [show u - 1 + 1 = u - 1 + 1 from rfl] at hA₂
  rw [hM₂, hB₂] at hA₂
  -- `Λ₁(u) = A(u) − A(u−1)`
  have htel := Lambda1Sum_sub N u
  have hA1' : Lambda1Sum N u = A_main N u + E₁ := by
    rw [Lambda1Sum, hA₁]; rfl
  have hA2' : Lambda1Sum N (u - 1) = A_main N (u - 1) + E₂ := by
    rw [Lambda1Sum, hA₂]; rfl
  rw [← htel, hA1', hA2']
  unfold lam1_main
  ring


/-- `1 ≤ M − n ↔ n ≤ M − 1` (for `M ≥ 1`). -/
lemma one_le_sub_iff {M n : ℕ} (hM : 1 ≤ M) : 1 ≤ M - n ↔ n ≤ M - 1 := by
  constructor <;> omega

/-- `M − n ≤ N ↔ M − N ≤ n` (no side conditions). -/
lemma sub_le_iff_sub_le {M N n : ℕ} : M - n ≤ N ↔ M - N ≤ n := by
  rw [Nat.sub_le_iff_le_add, Nat.sub_le_iff_le_add, Nat.add_comm N n]

/-- The diagonal `D11` coefficient as an interval sum over `ρ` (the indicator
`1 ≤ M−n ∧ M−n ≤ N` cuts `Icc 1 N` down to `Icc (max 1 (M−N)) (min N (M−1))`). -/
lemma D11Diag_eq_sum_Icc_rhoSeq (N M : ℕ) (hM : 1 ≤ M) :
    D11Diag N M
      = ((∑ n ∈ Finset.Icc (max 1 (M - N)) (min N (M - 1)),
          vaughanLambda1 N (M - n) * rhoSeq N n : ℝ) : ℂ) := by
  rw [D11Diag_eq_sum_rhoSeq]
  congr 1
  rw [← Finset.sum_filter]
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn1, hnN⟩, hm1, hmN⟩
    have h1 : n ≤ M - 1 := (one_le_sub_iff hM).mp hm1
    have h2 : M - N ≤ n := (sub_le_iff_sub_le).mp hmN
    exact ⟨max_le hn1 h2, le_min hnN h1⟩
  · rintro ⟨hLn, hnU⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 (M - N)) hLn
    have hnN : n ≤ N := le_trans hnU (min_le_left N (M - 1))
    have h1 : 1 ≤ M - n := by
      refine (one_le_sub_iff hM).mpr ?_
      omega
    have h2 : M - n ≤ N := by
      refine (sub_le_iff_sub_le).mpr ?_
      omega
    exact ⟨⟨hn1, hnN⟩, h1, h2⟩

/-- The main-term difference in explicit form (for `u ≥ 2`):
`Λ₁^main(u) = M₁(U)·(log u + (u−1)·log(u/(u−1))) − (B(U) + M₁(U))`. -/
lemma lam1_main_eq (N u : ℕ) (hu : 2 ≤ u) :
    lam1_main N u
      = M1Nat ⌊vaughanU N⌋₊ *
          (Real.log (u : ℝ) + ((u : ℝ) - 1) * Real.log ((u : ℝ) / ((u : ℝ) - 1)))
        - (BNat ⌊vaughanU N⌋₊ + M1Nat ⌊vaughanU N⌋₊) := by
  unfold lam1_main A_main
  have hu1 : 1 ≤ u := by omega
  have hcast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
    rw [Nat.cast_sub hu1]
    norm_num
  rw [hcast]
  have hden : (0 : ℝ) < ((u : ℝ) - 1) := by
    have h2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    linarith
  rw [Real.log_div (by positivity : ((u : ℝ)) ≠ 0) (ne_of_gt hden)]
  field_simp
  ring

/-- The bounded correction `(u−1)·log(u/(u−1))` lies in `[1 − 1/u, 1]`. -/
lemma alpha_bounds (u : ℕ) (hu : 2 ≤ u) :
    1 - 1 / (u : ℝ) ≤ ((u : ℝ) - 1) * Real.log ((u : ℝ) / ((u : ℝ) - 1))
      ∧ ((u : ℝ) - 1) * Real.log ((u : ℝ) / ((u : ℝ) - 1)) ≤ 1 := by
  have hu1 : 1 ≤ u := by omega
  have hcast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
    rw [Nat.cast_sub hu1]
    norm_num
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hden : (0 : ℝ) < ((u : ℝ) - 1) := by
    have h2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    linarith
  have hx1 : (1 : ℝ) ≤ (u : ℝ) / ((u : ℝ) - 1) := by
    rw [le_div_iff₀ hden]
    linarith
  constructor
  · -- lower bound: `1 − x⁻¹ ≤ log x` with `x = u/(u−1)`
    have hlog := one_sub_inv_le_log hx1
    have hinv : ((u : ℝ) / ((u : ℝ) - 1))⁻¹ = ((u : ℝ) - 1) / (u : ℝ) := by
      rw [inv_div]
    rw [hinv] at hlog
    have h1 : (1 : ℝ) - ((u : ℝ) - 1) / (u : ℝ) = 1 / (u : ℝ) := by
      field_simp
      ring
    rw [h1] at hlog
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hden)
    calc 1 - 1 / (u : ℝ) = ((u : ℝ) - 1) * (1 / (u : ℝ)) := by
          field_simp
      _ ≤ ((u : ℝ) - 1) * Real.log ((u : ℝ) / ((u : ℝ) - 1)) := this
  · -- upper bound: `log x ≤ x − 1`
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (u : ℝ) / ((u : ℝ) - 1))
    have h1 : (u : ℝ) / ((u : ℝ) - 1) - 1 = 1 / ((u : ℝ) - 1) := by
      field_simp
      ring
    rw [h1] at hlog
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hden)
    calc ((u : ℝ) - 1) * Real.log ((u : ℝ) / ((u : ℝ) - 1))
        ≤ ((u : ℝ) - 1) * (1 / ((u : ℝ) - 1)) := this
      _ = 1 := by
          field_simp


/-- The real version of the diagonal coefficient `c_M` (interval `ρ`-sum). -/
noncomputable def D11DiagR (N M : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (max 1 (M - N)) (min N (M - 1)), vaughanLambda1 N (M - n) * rhoSeq N n

/-- `D11Diag` is the complexification of `D11DiagR`. -/
lemma D11Diag_eq_ofReal_D11DiagR (N M : ℕ) (hM : 1 ≤ M) :
    D11Diag N M = ((D11DiagR N M : ℝ) : ℂ) := by
  rw [D11Diag_eq_sum_Icc_rhoSeq N M hM]
  unfold D11DiagR
  rfl

/-- Pointwise bound: for `u` above the mean-form threshold, `Λ₁(u)` differs from its main term by
`≤ 24·U·(1+log(u+2))`. -/
lemma eventually_lambda1_sub_lam1_main_bound :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ T : ℕ,
      ∀ u : ℕ, T + 1 ≤ u → u ≤ N →
        |vaughanLambda1 N u - lam1_main N u| ≤ 24 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) := by
  filter_upwards [eventually_vaughanLambda1_main_decomp] with N hN
  obtain ⟨T, hT⟩ := hN
  refine ⟨T, ?_⟩
  intro u hu huN
  obtain ⟨E₁, E₂, hE₁, hE₂, hid⟩ := hT u hu huN
  rw [hid]
  have hsimp : lam1_main N u + (E₁ - E₂) - lam1_main N u = E₁ - E₂ := by ring
  rw [hsimp]
  have hU : (0 : ℝ) ≤ vaughanU N := vaughanU_nonneg N
  have hcoef : (0 : ℝ) ≤ 12 * vaughanU N := by linarith
  have hinside : (1 : ℝ) + Real.log ((u : ℝ) + 1) ≤ 1 + Real.log ((u : ℝ) + 2) := by
    have hlog : Real.log ((u : ℝ) + 1) ≤ Real.log ((u : ℝ) + 2) :=
      Real.log_le_log (by linarith : (0 : ℝ) < (u : ℝ) + 1)
        (by linarith : (u : ℝ) + 1 ≤ (u : ℝ) + 2)
    linarith
  have hE₂' : |E₂| ≤ 12 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) :=
    le_trans hE₂ (mul_le_mul_of_nonneg_left hinside hcoef)
  have h1 : |E₁ - E₂| ≤ |E₁| + |E₂| := by
    have := abs_add_le E₁ (-E₂)
    simpa [sub_eq_add_neg] using this
  calc |E₁ - E₂| ≤ |E₁| + |E₂| := h1
    _ ≤ 12 * vaughanU N * (1 + Real.log ((u : ℝ) + 2))
        + 12 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) := add_le_add hE₁ hE₂'
    _ = 24 * vaughanU N * (1 + Real.log ((u : ℝ) + 2)) := by ring

/-- Bound on the total `ρ`-mass: `Σ_{n≤N} ρ_n ≤ N`. -/
lemma sum_rhoSeq_le (N : ℕ) : (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) ≤ (N : ℝ) := by
  calc (∑ n ∈ Finset.Icc 1 N, rhoSeq N n)
      ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        unfold rhoSeq
        split_ifs with hp
        · rw [Finset.mem_Icc] at hn
          have hn1 : 1 < N := by have := hp.two_le; omega
          have h1 : weight N n ≤ 1 := weight_le_one N n hn1 hp.pos
          have h2 : 0 ≤ weight N n := weight_nonneg N n hn1 hp.pos hn.2
          linarith
        · norm_num
    _ = (N : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp

/-- **Algebraic split of `c_M` at the mean-form threshold**: the diagonal coefficient is the sum of its
`Λ₁^main` part, the difference part and the small-`u` part. -/
lemma D11DiagR_split (N M T : ℕ) :
    D11DiagR N M
      = (∑ n ∈ (Finset.Icc (max 1 (M - N)) (min N (M - 1))).filter
            (fun n => T + 1 ≤ M - n), lam1_main N (M - n) * rhoSeq N n)
        + (∑ n ∈ (Finset.Icc (max 1 (M - N)) (min N (M - 1))).filter
            (fun n => T + 1 ≤ M - n),
            (vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n)
        + (∑ n ∈ (Finset.Icc (max 1 (M - N)) (min N (M - 1))).filter
            (fun n => ¬ T + 1 ≤ M - n), vaughanLambda1 N (M - n) * rhoSeq N n) := by
  set s : Finset ℕ := Finset.Icc (max 1 (M - N)) (min N (M - 1)) with hs
  unfold D11DiagR
  rw [← hs]
  have h1 : (∑ n ∈ s, vaughanLambda1 N (M - n) * rhoSeq N n)
      = (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), vaughanLambda1 N (M - n) * rhoSeq N n)
        + ∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n), vaughanLambda1 N (M - n) * rhoSeq N n :=
    (Finset.sum_filter_add_sum_filter_not s (fun n => T + 1 ≤ M - n) _).symm
  rw [h1]
  have h2 : (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), vaughanLambda1 N (M - n) * rhoSeq N n)
      = (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), lam1_main N (M - n) * rhoSeq N n)
        + ∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
            (vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [h2]


/-- Nonnegativity of the `ρ`-sequence on the support `Icc 1 N` (`N ≥ 2`). -/
lemma rhoSeq_nonneg (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) (hN : 1 < N) : 0 ≤ rhoSeq N n := by
  unfold rhoSeq
  split_ifs with hp
  · exact weight_nonneg N n hN hp.pos (Finset.mem_Icc.mp hn).2
  · norm_num

/-- The prefactor `24·U·(1+log(N+2))` is nonnegative. -/
lemma diff_prefactor_nonneg (N : ℕ) (hN : 2 ≤ N) :
    (0 : ℝ) ≤ 24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2)) := by
  have hU : (0 : ℝ) ≤ vaughanU N := vaughanU_nonneg N
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : (0 : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
    Real.log_nonneg (by linarith)
  have h1 : (0 : ℝ) ≤ 1 + Real.log ((N : ℝ) + 2) := by linarith
  positivity

/-- **Difference-sum bound**: the `(Λ₁ − Λ₁^main)` part of the coefficient split is bounded by
`24·U·(1+log(N+2))·Σρ_n`. -/
lemma eventually_D11DiagR_diff_bound :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ T : ℕ, 1 ≤ T ∧
      ∀ M : ℕ, 1 ≤ M → M ≤ 2 * N →
        |(∑ n ∈ (Finset.Icc (max 1 (M - N)) (min N (M - 1))).filter
              (fun n => T + 1 ≤ M - n),
              (vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n)|
          ≤ 24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2)) * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) := by
  filter_upwards [eventually_lambda1_sub_lam1_main_bound, eventually_gt_atTop 1]
    with N hN hNbig
  obtain ⟨T₀, hT₀⟩ := hN
  have hN2 : 2 ≤ N := hNbig
  refine ⟨max T₀ 1, le_max_right _ _, ?_⟩
  intro M hM hM2N
  set T : ℕ := max T₀ 1 with hT
  have hT1 : 1 ≤ T := le_max_right _ _
  have hT0 : T₀ ≤ T := le_max_left _ _
  set s : Finset ℕ := Finset.Icc (max 1 (M - N)) (min N (M - 1)) with hs
  set R : ℝ := ∑ n ∈ Finset.Icc 1 N, rhoSeq N n with hR
  have hbound : ∀ n ∈ s.filter (fun n => T + 1 ≤ M - n),
      |(vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n|
        ≤ 24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2)) * rhoSeq N n := by
    intro n hn
    have hu : T + 1 ≤ M - n := (Finset.mem_filter.mp hn).2
    have hnmem : n ∈ s := (Finset.mem_filter.mp hn).1
    rw [hs, Finset.mem_Icc] at hnmem
    have hu0 : T₀ + 1 ≤ M - n := by omega
    have huN : M - n ≤ N := by omega
    have hun : 1 ≤ M - n := by omega
    have hpt := hT₀ (M - n) hu0 huN
    have hlogN : Real.log (((M - n : ℕ) : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) := by
      apply Real.log_le_log (by positivity)
      have hcast : ((M - n : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast huN
      linarith
    have hrho : 0 ≤ rhoSeq N n := by
      refine rhoSeq_nonneg N n ?_ hNbig
      rw [Finset.mem_Icc]
      omega
    rw [abs_mul, abs_of_nonneg hrho]
    refine mul_le_mul_of_nonneg_right ?_ hrho
    refine le_trans hpt ?_
    have hcoef : (0 : ℝ) ≤ 24 * vaughanU N := by
      have := vaughanU_nonneg N
      linarith
    have hinside : (1 : ℝ) + Real.log (((M - n : ℕ) : ℝ) + 2) ≤ 1 + Real.log ((N : ℝ) + 2) := by
      linarith
    exact mul_le_mul_of_nonneg_left hinside hcoef
  have hsum_le : (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), rhoSeq N n) ≤ R := by
    rw [hR]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have hnmem : n ∈ s := (Finset.mem_filter.mp hn).1
      rw [hs, Finset.mem_Icc] at hnmem
      rw [Finset.mem_Icc]
      omega
    · intro n hn _
      exact rhoSeq_nonneg N n hn hNbig
  calc |(∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
          (vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n)|
      ≤ ∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
          |(vaughanLambda1 N (M - n) - lam1_main N (M - n)) * rhoSeq N n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ s.filter (fun n => T + 1 ≤ M - n),
          24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2)) * rhoSeq N n :=
        Finset.sum_le_sum hbound
    _ = 24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2)) *
          (∑ n ∈ s.filter (fun n => T + 1 ≤ M - n), rhoSeq N n) := by
        rw [Finset.mul_sum]
    _ ≤ 24 * vaughanU N * (1 + Real.log ((N : ℝ) + 2)) * R :=
        mul_le_mul_of_nonneg_left hsum_le (diff_prefactor_nonneg N hN2)


/-- **Small-`u` sum bound**: the `M−n ≤ T` part of the coefficient split is bounded by
`2·T·log T·Σρ_n`. -/
lemma D11DiagR_small_bound (N M T : ℕ) (hT : 1 ≤ T) (hN : 1 < N) :
    |(∑ n ∈ (Finset.Icc (max 1 (M - N)) (min N (M - 1))).filter
          (fun n => ¬ T + 1 ≤ M - n), vaughanLambda1 N (M - n) * rhoSeq N n)|
      ≤ 2 * (T : ℝ) * Real.log (T : ℝ) * (∑ n ∈ Finset.Icc 1 N, rhoSeq N n) := by
  set s : Finset ℕ := Finset.Icc (max 1 (M - N)) (min N (M - 1)) with hs
  set R : ℝ := ∑ n ∈ Finset.Icc 1 N, rhoSeq N n with hR
  have hTlog : (0 : ℝ) ≤ 2 * (T : ℝ) * Real.log (T : ℝ) := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hlog : (0 : ℝ) ≤ Real.log (T : ℝ) := Real.log_nonneg hT1
    positivity
  have hbound : ∀ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n),
      |vaughanLambda1 N (M - n) * rhoSeq N n| ≤ 2 * (T : ℝ) * Real.log (T : ℝ) * rhoSeq N n := by
    intro n hn
    have hu_le : M - n ≤ T := by
      have h := (Finset.mem_filter.mp hn).2
      omega
    have hnmem : n ∈ s := (Finset.mem_filter.mp hn).1
    rw [hs, Finset.mem_Icc] at hnmem
    have hrho : 0 ≤ rhoSeq N n := by
      refine rhoSeq_nonneg N n ?_ hN
      rw [Finset.mem_Icc]
      omega
    rw [abs_mul, abs_of_nonneg hrho]
    refine mul_le_mul_of_nonneg_right ?_ hrho
    rcases Nat.eq_zero_or_pos (M - n) with hu0 | hu0
    · rw [hu0]
      simp only [vaughanLambda1_zero, abs_zero]
      exact hTlog
    · set u : ℕ := M - n with hu_def
      have hlam := abs_vaughanLambda1_le N u
      have hcard : ((u).divisors.card : ℝ) ≤ (u : ℝ) + 1 := by
        have hsub : u.divisors ⊆ Finset.range (u + 1) := by
          intro d hd
          rw [Nat.mem_divisors] at hd
          rw [Finset.mem_range]
          have hle : d ≤ u := Nat.le_of_dvd hu0 hd.1
          omega
        have h := Finset.card_le_card hsub
        rw [Finset.card_range] at h
        exact_mod_cast h
      have hlog0 : (0 : ℝ) ≤ Real.log (u : ℝ) := Real.log_nonneg (by exact_mod_cast hu0)
      have hlogb : Real.log (u : ℝ) ≤ Real.log (T : ℝ) := by
        apply Real.log_le_log (by positivity)
        rw [hu_def]
        exact_mod_cast hu_le
      have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu0
      have hle1 : (u : ℝ) + 1 ≤ 2 * (u : ℝ) := by linarith
      have huT : (u : ℝ) ≤ (T : ℝ) := by
        rw [hu_def]
        exact_mod_cast hu_le
      calc |vaughanLambda1 N u|
          ≤ ((u).divisors.card : ℝ) * Real.log (u : ℝ) := hlam
        _ ≤ ((u : ℝ) + 1) * Real.log (u : ℝ) :=
            mul_le_mul_of_nonneg_right hcard hlog0
        _ ≤ (2 * (u : ℝ)) * Real.log (u : ℝ) := by
            apply mul_le_mul_of_nonneg_right hle1 hlog0
        _ = 2 * ((u : ℝ) * Real.log (u : ℝ)) := by ring
        _ ≤ 2 * ((T : ℝ) * Real.log (T : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply mul_le_mul huT hlogb hlog0
            have : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 0 ≤ T)
            linarith
        _ = 2 * (T : ℝ) * Real.log (T : ℝ) := by ring
  have hsum_le : (∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n), rhoSeq N n) ≤ R := by
    rw [hR]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have hnmem : n ∈ s := (Finset.mem_filter.mp hn).1
      rw [hs, Finset.mem_Icc] at hnmem
      rw [Finset.mem_Icc]
      omega
    · intro n hn _
      exact rhoSeq_nonneg N n hn hN
  calc |(∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n), vaughanLambda1 N (M - n) * rhoSeq N n)|
      ≤ ∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n),
          |vaughanLambda1 N (M - n) * rhoSeq N n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n),
          2 * (T : ℝ) * Real.log (T : ℝ) * rhoSeq N n :=
        Finset.sum_le_sum hbound
    _ = 2 * (T : ℝ) * Real.log (T : ℝ) *
          (∑ n ∈ s.filter (fun n => ¬ T + 1 ≤ M - n), rhoSeq N n) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (T : ℝ) * Real.log (T : ℝ) * R :=
        mul_le_mul_of_nonneg_left hsum_le hTlog


/-- The core of the mean main term: `log u + (u−1)·log(u/(u−1))`. -/
noncomputable def lam1MainCore (u : ℕ) : ℝ :=
  Real.log (u : ℝ) + ((u : ℝ) - 1) * Real.log ((u : ℝ) / ((u : ℝ) - 1))

/-- `Λ₁^main(u) = M₁(U)·lam1MainCore(u) − (B(U)+M₁(U))` for `u ≥ 2`. -/
lemma lam1_main_eq_core (N u : ℕ) (hu : 2 ≤ u) :
    lam1_main N u
      = M1Nat ⌊vaughanU N⌋₊ * lam1MainCore u
        - (BNat ⌊vaughanU N⌋₊ + M1Nat ⌊vaughanU N⌋₊) := by
  rw [lam1_main_eq N u hu]
  unfold lam1MainCore
  ring

/-- Two-sided bounds for the main-term core: `log u + 1 − 1/u ≤ core(u) ≤ log u + 1` (`u ≥ 2`). -/
lemma lam1MainCore_bounds (u : ℕ) (hu : 2 ≤ u) :
    Real.log (u : ℝ) + 1 - 1 / (u : ℝ) ≤ lam1MainCore u
      ∧ lam1MainCore u ≤ Real.log (u : ℝ) + 1 := by
  obtain ⟨hlo, hhi⟩ := alpha_bounds u hu
  unfold lam1MainCore
  constructor <;> linarith

/-- **Main-term rewrite of the coefficient split**: the `Λ₁^main` sum factors through `M₁(U)` and
`B(U)+M₁(U)`. -/
lemma D11DiagR_main_rewrite (N M T : ℕ) (hT : 1 ≤ T) :
    (∑ n ∈ (Finset.Icc (max 1 (M - N)) (min N (M - 1))).filter
          (fun n => T + 1 ≤ M - n), lam1_main N (M - n) * rhoSeq N n)
      = M1Nat ⌊vaughanU N⌋₊ *
          (∑ n ∈ (Finset.Icc (max 1 (M - N)) (min N (M - 1))).filter
              (fun n => T + 1 ≤ M - n), lam1MainCore (M - n) * rhoSeq N n)
        - (BNat ⌊vaughanU N⌋₊ + M1Nat ⌊vaughanU N⌋₊) *
          (∑ n ∈ (Finset.Icc (max 1 (M - N)) (min N (M - 1))).filter
              (fun n => T + 1 ≤ M - n), rhoSeq N n) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hu : T + 1 ≤ M - n := (Finset.mem_filter.mp hn).2
  have hu2 : 2 ≤ M - n := by omega
  rw [lam1_main_eq_core N (M - n) hu2]
  ring


/-- **Generic discrete Abel inequality** (absolute-difference form): for arbitrary real sequences
`a, b`,
`|∑_{k≤n} a_k b_k| ≤ |A_n|·|b_n| + ∑_{j<n} |A_j|·|b_{j+1} − b_j|`, `A_j = ∑_{k≤j} a_k`.
No monotonicity of `b` is required. -/
lemma abs_sum_mul_le_abel (a b : ℕ → ℝ) (n : ℕ) :
    |∑ k ∈ Finset.range (n + 1), a k * b k|
      ≤ |∑ k ∈ Finset.range (n + 1), a k| * |b n|
        + ∑ j ∈ Finset.range n,
            |∑ k ∈ Finset.range (j + 1), a k| * |b (j + 1) - b j| := by
  rw [abel_sum_range]
  set A : ℝ := ∑ k ∈ Finset.range (n + 1), a k with hA
  set S : ℝ := ∑ j ∈ Finset.range n,
    (∑ k ∈ Finset.range (j + 1), a k) * (b (j + 1) - b j) with hS
  calc |A * b n - S|
      ≤ |A * b n| + |S| := by
        simpa [sub_eq_add_neg] using abs_add_le (A * b n) (-S)
    _ = |A| * |b n| + |S| := by rw [abs_mul]
    _ ≤ |A| * |b n| + ∑ j ∈ Finset.range n,
          |∑ k ∈ Finset.range (j + 1), a k| * |b (j + 1) - b j| := by
        apply add_le_add (le_refl _)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]

/-- One-sided partial κ-sum in terms of the symmetric one. -/
lemma symPartialSum_kappa_one_sided (N m : ℕ) :
    (∑ k ∈ Finset.range m, kappa N ((k + 1 : ℕ) : ℤ))
      = (symPartialSum m (fun k => kappa N k) - kappa N 0) / 2 := by
  have h := symPartialSum_kappa_eq_zero_add N m
  linarith

/-- **One-sided sharp bound**: `|∑_{k=1}^{m} κ(k)| ≤ ½(2Q/(2m+1) + 2P(P+1)/Q + |κ(0)|)`. -/
lemma sum_kappa_one_sided_abs_le (N m : ℕ) (hN : 0 < N)
    (hstrict : 2 * paramP N * paramP N < (N : ℝ)) :
    |∑ k ∈ Finset.range m, kappa N ((k + 1 : ℕ) : ℤ)|
      ≤ (2 * paramQ N / ((2 * m + 1 : ℕ) : ℝ)
          + 2 * paramP N * (paramP N + 1) / paramQ N + |kappa N 0|) / 2 := by
  rw [symPartialSum_kappa_one_sided]
  have hsh := dirichlet_kernel_truncation_sharp N m hN hstrict
  have h1 : |symPartialSum m (fun k => kappa N k) - kappa N 0|
      ≤ 2 * paramQ N / ((2 * m + 1 : ℕ) : ℝ)
          + 2 * paramP N * (paramP N + 1) / paramQ N + |kappa N 0| := by
    have := abs_add_le (symPartialSum m (fun k => kappa N k)) (-(kappa N 0))
    have h2 : |-(kappa N 0)| = |kappa N 0| := abs_neg _
    calc |symPartialSum m (fun k => kappa N k) - kappa N 0|
        = |symPartialSum m (fun k => kappa N k) + -(kappa N 0)| := by ring_nf
      _ ≤ |symPartialSum m (fun k => kappa N k)| + |-(kappa N 0)| := this
      _ = |symPartialSum m (fun k => kappa N k)| + |kappa N 0| := by rw [h2]
      _ ≤ _ := by linarith
  rw [abs_div]
  have h2 : |(2 : ℝ)| = 2 := by norm_num
  rw [h2]
  exact div_le_div_of_nonneg_right h1 (by norm_num)

/-- `|κ(0)| ≤ 1` (it is the measure of the minor arcs). -/
lemma abs_kappa_zero_le_one (N : ℕ) : |kappa N 0| ≤ 1 :=
  kappa_zero_le_one N

/-- **Aggregated one-sided bound**: `∑_{m=1}^{N} |∑_{k=1}^{m}κ(k)| ≪ N·L/P`. -/
lemma sum_abs_one_sided_kappa_le (N : ℕ)
    (hP4 : paramP N ^ 4 ≤ (N : ℝ)) (hN4 : 4 < N) :
    ∑ m ∈ Finset.Icc 1 N, |∑ k ∈ Finset.range m, kappa N ((k + 1 : ℕ) : ℤ)|
      ≤ (2 * paramQ N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) + 4 * (N : ℝ) / paramP N) / 2
        + (N : ℝ) / 2 := by
  have hNpos : 0 < N := by omega
  have hstrict := two_mul_paramP_sq_lt_of_pow4_le N hP4 hN4
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      |∑ k ∈ Finset.range m, kappa N ((k + 1 : ℕ) : ℤ)|
        ≤ |symPartialSum m (fun k => kappa N k)| / 2 + 1 / 2 := by
    intro m _
    rw [symPartialSum_kappa_one_sided]
    have hb : |kappa N 0| ≤ 1 := abs_kappa_zero_le_one N
    have hsplit : |symPartialSum m (fun k => kappa N k) - kappa N 0|
        ≤ |symPartialSum m (fun k => kappa N k)| + 1 := by
      have := abs_add_le (symPartialSum m (fun k => kappa N k)) (-(kappa N 0))
      have h2 : |-(kappa N 0)| = |kappa N 0| := abs_neg _
      calc |symPartialSum m (fun k => kappa N k) - kappa N 0|
          = |symPartialSum m (fun k => kappa N k) + -(kappa N 0)| := by ring_nf
        _ ≤ |symPartialSum m (fun k => kappa N k)| + |-(kappa N 0)| := this
        _ = |symPartialSum m (fun k => kappa N k)| + |kappa N 0| := by rw [h2]
        _ ≤ |symPartialSum m (fun k => kappa N k)| + 1 := by linarith
    rw [abs_div]
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    rw [h2]
    calc |symPartialSum m (fun k => kappa N k) - kappa N 0| / 2
        ≤ (|symPartialSum m (fun k => kappa N k)| + 1) / 2 := by
          apply div_le_div_of_nonneg_right hsplit (by norm_num)
      _ = |symPartialSum m (fun k => kappa N k)| / 2 + 1 / 2 := by ring
  calc ∑ m ∈ Finset.Icc 1 N, |∑ k ∈ Finset.range m, kappa N ((k + 1 : ℕ) : ℤ)|
      ≤ ∑ m ∈ Finset.Icc 1 N, (|symPartialSum m (fun k => kappa N k)| / 2 + 1 / 2) :=
        Finset.sum_le_sum hterm
    _ = (∑ m ∈ Finset.Icc 1 N, |symPartialSum m (fun k => kappa N k)|) / 2 + (N : ℝ) / 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_const, Nat.card_Icc]
        simp
        ring
    _ ≤ _ := by
        have hS := sum_abs_symPartialSum_kappa_le N hP4 hN4
        linarith

end
