import Goldbach.PerronContour
import Goldbach.Chapter16_LaplaceMellin
import Goldbach.Chapter18_PoleCancellation
import Goldbach.Chapter19_ZeroResidual

/-!
# The truncated Perron representation of `D_{3,1}` (Theorem 18.5 / Appendix B.3, kernel level)

`D31 N s = ∑_{m,n ≤ N} Λ₃(m) ρ_n (m+n)^{-s}` is a genuine finite Dirichlet polynomial
(Chapter16_LaplaceMellin, Definition 16.4). Multiplying by the Perron numerator `M^s` turns
each term into `perronNum (M/(m+n)) s`, so the truncated vertical contour integral of
`D31(s)·M^s/s` is exactly the finite sum of single-term Perron integrals
`∑ Λ₃(m)ρ_n · perronVert (M/(m+n)) c T`, with the explicit `O(M^c/(T·|log(M/(m+n))|))`
truncation error from `perronVert_sum_truncation`.

This file constructs that representation and its error bound for the *actual* `D31`
definition, applying the independently-built contour machinery of `PerronContour`.
-/

open Complex MeasureTheory intervalIntegral Filter Set
open scoped Real NNReal ENNReal Topology Interval BigOperators

noncomputable section

/-- The index set of `D31`: pairs `(m,n)` with `1 ≤ m,n ≤ N`. -/
abbrev D31Idx (N : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 1 N).product (Finset.Icc 1 N)

/-- The coefficient of the pair `(m,n)` in `D31`: `Λ₃(m)·ρ_n`. -/
abbrev D31Coeff (N : ℕ) (p : ℕ × ℕ) : ℂ := (vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2

/-- Every `D31` base `m+n` is positive (`m,n ≥ 1`). -/
lemma D31_index_pos (N : ℕ) (p : ℕ × ℕ) (hp : p ∈ D31Idx N) : (0 : ℝ) < (p.1 + p.2 : ℕ) := by
  have hp' := Finset.mem_product.mp hp
  have h1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp'.1).1
  have h2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp'.2).1
  have hsum : 0 < p.1 + p.2 := by omega
  exact_mod_cast hsum

/-- **Dirichlet ↔ Perron bridge for `D31`**: `D31 N s · M^s = ∑ Λ₃(m)ρ_n · (M/(m+n))^s`. -/
lemma D31_mul_perronNum (N : ℕ) (M : ℝ) (hM : 0 < M) (s : ℂ) :
    D31 N s * perronNum M s
      = ∑ p ∈ D31Idx N, D31Coeff N p * perronNum (M / (p.1 + p.2 : ℕ)) s := by
  simp only [D31, D31Idx, D31Coeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hb := perronNum_mul_cpow_neg M ((p.1 + p.2 : ℕ) : ℝ) hM (D31_index_pos N p hp) s
  have hcast : (((p.1 + p.2 : ℕ) : ℝ) : ℂ) = ((p.1 + p.2 : ℕ) : ℂ) := by simp
  rw [hcast] at hb
  rw [show (vaughanLambda3 N p.1 * rhoWeight N p.2 * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)) * perronNum M s
      = (vaughanLambda3 N p.1 * rhoWeight N p.2) *
        (perronNum M s * ((p.1 + p.2 : ℕ) : ℂ) ^ (-s)) by ring]
  rw [hb]

/-- **Truncated Perron representation of `D31`** (Theorem 18.5, contour form):
`I·∫_{-T}^{T} D31(c+it)·M^{c+it}/(c+it) dt = ∑ Λ₃(m)ρ_n · perronVert (M/(m+n)) c T`.
The left side is `(1/2πi)∫_{c-iT}^{c+iT} D31(s)M^s/s ds` up to the `2πi` normalisation
carried by `perronVert`; the right side is the finite single-term sum. -/
theorem D31_perronVert_sum (N : ℕ) (M : ℝ) (hM : 0 < M) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    I • ∫ t : ℝ in (-T)..T, D31 N (c + t * I) * perronNum M (c + t * I) / (c + t * I)
      = ∑ p ∈ D31Idx N, D31Coeff N p * perronVert (M / (p.1 + p.2 : ℕ)) c T := by
  have hint : (∫ t : ℝ in (-T)..T, D31 N (c + t * I) * perronNum M (c + t * I) / (c + t * I))
      = ∫ t : ℝ in (-T)..T,
        (∑ p ∈ D31Idx N, D31Coeff N p * perronNum (M / (p.1 + p.2 : ℕ)) (c + t * I)) / (c + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [D31_mul_perronNum N M hM]
  rw [hint]
  exact perronVert_sum (D31Idx N) (D31Coeff N) (fun p => M / (p.1 + p.2 : ℕ)) hc T

/-- **Truncation error for the `D31` Perron representation**, valid when `M` avoids every
base `m+n` (the standard Perron non-endpoint condition `M/(m+n) ≠ 1`):
`‖∑ Λ₃ρ·perronVert(M/(m+n)) − 2πi·∑_{M/(m+n)>1} Λ₃ρ‖ ≤ ∑ ‖Λ₃ρ‖·2·(M/(m+n))^c/(|log(M/(m+n))|·T)`.
The indicator sum `∑_{M>m+n} Λ₃(m)ρ_n` is the partial-sum main term of Perron's formula. -/
theorem D31_perron_truncation (N : ℕ) (M : ℝ) (hM : 0 < M)
    (hMne : ∀ p ∈ D31Idx N, M ≠ (p.1 + p.2 : ℕ))
    {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖∑ p ∈ D31Idx N, D31Coeff N p * perronVert (M / (p.1 + p.2 : ℕ)) c T
      - (2 * π * I : ℂ) * ∑ p ∈ (D31Idx N).filter (fun p => 1 < M / (p.1 + p.2 : ℕ)), D31Coeff N p‖
      ≤ ∑ p ∈ D31Idx N, ‖D31Coeff N p‖ *
        (2 * (Real.exp (c * Real.log (M / (p.1 + p.2 : ℕ))) /
          |Real.log (M / (p.1 + p.2 : ℕ))| / T)) := by
  apply perronVert_sum_truncation (D31Idx N) (D31Coeff N) (fun p => M / (p.1 + p.2 : ℕ))
  · intro p hp
    exact div_pos hM (D31_index_pos N p hp)
  · intro p hp
    intro h
    apply hMne p hp
    have h_eq := (div_eq_one_iff_eq (D31_index_pos N p hp).ne').mp h
    exact_mod_cast h_eq
  · exact hc
  · exact hT

/-! ## The `Φ`-weighted (inversion-kernel) Perron representation

`Φ(s) = residuePhi N s = Σ_k κ(k)(N+k)^{s-1}` is the finite inversion kernel of Theorem 18.5.
Since `(N+k)^{s-1} = perronNum (N+k) s / (N+k)`, the product `D31(s)·Φ(s)/s` is a finite
triple sum of Perron kernels, so its truncated vertical integral is the `κ/(N+k)`-weighted
superposition of the single-`M` representations `D31_perronVert_sum` at `M = N+k`. -/

/-- The `Φ` base `N+k` is positive (`k ≥ 2-N` gives `N+k ≥ 2`). -/
lemma phi_base_pos (N : ℕ) (k : ℤ) (hk : k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)) :
    0 < (N : ℝ) + (k : ℝ) := by
  have h1 : (2 : ℤ) - (N : ℤ) ≤ k := (Finset.mem_Icc.mp hk).1
  have h2 : (2 : ℤ) ≤ (N : ℤ) + k := by omega
  have h2' : (2 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by exact_mod_cast h2
  linarith

/-- The complex `Φ` base `(N:ℂ)+(k:ℂ)` is the coercion of the real `N+k`. -/
lemma phi_base_cast (N : ℕ) (k : ℤ) :
    ((N : ℂ) + (k : ℂ)) = (((N : ℝ) + (k : ℝ)) : ℂ) := by
  push_cast; ring

/-- **Inversion-kernel bridge**: `Φ(s) = Σ_k [κ(k)/(N+k)]·perronNum (N+k) s`. -/
lemma residuePhi_eq_perronNum (N : ℕ) (s : ℂ) :
    residuePhi N s = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N k : ℂ) / ((N : ℂ) + (k : ℂ)) * perronNum ((N : ℝ) + (k : ℝ)) s := by
  simp only [residuePhi]
  apply Finset.sum_congr rfl
  intro k hk
  have hpos := phi_base_pos N k hk
  rw [phi_base_cast N k, ← Complex.ofReal_add,
    perronNum_cpow_sub_one ((N : ℝ) + (k : ℝ)) hpos s]
  ring

/-- **Truncated Perron representation of `D31·Φ`** (Theorem 18.5, contour form):
`I·∫_{-T}^{T} D31(c+it)·Φ(c+it)/(c+it) dt
  = Σ_k [κ(k)/(N+k)]·Σ_{m,n} Λ₃(m)ρ_n·perronVert ((N+k)/(m+n)) c T`.
This is the `κ`-weighted superposition of the single-`M` Perron representations at `M = N+k`,
i.e. the genuine finite contour representation underlying the discrete surrogate
`(1/2πi)·D31(2)·Φ(2)` of `perron_representation_axiom`. -/
theorem D31_phi_perronVert_sum (N : ℕ) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    I • ∫ t : ℝ in (-T)..T, D31 N (c + t * I) * residuePhi N (c + t * I) / (c + t * I)
      = ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), (kappa N k : ℂ) / ((N : ℂ) + (k : ℂ)) *
        ∑ p ∈ D31Idx N, D31Coeff N p * perronVert (((N : ℝ) + (k : ℝ)) / (p.1 + p.2 : ℕ)) c T := by
  have hbridge : ∀ s : ℂ, D31 N s * residuePhi N s
      = ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
        ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) *
        perronNum (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ)) s := by
    intro s
    rw [Finset.product_eq_sprod, Finset.sum_product, residuePhi_eq_perronNum N s, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hD := D31_mul_perronNum N ((N : ℝ) + (k : ℝ)) (phi_base_pos N k hk) s
    rw [show D31 N s * ((kappa N k : ℂ) / ((N : ℂ) + (k : ℂ)) * perronNum ((N : ℝ) + (k : ℝ)) s)
        = (kappa N k : ℂ) / ((N : ℂ) + (k : ℂ)) * (D31 N s * perronNum ((N : ℝ) + (k : ℝ)) s) by ring]
    rw [hD, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  have hPV := perronVert_sum ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N))
    (fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)
    (fun kp => ((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ)) hc T
  have hint : (∫ t : ℝ in (-T)..T, D31 N (c + t * I) * residuePhi N (c + t * I) / (c + t * I))
      = ∫ t : ℝ in (-T)..T,
        (∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
          ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) *
          perronNum (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ)) (c + t * I)) / (c + t * I) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hbridge]
  rw [hint, hPV, Finset.product_eq_sprod, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

/-! ## Provable sub-components of the synthesis `V31 = R1 + o(N/L)` (Theorem 19.5)

These are genuine finite identities preparing the residue-theorem synthesis: the residue sum
`R1` in normal form, and the Perron main term as an additive-convolution partial sum. -/

/-- **`R1` normal form**: unfolding `Φ(1+ρ) = Σ_k κ(k)(N+k)^ρ` gives
`R1 = Σ_ρ Σ_k (m_ρ/(Lρ))·κ(k)·(N+k)^ρ`, a finite `κ`/zero power sum. This is the residue sum
of original (19.6) expressed entirely in finite terms, ready for the `o(N/L)` bound. -/
lemma R1_eq_kappa_zero_sum (N : ℕ) :
    R1 N = ∑ ρ ∈ zetaZeros, ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * (kappa N k : ℂ) *
        ((N : ℂ) + (k : ℂ)) ^ ρ := by
  simp only [R1, residuePhi]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (1 + ρ) - 1 = ρ by ring]
  ring

/-- **Perron main term as a partial sum**: the indicator sum `Σ_{M/(m+n)>1} Λ₃(m)ρ_n` picked up
by the truncated Perron formula equals `Σ_{m+n<M} Λ₃(m)ρ_n` (since `M/(m+n)>1 ⟺ m+n<M` for
`m+n>0`). This identifies the main term of `D31_perron_truncation` with the partial sum of the
additive convolution over `m+n<M`. -/
lemma D31_perron_main_term (N : ℕ) (M : ℝ) :
    ∑ p ∈ (D31Idx N).filter (fun p => 1 < M / (p.1 + p.2 : ℕ)), D31Coeff N p
      = ∑ p ∈ (D31Idx N).filter (fun p => ((p.1 + p.2 : ℕ) : ℝ) < M), D31Coeff N p := by
  have hset : (D31Idx N).filter (fun p => 1 < M / (p.1 + p.2 : ℕ))
      = (D31Idx N).filter (fun p => ((p.1 + p.2 : ℕ) : ℝ) < M) := by
    apply Finset.filter_congr
    intro p hp
    exact one_lt_div (D31_index_pos N p hp)
  rw [hset]

/-- **Truncation error for the `D31·Φ` representation** (Theorem 19.5, finite form): when `N+k`
avoids every base `m+n`, the `κ`-weighted Perron sum deviates from its indicator main term
`2πi·Σ_{N+k>m+n} [κ(k)/(N+k)]Λ₃ρ` by at most the explicit
`Σ ‖[κ/(N+k)]Λ₃ρ‖·2·((N+k)/(m+n))^c/(|log((N+k)/(m+n))|·T)`. Combined with
`D31_phi_perronVert_sum` this bounds the truncated contour integral of `D31·Φ/s`. -/
theorem D31_phi_perron_truncation (N : ℕ)
    (hne : ∀ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
      ((N : ℝ) + (kp.1 : ℝ)) ≠ (kp.2.1 + kp.2.2 : ℕ))
    {c : ℝ} (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ‖∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
        ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2) *
        perronVert (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ)) c T
      - (2 * π * I : ℂ) *
        ∑ kp ∈ ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N)).filter
          (fun kp => 1 < ((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ)),
          ((kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)‖
      ≤ ∑ kp ∈ (Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N),
        ‖(kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2‖ *
        (2 * (Real.exp (c * Real.log (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ))) /
          |Real.log (((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ))| / T)) := by
  apply perronVert_sum_truncation
    ((Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ)).product (D31Idx N))
    (fun kp => (kappa N kp.1 : ℂ) / ((N : ℂ) + (kp.1 : ℂ)) * D31Coeff N kp.2)
    (fun kp => ((N : ℝ) + (kp.1 : ℝ)) / (kp.2.1 + kp.2.2 : ℕ))
  · intro kp hkp
    exact div_pos (phi_base_pos N kp.1 (Finset.mem_product.mp hkp).1)
      (D31_index_pos N kp.2 (Finset.mem_product.mp hkp).2)
  · intro kp hkp
    intro h
    apply hne kp hkp
    have h_eq := (div_eq_one_iff_eq
      (D31_index_pos N kp.2 (Finset.mem_product.mp hkp).2).ne').mp h
    exact_mod_cast h_eq
  · exact hc
  · exact hT

/-! ## The inversion kernel `Φ` is entire, and its residue pickup (Theorem 19.3 Step 1)

`Φ(s) = Σ_k κ(k)(N+k)^{s-1}` is a finite sum of entire Perron numerators (via
`residuePhi_eq_perronNum`), hence entire. The rectangle Cauchy formula
`rectBoundary_div_sub_eq_two_pi_I_mul` then picks up `2πi·Φ(w)` at any complex pole `w` straddled
by the contour — the engine for `Res_{s=1+ρ}[tildeD31·Φ] = (m_ρ/(Lρ))·Φ(1+ρ)`, the summand of `R1`. -/

/-- **`Φ` is entire**: `residuePhi N` is a finite `κ/(N+k)`-weighted sum of the entire Perron
numerators `perronNum (N+k)`, hence complex-differentiable everywhere. -/
lemma differentiable_residuePhi (N : ℕ) : Differentiable ℂ (residuePhi N) := by
  have h : residuePhi N = fun s => ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N k : ℂ) / ((N : ℂ) + (k : ℂ)) * perronNum ((N : ℝ) + (k : ℝ)) s := by
    funext s; exact residuePhi_eq_perronNum N s
  rw [h]
  apply Differentiable.fun_sum
  intro k hk
  exact (differentiable_perronNum _).const_mul _

/-- **Residue pickup for the `Φ` kernel** (Theorem 19.3 Step 1, contour form): for a complex `w`
straddled by the rectangle (`a < w.re < b`, `-T < w.im < T`),
`rectBoundary (fun s => Φ(s)/(s-w)) a b T = 2πi·Φ(w)`. At `w = 1+ρ` this is `2πi·Φ(1+ρ)`, which
multiplied by the simple-pole coefficient `m_ρ/(Lρ)` gives the `R1` summand. -/
theorem residuePhi_perron_residue (N : ℕ) (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => residuePhi N s / (s - w)) a b T = (2 * π * I : ℂ) * residuePhi N w :=
  rectBoundary_div_sub_eq_two_pi_I_mul (residuePhi N) w ha hb hT1 hT2 (differentiable_residuePhi N)

/-- The simple-pole coefficient `c` times the entire kernel `Φ` is again entire. -/
lemma differentiable_residuePhi_const_mul (N : ℕ) (c : ℂ) :
    Differentiable ℂ (fun s => c * residuePhi N s) :=
  (differentiable_residuePhi N).const_mul c

/-! ## Second-order (double-pole) residue pickup at `s = 2` and `s = 1` (Theorem 19.3 Step 1)

The double-pole layers of `tildeD31` (eq. 18.4) are `(M1U/L)/(s-2)²` and `(-C3·M1U)/(s-1)²`.
Their residues against `Φ` are `c·Φ'(w)`, evaluated by the second-order contour engine
`rectBoundary_div_sub_sq_eq_two_pi_I_mul_deriv`. We first identify the complex derivative of `Φ`
with the formal derivative `residuePhiDeriv` (`Φ'` of B4). -/

/-- **`Φ'` is the genuine complex derivative of `Φ`**: `residuePhi N` has derivative
`residuePhiDeriv N s` at every `s`, obtained by differentiating the finite sum of complex powers
`(N+k)^{s-1}` term by term (each base `N+k ≥ 2 > 0`). -/
lemma hasDerivAt_residuePhi (N : ℕ) (s : ℂ) :
    HasDerivAt (residuePhi N) (residuePhiDeriv N s) s := by
  have hbase : ∀ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ), ((N : ℂ) + (k : ℂ)) ≠ 0 := by
    intro k hk
    have hpos := phi_base_pos N k hk
    rw [phi_base_cast N k]
    exact_mod_cast (ne_of_gt hpos)
  rw [show residuePhi N = fun s => ∑ k ∈ Finset.Icc ((2 : ℤ) - (N : ℤ)) (N : ℤ),
      (kappa N k : ℂ) * ((N : ℂ) + (k : ℂ)) ^ (s - 1) from rfl]
  simp only [residuePhiDeriv]
  apply HasDerivAt.fun_sum
  intro k hk
  have h1 : HasDerivAt (fun s : ℂ => s - 1) 1 s := (hasDerivAt_id' (x := s)).sub_const 1
  have h2 := h1.const_cpow (Or.inl (hbase k hk))
  have h3 := h2.const_mul (kappa N k : ℂ)
  exact h3.congr_deriv (by ring)

/-- The complex derivative of `Φ` equals the formal derivative `residuePhiDeriv`. -/
lemma deriv_residuePhi_eq (N : ℕ) (s : ℂ) :
    deriv (residuePhi N) s = residuePhiDeriv N s :=
  (hasDerivAt_residuePhi N s).deriv

/-- **Second-order residue pickup for the `Φ` kernel** (Theorem 19.3 Step 1, contour form):
for a complex `w` straddled by the rectangle,
`rectBoundary (fun s => Φ(s)/(s-w)²) a b T = 2πi·Φ'(w)`. -/
theorem residuePhi_perron_residue_sq (N : ℕ) (w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => residuePhi N s / (s - w) ^ 2) a b T
      = (2 * π * I : ℂ) * residuePhiDeriv N w := by
  rw [rectBoundary_div_sub_sq_eq_two_pi_I_mul_deriv (residuePhi N) w ha hb hT1 hT2
    (differentiable_residuePhi N), deriv_residuePhi_eq]

/-- **Double-pole layer residue pickup** (Theorem 19.3 Step 1): a double-pole coefficient `c`
against `Φ` at `w` gives `rectBoundary (fun s => c·Φ(s)/(s-w)²) a b T = 2πi·c·Φ'(w)`. -/
theorem doublePole_summand_perron_residue (N : ℕ) (c w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => c * residuePhi N s / (s - w) ^ 2) a b T
      = (2 * π * I : ℂ) * (c * residuePhiDeriv N w) := by
  rw [rectBoundary_div_sub_sq_eq_two_pi_I_mul_deriv (fun s => c * residuePhi N s) w
    ha hb hT1 hT2 (differentiable_residuePhi_const_mul N c)]
  rw [deriv_const_mul c (differentiable_residuePhi N w), deriv_residuePhi_eq]

/-- **`s = 2` double-pole residue** of `tildeD31·Φ`: the layer `(M1U/L)/(s-2)²` contributes
`2πi·(M1U/L)·Φ'(2)`. -/
theorem tildeD31_doublePole_two_residue (N : ℕ) {a b T : ℝ}
    (ha : a < (2 : ℂ).re) (hb : (2 : ℂ).re < b)
    (hT1 : -T < (2 : ℂ).im) (hT2 : (2 : ℂ).im < T) :
    rectBoundary (fun s => ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) *
      residuePhi N s / (s - 2) ^ 2) a b T
      = (2 * π * I : ℂ) *
        (((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2) :=
  doublePole_summand_perron_residue N _ 2 ha hb hT1 hT2

/-- **`s = 1` double-pole residue** of `tildeD31·Φ`: the layer `(-C3·M1U)/(s-1)²` contributes
`2πi·(-C3·M1U)·Φ'(1)`. -/
theorem tildeD31_doublePole_one_residue (N : ℕ) {a b T : ℝ}
    (ha : a < (1 : ℂ).re) (hb : (1 : ℂ).re < b)
    (hT1 : -T < (1 : ℂ).im) (hT2 : (1 : ℂ).im < T) :
    rectBoundary (fun s => (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) *
      residuePhi N s / (s - 1) ^ 2) a b T
      = (2 * π * I : ℂ) *
        ((-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1) :=
  doublePole_summand_perron_residue N _ 1 ha hb hT1 hT2

/-- **General simple-pole layer residue pickup**: a simple-pole coefficient `c` against `Φ` at `w`
gives `rectBoundary (fun s => c·Φ(s)/(s-w)) a b T = 2πi·c·Φ(w)`. -/
theorem simplePole_summand_perron_residue (N : ℕ) (c w : ℂ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    rectBoundary (fun s => c * residuePhi N s / (s - w)) a b T
      = (2 * π * I : ℂ) * (c * residuePhi N w) :=
  rectBoundary_div_sub_eq_two_pi_I_mul (fun s => c * residuePhi N s) w ha hb hT1 hT2
    (differentiable_residuePhi_const_mul N c)

/-- **`s = 2` simple-pole residue** of `tildeD31·Φ`: the layer `-(M1U+C0/L)/(s-2)` contributes
`2πi·(-(M1U+C0/L))·Φ(2)`. -/
theorem tildeD31_simplePole_two_residue (N : ℕ) {a b T : ℝ}
    (ha : a < (2 : ℂ).re) (hb : (2 : ℂ).re < b)
    (hT1 : -T < (2 : ℂ).im) (hT2 : (2 : ℂ).im < T) :
    rectBoundary (fun s => (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) *
      residuePhi N s / (s - 2)) a b T
      = (2 * π * I : ℂ) *
        ((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N 2) :=
  simplePole_summand_perron_residue N _ 2 ha hb hT1 hT2

/-- **`s = 1` simple-pole residue** of `tildeD31·Φ`: the layer `g0/(s-1)` contributes
`2πi·g0·Φ(1)`. -/
theorem tildeD31_simplePole_one_residue (N : ℕ) {a b T : ℝ}
    (ha : a < (1 : ℂ).re) (hb : (1 : ℂ).re < b)
    (hT1 : -T < (1 : ℂ).im) (hT2 : (1 : ℂ).im < T) :
    rectBoundary (fun s => (g0 : ℂ) * residuePhi N s / (s - 1)) a b T
      = (2 * π * I : ℂ) * ((g0 : ℂ) * residuePhi N 1) :=
  simplePole_summand_perron_residue N _ 1 ha hb hT1 hT2

/-- **`s = ρ` layer as a superposition of simple-pole residue pickups** (Theorem 19.3): the layer
`∑_ρ (-C3·m_ρ)/(s-ρ)` contributes `2πi·∑_ρ (-C3·m_ρ)·Φ(ρ)` when one rectangle straddles every `ρ`. -/
theorem rhoLayer_eq_perron_residue_sum (N : ℕ) {a b T : ℝ}
    (hstr : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T) :
    ∑ ρ ∈ zetaZeros, rectBoundary (fun s => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
      residuePhi N s / (s - ρ)) a b T
      = (2 * π * I : ℂ) *
        ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ := by
  have hterm : ∀ ρ ∈ zetaZeros,
      rectBoundary (fun s => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        residuePhi N s / (s - ρ)) a b T
      = (2 * π * I : ℂ) * ((-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ) := by
    intro ρ hρ
    obtain ⟨h1, h2, h3, h4⟩ := hstr ρ hρ
    exact simplePole_summand_perron_residue N _ ρ h1 h2 h3 h4
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- **`R1` summand as a complex-pole residue pickup** (Theorem 19.3 Step 1, contour form):
for a zero `ρ` whose simple pole `1+ρ` is straddled by the rectangle,
`rectBoundary (fun s => (m_ρ/(Lρ))·Φ(s)/(s-(1+ρ))) a b T = 2πi·(m_ρ/(Lρ))·Φ(1+ρ)`.
The right side is `2πi` times the `ρ`-summand of `R1`, i.e. the genuine contour realisation of
`Res_{s=1+ρ}[tildeD31·Φ] = (m_ρ/(Lρ))·Φ(1+ρ)` at the kernel level. -/
theorem R1_summand_perron_residue (N : ℕ) (ρ : ℂ) {a b T : ℝ}
    (ha : a < (1 + ρ).re) (hb : (1 + ρ).re < b)
    (hT1 : -T < (1 + ρ).im) (hT2 : (1 + ρ).im < T) :
    rectBoundary (fun s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
      residuePhi N s / (s - (1 + ρ))) a b T
      = (2 * π * I : ℂ) *
        (((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N (1 + ρ)) :=
  rectBoundary_div_sub_eq_two_pi_I_mul
    (fun s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N s) (1 + ρ)
    ha hb hT1 hT2 (differentiable_residuePhi_const_mul N _)

/-- **`R1` as a superposition of complex-pole residue pickups** (Theorem 19.3, finite form):
if one rectangle straddles every zero-pole `1+ρ` (`ρ ∈ zetaZeros`), then
`∑_ρ rectBoundary (fun s => (m_ρ/(Lρ))·Φ(s)/(s-(1+ρ))) a b T = 2πi·R1 N`.
This identifies the full residue sum `R1` with the contour pickup of the simple zero-poles —
the finite, kernel-level content underlying the `o(N/L)` synthesis of Theorem 19.5. -/
theorem R1_eq_perron_residue_sum (N : ℕ) {a b T : ℝ}
    (hstr : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    ∑ ρ ∈ zetaZeros, rectBoundary (fun s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
      residuePhi N s / (s - (1 + ρ))) a b T = (2 * π * I : ℂ) * R1 N := by
  have hterm : ∀ ρ ∈ zetaZeros,
      rectBoundary (fun s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        residuePhi N s / (s - (1 + ρ))) a b T
      = (2 * π * I : ℂ) *
        (((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N (1 + ρ)) := by
    intro ρ hρ
    obtain ⟨h1, h2, h3, h4⟩ := hstr ρ hρ
    exact R1_summand_perron_residue N ρ h1 h2 h3 h4
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rfl

/-! ## Principal-part decomposition of `tildeD31` at a simple zero-pole (Theorem 19.3 Step 1)

`tildeD31` is the explicit finite principal-part sum of (18.4). To apply the residue engine we
isolate the single simple pole `s = 1+ρ₀` that produces the `R1` summand, and show the remaining
principal parts are holomorphic at `1+ρ₀`. Because every zero lies in the open critical strip
`0 < Re ρ < 1`, the point `1+ρ₀` has `1 < Re < 2`, so it automatically avoids the poles at
`s = 2`, `s = 1`, `s = ρ`, and `s = 1+ρ` for `ρ ≠ ρ₀`. -/

/-- Every zero in `zetaZeros` lies in the open critical strip `0 < Re ρ < 1`. -/
lemma zetaZeros_strip (ρ : ℂ) (hρ : ρ ∈ zetaZeros) : 0 < ρ.re ∧ ρ.re < 1 :=
  Goldbach.zetaZerosUpTo_subset_strip zetaTruncRadius ρ hρ

/-- The holomorphic remainder of `tildeD31` after removing the simple pole at `1+ρ₀`:
all principal parts except the `ρ₀`-term of the `1+ρ` layer (the `s=2`, `s=1`, `s=ρ` layers and
the `1+ρ` layer with `ρ₀` erased). The `s=2` double-pole coefficient is folded as `M1U/L`. -/
noncomputable def tildeD31_holoRest (N : ℕ) (ρ₀ : ℂ) (s : ℂ) : ℂ :=
  -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) / (s - 2)
  + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) / (s - 2) ^ 2
  + (g0 : ℂ) / (s - 1)
  - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / (s - 1) ^ 2
  + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (s - ρ)
  + ∑ ρ ∈ zetaZeros.erase ρ₀, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (s - 1 - ρ)

/-- **Principal-part decomposition at `1+ρ₀`**: for `ρ₀ ∈ zetaZeros`,
`tildeD31 N s = (m_ρ₀/(Lρ₀))/(s-(1+ρ₀)) + tildeD31_holoRest N ρ₀ s`.
This isolates the simple zero-pole that produces the `R1` summand. -/
lemma tildeD31_principal_part (N : ℕ) (ρ₀ : ℂ) (hρ₀ : ρ₀ ∈ zetaZeros) (s : ℂ) :
    tildeD31 N s = ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) / (s - (1 + ρ₀))
      + tildeD31_holoRest N ρ₀ s := by
  have hden : s - 1 - ρ₀ = s - (1 + ρ₀) := by ring
  have hfold : (M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * (s - 2) ^ 2)
      = ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) / (s - 2) ^ 2 := by
    rw [div_mul_eq_div_div]
  have hsplit : ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (s - 1 - ρ)
      = ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) / (s - (1 + ρ₀))
        + ∑ ρ ∈ zetaZeros.erase ρ₀,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (s - 1 - ρ) := by
    conv_lhs => rw [← Finset.insert_erase hρ₀]
    rw [Finset.sum_insert (Finset.notMem_erase ρ₀ zetaZeros), hden]
  unfold tildeD31 tildeD31_holoRest
  rw [hfold, hsplit]
  ring

/-- **The remainder is holomorphic at `1+ρ₀`**: `tildeD31_holoRest N ρ₀` is complex-differentiable
at `1+ρ₀` for `ρ₀ ∈ zetaZeros`. The non-collision conditions follow from the critical-strip
location of the zeros (`1 < Re(1+ρ₀) < 2` avoids `2`, `1`, every `ρ`, and `1+ρ` for `ρ ≠ ρ₀`). -/
lemma differentiableAt_tildeD31_holoRest (N : ℕ) (ρ₀ : ℂ) (hρ₀ : ρ₀ ∈ zetaZeros) :
    DifferentiableAt ℂ (tildeD31_holoRest N ρ₀) (1 + ρ₀) := by
  have hstrip := zetaZeros_strip ρ₀ hρ₀
  have h2 : (1 + ρ₀) ≠ (2 : ℂ) := by
    intro h
    have hre : 1 + ρ₀.re = 2 := by have := congrArg Complex.re h; simpa using this
    linarith [hstrip.2]
  have h1 : (1 + ρ₀) ≠ (1 : ℂ) := by
    intro h
    have hre : 1 + ρ₀.re = 1 := by have := congrArg Complex.re h; simpa using this
    linarith [hstrip.1]
  have hρne : ∀ ρ ∈ zetaZeros, (1 + ρ₀) ≠ ρ := by
    intro ρ hρ h
    have hre : 1 + ρ₀.re = ρ.re := by have := congrArg Complex.re h; simpa using this
    linarith [hstrip.1, (zetaZeros_strip ρ hρ).2]
  have herase : ∀ ρ ∈ zetaZeros.erase ρ₀, (1 + ρ₀) ≠ (1 + ρ) := by
    intro ρ hρ h
    have hρne' : ρ ≠ ρ₀ := Finset.ne_of_mem_erase hρ
    have h' : ρ₀ = ρ := by
      have := congrArg (fun z => z - 1) h
      simpa using this
    exact hρne' h'.symm
  have d2 : (1 + ρ₀) - 2 ≠ 0 := sub_ne_zero.mpr h2
  have d1 : (1 + ρ₀) - 1 ≠ 0 := sub_ne_zero.mpr h1
  have d2sq : ((1 + ρ₀) - 2) ^ 2 ≠ 0 := pow_ne_zero 2 d2
  have d1sq : ((1 + ρ₀) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 d1
  have t1 : DifferentiableAt ℂ
      (fun s => -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) / (s - 2)) (1 + ρ₀) :=
    (differentiableAt_const _).div (by fun_prop) d2
  have t2 : DifferentiableAt ℂ
      (fun s => ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) / (s - 2) ^ 2) (1 + ρ₀) :=
    (differentiableAt_const _).div (by fun_prop) d2sq
  have t3 : DifferentiableAt ℂ (fun s => (g0 : ℂ) / (s - 1)) (1 + ρ₀) :=
    (differentiableAt_const _).div (by fun_prop) d1
  have t4 : DifferentiableAt ℂ
      (fun s => (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / (s - 1) ^ 2) (1 + ρ₀) :=
    (differentiableAt_const _).div (by fun_prop) d1sq
  have t5 : DifferentiableAt ℂ
      (fun s => ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (s - ρ)) (1 + ρ₀) := by
    apply DifferentiableAt.fun_sum
    intro ρ hρ
    exact (differentiableAt_const _).div (by fun_prop) (sub_ne_zero.mpr (hρne ρ hρ))
  have t6 : DifferentiableAt ℂ
      (fun s => ∑ ρ ∈ zetaZeros.erase ρ₀,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (s - 1 - ρ)) (1 + ρ₀) := by
    apply DifferentiableAt.fun_sum
    intro ρ hρ
    have hden : (1 + ρ₀) - 1 - ρ ≠ 0 := by
      have heq : (1 + ρ₀) - 1 - ρ = (1 + ρ₀) - (1 + ρ) := by ring
      rw [heq]
      exact sub_ne_zero.mpr (herase ρ hρ)
    exact (differentiableAt_const _).div (by fun_prop) hden
  unfold tildeD31_holoRest
  exact ((((t1.add t2).add t3).sub t4).add t5).add t6

/-- **General holomorphy of the remainder**: `tildeD31_holoRest N ρ₀` is complex-differentiable at
any point `s` avoiding its poles (`2`, `1`, every `ρ ∈ zetaZeros`, and `1+ρ` for `ρ ≠ ρ₀`). -/
lemma differentiableAt_tildeD31_holoRest_of_ne (N : ℕ) (ρ₀ : ℂ) (s : ℂ)
    (h2 : s ≠ (2 : ℂ)) (h1 : s ≠ (1 : ℂ))
    (hρ : ∀ ρ ∈ zetaZeros, s ≠ ρ)
    (herase : ∀ ρ ∈ zetaZeros.erase ρ₀, s ≠ (1 + ρ)) :
    DifferentiableAt ℂ (tildeD31_holoRest N ρ₀) s := by
  have d2 : s - 2 ≠ 0 := sub_ne_zero.mpr h2
  have d1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have d2sq : (s - 2) ^ 2 ≠ 0 := pow_ne_zero 2 d2
  have d1sq : (s - 1) ^ 2 ≠ 0 := pow_ne_zero 2 d1
  have t1 : DifferentiableAt ℂ
      (fun s => -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) / (s - 2)) s :=
    (differentiableAt_const _).div (by fun_prop) d2
  have t2 : DifferentiableAt ℂ
      (fun s => ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) / (s - 2) ^ 2) s :=
    (differentiableAt_const _).div (by fun_prop) d2sq
  have t3 : DifferentiableAt ℂ (fun s => (g0 : ℂ) / (s - 1)) s :=
    (differentiableAt_const _).div (by fun_prop) d1
  have t4 : DifferentiableAt ℂ
      (fun s => (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / (s - 1) ^ 2) s :=
    (differentiableAt_const _).div (by fun_prop) d1sq
  have t5 : DifferentiableAt ℂ
      (fun s => ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (s - ρ)) s := by
    apply DifferentiableAt.fun_sum
    intro ρ hρ'
    exact (differentiableAt_const _).div (by fun_prop) (sub_ne_zero.mpr (hρ ρ hρ'))
  have t6 : DifferentiableAt ℂ
      (fun s => ∑ ρ ∈ zetaZeros.erase ρ₀,
        ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (s - 1 - ρ)) s := by
    apply DifferentiableAt.fun_sum
    intro ρ hρ'
    have hden : s - 1 - ρ ≠ 0 := by
      have heq : s - 1 - ρ = s - (1 + ρ) := by ring
      rw [heq]
      exact sub_ne_zero.mpr (herase ρ hρ')
    exact (differentiableAt_const _).div (by fun_prop) hden
  unfold tildeD31_holoRest
  exact ((((t1.add t2).add t3).sub t4).add t5).add t6

/-- **The holomorphic remainder contributes nothing**: on a closed rectangle avoiding every pole of
`tildeD31_holoRest N ρ₀` (i.e. isolating the single zero-pole `1+ρ₀` from all other poles), the
boundary integral of `H(s)·Φ(s)` vanishes by Cauchy-Goursat (`Φ` is entire, `H` holomorphic there). -/
lemma rectBoundary_holoRest_phi_eq_zero (N : ℕ) (ρ₀ : ℂ) {a b T : ℝ}
    (h2 : (2 : ℂ) ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ))
    (h1 : (1 : ℂ) ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ))
    (hρ : ∀ ρ ∈ zetaZeros, ρ ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ))
    (hρ' : ∀ ρ ∈ zetaZeros.erase ρ₀, (1 + ρ) ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ)) :
    rectBoundary (fun s => tildeD31_holoRest N ρ₀ s * residuePhi N s) a b T = 0 := by
  have hdiff : ∀ s ∈ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ),
      DifferentiableAt ℂ (fun s => tildeD31_holoRest N ρ₀ s * residuePhi N s) s := by
    intro s hs
    refine (differentiableAt_tildeD31_holoRest_of_ne N ρ₀ s ?_ ?_ ?_ ?_).mul
      (differentiable_residuePhi N s)
    · exact fun h => h2 (h ▸ hs)
    · exact fun h => h1 (h ▸ hs)
    · exact fun ρ hρ'' heq => hρ ρ hρ'' (heq ▸ hs)
    · exact fun ρ hρ'' heq => hρ' ρ hρ'' (heq ▸ hs)
  apply rectBoundary_eq_zero_off_countable _ a b T ∅ Set.countable_empty
  · intro s hs
    exact (hdiff s hs).continuousAt.continuousWithinAt
  · intro x hx
    have hxrect : x ∈ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ) :=
      ⟨Set.Ioo_subset_Icc_self hx.1.1, Set.Ioo_subset_Icc_self hx.1.2⟩
    exact hdiff x hxrect

/-- Edge integrability from continuity on a set containing the four edges. -/
lemma rectBoundary_edge_integrable (F : ℂ → ℂ) (a b T : ℝ) (S : Set ℂ)
    (hF : ContinuousOn F S)
    (hbot : ∀ x ∈ uIcc a b, (x : ℂ) + (-T) * I ∈ S)
    (htop : ∀ x ∈ uIcc a b, (x : ℂ) + T * I ∈ S)
    (hright : ∀ t ∈ uIcc (-T) T, (b : ℂ) + t * I ∈ S)
    (hleft : ∀ t ∈ uIcc (-T) T, (a : ℂ) + t * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + (-T) * I)) volume a b ∧
    IntervalIntegrable (fun x : ℝ => F (x + T * I)) volume a b ∧
    IntervalIntegrable (fun t : ℝ => F (b + t * I)) volume (-T) T ∧
    IntervalIntegrable (fun t : ℝ => F (a + t * I)) volume (-T) T := by
  have hcb : ContinuousOn (fun x : ℝ => (x : ℂ) + (-T) * I) (uIcc a b) :=
    (Complex.continuous_ofReal.add continuous_const).continuousOn
  have hct : ContinuousOn (fun x : ℝ => (x : ℂ) + T * I) (uIcc a b) :=
    (Complex.continuous_ofReal.add continuous_const).continuousOn
  have hcr : ContinuousOn (fun t : ℝ => (b : ℂ) + t * I) (uIcc (-T) T) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hcl : ContinuousOn (fun t : ℝ => (a : ℂ) + t * I) (uIcc (-T) T) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  exact ⟨(hF.comp' hcb hbot).intervalIntegrable, (hF.comp' hct htop).intervalIntegrable,
    (hF.comp' hcr hright).intervalIntegrable, (hF.comp' hcl hleft).intervalIntegrable⟩

/-- **Residue of `tildeD31·Φ` at an isolated simple zero-pole** (Theorem 19.3 Step 1, contour form):
on a rectangle straddling `1+ρ₀` but avoiding every other pole of `tildeD31` (`2`, `1`, all `ρ`, and
`1+ρ` for `ρ ≠ ρ₀`), the boundary integral of `tildeD31(s)·Φ(s)` equals
`2πi·(m_ρ₀/(Lρ₀))·Φ(1+ρ₀)`. The principal-part decomposition isolates the simple pole (picked up by
the Cauchy engine), and the holomorphic remainder contributes nothing (Cauchy-Goursat). -/
theorem tildeD31_phi_residue_at_zero_pole (N : ℕ) (ρ₀ : ℂ) (hρ₀ : ρ₀ ∈ zetaZeros)
    {a b T : ℝ}
    (ha : a < (1 + ρ₀).re) (hb : (1 + ρ₀).re < b)
    (hT1 : -T < (1 + ρ₀).im) (hT2 : (1 + ρ₀).im < T)
    (h2 : (2 : ℂ) ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ))
    (h1 : (1 : ℂ) ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ))
    (hρ : ∀ ρ ∈ zetaZeros, ρ ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ))
    (hρ' : ∀ ρ ∈ zetaZeros.erase ρ₀, (1 + ρ) ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ)) :
    rectBoundary (fun s => tildeD31 N s * residuePhi N s) a b T
      = (2 * π * I : ℂ) *
        (((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N (1 + ρ₀)) := by
  have ha' : a < 1 + ρ₀.re := by simpa using ha
  have hb' : 1 + ρ₀.re < b := by simpa using hb
  have hT1' : -T < ρ₀.im := by simpa using hT1
  have hT2' : ρ₀.im < T := by simpa using hT2
  have hdec : ∀ s : ℂ, tildeD31 N s * residuePhi N s
      = ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀))
        + tildeD31_holoRest N ρ₀ s * residuePhi N s := by
    intro s
    rw [tildeD31_principal_part N ρ₀ hρ₀ s, add_mul, div_mul_eq_mul_div₀]
  have hcong : rectBoundary (fun s => tildeD31 N s * residuePhi N s) a b T
      = rectBoundary (fun s =>
          ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀))
          + tildeD31_holoRest N ρ₀ s * residuePhi N s) a b T := by
    apply rectBoundary_congr <;> intro x _ <;> exact hdec _
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ (1 + ρ₀) := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ (1 + ρ₀) := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ (1 + ρ₀) := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ (1 + ρ₀) := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hfC : ContinuousOn
      (fun s => ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀)))
      {(1 + ρ₀)}ᶜ := by
    apply ContinuousOn.div
    · exact (continuous_const.mul (differentiable_residuePhi N).continuous).continuousOn
    · exact continuousOn_id.sub continuousOn_const
    · intro s hs
      exact sub_ne_zero.mpr (by simpa using hs)
  have hfI := rectBoundary_edge_integrable
    (fun s => ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀)))
    a b T {(1 + ρ₀)}ᶜ hfC
    (fun x _ => by simpa using hne_bot x) (fun x _ => by simpa using hne_top x)
    (fun t _ => by simpa using hne_right t) (fun t _ => by simpa using hne_left t)
  have hgC : ContinuousOn (fun s => tildeD31_holoRest N ρ₀ s * residuePhi N s)
      ([[a, b]] ×ℂ [[-T, T]] : Set ℂ) := by
    intro s hs
    exact ((differentiableAt_tildeD31_holoRest_of_ne N ρ₀ s
      (fun h => h2 (h ▸ hs)) (fun h => h1 (h ▸ hs))
      (fun ρ hρ'' heq => hρ ρ hρ'' (heq ▸ hs))
      (fun ρ hρ'' heq => hρ' ρ hρ'' (heq ▸ hs))).mul
      (differentiable_residuePhi N s)).continuousAt.continuousWithinAt
  have hgI := rectBoundary_edge_integrable
    (fun s => tildeD31_holoRest N ρ₀ s * residuePhi N s) a b T
    ([[a, b]] ×ℂ [[-T, T]] : Set ℂ) hgC
    (fun x hx => ⟨by simpa using hx, by simp⟩) (fun x hx => ⟨by simpa using hx, by simp⟩)
    (fun t ht => ⟨by simp, by simpa using ht⟩) (fun t ht => ⟨by simp, by simpa using ht⟩)
  have hadd : rectBoundary (fun s =>
        ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀))
        + tildeD31_holoRest N ρ₀ s * residuePhi N s) a b T
      = rectBoundary
          (fun s => ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀)))
          a b T
        + rectBoundary (fun s => tildeD31_holoRest N ρ₀ s * residuePhi N s) a b T :=
    rectBoundary_add _ _ a b T hfI.1 hfI.2.1 hfI.2.2.1 hfI.2.2.2
      hgI.1 hgI.2.1 hgI.2.2.1 hgI.2.2.2
  rw [hcong, hadd, R1_summand_perron_residue N ρ₀ ha hb hT1 hT2,
    rectBoundary_holoRest_phi_eq_zero N ρ₀ h2 h1 hρ hρ', add_zero]

/-! ## ② The `D31 ↔ tildeD31` bridge (Lemma 18.4a: `D31` is entire; pole layer of `D − tildeD`)

The paper (L282, L2442) stresses that `D31(s) = Σ_{m,n≤N} Λ₃(m)ρ_n(m+n)^{-s}` is a **finite
Dirichlet polynomial, hence an entire function**: all poles belong to the meromorphic approximation
`tildeD31`. Consequently (L2448) the pole-layer bookkeeping of the difference is `D − tildeD = −tildeD`.
We formalize this at the zero-pole residue level: on a rectangle isolating `1+ρ₀`, the closed contour
integral of `(D31 − tildeD31)·Φ` is `−2πi·(m_ρ₀/(Lρ₀))·Φ(1+ρ₀)` (the entire `D31·Φ` contributes `0`). -/

/-- **`D31` is entire** (Lemma 18.4a): a finite sum of entire Perron numerators `perronNum (m+n) (-s)`,
hence complex-differentiable everywhere. -/
lemma differentiable_D31 (N : ℕ) : Differentiable ℂ (D31 N) := by
  have h : D31 N = fun s => ∑ p ∈ D31Idx N,
      (vaughanLambda3 N p.1 : ℂ) * rhoWeight N p.2 * perronNum ((p.1 + p.2 : ℕ) : ℝ) (-s) := by
    funext s
    simp only [D31]
    apply Finset.sum_congr rfl
    intro p hp
    have hb := D31_index_pos N p hp
    have hcast : ((p.1 + p.2 : ℕ) : ℂ) = (((p.1 + p.2 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← perronNum_eq_cpow ((p.1 + p.2 : ℕ) : ℝ) (by exact_mod_cast hb) (-s)]
  rw [h]
  apply Differentiable.fun_sum
  intro p hp
  exact ((differentiable_perronNum _).comp differentiable_id.neg).const_mul _

/-- `D31·Φ` is entire (product of the entire `D31` and the entire inversion kernel `Φ`). -/
lemma differentiable_D31_phi (N : ℕ) :
    Differentiable ℂ (fun s => D31 N s * residuePhi N s) :=
  (differentiable_D31 N).mul (differentiable_residuePhi N)

/-- The closed rectangle contour integral of the entire `D31·Φ` vanishes (Cauchy-Goursat). -/
lemma rectBoundary_D31_phi_eq_zero (N : ℕ) (a b T : ℝ) :
    rectBoundary (fun s => D31 N s * residuePhi N s) a b T = 0 := by
  apply rectBoundary_eq_zero_off_countable _ a b T ∅ Set.countable_empty
  · exact (differentiable_D31_phi N).continuous.continuousOn
  · intro x _
    exact differentiable_D31_phi N x

set_option maxHeartbeats 800000 in
/-- **② Difference-term bridge at an isolated zero-pole** (Lemma 18.4a / L2448, contour form):
on a rectangle straddling `1+ρ₀` and avoiding every other pole,
`∮ (D31(s) − tildeD31(s))·Φ(s) ds = −2πi·(m_ρ₀/(Lρ₀))·Φ(1+ρ₀)`.
Since `D31·Φ` is entire its closed contour integral is `0`, so the difference carries exactly the
negative of the `tildeD31·Φ` residue — the pole-layer identity `D − tildeD = −tildeD`. -/
theorem D31_sub_tildeD31_phi_residue (N : ℕ) (ρ₀ : ℂ) (hρ₀ : ρ₀ ∈ zetaZeros)
    {a b T : ℝ}
    (ha : a < (1 + ρ₀).re) (hb : (1 + ρ₀).re < b)
    (hT1 : -T < (1 + ρ₀).im) (hT2 : (1 + ρ₀).im < T)
    (h2 : (2 : ℂ) ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ))
    (h1 : (1 : ℂ) ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ))
    (hρ : ∀ ρ ∈ zetaZeros, ρ ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ))
    (hρ' : ∀ ρ ∈ zetaZeros.erase ρ₀, (1 + ρ) ∉ ([[a, b]] ×ℂ [[-T, T]] : Set ℂ)) :
    rectBoundary (fun s => (D31 N s - tildeD31 N s) * residuePhi N s) a b T
      = -((2 * π * I : ℂ) *
        (((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N (1 + ρ₀))) := by
  have hdec : ∀ s : ℂ, tildeD31 N s * residuePhi N s
      = ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀))
        + tildeD31_holoRest N ρ₀ s * residuePhi N s := by
    intro s
    rw [tildeD31_principal_part N ρ₀ hρ₀ s, add_mul, div_mul_eq_mul_div₀]
  have hcong : rectBoundary (fun s => (D31 N s - tildeD31 N s) * residuePhi N s) a b T
      = rectBoundary (fun s => D31 N s * residuePhi N s -
          (((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀))
            + tildeD31_holoRest N ρ₀ s * residuePhi N s)) a b T := by
    apply rectBoundary_congr <;> intro x _ <;> rw [sub_mul, hdec]
  have hF0I := rectBoundary_edge_integrable (fun s => D31 N s * residuePhi N s) a b T Set.univ
    (differentiable_D31_phi N).continuous.continuousOn
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
  have ha' : a < 1 + ρ₀.re := by simpa using ha
  have hb' : 1 + ρ₀.re < b := by simpa using hb
  have hT1' : -T < ρ₀.im := by simpa using hT1
  have hT2' : ρ₀.im < T := by simpa using hT2
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ (1 + ρ₀) := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ (1 + ρ₀) := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ (1 + ρ₀) := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ (1 + ρ₀) := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hfC : ContinuousOn
      (fun s => ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀)))
      {(1 + ρ₀)}ᶜ := by
    apply ContinuousOn.div
    · exact (continuous_const.mul (differentiable_residuePhi N).continuous).continuousOn
    · exact continuousOn_id.sub continuousOn_const
    · intro s hs
      exact sub_ne_zero.mpr (by simpa using hs)
  have hfI := rectBoundary_edge_integrable
    (fun s => ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀)))
    a b T {(1 + ρ₀)}ᶜ hfC
    (fun x _ => by simpa using hne_bot x) (fun x _ => by simpa using hne_top x)
    (fun t _ => by simpa using hne_right t) (fun t _ => by simpa using hne_left t)
  have hgC : ContinuousOn (fun s => tildeD31_holoRest N ρ₀ s * residuePhi N s)
      ([[a, b]] ×ℂ [[-T, T]] : Set ℂ) := by
    intro s hs
    exact ((differentiableAt_tildeD31_holoRest_of_ne N ρ₀ s
      (fun h => h2 (h ▸ hs)) (fun h => h1 (h ▸ hs))
      (fun ρ hρ'' heq => hρ ρ hρ'' (heq ▸ hs))
      (fun ρ hρ'' heq => hρ' ρ hρ'' (heq ▸ hs))).mul
      (differentiable_residuePhi N s)).continuousAt.continuousWithinAt
  have hgI := rectBoundary_edge_integrable
    (fun s => tildeD31_holoRest N ρ₀ s * residuePhi N s) a b T
    ([[a, b]] ×ℂ [[-T, T]] : Set ℂ) hgC
    (fun x hx => ⟨by simpa using hx, by simp⟩) (fun x hx => ⟨by simpa using hx, by simp⟩)
    (fun t ht => ⟨by simp, by simpa using ht⟩) (fun t ht => ⟨by simp, by simpa using ht⟩)
  have hPQI : IntervalIntegrable
      (fun x : ℝ => ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N (x + (-T) * I) /
        (x + (-T) * I - (1 + ρ₀)) + tildeD31_holoRest N ρ₀ (x + (-T) * I) * residuePhi N (x + (-T) * I))
      volume a b ∧
    IntervalIntegrable
      (fun x : ℝ => ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N (x + T * I) /
        (x + T * I - (1 + ρ₀)) + tildeD31_holoRest N ρ₀ (x + T * I) * residuePhi N (x + T * I))
      volume a b ∧
    IntervalIntegrable
      (fun t : ℝ => ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N (b + t * I) /
        (b + t * I - (1 + ρ₀)) + tildeD31_holoRest N ρ₀ (b + t * I) * residuePhi N (b + t * I))
      volume (-T) T ∧
    IntervalIntegrable
      (fun t : ℝ => ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N (a + t * I) /
        (a + t * I - (1 + ρ₀)) + tildeD31_holoRest N ρ₀ (a + t * I) * residuePhi N (a + t * I))
      volume (-T) T :=
    ⟨hfI.1.add hgI.1, hfI.2.1.add hgI.2.1, hfI.2.2.1.add hgI.2.2.1, hfI.2.2.2.add hgI.2.2.2⟩
  have hsub : rectBoundary (fun s => D31 N s * residuePhi N s -
        (((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀))
          + tildeD31_holoRest N ρ₀ s * residuePhi N s)) a b T
      = rectBoundary (fun s => D31 N s * residuePhi N s) a b T
        - rectBoundary (fun s =>
            ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀))
            + tildeD31_holoRest N ρ₀ s * residuePhi N s) a b T :=
    rectBoundary_sub _ _ a b T hF0I.1 hF0I.2.1 hF0I.2.2.1 hF0I.2.2.2
      hPQI.1 hPQI.2.1 hPQI.2.2.1 hPQI.2.2.2
  have hadd : rectBoundary (fun s =>
        ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀))
        + tildeD31_holoRest N ρ₀ s * residuePhi N s) a b T
      = rectBoundary (fun s =>
          ((zetaZeroMult ρ₀ : ℂ) / ((logN N : ℂ) * ρ₀)) * residuePhi N s / (s - (1 + ρ₀))) a b T
        + rectBoundary (fun s => tildeD31_holoRest N ρ₀ s * residuePhi N s) a b T :=
    rectBoundary_add _ _ a b T hfI.1 hfI.2.1 hfI.2.2.1 hfI.2.2.2
      hgI.1 hgI.2.1 hgI.2.2.1 hgI.2.2.2
  rw [hcong, hsub, hadd, rectBoundary_D31_phi_eq_zero N a b T,
    R1_summand_perron_residue N ρ₀ ha hb hT1 hT2,
    rectBoundary_holoRest_phi_eq_zero N ρ₀ h2 h1 hρ hρ']
  ring

/-! ## Multi-pole residue summation of the zero-pole layer (Theorem 19.3 Step 1, full sum)

The single-pole engine picks up one `R1` summand at a time. Here we assemble the **whole** `1+ρ`
simple zero-pole layer of `tildeD31` and show that its `Φ`-weighted contour integral over a rectangle
straddling *every* zero-pole equals `2πi·R1 N` — the genuine multi-pole residue summation underlying
`R1 = ∑_ρ Res_{s=1+ρ}[tildeD31·Φ]`. The assembly uses finite-sum linearity of `rectBoundary`. -/

/-- The `1+ρ` simple zero-pole layer of `tildeD31`: `∑_ρ (m_ρ/(Lρ))/(s-(1+ρ))`. -/
noncomputable def tildeD31_zeroLayer (N : ℕ) (s : ℂ) : ℂ :=
  ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) / (s - 1 - ρ)

/-- Pointwise: the `Φ`-weighted zero-pole layer is the sum of the single-pole residue kernels. -/
lemma tildeD31_zeroLayer_mul_phi (N : ℕ) (s : ℂ) :
    tildeD31_zeroLayer N s * residuePhi N s
      = ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          residuePhi N s / (s - (1 + ρ)) := by
  simp only [tildeD31_zeroLayer, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hden : s - 1 - ρ = s - (1 + ρ) := by ring
  rw [div_mul_eq_mul_div₀, hden]

/-- **Multi-pole residue summation of the zero-pole layer** (Theorem 19.3 Step 1, contour form):
if one rectangle straddles every zero-pole `1+ρ` (`ρ ∈ zetaZeros`), then
`∮ (∑_ρ (m_ρ/(Lρ))/(s-(1+ρ)))·Φ(s) ds = 2πi·R1 N`. -/
theorem rectBoundary_zeroLayer_phi_eq_two_pi_I_mul_R1 (N : ℕ) {a b T : ℝ}
    (hstr : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    rectBoundary (fun s => tildeD31_zeroLayer N s * residuePhi N s) a b T
      = (2 * π * I : ℂ) * R1 N := by
  have hcong : rectBoundary (fun s => tildeD31_zeroLayer N s * residuePhi N s) a b T
      = rectBoundary (fun s => ∑ ρ ∈ zetaZeros, ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
          residuePhi N s / (s - (1 + ρ))) a b T := by
    apply rectBoundary_congr <;> intro x _ <;> rw [tildeD31_zeroLayer_mul_phi]
  have hI : ∀ ρ ∈ zetaZeros,
      IntervalIntegrable (fun x : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        residuePhi N (x + (-T) * I) / (x + (-T) * I - (1 + ρ))) volume a b ∧
      IntervalIntegrable (fun x : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        residuePhi N (x + T * I) / (x + T * I - (1 + ρ))) volume a b ∧
      IntervalIntegrable (fun t : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        residuePhi N (b + t * I) / (b + t * I - (1 + ρ))) volume (-T) T ∧
      IntervalIntegrable (fun t : ℝ => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) *
        residuePhi N (a + t * I) / (a + t * I - (1 + ρ))) volume (-T) T := by
    intro ρ hρ
    obtain ⟨ha, hb, hT1, hT2⟩ := hstr ρ hρ
    have ha' : a < 1 + ρ.re := by simpa using ha
    have hb' : 1 + ρ.re < b := by simpa using hb
    have hT1' : -T < ρ.im := by simpa using hT1
    have hT2' : ρ.im < T := by simpa using hT2
    have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ (1 + ρ) := by
      intro x h; have := congrArg Complex.im h; simp at this; linarith
    have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ (1 + ρ) := by
      intro x h; have := congrArg Complex.im h; simp at this; linarith
    have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ (1 + ρ) := by
      intro t h; have := congrArg Complex.re h; simp at this; linarith
    have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ (1 + ρ) := by
      intro t h; have := congrArg Complex.re h; simp at this; linarith
    have hfC : ContinuousOn
        (fun s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N s / (s - (1 + ρ)))
        {(1 + ρ)}ᶜ := by
      apply ContinuousOn.div
      · exact (continuous_const.mul (differentiable_residuePhi N).continuous).continuousOn
      · exact continuousOn_id.sub continuousOn_const
      · intro s hs; exact sub_ne_zero.mpr (by simpa using hs)
    exact rectBoundary_edge_integrable _ a b T {(1 + ρ)}ᶜ hfC
      (fun x _ => by simpa using hne_bot x) (fun x _ => by simpa using hne_top x)
      (fun t _ => by simpa using hne_right t) (fun t _ => by simpa using hne_left t)
  rw [hcong, rectBoundary_finset_sum zetaZeros
      (fun ρ s => ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N s / (s - (1 + ρ)))
      a b T
      (fun ρ hρ => (hI ρ hρ).1) (fun ρ hρ => (hI ρ hρ).2.1)
      (fun ρ hρ => (hI ρ hρ).2.2.1) (fun ρ hρ => (hI ρ hρ).2.2.2),
    R1_eq_perron_residue_sum N hstr]

/-! ## Full residue inventory of `tildeD31·Φ` (Theorem 19.3, all six layers)

We assemble the boundary integral of `tildeD31·Φ` over a rectangle straddling **all** poles
(`2`, `1`, every `ρ`, every `1+ρ`) into `2πi` times the sum of the six layer residues:
the four explicit scalar layers at `2` and `1`, the zero-pole layer (`R1`), and the `ρ`-layer. -/

/-- Edge-integrability of a single scaled kernel `c·Φ(s)/(s-w)^k` when the rectangle straddles `w`. -/
lemma kernel_mul_phi_edge_integrable (N : ℕ) (c w : ℂ) (k : ℕ) {a b T : ℝ}
    (ha : a < w.re) (hb : w.re < b) (hT1 : -T < w.im) (hT2 : w.im < T) :
    IntervalIntegrable (fun x : ℝ => c * residuePhi N (x + (-T) * I) / (x + (-T) * I - w) ^ k)
        volume a b ∧
    IntervalIntegrable (fun x : ℝ => c * residuePhi N (x + T * I) / (x + T * I - w) ^ k)
        volume a b ∧
    IntervalIntegrable (fun t : ℝ => c * residuePhi N (b + t * I) / (b + t * I - w) ^ k)
        volume (-T) T ∧
    IntervalIntegrable (fun t : ℝ => c * residuePhi N (a + t * I) / (a + t * I - w) ^ k)
        volume (-T) T := by
  have hne_bot : ∀ x : ℝ, (x : ℂ) + (-T) * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_top : ∀ x : ℝ, (x : ℂ) + T * I ≠ w := by
    intro x h; have := congrArg Complex.im h; simp at this; linarith
  have hne_right : ∀ t : ℝ, (b : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hne_left : ∀ t : ℝ, (a : ℂ) + t * I ≠ w := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hfC : ContinuousOn (fun s => c * residuePhi N s / (s - w) ^ k) {w}ᶜ := by
    apply ContinuousOn.div
    · exact (continuous_const.mul (differentiable_residuePhi N).continuous).continuousOn
    · exact ((continuousOn_id.sub continuousOn_const).pow k)
    · intro s hs; exact pow_ne_zero k (sub_ne_zero.mpr (by simpa using hs))
  exact rectBoundary_edge_integrable _ a b T {w}ᶜ hfC
    (fun x _ => by simpa using hne_bot x) (fun x _ => by simpa using hne_top x)
    (fun t _ => by simpa using hne_right t) (fun t _ => by simpa using hne_left t)

/-- The `ρ` simple-pole layer of `tildeD31`: `∑_ρ (-C3·m_ρ)/(s-ρ)`. -/
noncomputable def tildeD31_rhoLayer (N : ℕ) (s : ℂ) : ℂ :=
  ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) / (s - ρ)

/-- The four explicit scalar layers of `tildeD31` at `2` and `1` (eq. 18.4, first four terms). -/
noncomputable def tildeD31_explicitPart (N : ℕ) (s : ℂ) : ℂ :=
  -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) / (s - 2)
  + (M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * (s - 2) ^ 2)
  + (g0 : ℂ) / (s - 1)
  - (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / (s - 1) ^ 2

/-- **Layer decomposition**: `tildeD31 = explicitPart + zeroLayer + rhoLayer`. -/
lemma tildeD31_layer_decomp (N : ℕ) (s : ℂ) :
    tildeD31 N s = tildeD31_explicitPart N s + tildeD31_zeroLayer N s + tildeD31_rhoLayer N s := by
  simp only [tildeD31, tildeD31_explicitPart, tildeD31_zeroLayer, tildeD31_rhoLayer]

/-- Pointwise: the `Φ`-weighted `ρ`-layer is the sum of single-pole residue kernels. -/
lemma tildeD31_rhoLayer_mul_phi (N : ℕ) (s : ℂ) :
    tildeD31_rhoLayer N s * residuePhi N s
      = ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N s / (s - ρ) := by
  simp only [tildeD31_rhoLayer, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [div_mul_eq_mul_div₀]

/-- **Multi-pole residue summation of the `ρ`-layer** (Theorem 19.3): if one rectangle straddles
every `ρ`, then `∮ (∑_ρ (-C3·m_ρ)/(s-ρ))·Φ(s) ds = 2πi·∑_ρ (-C3·m_ρ)·Φ(ρ)`. -/
theorem rectBoundary_rhoLayer_phi (N : ℕ) {a b T : ℝ}
    (hstr : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T) :
    rectBoundary (fun s => tildeD31_rhoLayer N s * residuePhi N s) a b T
      = (2 * π * I : ℂ) *
        ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ := by
  have hcong : rectBoundary (fun s => tildeD31_rhoLayer N s * residuePhi N s) a b T
      = rectBoundary (fun s => ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
          residuePhi N s / (s - ρ)) a b T := by
    apply rectBoundary_congr <;> intro x _ <;> rw [tildeD31_rhoLayer_mul_phi]
  have hI : ∀ ρ ∈ zetaZeros,
      IntervalIntegrable (fun x : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        residuePhi N (x + (-T) * I) / (x + (-T) * I - ρ)) volume a b ∧
      IntervalIntegrable (fun x : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        residuePhi N (x + T * I) / (x + T * I - ρ)) volume a b ∧
      IntervalIntegrable (fun t : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        residuePhi N (b + t * I) / (b + t * I - ρ)) volume (-T) T ∧
      IntervalIntegrable (fun t : ℝ => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) *
        residuePhi N (a + t * I) / (a + t * I - ρ)) volume (-T) T := by
    intro ρ hρ
    obtain ⟨ha, hb, hT1, hT2⟩ := hstr ρ hρ
    have h := kernel_mul_phi_edge_integrable N (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) ρ 1
      ha hb hT1 hT2
    simpa only [pow_one] using h
  rw [hcong, rectBoundary_finset_sum zetaZeros
      (fun ρ s => (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N s / (s - ρ)) a b T
      (fun ρ hρ => (hI ρ hρ).1) (fun ρ hρ => (hI ρ hρ).2.1)
      (fun ρ hρ => (hI ρ hρ).2.2.1) (fun ρ hρ => (hI ρ hρ).2.2.2),
    rhoLayer_eq_perron_residue_sum N hstr]

/-- Pointwise: the `Φ`-weighted explicit part is the sum of its four scalar residue kernels. -/
lemma tildeD31_explicitPart_mul_phi (N : ℕ) (s : ℂ) :
    tildeD31_explicitPart N s * residuePhi N s
      = (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N s / (s - 2)
        + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhi N s / (s - 2) ^ 2
        + (g0 : ℂ) * residuePhi N s / (s - 1)
        + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhi N s / (s - 1) ^ 2 := by
  simp only [tildeD31_explicitPart, add_mul, sub_mul, div_mul_eq_mul_div₀, div_eq_mul_inv,
    mul_inv, inv_pow]
  ring

/-- **Residue pickup of the four explicit scalar layers** (Theorem 19.3): on a rectangle straddling
`2` and `1`, `∮ explicitPart·Φ = 2πi·(-(M1U+C0/L)·Φ(2) + (M1U/L)·Φ'(2) + g0·Φ(1) + (-C3·M1U)·Φ'(1))`. -/
theorem rectBoundary_explicitPart_phi (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T) :
    rectBoundary (fun s => tildeD31_explicitPart N s * residuePhi N s) a b T
      = (2 * π * I : ℂ) *
        ((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N 2
          + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2
          + (g0 : ℂ) * residuePhi N 1
          + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1) := by
  obtain ⟨ha2, hb2, hT12, hT22⟩ := h2
  obtain ⟨ha1, hb1, hT11, hT21⟩ := h1
  set c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) with hc1
  set c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ) with hc2
  set c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) with hc4
  have hI1 := kernel_mul_phi_edge_integrable N c1 2 1 ha2 hb2 hT12 hT22
  have hI2 := kernel_mul_phi_edge_integrable N c2 2 2 ha2 hb2 hT12 hT22
  have hI3 := kernel_mul_phi_edge_integrable N (g0 : ℂ) 1 1 ha1 hb1 hT11 hT21
  have hI4 := kernel_mul_phi_edge_integrable N c4 1 2 ha1 hb1 hT11 hT21
  simp only [pow_one] at hI1 hI3
  have hcong : rectBoundary (fun s => tildeD31_explicitPart N s * residuePhi N s) a b T
      = rectBoundary (fun s => c1 * residuePhi N s / (s - 2)
          + (c2 * residuePhi N s / (s - 2) ^ 2
            + ((g0 : ℂ) * residuePhi N s / (s - 1)
              + c4 * residuePhi N s / (s - 1) ^ 2))) a b T := by
    apply rectBoundary_congr <;> intro x _ <;>
      rw [tildeD31_explicitPart_mul_phi] <;> ring
  rw [hcong]
  rw [show (fun s => c1 * residuePhi N s / (s - 2)
        + (c2 * residuePhi N s / (s - 2) ^ 2
          + ((g0 : ℂ) * residuePhi N s / (s - 1) + c4 * residuePhi N s / (s - 1) ^ 2)))
      = ((fun s => c1 * residuePhi N s / (s - 2))
        + (fun s => c2 * residuePhi N s / (s - 2) ^ 2
          + ((g0 : ℂ) * residuePhi N s / (s - 1) + c4 * residuePhi N s / (s - 1) ^ 2))) from rfl]
  rw [rectBoundary_add (fun s => c1 * residuePhi N s / (s - 2))
      (fun s => c2 * residuePhi N s / (s - 2) ^ 2
        + ((g0 : ℂ) * residuePhi N s / (s - 1) + c4 * residuePhi N s / (s - 1) ^ 2)) a b T
      hI1.1 hI1.2.1 hI1.2.2.1 hI1.2.2.2
      (hI2.1.add (hI3.1.add hI4.1)) (hI2.2.1.add (hI3.2.1.add hI4.2.1))
      (hI2.2.2.1.add (hI3.2.2.1.add hI4.2.2.1)) (hI2.2.2.2.add (hI3.2.2.2.add hI4.2.2.2))]
  rw [show (fun s => c2 * residuePhi N s / (s - 2) ^ 2
        + ((g0 : ℂ) * residuePhi N s / (s - 1) + c4 * residuePhi N s / (s - 1) ^ 2))
      = ((fun s => c2 * residuePhi N s / (s - 2) ^ 2)
        + (fun s => (g0 : ℂ) * residuePhi N s / (s - 1) + c4 * residuePhi N s / (s - 1) ^ 2)) from rfl]
  rw [rectBoundary_add (fun s => c2 * residuePhi N s / (s - 2) ^ 2)
      (fun s => (g0 : ℂ) * residuePhi N s / (s - 1) + c4 * residuePhi N s / (s - 1) ^ 2) a b T
      hI2.1 hI2.2.1 hI2.2.2.1 hI2.2.2.2
      (hI3.1.add hI4.1) (hI3.2.1.add hI4.2.1)
      (hI3.2.2.1.add hI4.2.2.1) (hI3.2.2.2.add hI4.2.2.2)]
  rw [show (fun s => (g0 : ℂ) * residuePhi N s / (s - 1) + c4 * residuePhi N s / (s - 1) ^ 2)
      = ((fun s => (g0 : ℂ) * residuePhi N s / (s - 1))
        + (fun s => c4 * residuePhi N s / (s - 1) ^ 2)) from rfl]
  rw [rectBoundary_add (fun s => (g0 : ℂ) * residuePhi N s / (s - 1))
      (fun s => c4 * residuePhi N s / (s - 1) ^ 2) a b T
      hI3.1 hI3.2.1 hI3.2.2.1 hI3.2.2.2 hI4.1 hI4.2.1 hI4.2.2.1 hI4.2.2.2]
  rw [hc1, hc2, hc4,
    tildeD31_simplePole_two_residue N ha2 hb2 hT12 hT22,
    tildeD31_doublePole_two_residue N ha2 hb2 hT12 hT22,
    tildeD31_simplePole_one_residue N ha1 hb1 hT11 hT21,
    tildeD31_doublePole_one_residue N ha1 hb1 hT11 hT21]
  ring

/-- The explicit part is holomorphic off `2` and `1`. -/
lemma differentiableAt_explicitPart (N : ℕ) (s : ℂ) (h2 : s ≠ 2) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (tildeD31_explicitPart N) s := by
  have d2 : s - 2 ≠ 0 := sub_ne_zero.mpr h2
  have d1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have t1 : DifferentiableAt ℂ
      (fun s => -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) / (s - 2)) s :=
    (differentiableAt_const _).div (by fun_prop) d2
  have t2 : DifferentiableAt ℂ
      (fun s => (M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * (s - 2) ^ 2)) s := by
    have heq : (fun s => (M1U (paramP N : ℝ) : ℂ) / ((logN N : ℂ) * (s - 2) ^ 2))
        = (fun s => ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) / (s - 2) ^ 2) := by
      funext s; rw [div_div]
    rw [heq]
    exact (differentiableAt_const _).div (by fun_prop) (pow_ne_zero 2 d2)
  have t3 : DifferentiableAt ℂ (fun s => (g0 : ℂ) / (s - 1)) s :=
    (differentiableAt_const _).div (by fun_prop) d1
  have t4 : DifferentiableAt ℂ
      (fun s => (constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) / (s - 1) ^ 2) s :=
    (differentiableAt_const _).div (by fun_prop) (pow_ne_zero 2 d1)
  unfold tildeD31_explicitPart
  exact ((t1.add t2).add t3).sub t4

/-- The zero-pole layer is holomorphic off every `1+ρ`. -/
lemma differentiableAt_zeroLayer (N : ℕ) (s : ℂ) (h : ∀ ρ ∈ zetaZeros, s ≠ 1 + ρ) :
    DifferentiableAt ℂ (tildeD31_zeroLayer N) s := by
  unfold tildeD31_zeroLayer
  apply DifferentiableAt.fun_sum
  intro ρ hρ
  apply DifferentiableAt.div (differentiableAt_const _) (by fun_prop)
  have heq : s - 1 - ρ = s - (1 + ρ) := by ring
  rw [heq]; exact sub_ne_zero.mpr (h ρ hρ)

/-- The `ρ`-layer is holomorphic off every `ρ`. -/
lemma differentiableAt_rhoLayer (N : ℕ) (s : ℂ) (h : ∀ ρ ∈ zetaZeros, s ≠ ρ) :
    DifferentiableAt ℂ (tildeD31_rhoLayer N) s := by
  unfold tildeD31_rhoLayer
  apply DifferentiableAt.fun_sum
  intro ρ hρ
  exact (differentiableAt_const _).div (by fun_prop) (sub_ne_zero.mpr (h ρ hρ))

/-- **Full residue inventory of `tildeD31·Φ`** (Theorem 19.3, all six layers assembled): on a
rectangle straddling every pole (`2`, `1`, every `ρ`, every `1+ρ`), the boundary integral of
`tildeD31(s)·Φ(s)` equals `2πi` times the sum of all six layer residues — the four explicit scalar
residues at `2` and `1`, the zero-pole sum `R1`, and the `ρ`-layer sum. This is the complete
kernel-level residue identity underlying the `V31 = R1 + o(N/L)` synthesis. -/
theorem tildeD31_phi_full_residue (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    rectBoundary (fun s => tildeD31 N s * residuePhi N s) a b T
      = (2 * π * I : ℂ) *
        ((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N 2
          + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2
          + (g0 : ℂ) * residuePhi N 1
          + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1
          + R1 N
          + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ) := by
  -- pole-avoidance set and edge membership
  set S : Set ℂ := {s | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)}
    with hS
  have hbot : ∀ x ∈ uIcc a b, (x : ℂ) + (-T) * I ∈ S := by
    intro x _
    have him : ((x : ℂ) + (-T) * I).im = -T := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Complex.im h; rw [him] at this; linarith [h2.2.2.1]
    · intro h; have := congrArg Complex.im h; rw [him] at this; linarith [h1.2.2.1]
    · intro ρ hm h; have := congrArg Complex.im h; rw [him] at this; linarith [(hρ ρ hm).2.2.1]
    · intro ρ hm h; have := congrArg Complex.im h; rw [him] at this; linarith [(h1ρ ρ hm).2.2.1]
  have htop : ∀ x ∈ uIcc a b, (x : ℂ) + T * I ∈ S := by
    intro x _
    have him : ((x : ℂ) + T * I).im = T := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Complex.im h; rw [him] at this; linarith [h2.2.2.2]
    · intro h; have := congrArg Complex.im h; rw [him] at this; linarith [h1.2.2.2]
    · intro ρ hm h; have := congrArg Complex.im h; rw [him] at this; linarith [(hρ ρ hm).2.2.2]
    · intro ρ hm h; have := congrArg Complex.im h; rw [him] at this; linarith [(h1ρ ρ hm).2.2.2]
  have hright : ∀ t ∈ uIcc (-T) T, (b : ℂ) + t * I ∈ S := by
    intro t _
    have hre : ((b : ℂ) + t * I).re = b := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Complex.re h; rw [hre] at this; linarith [h2.2.1]
    · intro h; have := congrArg Complex.re h; rw [hre] at this; linarith [h1.2.1]
    · intro ρ hm h; have := congrArg Complex.re h; rw [hre] at this; linarith [(hρ ρ hm).2.1]
    · intro ρ hm h; have := congrArg Complex.re h; rw [hre] at this; linarith [(h1ρ ρ hm).2.1]
  have hleft : ∀ t ∈ uIcc (-T) T, (a : ℂ) + t * I ∈ S := by
    intro t _
    have hre : ((a : ℂ) + t * I).re = a := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Complex.re h; rw [hre] at this; linarith [h2.1]
    · intro h; have := congrArg Complex.re h; rw [hre] at this; linarith [h1.1]
    · intro ρ hm h; have := congrArg Complex.re h; rw [hre] at this; linarith [(hρ ρ hm).1]
    · intro ρ hm h; have := congrArg Complex.re h; rw [hre] at this; linarith [(h1ρ ρ hm).1]
  -- continuity of each part on S
  have hcontE : ContinuousOn (fun s => tildeD31_explicitPart N s * residuePhi N s) S := by
    intro s hs
    exact ((differentiableAt_explicitPart N s hs.1 hs.2.1).mul
      (differentiable_residuePhi N s)).continuousAt.continuousWithinAt
  have hcontZ : ContinuousOn (fun s => tildeD31_zeroLayer N s * residuePhi N s) S := by
    intro s hs
    exact ((differentiableAt_zeroLayer N s hs.2.2.2).mul
      (differentiable_residuePhi N s)).continuousAt.continuousWithinAt
  have hcontR : ContinuousOn (fun s => tildeD31_rhoLayer N s * residuePhi N s) S := by
    intro s hs
    exact ((differentiableAt_rhoLayer N s hs.2.2.1).mul
      (differentiable_residuePhi N s)).continuousAt.continuousWithinAt
  have hIE := rectBoundary_edge_integrable _ a b T S hcontE hbot htop hright hleft
  have hIZ := rectBoundary_edge_integrable _ a b T S hcontZ hbot htop hright hleft
  have hIR := rectBoundary_edge_integrable _ a b T S hcontR hbot htop hright hleft
  -- decompose and peel
  have hcong : rectBoundary (fun s => tildeD31 N s * residuePhi N s) a b T
      = rectBoundary (fun s => tildeD31_explicitPart N s * residuePhi N s
          + (tildeD31_zeroLayer N s * residuePhi N s
            + tildeD31_rhoLayer N s * residuePhi N s)) a b T := by
    apply rectBoundary_congr <;> intro x _ <;> rw [tildeD31_layer_decomp] <;> ring
  rw [hcong]
  rw [show (fun s => tildeD31_explicitPart N s * residuePhi N s
        + (tildeD31_zeroLayer N s * residuePhi N s + tildeD31_rhoLayer N s * residuePhi N s))
      = ((fun s => tildeD31_explicitPart N s * residuePhi N s)
        + (fun s => tildeD31_zeroLayer N s * residuePhi N s
          + tildeD31_rhoLayer N s * residuePhi N s)) from rfl]
  rw [rectBoundary_add (fun s => tildeD31_explicitPart N s * residuePhi N s)
      (fun s => tildeD31_zeroLayer N s * residuePhi N s + tildeD31_rhoLayer N s * residuePhi N s)
      a b T hIE.1 hIE.2.1 hIE.2.2.1 hIE.2.2.2
      (hIZ.1.add hIR.1) (hIZ.2.1.add hIR.2.1)
      (hIZ.2.2.1.add hIR.2.2.1) (hIZ.2.2.2.add hIR.2.2.2)]
  rw [show (fun s => tildeD31_zeroLayer N s * residuePhi N s + tildeD31_rhoLayer N s * residuePhi N s)
      = ((fun s => tildeD31_zeroLayer N s * residuePhi N s)
        + (fun s => tildeD31_rhoLayer N s * residuePhi N s)) from rfl]
  rw [rectBoundary_add (fun s => tildeD31_zeroLayer N s * residuePhi N s)
      (fun s => tildeD31_rhoLayer N s * residuePhi N s) a b T
      hIZ.1 hIZ.2.1 hIZ.2.2.1 hIZ.2.2.2 hIR.1 hIR.2.1 hIR.2.2.1 hIR.2.2.2]
  rw [rectBoundary_explicitPart_phi N h2 h1,
    rectBoundary_zeroLayer_phi_eq_two_pi_I_mul_R1 N h1ρ,
    rectBoundary_rhoLayer_phi N hρ]
  ring

/-! ### ④ The `ρ`-layer residue is `o(N/L)`

Since every `ρ ∈ zetaZeros` lies in the critical strip (`Re ρ < 1`, `zeta_zeros_critical_strip`),
Lemma 19.1 (`residuePhi_norm_le_of_lt_one`) gives `‖Φ(ρ)‖ ≤ 2^{Re ρ-1}·Σ|κ| ≤ Σ|κ|`, with **no**
`N`-growth factor.  The `Icc` κ-sum is bounded by the `P·L²` majorant (`sum_kappa_Icc_le_P`,
bridging to `sum_kappa_le`), so each `‖Φ(ρ)‖ ≤ 2P(1+log(N+1))²`.  Multiplying by the fixed
coefficients `-C3·m_ρ` and summing over the finite zero set, the `ρ`-layer residue is dominated by
`C·2P(1+log(N+1))²` with `C = Σ‖-C3·m_ρ‖` independent of `N`; dividing by `N/L` and using
`(1+log(N+1))² ≤ 9L²`, `N⁻¹ = e^{-log N} ≤ e^{-√log N}` reduces this to
`18C·P·L⁴·e^{-√log N} → 0`.  This is the `ρ`-layer companion of `residue_cancellation_at_one`. -/

/-- The `Icc` κ-sum is bounded by the `P·L²` majorant (bridge to `sum_kappa_le`). -/
lemma sum_kappa_Icc_le_P (N : ℕ) (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|
      ≤ 1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
  have hsum := sum_kappa_le N hP
  have hinj : Function.Injective (fun k : ℕ => (k : ℤ) - (N : ℤ)) := by
    intro a b hab
    have h : (a : ℤ) = (b : ℤ) := by
      have h' := congrArg (fun z : ℤ => z + (N : ℤ)) hab
      simpa [sub_add_cancel] using h'
    exact Nat.cast_injective h
  have hsubset : Finset.Icc (2 - (N : ℤ)) (N : ℤ) ⊆
      (Finset.range (2 * N + 1)).map ⟨fun k : ℕ => (k : ℤ) - (N : ℤ), hinj⟩ := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have h0 : (0 : ℤ) ≤ k + (N : ℤ) := by omega
    have htoNat : ((k + (N : ℤ)).toNat : ℤ) = k + (N : ℤ) := Int.toNat_of_nonneg h0
    refine Finset.mem_map.mpr ⟨(k + (N : ℤ)).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hlt : ((k + (N : ℤ)).toNat : ℤ) < 2 * (N : ℤ) + 1 := by rw [htoNat]; omega
      exact_mod_cast hlt
    · change ((k + (N : ℤ)).toNat : ℤ) - (N : ℤ) = k
      rw [htoNat]; ring
  have hsumle0 : (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
      ≤ ∑ k ∈ (Finset.range (2 * N + 1)).map ⟨fun k : ℕ => (k : ℤ) - (N : ℤ), hinj⟩,
          |kappa N k| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun x _ _ => abs_nonneg _)
  have hmap : (∑ k ∈ (Finset.range (2 * N + 1)).map ⟨fun k : ℕ => (k : ℤ) - (N : ℤ), hinj⟩,
        |kappa N k|)
      = ∑ k ∈ Finset.range (2 * N + 1), |kappa N ((k : ℤ) - (N : ℤ))| := by
    rw [Finset.sum_map]; rfl
  rw [hmap] at hsumle0
  exact hsumle0.trans hsum

/-- For `Re s < 1`, `‖Φ(s)‖ ≤ 2P(1+log(N+1))²` (no `N`-growth; the `2^{Re s-1} ≤ 1` collapse). -/
lemma residuePhi_norm_le_lt_one_B (N : ℕ) (s : ℂ) (hs1 : s.re < 1) (hN : 2 ≤ N)
    (hP : 2 * paramP N * paramP N ≤ (N : ℝ)) :
    ‖residuePhi N s‖ ≤ 2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
  have h1 := residuePhi_norm_le_of_lt_one N s hs1 hN
  have h2 : (2 : ℝ) ^ (s.re - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hsum := sum_kappa_Icc_le_P N hP
  have hK := one_add_PhiConst_le N hN
  have hnn : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
    Finset.sum_nonneg (fun x _ => abs_nonneg _)
  calc ‖residuePhi N s‖
      ≤ 2 ^ (s.re - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := h1
    _ ≤ 1 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
        mul_le_mul_of_nonneg_right h2 hnn
    _ = ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := one_mul _
    _ ≤ 1 + paramP N * (2 / Real.pi) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := hsum
    _ ≤ 2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := hK

/-- The `P·L²` majorant divided by `N/L` tends to `0`. -/
lemma tendsto_PhiBound_div_NL :
    Tendsto (fun N : ℕ => (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
        / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hbase0 : Tendsto (fun N : ℕ => paramP N ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ (4 : ℝ)
      * Real.exp (-1 * Real.sqrt (Real.log (N : ℝ)))) atTop (nhds 0) :=
    Goldbach.CrossTerm.tendsto_P_pow_mul_poly_exp_neg_sqrt 1 4 1
      (by norm_num) (by norm_num) (by norm_num)
  have hbase : Tendsto (fun N : ℕ => paramP N * (Real.log (N : ℝ)) ^ 4
      * Real.exp (-Real.sqrt (Real.log (N : ℝ)))) atTop (nhds 0) := by
    simpa [Real.rpow_one, Real.rpow_natCast, neg_one_mul] using hbase0
  have hg : Tendsto (fun N : ℕ => 18 * (paramP N * (Real.log (N : ℝ)) ^ 4
      * Real.exp (-Real.sqrt (Real.log (N : ℝ))))) atTop (nhds 0) := by
    simpa using hbase.const_mul 18
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [eventually_gt_atTop (2 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2 : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast (by omega : 3 ≤ N))
    linarith [Real.log_three_gt_d9]
  have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hpos h1
    have h3 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hNpos)
    have h4 : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast (by omega : 2 ≤ N))
    linarith
  have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by
    have h1 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    have h2 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
      have : (0:ℝ) ≤ Real.log ((N+1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
      linarith
    have h3 : (0 : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    calc (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * Real.log (N : ℝ)) ^ 2 := by
          apply sq_le_sq.mpr
          rw [abs_of_nonneg h2, abs_of_nonneg h3]
          exact h1
      _ = 9 * (Real.log (N : ℝ)) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith [hL1, hLpos]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hLpos.le] at h2
  have hexp_le : Real.exp (-Real.log (N : ℝ))
      ≤ Real.exp (-Real.sqrt (Real.log (N : ℝ))) := by
    apply Real.exp_le_exp.mpr; linarith
  have hinv : (N : ℝ)⁻¹ = Real.exp (-Real.log (N : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log hNpos]
  have hL3le4 : (Real.log (N : ℝ)) ^ 3 ≤ (Real.log (N : ℝ)) ^ 4 := by
    calc (Real.log (N : ℝ)) ^ 3 = (Real.log (N : ℝ)) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (Real.log (N : ℝ)) ^ 3 * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left hL1 (pow_nonneg hLpos.le 3)
      _ = (Real.log (N : ℝ)) ^ 4 := by ring
  have hmp : (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) / ((N : ℝ) / logN N)
      = (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
          * Real.log (N : ℝ) * (N : ℝ)⁻¹ := by
    unfold logN; field_simp
  have hnonneg : (0 : ℝ) ≤ (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
      / ((N : ℝ) / logN N) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (paramP_pos N).le) (sq_nonneg _))
      (div_nonneg hNpos.le hLpos.le)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hmp]
  calc (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * Real.log (N : ℝ) * (N : ℝ)⁻¹
      ≤ (2 * paramP N * (9 * (Real.log (N : ℝ)) ^ 2)) * Real.log (N : ℝ) * (N : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hNpos.le)
        apply mul_le_mul_of_nonneg_right _ hLpos.le
        exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (by norm_num) (paramP_pos N).le)
    _ = 18 * (paramP N * (Real.log (N : ℝ)) ^ 3 * Real.exp (-Real.log (N : ℝ))) := by
        rw [hinv]; ring
    _ ≤ 18 * (paramP N * (Real.log (N : ℝ)) ^ 4
          * Real.exp (-Real.sqrt (Real.log (N : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 18)
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hL3le4 (paramP_pos N).le)
          hexp_le (Real.exp_pos _).le
          (mul_nonneg (paramP_pos N).le (pow_nonneg hLpos.le 4))
    _ = 18 * (paramP N * (Real.log (N : ℝ)) ^ 4
          * Real.exp (-Real.sqrt (Real.log (N : ℝ)))) := by ring

/-- **④ `ρ`-layer residue is `o(N/L)`**: the residue-theorem pickup of the `ρ` simple-pole layer,
`∑_ρ (-C3·m_ρ)·Φ(ρ)`, satisfies `‖·‖/(N/L) → 0`.  Combined with the already-proved `s=2`, `s=1`
simple residues (`residue_cancellation_mean_value_genuine`) and the zero-layer `R1` (`R1_target`),
every layer of the full residue inventory `tildeD31_phi_full_residue` is `o(N/L)`. -/
theorem rhoLayer_o_of_NL :
    Tendsto (fun N : ℕ =>
        ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  set C := ∑ ρ ∈ zetaZeros, ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ with hC
  have hmajor : Tendsto (fun N : ℕ =>
      C * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) / ((N : ℝ) / logN N))
      atTop (nhds 0) := by
    have h := tendsto_PhiBound_div_NL.const_mul C
    have heq : (fun N : ℕ =>
        C * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) / ((N : ℝ) / logN N))
        = (fun N : ℕ => C * ((2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2)
            / ((N : ℝ) / logN N))) := by
      funext N
      rw [mul_div_assoc]
    rw [heq]
    simpa using h
  refine squeeze_zero_norm' ?_ hmajor
  filter_upwards [eventually_gt_atTop (2 : ℕ), paramP_sq_le_eventually] with N hN hP
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by
    unfold logN; exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden : (0 : ℝ) < (N : ℝ) / logN N := div_pos hNpos hLpos
  have hB : ∀ ρ ∈ zetaZeros,
      ‖residuePhi N ρ‖ ≤ 2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    intro ρ hρ
    exact residuePhi_norm_le_lt_one_B N ρ (zeta_zeros_critical_strip ρ hρ).2 (by omega) hP
  have hnorm : ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
      ≤ ∑ ρ ∈ zetaZeros,
          ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * ‖residuePhi N ρ‖ := by
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [norm_mul]
  have hsumle : (∑ ρ ∈ zetaZeros,
        ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * ‖residuePhi N ρ‖)
      ≤ ∑ ρ ∈ zetaZeros, ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖
          * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
    apply Finset.sum_le_sum
    intro ρ hρ
    exact mul_le_mul_of_nonneg_left (hB ρ hρ) (norm_nonneg _)
  have hCeq : (∑ ρ ∈ zetaZeros, ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖
        * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2))
      = C * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
    rw [hC, Finset.sum_mul]
  have hle : ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
      ≤ C * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) :=
    (hnorm.trans hsumle).trans (le_of_eq hCeq)
  have hnonneg : (0 : ℝ) ≤
      ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
        / ((N : ℝ) / logN N) := div_nonneg (norm_nonneg _) hden.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact div_le_div_of_nonneg_right hle hden.le

/-! ### ④ (continued) The `s = 1` double-pole residue is `o(N/L)`

The double-pole layer `(-C3·M1U)/(s-1)²` contributes `2πi·(-C3·M1U)·Φ'(1)`.  At `s = 1` the
`Φ'` summand `(N+k)^{s-1}` collapses to `1`, so `Φ'(1) = Σ κ(k)·log(N+k)` and
`‖Φ'(1)‖ ≤ log(2N)·Σ|κ| ≤ 2L·2P(1+log(N+1))²` (no `N`-growth).  The coefficient `M1U(paramP N)`
is eventually `≤ 1` (`M1U_tendsto_zero_real` + `arcCutoff_tendsto_atTop`), so the residue is
`≤ 4|C3|·P·L·(1+log(N+1))²`; dividing by `N/L` and using `(1+log(N+1))² ≤ 9L²` reduces this to
`36|C3|·P·L⁴/N → 0` (`tendsto_paramP_log4_div_N`).  The `s = 2` double pole needs the sharp
derivative transient `Φ'(2) ≪ N·L/P` (not yet available); only the `s = 1` double pole is proved here. -/

/-- `‖Φ'(1)‖ ≤ log(2N)·Σ_{Icc}|κ|`: at `s = 1` the `(N+k)^{s-1}` factor is `1`. -/
lemma residuePhiDeriv_one_norm_le (N : ℕ) (hN : 2 ≤ N) :
    ‖residuePhiDeriv N 1‖
      ≤ Real.log (2 * (N : ℝ)) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
  unfold residuePhiDeriv
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ),
      ‖(kappa N k : ℂ) * Complex.log ((N : ℂ) + (k : ℂ))
          * ((N : ℂ) + (k : ℂ)) ^ ((1 : ℂ) - 1)‖
        ≤ Real.log (2 * (N : ℝ)) * |kappa N k| := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hk1' : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk2' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk2
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hMpos : (0 : ℝ) < (N : ℝ) + (k : ℝ) := by linarith
    have hMge1 : (1 : ℝ) ≤ (N : ℝ) + (k : ℝ) := by linarith
    have hMle : (N : ℝ) + (k : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have hcast : (N : ℂ) + (k : ℂ) = (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have hpow : ((N : ℂ) + (k : ℂ)) ^ ((1 : ℂ) - 1) = 1 := by
      rw [show (1 : ℂ) - 1 = 0 by ring, cpow_zero]
    rw [hpow, mul_one, hcast]
    have hlog : Complex.log (((N : ℝ) + (k : ℝ) : ℝ) : ℂ)
        = ((Real.log ((N : ℝ) + (k : ℝ)) : ℝ) : ℂ) := (Complex.ofReal_log hMpos.le).symm
    rw [hlog]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.log_nonneg hMge1)]
    have hlogle : Real.log ((N : ℝ) + (k : ℝ)) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log hMpos hMle
    calc |kappa N k| * Real.log ((N : ℝ) + (k : ℝ))
        ≤ |kappa N k| * Real.log (2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogle (abs_nonneg _)
      _ = Real.log (2 * (N : ℝ)) * |kappa N k| := by ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.mul_sum]

/-- `P·(log N)⁴/N → 0` (the `s = 1` double-pole majorant). -/
lemma tendsto_paramP_log4_div_N :
    Tendsto (fun N : ℕ => paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) atTop (nhds 0) := by
  have hbase0 : Tendsto (fun N : ℕ => paramP N ^ (1 : ℝ) * (Real.log (N : ℝ)) ^ (4 : ℝ)
      * Real.exp (-1 * Real.sqrt (Real.log (N : ℝ)))) atTop (nhds 0) :=
    Goldbach.CrossTerm.tendsto_P_pow_mul_poly_exp_neg_sqrt 1 4 1
      (by norm_num) (by norm_num) (by norm_num)
  have hbase : Tendsto (fun N : ℕ => paramP N * (Real.log (N : ℝ)) ^ 4
      * Real.exp (-Real.sqrt (Real.log (N : ℝ)))) atTop (nhds 0) := by
    simpa [Real.rpow_one, Real.rpow_natCast, neg_one_mul] using hbase0
  refine squeeze_zero_norm' ?_ hbase
  filter_upwards [eventually_gt_atTop (2 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2 : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast (by omega : 3 ≤ N))
    linarith [Real.log_three_gt_d9]
  have hsqrt_le : Real.sqrt (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith [hL1, hLpos]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hLpos.le] at h2
  have hexp_le : Real.exp (-Real.log (N : ℝ))
      ≤ Real.exp (-Real.sqrt (Real.log (N : ℝ))) := by
    apply Real.exp_le_exp.mpr; linarith
  have hinv : (N : ℝ)⁻¹ = Real.exp (-Real.log (N : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log hNpos]
  have hnonneg : (0 : ℝ) ≤ paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ) :=
    div_nonneg (mul_nonneg (paramP_pos N).le (pow_nonneg hLpos.le 4)) hNpos.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, div_eq_mul_inv, hinv]
  exact mul_le_mul_of_nonneg_left hexp_le
    (mul_nonneg (paramP_pos N).le (pow_nonneg hLpos.le 4))

/-- **④ `s = 1` double-pole residue is `o(N/L)`**: `(-C3·M1U)·Φ'(1)` satisfies `‖·‖/(N/L) → 0`. -/
theorem doublePole_one_o_of_NL :
    Tendsto (fun N : ℕ =>
        ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hP : Tendsto (fun N : ℕ => paramP N) atTop atTop := arcCutoff_tendsto_atTop
  have hM := M1U_tendsto_zero_real.comp hP
  have hM1b : ∀ᶠ N : ℕ in atTop, |M1U (paramP N)| ≤ 1 := by
    have h := hM.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [h] with n hn
    have h2 : |M1U (paramP n)| < 1 := by
      have h3 : dist (M1U (paramP n)) 0 < 1 := Metric.mem_ball.mp hn
      rwa [Real.dist_eq, sub_zero] at h3
    exact le_of_lt h2
  have hg : Tendsto (fun N : ℕ => (36 * |constC3|) *
      (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ))) atTop (nhds 0) := by
    simpa using tendsto_paramP_log4_div_N.const_mul (36 * |constC3|)
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hM1b, eventually_gt_atTop (2 : ℕ), paramP_sq_le_eventually] with N hM1 hN hP2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : (0 : ℝ) < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h2 : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast (by omega : 3 ≤ N))
    linarith [Real.log_three_gt_d9]
  have hden : (0 : ℝ) < (N : ℝ) / logN N := by
    unfold logN; exact div_pos hNpos hLpos
  have hsumB : ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|
      ≤ 2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 :=
    (sum_kappa_Icc_le_P N hP2).trans (one_add_PhiConst_le N (by omega))
  have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    have h : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hNpos)
    have h4 : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast (by omega : 2 ≤ N))
    linarith
  have hPhi : ‖residuePhiDeriv N 1‖
      ≤ 2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (2 * Real.log (N : ℝ)) := by
    have h1 := residuePhiDeriv_one_norm_le N (by omega)
    calc ‖residuePhiDeriv N 1‖
        ≤ Real.log (2 * (N : ℝ)) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := h1
      _ ≤ (2 * Real.log (N : ℝ)) * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) := by
          apply mul_le_mul hlog2N hsumB
            (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
            (mul_nonneg (by norm_num) hLpos.le)
      _ = 2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 * (2 * Real.log (N : ℝ)) := by ring
  have hcoef : ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))‖
      = |constC3| * |M1U (paramP N)| := by
    rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hnormres : ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1‖
      ≤ 4 * |constC3| * paramP N * Real.log (N : ℝ)
          * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [norm_mul, hcoef]
    have hstep1 : |constC3| * |M1U (paramP N)| * ‖residuePhiDeriv N 1‖
        ≤ |constC3| * 1 * ‖residuePhiDeriv N 1‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left hM1 (abs_nonneg _)
    have hstep2 : |constC3| * 1 * ‖residuePhiDeriv N 1‖
        ≤ |constC3| * (2 * paramP N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2
            * (2 * Real.log (N : ℝ))) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_left hPhi (abs_nonneg _)
    refine (hstep1.trans hstep2).trans (le_of_eq ?_)
    ring
  have hsq : (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by
    have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        linarith
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have h2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hpos h1
      linarith [hlog2N]
    have h1 : (1 : ℝ) + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    have h2 : (0 : ℝ) ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
      have : (0:ℝ) ≤ Real.log ((N+1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 1))
      linarith
    have h3 : (0 : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
    calc (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * Real.log (N : ℝ)) ^ 2 := by
          apply sq_le_sq.mpr
          rw [abs_of_nonneg h2, abs_of_nonneg h3]
          exact h1
      _ = 9 * (Real.log (N : ℝ)) ^ 2 := by ring
  have hmp : ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1‖
      / ((N : ℝ) / logN N)
      = ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1‖
          * Real.log (N : ℝ) / (N : ℝ) := by
    unfold logN; field_simp
  have hnonneg : (0 : ℝ) ≤
      ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1‖
        / ((N : ℝ) / logN N) := div_nonneg (norm_nonneg _) hden.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hmp]
  calc ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1‖
        * Real.log (N : ℝ) / (N : ℝ)
      ≤ (4 * |constC3| * paramP N * Real.log (N : ℝ)
          * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ^ 2) * Real.log (N : ℝ) / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hNpos.le
        exact mul_le_mul_of_nonneg_right hnormres hLpos.le
    _ ≤ (4 * |constC3| * paramP N * Real.log (N : ℝ)
          * (9 * (Real.log (N : ℝ)) ^ 2)) * Real.log (N : ℝ) / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hNpos.le
        apply mul_le_mul_of_nonneg_right _ hLpos.le
        apply mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
            (paramP_pos N).le) hLpos.le)
    _ = (36 * |constC3|) * (paramP N * (Real.log (N : ℝ)) ^ 4 / (N : ℝ)) := by ring

/-- **(A) Harmonic aggregation of sharp partial sums.**
`∑_{J=1}^{N} |S(J)| ≤ 2Q(1+log(N+1)) + 4N/P ≪ N·L/P`.
Each `|S(J)|` is bounded by `dirichlet_kernel_truncation_sharp` (general `J`);
the `2Q/(2J+1)` terms aggregate harmonically, the uniform `2P(P+1)/Q ≤ 4/P`
term contributes `4N/P`. Core enabling asset for the Abel bound on `Φ'(2)`. -/
lemma sum_abs_symPartialSum_kappa_le (N : ℕ)
    (hP4 : paramP N ^ 4 ≤ (N : ℝ)) (hN4 : 4 < N) :
    ∑ J ∈ Finset.Icc 1 N, |symPartialSum J (fun k => kappa N k)|
      ≤ 2 * paramQ N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) + 4 * (N : ℝ) / paramP N := by
  have hNpos : 0 < N := by omega
  have hP1 : 1 ≤ paramP N := paramP_ge_one N
  have hPpos : 0 < paramP N := paramP_pos N
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hstrict := two_mul_paramP_sq_lt_of_pow4_le N hP4 hN4
  have hQpos : 0 < paramQ N := by linarith [paramQ_gt_one N (le_of_lt hstrict)]
  have hQ : paramQ N = (N : ℝ) / paramP N := by simp [paramQ, paramP, arcScale, arcCutoff]
  have hterm2 : 2 * paramP N * (paramP N + 1) / paramQ N ≤ 4 / paramP N := by
    rw [hQ]
    have h1 : 2 * paramP N * (paramP N + 1) / ((N : ℝ) / paramP N) =
        2 * paramP N ^ 2 * (paramP N + 1) / (N : ℝ) := by field_simp
    rw [h1]
    have h2 : 2 * paramP N ^ 2 * (paramP N + 1) / (N : ℝ) ≤ 4 * paramP N ^ 3 / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [hP1, sq_nonneg (paramP N)]
    have h3 : 4 * paramP N ^ 3 / (N : ℝ) ≤ 4 / paramP N := by
      rw [div_le_div_iff₀ hNposR hPpos]
      nlinarith [hP4]
    linarith
  have hJ : ∀ J ∈ Finset.Icc 1 N, |symPartialSum J (fun k => kappa N k)|
      ≤ 2 * paramQ N / ((2 * J + 1 : ℕ) : ℝ) + 4 / paramP N := by
    intro J _
    exact (dirichlet_kernel_truncation_sharp N J hNpos hstrict).trans
      (add_le_add (le_refl _) hterm2)
  have hharm : ∑ J ∈ Finset.Icc 1 N, (1 : ℝ) / ((2 * J + 1 : ℕ) : ℝ)
      ≤ 1 + Real.log ((N + 1 : ℕ) : ℝ) := by
    have h1 : ∑ J ∈ Finset.Icc 1 N, (1 : ℝ) / ((2 * J + 1 : ℕ) : ℝ)
        ≤ ∑ J ∈ Finset.Icc 1 N, (1 : ℝ) / ((J + 1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro J _
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (by omega : (J + 1 : ℕ) ≤ (2 * J + 1 : ℕ))
    have h2 : ∑ J ∈ Finset.Icc 1 N, (1 : ℝ) / ((J + 1 : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro J hJ
        rw [Finset.mem_Icc] at hJ
        rw [Finset.mem_range]
        omega
      · intro x _ _
        positivity
    linarith [h1, h2, harmonic_le N]
  have hsplit : ∑ J ∈ Finset.Icc 1 N,
        (2 * paramQ N / ((2 * J + 1 : ℕ) : ℝ) + 4 / paramP N)
      = 2 * paramQ N * (∑ J ∈ Finset.Icc 1 N, (1 : ℝ) / ((2 * J + 1 : ℕ) : ℝ))
        + (N : ℝ) * (4 / paramP N) := by
    rw [Finset.sum_add_distrib]
    have hcard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
    have hc : ∑ J ∈ Finset.Icc 1 N, (4 / paramP N : ℝ) = (N : ℝ) * (4 / paramP N) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hm : ∑ J ∈ Finset.Icc 1 N, 2 * paramQ N / ((2 * J + 1 : ℕ) : ℝ)
        = 2 * paramQ N * ∑ J ∈ Finset.Icc 1 N, (1 : ℝ) / ((2 * J + 1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      rw [mul_one_div]
    rw [hc, hm]
  calc ∑ J ∈ Finset.Icc 1 N, |symPartialSum J (fun k => kappa N k)|
      ≤ ∑ J ∈ Finset.Icc 1 N,
          (2 * paramQ N / ((2 * J + 1 : ℕ) : ℝ) + 4 / paramP N) := Finset.sum_le_sum hJ
    _ = 2 * paramQ N * (∑ J ∈ Finset.Icc 1 N, (1 : ℝ) / ((2 * J + 1 : ℕ) : ℝ))
        + (N : ℝ) * (4 / paramP N) := hsplit
    _ ≤ 2 * paramQ N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) + (N : ℝ) * (4 / paramP N) := by
        apply add_le_add _ (le_refl _)
        exact mul_le_mul_of_nonneg_left hharm (mul_nonneg (by norm_num) hQpos.le)
    _ = 2 * paramQ N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) + 4 * (N : ℝ) / paramP N := by ring

/-- **(D-core) Discrete Abel summation by parts** over `range (n+1)`.
`∑_{k≤n} a_k b_k = A_n b_n − ∑_{j<n} A_j (b_{j+1}−b_j)`, `A_j = ∑_{k≤j} a_k`.
Backbone for the sharp `Φ'(2)` bound: apply with `a_k = κ(k+1)`, `b_k = h(k+1)`. -/
lemma abel_sum_range (a b : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k * b k
      = (∑ k ∈ Finset.range (n + 1), a k) * b n
        - ∑ j ∈ Finset.range n, (∑ k ∈ Finset.range (j + 1), a k) * (b (j + 1) - b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => a k * b k)]
    rw [Finset.sum_range_succ (fun j => (∑ k ∈ Finset.range (j + 1), a k) * (b (j + 1) - b j))]
    rw [Finset.sum_range_succ a]
    rw [ih]
    ring

/-- **(C) Second-difference cancellation of `x·log x`.**
`|N·log N − ((N+1)log(N+1)+(N−1)log(N−1))/2| ≤ 3/N` for `N ≥ 2`.
This is `−½·Δ²f(N)` with `f(x)=x·log x`, `f''(x)=1/x`, hence `O(1/N)`.
It makes the `κ(0)` boundary coefficient of the Abel expansion `o(N)`. -/
lemma second_diff_NlogN_le (N : ℕ) (hN : 2 ≤ N) :
    |(N : ℝ) * Real.log (N : ℝ)
        - (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)
          + ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1)) / 2| ≤ 3 / (N : ℝ) := by
  have hn : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnpos : 0 < (N : ℝ) := by linarith
  have hn1pos : 0 < (N : ℝ) - 1 := by linarith
  have hn2m1 : 0 < (N : ℝ) ^ 2 - 1 := by nlinarith
  set n := (N : ℝ) with hn_def
  -- D = (n+1)log(n+1)+(n-1)log(n-1)-2n log n = n·log(1-1/n²)+log((n+1)/(n-1))
  have hlog1 : Real.log (n + 1) + Real.log (n - 1) - 2 * Real.log n
      = Real.log (1 - 1 / n ^ 2) := by
    have hne : n ≠ 0 := ne_of_gt hnpos
    have hne1 : n - 1 ≠ 0 := ne_of_gt hn1pos
    have hne2 : n + 1 ≠ 0 := by positivity
    have hm : Real.log (n + 1) + Real.log (n - 1) = Real.log ((n + 1) * (n - 1)) :=
      (Real.log_mul hne2 hne1).symm
    have hs : Real.log ((n + 1) * (n - 1)) = Real.log (n ^ 2 - 1) := by
      congr 1; ring
    have h2 : 2 * Real.log n = Real.log (n ^ 2) := by
      rw [pow_two, Real.log_mul hne hne]; ring
    have hpos : 0 < n ^ 2 - 1 := hn2m1
    have hpos2 : 0 < n ^ 2 := by positivity
    rw [hm, hs, h2, ← Real.log_div (ne_of_gt hpos) (ne_of_gt hpos2)]
    congr 1
    field_simp
  have hlog2 : Real.log (n + 1) - Real.log (n - 1) = Real.log ((n + 1) / (n - 1)) :=
    (Real.log_div (by positivity) (ne_of_gt hn1pos)).symm
  have hD : (n + 1) * Real.log (n + 1) + (n - 1) * Real.log (n - 1) - 2 * n * Real.log n
      = n * Real.log (1 - 1 / n ^ 2) + Real.log ((n + 1) / (n - 1)) := by
    have hsplit : (n + 1) * Real.log (n + 1) + (n - 1) * Real.log (n - 1) - 2 * n * Real.log n
        = n * (Real.log (n + 1) + Real.log (n - 1) - 2 * Real.log n)
          + (Real.log (n + 1) - Real.log (n - 1)) := by ring
    rw [hsplit, hlog1, hlog2]
  -- |n·log(1-1/n²)| ≤ n/(n²-1)
  have hxpos : 0 < 1 - 1 / n ^ 2 := by
    have : 1 / n ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  have hp1 : |n * Real.log (1 - 1 / n ^ 2)| ≤ n / (n ^ 2 - 1) := by
    have hlogneg : Real.log (1 - 1 / n ^ 2) ≤ 0 := by
      apply Real.log_nonpos (by linarith)
      have : 1 / n ^ 2 ≥ 0 := by positivity
      linarith
    have habs : |Real.log (1 - 1 / n ^ 2)| = -Real.log (1 - 1 / n ^ 2) :=
      abs_of_nonpos hlogneg
    have hinv : -Real.log (1 - 1 / n ^ 2) = Real.log ((1 - 1 / n ^ 2)⁻¹) := by
      rw [Real.log_inv]
    have hle : Real.log ((1 - 1 / n ^ 2)⁻¹) ≤ (1 - 1 / n ^ 2)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    have hsimpl : (1 - 1 / n ^ 2)⁻¹ - 1 = 1 / (n ^ 2 - 1) := by
      field_simp
      ring
    rw [abs_mul, abs_of_nonneg hnpos.le, habs, hinv]
    calc n * Real.log ((1 - 1 / n ^ 2)⁻¹) ≤ n * ((1 - 1 / n ^ 2)⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left hle hnpos.le
      _ = n * (1 / (n ^ 2 - 1)) := by rw [hsimpl]
      _ = n / (n ^ 2 - 1) := by ring
  -- |log((n+1)/(n-1))| ≤ 2/(n-1)
  have hp2 : |Real.log ((n + 1) / (n - 1))| ≤ 2 / (n - 1) := by
    have hge1 : 1 ≤ (n + 1) / (n - 1) := by
      rw [le_div_iff₀ hn1pos]; nlinarith
    have hlognn : 0 ≤ Real.log ((n + 1) / (n - 1)) := Real.log_nonneg hge1
    have hrewrite : (n + 1) / (n - 1) = 1 + 2 / (n - 1) := by
      field_simp
      ring
    have hle : Real.log ((n + 1) / (n - 1)) ≤ 2 / (n - 1) := by
      rw [hrewrite]
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / (n - 1))
      linarith
    rw [abs_of_nonneg hlognn]
    exact hle
  have hDle : |(n + 1) * Real.log (n + 1) + (n - 1) * Real.log (n - 1) - 2 * n * Real.log n|
      ≤ 6 / n := by
    rw [hD]
    have htri := abs_add_le (n * Real.log (1 - 1 / n ^ 2)) (Real.log ((n + 1) / (n - 1)))
    have hb1 : n / (n ^ 2 - 1) ≤ 2 / n := by
      rw [div_le_div_iff₀ hn2m1 hnpos]
      nlinarith
    have hb2 : 2 / (n - 1) ≤ 4 / n := by
      rw [div_le_div_iff₀ hn1pos hnpos]
      nlinarith
    have h6 : (2 : ℝ) / n + 4 / n = 6 / n := by ring
    linarith [htri, hp1, hp2, hb1, hb2]
  have htarget : n * Real.log n - ((n + 1) * Real.log (n + 1) + (n - 1) * Real.log (n - 1)) / 2
      = -((n + 1) * Real.log (n + 1) + (n - 1) * Real.log (n - 1) - 2 * n * Real.log n) / 2 := by
    ring
  rw [htarget, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h3 : (6 : ℝ) / n / 2 = 3 / n := by ring
  calc |(n + 1) * Real.log (n + 1) + (n - 1) * Real.log (n - 1) - 2 * n * Real.log n| / 2
      ≤ (6 / n) / 2 := by
        apply div_le_div_of_nonneg_right hDle (by norm_num)
    _ = 3 / n := h3

/-- Unit forward difference of `f(x)=x·log x` for `x ≥ 1`: nonnegative and `≤ 1+log(x+1)`.
Uses `log(1+1/x) ≤ 1/x`. -/
lemma xlogx_unit_diff (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ (x + 1) * Real.log (x + 1) - x * Real.log x
      ∧ (x + 1) * Real.log (x + 1) - x * Real.log x ≤ 1 + Real.log (x + 1) := by
  have hxpos : 0 < x := by linarith
  have hx1pos : 0 < x + 1 := by linarith
  have hdecomp : (x + 1) * Real.log (x + 1) - x * Real.log x
      = x * Real.log (1 + 1 / x) + Real.log (x + 1) := by
    have hlog : Real.log (x + 1) - Real.log x = Real.log (1 + 1 / x) := by
      have h1 : Real.log (x + 1) - Real.log x = Real.log ((x + 1) / x) :=
        (Real.log_div (ne_of_gt hx1pos) (ne_of_gt hxpos)).symm
      rw [h1]
      congr 1
      field_simp
    have hexpand : (x + 1) * Real.log (x + 1) - x * Real.log x
        = x * (Real.log (x + 1) - Real.log x) + Real.log (x + 1) := by ring
    rw [hexpand, hlog]
  have hlognn : 0 ≤ Real.log (1 + 1 / x) := by
    apply Real.log_nonneg
    have : 0 ≤ 1 / x := by positivity
    linarith
  have hlogle : Real.log (1 + 1 / x) ≤ 1 / x := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / x)
    linarith
  have hlogx1nn : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  constructor
  · rw [hdecomp]
    positivity
  · rw [hdecomp]
    have hxmul : x * Real.log (1 + 1 / x) ≤ x * (1 / x) :=
      mul_le_mul_of_nonneg_left hlogle hxpos.le
    have hxsimpl : x * (1 / x) = 1 := by field_simp
    linarith

/-- **(B) Weight second-mixed difference bound.** For `N ≥ 3`, `1 ≤ j ≤ N−1`,
`|h(j+1) − h(j)| ≤ 5·log N` where `h(j) = (N+j)log(N+j) + (N−j)log(N−j)`.
Each unit difference of `x·log x` is `≤ 1+log(·)`; the two pieces sum to `≤ 2+3L ≤ 5L`. -/
lemma delta_h_bound (N : ℕ) (hN : 3 ≤ N) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ N - 1) :
    |(((N : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.log ((N : ℝ) + ((j + 1 : ℕ) : ℝ))
        + ((N : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.log ((N : ℝ) - ((j + 1 : ℕ) : ℝ)))
      - (((N : ℝ) + (j : ℝ)) * Real.log ((N : ℝ) + (j : ℝ))
        + ((N : ℝ) - (j : ℝ)) * Real.log ((N : ℝ) - (j : ℝ)))|
      ≤ 5 * Real.log (N : ℝ) := by
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have := Real.log_three_gt_d9
    have hmono := Real.log_le_log (by norm_num) h3
    linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hj2R : (j : ℝ) ≤ (N : ℝ) - 1 := by
    have : (j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hj2
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      norm_num
    linarith
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  -- arguments
  have hA1 : 1 ≤ (N : ℝ) + (j : ℝ) := by linarith
  have hB1 : 1 ≤ (N : ℝ) - (j : ℝ) := by linarith
  have hj1cast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [hj1cast]
  rw [show (N : ℝ) + ((j : ℝ) + 1) = (N : ℝ) + (j : ℝ) + 1 by ring,
    show (N : ℝ) - ((j : ℝ) + 1) = (N : ℝ) - (j : ℝ) - 1 by ring]
  -- Δh = [f(N+j+1)-f(N+j)] - [f(N-j)-f(N-j-1)]
  set a := (N : ℝ) + (j : ℝ) with ha
  set b := (N : ℝ) - (j : ℝ) with hb
  have hb1 : 1 ≤ b := hB1
  have ha1 : 1 ≤ a := hA1
  have hΔ : ((a + 1) * Real.log (a + 1) + (b - 1) * Real.log (b - 1))
      - (a * Real.log a + b * Real.log b)
      = ((a + 1) * Real.log (a + 1) - a * Real.log a)
        - (b * Real.log b - (b - 1) * Real.log (b - 1)) := by ring
  -- first difference bound
  have hd1 := xlogx_unit_diff a ha1
  have hd1le : (a + 1) * Real.log (a + 1) - a * Real.log a ≤ 1 + Real.log (a + 1) := hd1.2
  have hd1nn : 0 ≤ (a + 1) * Real.log (a + 1) - a * Real.log a := hd1.1
  have ha1le : a + 1 ≤ 2 * (N : ℝ) := by
    rw [ha]; linarith
  have hloga1 : Real.log (a + 1) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by linarith) ha1le
  have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    have h2N : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) (by linarith)
    have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hd1bound : (a + 1) * Real.log (a + 1) - a * Real.log a ≤ 1 + 2 * Real.log (N : ℝ) := by
    linarith
  -- second difference: b = N - j is an integer ≥ 1; split b = 1 vs b ≥ 2
  have hbint : b = ((N - j : ℕ) : ℝ) := by
    rw [hb, ← Nat.cast_sub (by omega : j ≤ N)]
  have hd2bound : b * Real.log b - (b - 1) * Real.log (b - 1) ≤ 1 + Real.log (N : ℝ) := by
    by_cases hjN1 : N - j = 1
    · have hb1eq : b = 1 := by rw [hbint, hjN1]; norm_num
      have hb0 : b - 1 = 0 := by linarith
      rw [hb0, hb1eq, Real.log_zero, Real.log_one]
      ring_nf
      linarith
    · have hjNge2 : 2 ≤ N - j := by
        have : 1 ≤ N - j := by omega
        omega
      have hb2 : (2 : ℝ) ≤ b := by rw [hbint]; exact_mod_cast hjNge2
      have hb1ge1 : 1 ≤ b - 1 := by linarith
      have hd2 := xlogx_unit_diff (b - 1) hb1ge1
      have hd2le : b * Real.log b - (b - 1) * Real.log (b - 1) ≤ 1 + Real.log b := by
        have := hd2.2
        have hcast : (b - 1) + 1 = b := by ring
        rw [hcast] at this
        exact this
      have hlogb : Real.log b ≤ Real.log (N : ℝ) := by
        apply Real.log_le_log (by linarith)
        rw [hb]; linarith
      linarith
  have hd2nn : 0 ≤ b * Real.log b - (b - 1) * Real.log (b - 1) := by
    by_cases hjN1 : N - j = 1
    · have hb1eq : b = 1 := by rw [hbint, hjN1]; norm_num
      have hb0 : b - 1 = 0 := by linarith
      rw [hb0, hb1eq, Real.log_zero, Real.log_one]
      ring_nf
      norm_num
    · have hjNge2 : 2 ≤ N - j := by
        have : 1 ≤ N - j := by omega
        omega
      have hb2 : (2 : ℝ) ≤ b := by rw [hbint]; exact_mod_cast hjNge2
      have hd2 := xlogx_unit_diff (b - 1) (by linarith)
      have hcast : (b - 1) + 1 = b := by ring
      have := hd2.1
      rw [hcast] at this
      exact this
  -- assemble |Δh| ≤ d1 + d2 ≤ (1+2L)+(1+L) = 2+3L ≤ 5L
  have hgoal : |((a + 1) * Real.log (a + 1) + (b - 1) * Real.log (b - 1))
      - (a * Real.log a + b * Real.log b)| ≤ 5 * Real.log (N : ℝ) := by
    rw [hΔ]
    have htri : |((a + 1) * Real.log (a + 1) - a * Real.log a)
        - (b * Real.log b - (b - 1) * Real.log (b - 1))|
        ≤ ((a + 1) * Real.log (a + 1) - a * Real.log a)
          + (b * Real.log b - (b - 1) * Real.log (b - 1)) := by
      apply abs_le.mpr
      constructor <;> linarith
    have hsum : ((a + 1) * Real.log (a + 1) - a * Real.log a)
        + (b * Real.log b - (b - 1) * Real.log (b - 1))
        ≤ (1 + 2 * Real.log (N : ℝ)) + (1 + Real.log (N : ℝ)) := by linarith
    have h5 : (1 + 2 * Real.log (N : ℝ)) + (1 + Real.log (N : ℝ)) ≤ 5 * Real.log (N : ℝ) := by
      linarith
    linarith
  exact hgoal

/-! ## Assembly: sharp `Φ'(2) ≪ N·L²/P` via Abel summation (closes the `s = 2` double-pole layer) -/

/-- Real weight `w(k) = (N+k)·log(N+k)` (the `s = 2` derivative weight). -/
noncomputable def wReal (N : ℕ) (k : ℤ) : ℝ :=
  ((N : ℝ) + (k : ℝ)) * Real.log ((N : ℝ) + (k : ℝ))

/-- Paired weight `h(k) = w(k) + w(−k)` for `k : ℕ`. -/
noncomputable def hReal (N : ℕ) (k : ℕ) : ℝ := wReal N (k : ℤ) + wReal N (-(k : ℤ))

/-- **① Complex→real bridge at `s = 2`.** `Φ'(2) = ↑(∑_{k∈Icc(2−N)N} κ(k)·w(k))`. -/
lemma residuePhiDeriv_two_eq_ofReal (N : ℕ) (hN : 1 ≤ N) :
    residuePhiDeriv N 2
      = (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), kappa N k * wReal N k : ℂ) := by
  unfold residuePhiDeriv wReal
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have hk1' : (2 : ℝ) - (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hMpos : (0 : ℝ) < (N : ℝ) + (k : ℝ) := by linarith
  have hcast : (N : ℂ) + (k : ℂ) = (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hpow : ((N : ℂ) + (k : ℂ)) ^ ((2 : ℂ) - 1) = (((N : ℝ) + (k : ℝ) : ℝ) : ℂ) := by
    rw [show (2 : ℂ) - 1 = 1 by ring, Complex.cpow_one, hcast]
  have hlog : Complex.log ((N : ℂ) + (k : ℂ))
      = ((Real.log ((N : ℝ) + (k : ℝ)) : ℝ) : ℂ) := by
    rw [hcast]; exact (Complex.ofReal_log hMpos.le).symm
  rw [hpow, hlog]
  push_cast
  ring

/-- **② Symmetric extension + pairing.** The two boundary weights `w(−N)=w(1−N)=0`
(since `log 0 = log 1 = 0`), so the sum extends to `Icc(−N)N`; pairing `k ↔ −k`
(`κ` even) gives `κ(0)w(0) + ∑_{k=1}^N κ(k)h(k)`. -/
lemma sum_wReal_pair (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), kappa N k * wReal N k
      = kappa N 0 * wReal N 0
        + ∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ) * hReal N (k + 1) := by
  have hset : Finset.Icc (-(N : ℤ)) (N : ℤ) =
      insert (-(N : ℤ)) (insert (1 - (N : ℤ)) (Finset.Icc (2 - (N : ℤ)) (N : ℤ))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hmem1 : (1 - (N : ℤ)) ∉ Finset.Icc (2 - (N : ℤ)) (N : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  have hmem2 : (-(N : ℤ)) ∉ insert (1 - (N : ℤ)) (Finset.Icc (2 - (N : ℤ)) (N : ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hwN : wReal N (-(N : ℤ)) = 0 := by
    simp [wReal, Int.cast_neg, Real.log_zero]
  have hw1N : wReal N (1 - (N : ℤ)) = 0 := by
    have h1 : (N : ℝ) + ((1 - (N : ℤ)) : ℝ) = 1 := by
      simp [Int.cast_sub]
    simp [wReal, h1, Real.log_one]
  have hextend : ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), kappa N k * wReal N k
      = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), kappa N k * wReal N k := by
    rw [hset, Finset.sum_insert hmem2, Finset.sum_insert hmem1, hwN, hw1N]
    ring
  rw [hextend, ← symPartialSum_eq_sum_Icc N (fun k => kappa N k * wReal N k)]
  simp only [symPartialSum, hReal]
  rw [Finset.sum_range_succ' (fun k => kappa N (k : ℤ) * wReal N (k : ℤ))]
  have heven : ∑ k ∈ Finset.range N,
        kappa N (-((k + 1 : ℕ) : ℤ)) * wReal N (-((k + 1 : ℕ) : ℤ))
      = ∑ k ∈ Finset.range N,
        kappa N ((k + 1 : ℕ) : ℤ) * wReal N (-((k + 1 : ℕ) : ℤ)) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [kappa_even]
  rw [heven]
  have hR : ∑ k ∈ Finset.range N,
        kappa N ((k + 1 : ℕ) : ℤ)
          * (wReal N ((k + 1 : ℕ) : ℤ) + wReal N (-((k + 1 : ℕ) : ℤ)))
      = (∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ) * wReal N ((k + 1 : ℕ) : ℤ))
        + ∑ k ∈ Finset.range N,
          kappa N ((k + 1 : ℕ) : ℤ) * wReal N (-((k + 1 : ℕ) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hR]
  ring

/-- **③ Abel expansion of the paired sum.** With `P(m)=∑_{k=1}^m κ(k)`,
`∑_{k=1}^N κ(k)h(k) = P(N)h(N) − ∑_{j=1}^{N−1} P(j)(h(j+1)−h(j))`. -/
lemma sum_kappa_h_abel (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ) * hReal N (k + 1)
      = (∑ k ∈ Finset.range N, kappa N ((k + 1 : ℕ) : ℤ)) * hReal N N
        - ∑ j ∈ Finset.range (N - 1),
            (∑ k ∈ Finset.range (j + 1), kappa N ((k + 1 : ℕ) : ℤ))
              * (hReal N (j + 2) - hReal N (j + 1)) := by
  have h := abel_sum_range (fun k => kappa N ((k + 1 : ℕ) : ℤ))
    (fun k => hReal N (k + 1)) (N - 1)
  have hN1 : (N - 1) + 1 = N := Nat.sub_add_cancel hN
  rw [hN1] at h
  have hbN : hReal N ((N - 1) + 1) = hReal N N := by rw [hN1]
  have hb : ∀ j : ℕ, hReal N ((j + 1) + 1) = hReal N (j + 2) := by
    intro j; rw [show (j + 1) + 1 = j + 2 by omega]
  simp only [hb] at h
  exact h

/-- **④ Symmetric partial sum = `κ(0) + 2·P(m)`** (`κ` even). -/
lemma symPartialSum_kappa_eq_zero_add (N m : ℕ) :
    symPartialSum m (fun k => kappa N k)
      = kappa N 0 + 2 * ∑ k ∈ Finset.range m, kappa N ((k + 1 : ℕ) : ℤ) := by
  simp only [symPartialSum]
  rw [Finset.sum_range_succ' (fun k => kappa N (k : ℤ))]
  have heven : ∑ k ∈ Finset.range m, kappa N (-((k + 1 : ℕ) : ℤ))
      = ∑ k ∈ Finset.range m, kappa N ((k + 1 : ℕ) : ℤ) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [kappa_even]
  rw [heven]
  ring

/-- **⑤ Full real Abel identity for `Φ'(2)`.**
`∑_{Icc(2−N)N} κ·w = κ(0)(w(0)−h(1)/2) + S(N)h(N)/2 − ½∑_{j=1}^{N−1} S(j)(h(j+1)−h(j))`.
Combines ②③④ with telescoping `∑Δh = h(N)−h(1)`; the `κ(0)` terms collect into the
second difference `w(0)−h(1)/2`. -/
lemma phiDeriv_two_real_identity (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), kappa N k * wReal N k
      = kappa N 0 * (wReal N 0 - hReal N 1 / 2)
        + symPartialSum N (fun k => kappa N k) * hReal N N / 2
        - (1 / 2) * ∑ j ∈ Finset.range (N - 1),
            symPartialSum (j + 1) (fun k => kappa N k) * (hReal N (j + 2) - hReal N (j + 1)) := by
  rw [sum_wReal_pair N hN, sum_kappa_h_abel N hN]
  have hP : ∀ m : ℕ, (∑ k ∈ Finset.range m, kappa N ((k + 1 : ℕ) : ℤ))
      = (symPartialSum m (fun k => kappa N k) - kappa N 0) / 2 := by
    intro m
    have h := symPartialSum_kappa_eq_zero_add N m
    linarith
  simp only [hP]
  have htele : ∑ j ∈ Finset.range (N - 1), (hReal N (j + 2) - hReal N (j + 1))
      = hReal N N - hReal N 1 := by
    have h := Finset.sum_range_sub (fun j => hReal N (j + 1)) (N - 1)
    have h1 : (N - 1) + 1 = N := Nat.sub_add_cancel hN
    have h2 : ∀ j : ℕ, (j + 1) + 1 = j + 2 := fun j => by omega
    simp only [h1, h2, Nat.zero_add] at h
    exact h
  have hsplit : ∑ j ∈ Finset.range (N - 1),
        (symPartialSum (j + 1) (fun k => kappa N k) - kappa N 0) / 2
          * (hReal N (j + 2) - hReal N (j + 1))
      = (∑ j ∈ Finset.range (N - 1),
          symPartialSum (j + 1) (fun k => kappa N k) * (hReal N (j + 2) - hReal N (j + 1))) / 2
        - kappa N 0 * (hReal N N - hReal N 1) / 2 := by
    have hcong : ∑ j ∈ Finset.range (N - 1),
          (symPartialSum (j + 1) (fun k => kappa N k) - kappa N 0) / 2
            * (hReal N (j + 2) - hReal N (j + 1))
        = ∑ j ∈ Finset.range (N - 1),
            (symPartialSum (j + 1) (fun k => kappa N k) * (hReal N (j + 2) - hReal N (j + 1)) / 2
              - kappa N 0 * (hReal N (j + 2) - hReal N (j + 1)) / 2) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hcong, Finset.sum_sub_distrib]
    have h1 : ∑ j ∈ Finset.range (N - 1),
          symPartialSum (j + 1) (fun k => kappa N k) * (hReal N (j + 2) - hReal N (j + 1)) / 2
        = (∑ j ∈ Finset.range (N - 1),
            symPartialSum (j + 1) (fun k => kappa N k)
              * (hReal N (j + 2) - hReal N (j + 1))) / 2 := by
      rw [Finset.sum_div]
    have h2 : ∑ j ∈ Finset.range (N - 1),
          kappa N 0 * (hReal N (j + 2) - hReal N (j + 1)) / 2
        = kappa N 0 * (∑ j ∈ Finset.range (N - 1),
            (hReal N (j + 2) - hReal N (j + 1))) / 2 := by
      have htmp : ∑ j ∈ Finset.range (N - 1),
            kappa N 0 * (hReal N (j + 2) - hReal N (j + 1)) / 2
          = (kappa N 0 / 2) * ∑ j ∈ Finset.range (N - 1),
              (hReal N (j + 2) - hReal N (j + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [htmp]
      ring
    rw [h1, h2, htele]
  rw [hsplit]
  ring

/-- **⑥ Sharp bound on the real `Φ'(2)` sum.**
`|∑ κ·w| ≤ 3/N + 10·N·L/P + (5L/2)(2Q(1+log(N+1))+4N/P) ≪ N·L²/P`.
Three terms of ⑤ bounded by (C)+`|κ(0)|≤1`, `|S(N)|≤5/P`+`h(N)≤4NL`, and (A)+(B). -/
lemma phiDeriv_two_real_abs_le (N : ℕ) (hP4 : paramP N ^ 4 ≤ (N : ℝ)) (hN4 : 4 < N) :
    |∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), kappa N k * wReal N k|
      ≤ 3 / (N : ℝ) + 10 * (N : ℝ) * Real.log (N : ℝ) / paramP N
        + (5 * Real.log (N : ℝ) / 2)
          * (2 * paramQ N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) + 4 * (N : ℝ) / paramP N) := by
  have hN3 : 3 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : 0 < paramP N := paramP_pos N
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
      (by exact_mod_cast hN3 : (3 : ℝ) ≤ (N : ℝ))
    linarith [Real.log_three_gt_d9]
  have h5L2nn : 0 ≤ 5 * Real.log (N : ℝ) / 2 :=
    div_nonneg (mul_nonneg (by norm_num) hLpos.le) (by norm_num)
  rw [phiDeriv_two_real_identity N hN1]
  -- term A: κ(0)·(w(0)−h(1)/2)
  have hsd : |wReal N 0 - hReal N 1 / 2| ≤ 3 / (N : ℝ) := by
    have h := second_diff_NlogN_le N hN2
    have hw0 : wReal N 0 = (N : ℝ) * Real.log (N : ℝ) := by simp [wReal]
    have hh1 : hReal N 1
        = ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) + ((N : ℝ) - 1) * Real.log ((N : ℝ) - 1) := by
      simp [hReal, wReal]; ring_nf
    rw [hw0, hh1]
    exact h
  have hA : |kappa N 0 * (wReal N 0 - hReal N 1 / 2)| ≤ 3 / (N : ℝ) := by
    rw [abs_mul]
    calc |kappa N 0| * |wReal N 0 - hReal N 1 / 2|
        ≤ 1 * (3 / (N : ℝ)) :=
          mul_le_mul (kappa_zero_le_one N) hsd (abs_nonneg _) (by norm_num)
      _ = 3 / (N : ℝ) := one_mul _
  -- term B: S(N)·h(N)/2
  have hS5 : |symPartialSum N (fun k => kappa N k)| ≤ 5 / paramP N :=
    symPartialSum_kappa_abs_le_five_div_paramP N hP4 hN4
  have hhN : hReal N N = 2 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by
    have h1 : wReal N (N : ℤ) = 2 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by
      simp [wReal]; ring_nf
    have h2 : wReal N (-(N : ℤ)) = 0 := by simp [wReal, Int.cast_neg, Real.log_zero]
    simp [hReal, h1, h2]
  have hhNle : |hReal N N| ≤ 4 * (N : ℝ) * Real.log (N : ℝ) := by
    rw [hhN]
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      have h2N : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
        Real.log_mul (by norm_num) (by linarith)
      have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
      linarith
    have hnn : 0 ≤ 2 * (N : ℝ) * Real.log (2 * (N : ℝ)) :=
      mul_nonneg (mul_nonneg (by norm_num) hNpos.le)
        (Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ (N : ℝ) from by exact_mod_cast hN1]))
    rw [abs_of_nonneg hnn]
    calc 2 * (N : ℝ) * Real.log (2 * (N : ℝ))
        ≤ 2 * (N : ℝ) * (2 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog2N (by positivity)
      _ = 4 * (N : ℝ) * Real.log (N : ℝ) := by ring
  have hB : |symPartialSum N (fun k => kappa N k) * hReal N N / 2|
      ≤ 10 * (N : ℝ) * Real.log (N : ℝ) / paramP N := by
    have habs : |symPartialSum N (fun k => kappa N k) * hReal N N / 2|
        = |symPartialSum N (fun k => kappa N k)| * |hReal N N| / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [habs]
    calc |symPartialSum N (fun k => kappa N k)| * |hReal N N| / 2
        ≤ (5 / paramP N) * (4 * (N : ℝ) * Real.log (N : ℝ)) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul hS5 hhNle (abs_nonneg _) (by positivity)
      _ = 10 * (N : ℝ) * Real.log (N : ℝ) / paramP N := by field_simp; ring
  -- term C: (1/2)·∑ S(j+1)·Δh(j+1)
  have hΔ : ∀ j ∈ Finset.range (N - 1),
      |hReal N (j + 2) - hReal N (j + 1)| ≤ 5 * Real.log (N : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j + 1 := by omega
    have hj2 : j + 1 ≤ N - 1 := by rw [Finset.mem_range] at hj; omega
    have h := delta_h_bound N hN3 (j + 1) hj1 hj2
    convert h using 2
    simp [hReal, wReal]; push_cast; ring_nf
  have hsumS : ∑ j ∈ Finset.range (N - 1), |symPartialSum (j + 1) (fun k => kappa N k)|
      ≤ ∑ J ∈ Finset.Icc 1 N, |symPartialSum J (fun k => kappa N k)| := by
    have h1 : ∑ j ∈ Finset.range (N - 1), |symPartialSum (j + 1) (fun k => kappa N k)|
        = ∑ k ∈ Finset.Ico 1 N, |symPartialSum k (fun k => kappa N k)| := by
      rw [Finset.sum_Ico_eq_sum_range (fun k => |symPartialSum k (fun k => kappa N k)|) 1 N]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.add_comm k 1]
    rw [h1]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_Icc]
      omega
    · intro x _ _
      positivity
  have hAagg := sum_abs_symPartialSum_kappa_le N hP4 hN4
  have hC : |(1 / 2) * ∑ j ∈ Finset.range (N - 1),
        symPartialSum (j + 1) (fun k => kappa N k) * (hReal N (j + 2) - hReal N (j + 1))|
      ≤ (5 * Real.log (N : ℝ) / 2)
        * (2 * paramQ N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) + 4 * (N : ℝ) / paramP N) := by
    have habs : |(1 / 2) * ∑ j ∈ Finset.range (N - 1),
          symPartialSum (j + 1) (fun k => kappa N k) * (hReal N (j + 2) - hReal N (j + 1))|
        = (1 / 2) * |∑ j ∈ Finset.range (N - 1),
            symPartialSum (j + 1) (fun k => kappa N k)
              * (hReal N (j + 2) - hReal N (j + 1))| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [habs]
    calc (1 / 2) * |∑ j ∈ Finset.range (N - 1),
            symPartialSum (j + 1) (fun k => kappa N k)
              * (hReal N (j + 2) - hReal N (j + 1))|
        ≤ (1 / 2) * ∑ j ∈ Finset.range (N - 1),
            |symPartialSum (j + 1) (fun k => kappa N k)
              * (hReal N (j + 2) - hReal N (j + 1))| := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / 2) * ∑ j ∈ Finset.range (N - 1),
            |symPartialSum (j + 1) (fun k => kappa N k)| * (5 * Real.log (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hΔ j hj) (abs_nonneg _)
      _ = (5 * Real.log (N : ℝ) / 2)
          * ∑ j ∈ Finset.range (N - 1), |symPartialSum (j + 1) (fun k => kappa N k)| := by
          have htmp : ∑ j ∈ Finset.range (N - 1),
              |symPartialSum (j + 1) (fun k => kappa N k)| * (5 * Real.log (N : ℝ))
              = (5 * Real.log (N : ℝ))
                * ∑ j ∈ Finset.range (N - 1), |symPartialSum (j + 1) (fun k => kappa N k)| := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          rw [htmp]
          ring
      _ ≤ (5 * Real.log (N : ℝ) / 2)
          * ∑ J ∈ Finset.Icc 1 N, |symPartialSum J (fun k => kappa N k)| :=
          mul_le_mul_of_nonneg_left hsumS h5L2nn
      _ ≤ (5 * Real.log (N : ℝ) / 2)
          * (2 * paramQ N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) + 4 * (N : ℝ) / paramP N) :=
          mul_le_mul_of_nonneg_left hAagg h5L2nn
  -- combine |A + B − C| ≤ |A| + |B| + |C|
  have htri : |kappa N 0 * (wReal N 0 - hReal N 1 / 2)
        + symPartialSum N (fun k => kappa N k) * hReal N N / 2
        - (1 / 2) * ∑ j ∈ Finset.range (N - 1),
            symPartialSum (j + 1) (fun k => kappa N k)
              * (hReal N (j + 2) - hReal N (j + 1))|
      ≤ |kappa N 0 * (wReal N 0 - hReal N 1 / 2)|
        + |symPartialSum N (fun k => kappa N k) * hReal N N / 2|
        + |(1 / 2) * ∑ j ∈ Finset.range (N - 1),
            symPartialSum (j + 1) (fun k => kappa N k)
              * (hReal N (j + 2) - hReal N (j + 1))| := by
    have hgen : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := by
      intro a b c
      have h1 : |a + b - c| ≤ |a + b| + |c| := by
        have h := abs_add_le (a + b) (-c)
        rwa [abs_neg] at h
      have h2 := abs_add_le a b
      linarith
    exact hgen _ _ _
  exact htri.trans (add_le_add (add_le_add hA hB) hC)

/-- **⑦ Norm transfer.** Via the `ofReal` bridge ①, `‖Φ'(2)‖` equals the real absolute
value bounded in ⑥. -/
lemma residuePhiDeriv_two_norm_le (N : ℕ) (hP4 : paramP N ^ 4 ≤ (N : ℝ)) (hN4 : 4 < N) :
    ‖residuePhiDeriv N 2‖
      ≤ 3 / (N : ℝ) + 10 * (N : ℝ) * Real.log (N : ℝ) / paramP N
        + (5 * Real.log (N : ℝ) / 2)
          * (2 * paramQ N * (1 + Real.log ((N + 1 : ℕ) : ℝ)) + 4 * (N : ℝ) / paramP N) := by
  have hN1 : 1 ≤ N := by omega
  rw [residuePhiDeriv_two_eq_ofReal N hN1]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact phiDeriv_two_real_abs_le N hP4 hN4

/-- **⑧ Clean majorant.** `‖Φ'(2)‖/N ≤ 3/N² + 35·L²/P`, using `Q = N/P`,
`log(N+1) ≤ 2L` and `L ≥ 1`. -/
lemma phiDeriv_two_norm_div_N_le (N : ℕ) (hP4 : paramP N ^ 4 ≤ (N : ℝ)) (hN4 : 4 < N) :
    ‖residuePhiDeriv N 2‖ / (N : ℝ)
      ≤ 3 / (N : ℝ) ^ 2 + 35 * (Real.log (N : ℝ)) ^ 2 / paramP N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hPpos : 0 < paramP N := paramP_pos N
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have h2 : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ N))
    linarith [Real.log_three_gt_d9]
  have hQ : paramQ N = (N : ℝ) / paramP N := by
    simp [paramQ, paramP, arcScale, arcCutoff]
  have hlogN1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have h2 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log hpos h1
    have h3 : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) (ne_of_gt hNpos)
    have h4 : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ N))
    linarith
  have h1log : 1 + Real.log ((N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
  have hB := residuePhiDeriv_two_norm_le N hP4 hN4
  have hdiv : (3 / (N : ℝ) + 10 * (N : ℝ) * Real.log (N : ℝ) / paramP N
        + (5 * Real.log (N : ℝ) / 2)
          * (2 * ((N : ℝ) / paramP N) * (1 + Real.log ((N + 1 : ℕ) : ℝ))
            + 4 * (N : ℝ) / paramP N)) / (N : ℝ)
      = 3 / (N : ℝ) ^ 2 + 20 * Real.log (N : ℝ) / paramP N
        + 5 * Real.log (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) / paramP N := by
    field_simp; ring
  have hBN : ‖residuePhiDeriv N 2‖ / (N : ℝ)
      ≤ 3 / (N : ℝ) ^ 2 + 20 * Real.log (N : ℝ) / paramP N
        + 5 * Real.log (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) / paramP N := by
    calc ‖residuePhiDeriv N 2‖ / (N : ℝ)
        ≤ (3 / (N : ℝ) + 10 * (N : ℝ) * Real.log (N : ℝ) / paramP N
            + (5 * Real.log (N : ℝ) / 2)
              * (2 * paramQ N * (1 + Real.log ((N + 1 : ℕ) : ℝ))
                + 4 * (N : ℝ) / paramP N)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hB hNpos.le
      _ = 3 / (N : ℝ) ^ 2 + 20 * Real.log (N : ℝ) / paramP N
          + 5 * Real.log (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) / paramP N := by
          rw [hQ]; exact hdiv
  have h20 : 20 * Real.log (N : ℝ) / paramP N
      ≤ 20 * (Real.log (N : ℝ)) ^ 2 / paramP N := by
    apply div_le_div_of_nonneg_right _ hPpos.le
    exact mul_le_mul_of_nonneg_left (by nlinarith [hL1, hLpos]) (by norm_num)
  have h5 : 5 * Real.log (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) / paramP N
      ≤ 15 * (Real.log (N : ℝ)) ^ 2 / paramP N := by
    apply div_le_div_of_nonneg_right _ hPpos.le
    calc 5 * Real.log (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ))
        ≤ 5 * Real.log (N : ℝ) * (3 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h1log (mul_nonneg (by norm_num) hLpos.le)
      _ = 15 * (Real.log (N : ℝ)) ^ 2 := by ring
  calc ‖residuePhiDeriv N 2‖ / (N : ℝ)
      ≤ 3 / (N : ℝ) ^ 2 + 20 * Real.log (N : ℝ) / paramP N
        + 5 * Real.log (N : ℝ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) / paramP N := hBN
    _ ≤ 3 / (N : ℝ) ^ 2 + 20 * (Real.log (N : ℝ)) ^ 2 / paramP N
        + 15 * (Real.log (N : ℝ)) ^ 2 / paramP N :=
        add_le_add (add_le_add (le_refl _) h20) h5
    _ = 3 / (N : ℝ) ^ 2 + 35 * (Real.log (N : ℝ)) ^ 2 / paramP N := by ring

/-- **⑨ `s = 2` double-pole residue is `o(N/L)`.** The layer `(M1U/L)·Φ'(2)` satisfies
`‖·‖/(N/L) = |M1U|·‖Φ'(2)‖/N → 0`: `|M1U| ≤ 1` eventually (`M1U_tendsto_zero_real`),
and `‖Φ'(2)‖/N ≤ 3/N² + 35L²/P → 0` (⑧ + `tendsto_logN_sq_div_paramP_zero`).
This closes the last remaining residue layer of ④. -/
theorem doublePole_two_o_of_NL :
    Tendsto (fun N : ℕ =>
        ‖((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hP : Tendsto (fun N : ℕ => paramP N) atTop atTop := arcCutoff_tendsto_atTop
  have hM := M1U_tendsto_zero_real.comp hP
  have hM1b : ∀ᶠ N : ℕ in atTop, |M1U (paramP N)| ≤ 1 := by
    have h := hM.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [h] with n hn
    have h2 : |M1U (paramP n)| < 1 := by
      have h3 : dist (M1U (paramP n)) 0 < 1 := Metric.mem_ball.mp hn
      rwa [Real.dist_eq, sub_zero] at h3
    exact le_of_lt h2
  have hg1 : Tendsto (fun N : ℕ => 3 / (N : ℝ) ^ 2) atTop (nhds 0) := by
    have h3 : Tendsto (fun N : ℕ => 3 / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 3
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards with N
      exact div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 2)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [div_le_div_iff₀ (pow_pos hNpos 2) hNpos]
      nlinarith
  have hg2 : Tendsto (fun N : ℕ => 35 * (Real.log (N : ℝ)) ^ 2 / paramP N) atTop (nhds 0) := by
    have h := tendsto_logN_sq_div_paramP_zero.const_mul (35 : ℝ)
    simpa [logN, mul_div_assoc] using h
  have hg : Tendsto (fun N : ℕ =>
      3 / (N : ℝ) ^ 2 + 35 * (Real.log (N : ℝ)) ^ 2 / paramP N) atTop (nhds 0) := by
    simpa using hg1.add hg2
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hM1b, Goldbach.EvenMoment.eventually_paramP_pow4_le',
    eventually_gt_atTop (4 : ℕ)] with N hM1 hP4 hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden : (0 : ℝ) < (N : ℝ) / logN N := by unfold logN; exact div_pos hNpos hLpos
  have hcoef : ‖((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ))‖
      = |M1U (paramP N)| / Real.log (N : ℝ) := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [show |logN N| = Real.log (N : ℝ) by
      unfold logN; exact abs_of_nonneg (le_of_lt hLpos)]
  have hnorm : ‖((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2‖
        / ((N : ℝ) / logN N)
      = |M1U (paramP N)| * (‖residuePhiDeriv N 2‖ / (N : ℝ)) := by
    rw [norm_mul, hcoef]
    unfold logN
    field_simp
  have hbound : ‖residuePhiDeriv N 2‖ / (N : ℝ)
      ≤ 3 / (N : ℝ) ^ 2 + 35 * (Real.log (N : ℝ)) ^ 2 / paramP N :=
    phiDeriv_two_norm_div_N_le N hP4 hN4
  have hnn : 0 ≤ ‖residuePhiDeriv N 2‖ / (N : ℝ) := div_nonneg (norm_nonneg _) hNpos.le
  have hnonneg : 0 ≤ ‖((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2‖
      / ((N : ℝ) / logN N) := div_nonneg (norm_nonneg _) hden.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hnorm]
  calc |M1U (paramP N)| * (‖residuePhiDeriv N 2‖ / (N : ℝ))
      ≤ 1 * (‖residuePhiDeriv N 2‖ / (N : ℝ)) := mul_le_mul_of_nonneg_right hM1 hnn
    _ = ‖residuePhiDeriv N 2‖ / (N : ℝ) := one_mul _
    _ ≤ 3 / (N : ℝ) ^ 2 + 35 * (Real.log (N : ℝ)) ^ 2 / paramP N := hbound

/-! ## Bridge 1: the non-`R1` residue inventory is `o(N/L)`

Combines all five non-`R1` layers of `tildeD31_phi_full_residue` — the `s=2` simple
(`residue_cancellation_at_two`), `s=2` double (`doublePole_two_o_of_NL`), `s=1` simple
(`residue_cancellation_at_one`), `s=1` double (`doublePole_one_o_of_NL`) and `ρ`-layer
(`rhoLayer_o_of_NL`) — into a single `o(N/L)` bound. -/

/-- `o(N/L²) ⇒ o(N/L)` for norm-valued sequences (since `L ≥ 1` eventually). -/
lemma o_NL_of_o_NL2 (g : ℕ → ℂ)
    (h : Tendsto (fun N : ℕ => ‖g N‖ / ((N : ℝ) / (logN N) ^ 2)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ‖g N‖ / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 3] with N hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by
    unfold logN; exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL1 : 1 ≤ logN N := by
    unfold logN
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3, Real.log_three_gt_d9]
  have hden2 : 0 < (N : ℝ) / (logN N) ^ 2 := div_pos hNpos (pow_pos hLpos 2)
  have hden1 : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
  have hdenle : (N : ℝ) / (logN N) ^ 2 ≤ (N : ℝ) / logN N :=
    div_le_div_of_nonneg_left hNpos.le hLpos (by nlinarith [hL1, hLpos])
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden1.le)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hden2 hdenle

/-- **Bridge 1.** The sum of the four explicit scalar residues and the `ρ`-layer residue
(everything in the full inventory except `R1`) is `o(N/L)`. -/
theorem tildeD31_nonR1_residue_o_of_NL :
    Tendsto (fun N : ℕ =>
        ‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N 2
          + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2
          + (g0 : ℂ) * residuePhi N 1
          + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1
          + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hf1 : Tendsto (fun N : ℕ =>
      ‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N 2‖
        / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    have h := o_NL_of_o_NL2
      (fun N => ((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) * residuePhi N 2)
      residue_cancellation_at_two
    convert h using 1
    funext N
    rw [neg_mul, norm_neg]
  have hf2 := doublePole_two_o_of_NL
  have hf3 : Tendsto (fun N : ℕ =>
      ‖(g0 : ℂ) * residuePhi N 1‖ / ((N : ℝ) / logN N)) atTop (nhds 0) :=
    o_NL_of_o_NL2 (fun N => (g0 : ℂ) * residuePhi N 1) residue_cancellation_at_one
  have hf4 := doublePole_one_o_of_NL
  have hf5 := rhoLayer_o_of_NL
  have hsum : Tendsto (fun N : ℕ =>
      (‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N 2‖
        + ‖((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2‖
        + ‖(g0 : ℂ) * residuePhi N 1‖
        + ‖(-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1‖
        + ‖∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ‖)
        / ((N : ℝ) / logN N)) atTop (nhds 0) := by
    have h := hf1.add (hf2.add (hf3.add (hf4.add hf5)))
    simp only [zero_add, add_zero] at h
    convert h using 1
    funext N
    simp only [add_div]
    ring
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [eventually_ge_atTop 3] with N hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < logN N := by
    unfold logN; exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hden : 0 < (N : ℝ) / logN N := div_pos hNpos hLpos
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hden.le)]
  apply div_le_div_of_nonneg_right _ hden.le
  set t1 := (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N 2
  set t2 := ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2
  set t3 := (g0 : ℂ) * residuePhi N 1
  set t4 := (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1
  set t5 := ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ
  have h1 := norm_add_le (t1 + t2 + t3 + t4) t5
  have h2 := norm_add_le (t1 + t2 + t3) t4
  have h3 := norm_add_le (t1 + t2) t3
  have h4 := norm_add_le t1 t2
  linarith

/-! ## Bridge 2: the contour inventory equals `R1 + o(N/L)`

Dividing the full residue inventory `tildeD31_phi_full_residue` by `2πi` and subtracting `R1`
leaves exactly the non-`R1` residue sum, which Bridge 1 bounds by `o(N/L)`. This is the
residue-theorem output side of the `V31 = R1 + o(N/L)` synthesis. -/

/-- **Bridge 2.** On any rectangle straddling every pole, the boundary integral of `tildeD31·Φ`
divided by `2πi`, minus `R1`, is `o(N/L)`. -/
theorem tildeD31_phi_contour_sub_R1_o_of_NL {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    Tendsto (fun N : ℕ =>
        ‖rectBoundary (fun s => tildeD31 N s * residuePhi N s) a b T / (2 * π * I) - R1 N‖
          / ((N : ℝ) / logN N)) atTop (nhds 0) := by
  have hinv : (2 * π * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  have heq : ∀ N : ℕ,
      rectBoundary (fun s => tildeD31 N s * residuePhi N s) a b T / (2 * π * I) - R1 N
        = (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N 2
          + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2
          + (g0 : ℂ) * residuePhi N 1
          + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1
          + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ := by
    intro N
    rw [tildeD31_phi_full_residue N h2 h1 hρ h1ρ, mul_div_cancel_left₀ _ hinv]
    ring
  have h := tildeD31_nonR1_residue_o_of_NL
  convert h using 1
  funext N
  rw [heq N]

/-! ## Bridge 3 (finite Fourier side): the full-circle `F₃·E₁` integral is the `D31` convolution

The genuine finite identity underlying the α-integral ↔ Perron bridge: by exponential
orthogonality (`convolution_integral_two`), the full-circle integral `∫₀¹ F₃·E₁·e(−Nα)`
equals the additive convolution `Σ_{m+n=N} Λ₃(m)·ρ_n = Σ_{m+n=N} D31Coeff N (m,n)`.
Here `E₁`'s coefficient `if p.Prime then weight N p else 0` is exactly `rhoWeight N p`
(`rhoWeight_eq`). -/

/-- `E₁` as a full `range (N+1)` exponential sum with coefficients `rhoWeight N`. -/
lemma E1_eq_sum_rhoWeight (N : ℕ) (α : ℝ) :
    E1 N α = ∑ n ∈ Finset.range (N + 1), rhoWeight N n * e (α * (n : ℝ)) := by
  unfold E1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [rhoWeight_eq]
  by_cases h : n.Prime <;> simp [h]

/-- **Bridge 3 (finite Fourier identity).** `∫₀¹ F₃·E₁·e(−Nα) = Σ_{m+n=N} D31Coeff N (m,n)`.
This is the exact full-circle convolution picked out by orthogonality — the finite α-side
counterpart of the `D31` Dirichlet polynomial's additive convolution at `N`. -/
theorem F3_E1_integral01_eq_D31Conv (N : ℕ) :
    integral01 (fun α => F3 N α * E1 N α * e (-(N : ℝ) * α))
      = ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          (if m + n = N then D31Coeff N (m, n) else 0) := by
  have h := convolution_integral_two N (fun m => (vaughanLambda3 N m : ℂ)) (rhoWeight N)
  have hcong : (fun α => F3 N α * E1 N α * e (-(N : ℝ) * α))
      = (fun α => (∑ m ∈ Finset.range (N + 1), (vaughanLambda3 N m : ℂ) * e (α * (m : ℝ)))
          * (∑ n ∈ Finset.range (N + 1), rhoWeight N n * e (α * (n : ℝ)))
          * e (-(N : ℝ) * α)) := by
    funext α
    rw [E1_eq_sum_rhoWeight N α]
    rfl
  rw [hcong]
  simpa only [D31Coeff] using h

/-- **Bridge 3b (full = minor + major).** The full-circle `F₃·E₁` integral splits into the
minor-arc component `VminComp (majorArcs N) N 3 1` plus the major-arc integral. Together with
Bridge 3 this expresses `VminComp` as the `D31` convolution at `N` minus the major-arc integral —
the finite circle-method decomposition isolating the retained major-arc asymptotics. -/
theorem F3_E1_full_eq_VminComp_add_major (N : ℕ) :
    integral01 (fun α => F3 N α * E1 N α * e (-(N : ℝ) * α))
      = VminComp (majorArcs N) N 3 1
        + ∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α) := by
  have hE1c : Continuous (fun α : ℝ => E1 N α) := by
    unfold E1
    exact continuous_finsetSum _
      (fun p hp => continuous_const.mul (continuous_e.comp (continuous_id.mul continuous_const)))
  have hcont : Continuous (fun α : ℝ => F3 N α * E1 N α * e (-(N : ℝ) * α)) :=
    ((continuous_F3 N).mul hE1c).mul (continuous_e.comp (continuous_const.mul continuous_id))
  have hf : MeasureTheory.IntegrableOn
      (fun α : ℝ => F3 N α * E1 N α * e (-(N : ℝ) * α)) (Set.Icc (0 : ℝ) 1) MeasureTheory.volume :=
    hcont.continuousOn.integrableOn_Icc
  have hmaj : MeasurableSet (majorArcs N) := measurableSet_majorArcs N
  have hsub : majorArcs N ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.1⟩
  have hfe : (fun α : ℝ => vaughanF_component 3 N α * vaughanE_component 1 N α * e (-(N : ℝ) * α))
      = (fun α : ℝ => F3 N α * E1 N α * e (-(N : ℝ) * α)) := by
    funext α; simp [vaughanF_component, vaughanE_component]
  have hminor : VminComp (majorArcs N) N 3 1
      = ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α) := by
    unfold VminComp minorArcIntegral
    rw [hfe]
  have hsdiff := MeasureTheory.setIntegral_sdiff hmaj hf hsub
  rw [integral01_eq_setIntegral, hminor, hsdiff]
  ring

/-- **Bridge 3c (VminComp in finite terms).** Combining Bridges 3 and 3b:
`VminComp (majorArcs N) N 3 1 = Σ_{m+n=N} D31Coeff N (m,n) − ∫_{majorArcs} F₃·E₁·e(−Nα)`.
This isolates the entire remaining analytic gap of `Vmin_31_perron_axiom` into the major-arc
asymptotics (the retained effective-PNT / singular-series core); every other piece of the
`V31 = R1 + o(N/L)` chain is now proved. -/
theorem VminComp_eq_D31Conv_sub_major (N : ℕ) :
    VminComp (majorArcs N) N 3 1
      = (∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          (if m + n = N then D31Coeff N (m, n) else 0))
        - ∫ α in majorArcs N, F3 N α * E1 N α * e (-(N : ℝ) * α) := by
  have h3 := F3_E1_integral01_eq_D31Conv N
  have h3b := F3_E1_full_eq_VminComp_add_major N
  rw [h3] at h3b
  exact eq_sub_iff_add_eq.mpr h3b.symm

/-! ## Skeleton A: full-rectangle difference bridge (② upgraded to the complete inventory)

`D31·Φ` is entire so its closed contour integral vanishes (`rectBoundary_D31_phi_eq_zero`);
`tildeD31·Φ` carries the full six-layer residue inventory (`tildeD31_phi_full_residue`). Hence on
any rectangle straddling every pole, `∮ (D31 − tildeD31)·Φ = −2πi·(full inventory)`. This upgrades
the isolated-zero bridge `D31_sub_tildeD31_phi_residue` to all six layers at once — the contour
form of the pole-layer identity `D − tildeD = −tildeD` underlying the `V31 = R1 + o(N/L)` synthesis. -/

/-- `tildeD31·Φ` is continuous off its pole set `{2,1} ∪ {ρ} ∪ {1+ρ}`. -/
lemma continuousOn_tildeD31_phi (N : ℕ) :
    ContinuousOn (fun s => tildeD31 N s * residuePhi N s)
      {s : ℂ | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)} := by
  intro s hs
  have hdec : tildeD31 N = fun s => tildeD31_explicitPart N s
      + (tildeD31_zeroLayer N s + tildeD31_rhoLayer N s) := by
    funext s; rw [tildeD31_layer_decomp]; ring
  have htilde : DifferentiableAt ℂ (tildeD31 N) s := by
    rw [hdec]
    exact (differentiableAt_explicitPart N s hs.1 hs.2.1).add
      ((differentiableAt_zeroLayer N s hs.2.2.2).add (differentiableAt_rhoLayer N s hs.2.2.1))
  exact (htilde.mul (differentiable_residuePhi N s)).continuousAt.continuousWithinAt

/-- Edge integrability of `tildeD31·Φ` on a rectangle straddling every pole (the four edges avoid
`{2,1} ∪ {ρ} ∪ {1+ρ}`, where the integrand is continuous). -/
lemma tildeD31_phi_edge_integrable (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    IntervalIntegrable
      (fun x : ℝ => tildeD31 N (x + (-T) * I) * residuePhi N (x + (-T) * I)) volume a b ∧
    IntervalIntegrable
      (fun x : ℝ => tildeD31 N (x + T * I) * residuePhi N (x + T * I)) volume a b ∧
    IntervalIntegrable
      (fun t : ℝ => tildeD31 N (b + t * I) * residuePhi N (b + t * I)) volume (-T) T ∧
    IntervalIntegrable
      (fun t : ℝ => tildeD31 N (a + t * I) * residuePhi N (a + t * I)) volume (-T) T := by
  set S : Set ℂ := {s | s ≠ 2 ∧ s ≠ 1 ∧ (∀ ρ ∈ zetaZeros, s ≠ ρ) ∧ (∀ ρ ∈ zetaZeros, s ≠ 1 + ρ)}
    with hS
  have hbot : ∀ x ∈ uIcc a b, (x : ℂ) + (-T) * I ∈ S := by
    intro x _
    have him : ((x : ℂ) + (-T) * I).im = -T := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Complex.im h; rw [him] at this; linarith [h2.2.2.1]
    · intro h; have := congrArg Complex.im h; rw [him] at this; linarith [h1.2.2.1]
    · intro ρ hm h; have := congrArg Complex.im h; rw [him] at this; linarith [(hρ ρ hm).2.2.1]
    · intro ρ hm h; have := congrArg Complex.im h; rw [him] at this; linarith [(h1ρ ρ hm).2.2.1]
  have htop : ∀ x ∈ uIcc a b, (x : ℂ) + T * I ∈ S := by
    intro x _
    have him : ((x : ℂ) + T * I).im = T := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Complex.im h; rw [him] at this; linarith [h2.2.2.2]
    · intro h; have := congrArg Complex.im h; rw [him] at this; linarith [h1.2.2.2]
    · intro ρ hm h; have := congrArg Complex.im h; rw [him] at this; linarith [(hρ ρ hm).2.2.2]
    · intro ρ hm h; have := congrArg Complex.im h; rw [him] at this; linarith [(h1ρ ρ hm).2.2.2]
  have hright : ∀ t ∈ uIcc (-T) T, (b : ℂ) + t * I ∈ S := by
    intro t _
    have hre : ((b : ℂ) + t * I).re = b := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Complex.re h; rw [hre] at this; linarith [h2.2.1]
    · intro h; have := congrArg Complex.re h; rw [hre] at this; linarith [h1.2.1]
    · intro ρ hm h; have := congrArg Complex.re h; rw [hre] at this; linarith [(hρ ρ hm).2.1]
    · intro ρ hm h; have := congrArg Complex.re h; rw [hre] at this; linarith [(h1ρ ρ hm).2.1]
  have hleft : ∀ t ∈ uIcc (-T) T, (a : ℂ) + t * I ∈ S := by
    intro t _
    have hre : ((a : ℂ) + t * I).re = a := by simp
    simp only [hS, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg Complex.re h; rw [hre] at this; linarith [h2.1]
    · intro h; have := congrArg Complex.re h; rw [hre] at this; linarith [h1.1]
    · intro ρ hm h; have := congrArg Complex.re h; rw [hre] at this; linarith [(hρ ρ hm).1]
    · intro ρ hm h; have := congrArg Complex.re h; rw [hre] at this; linarith [(h1ρ ρ hm).1]
  exact rectBoundary_edge_integrable _ a b T S (continuousOn_tildeD31_phi N) hbot htop hright hleft

set_option maxHeartbeats 800000 in
/-- **Skeleton A (full-rectangle difference bridge).** On a rectangle straddling every pole,
`∮ (D31(s) − tildeD31(s))·Φ(s) ds = −2πi·(full six-layer inventory)`. Since `D31·Φ` is entire its
boundary integral is `0`, so the difference carries exactly the negative of the `tildeD31·Φ`
residue inventory. -/
theorem D31_sub_tildeD31_phi_full_residue (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    rectBoundary (fun s => (D31 N s - tildeD31 N s) * residuePhi N s) a b T
      = -((2 * π * I : ℂ) *
        ((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N 2
          + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2
          + (g0 : ℂ) * residuePhi N 1
          + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1
          + R1 N
          + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ)) := by
  have hcong : rectBoundary (fun s => (D31 N s - tildeD31 N s) * residuePhi N s) a b T
      = rectBoundary (fun s => D31 N s * residuePhi N s - tildeD31 N s * residuePhi N s) a b T := by
    apply rectBoundary_congr <;> intro x _ <;> rw [sub_mul]
  have hF0I := rectBoundary_edge_integrable (fun s => D31 N s * residuePhi N s) a b T Set.univ
    (differentiable_D31_phi N).continuous.continuousOn
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
  have hTI := tildeD31_phi_edge_integrable N h2 h1 hρ h1ρ
  have hsub : rectBoundary (fun s => D31 N s * residuePhi N s - tildeD31 N s * residuePhi N s) a b T
      = rectBoundary (fun s => D31 N s * residuePhi N s) a b T
        - rectBoundary (fun s => tildeD31 N s * residuePhi N s) a b T :=
    rectBoundary_sub (fun s => D31 N s * residuePhi N s) (fun s => tildeD31 N s * residuePhi N s)
      a b T hF0I.1 hF0I.2.1 hF0I.2.2.1 hF0I.2.2.2 hTI.1 hTI.2.1 hTI.2.2.1 hTI.2.2.2
  rw [hcong, hsub, rectBoundary_D31_phi_eq_zero N a b T, tildeD31_phi_full_residue N h2 h1 hρ h1ρ]
  ring

/-! ## Skeleton B: superposition contour-shift identity (vertical ↔ horizontal + residues)

The rectangle boundary integral rearranges into a contour-shift identity: moving the vertical line
of integration from real part `a` to `b` picks up the two horizontal truncation segments plus the
full boundary integral. Specialised to `tildeD31·Φ`, the boundary integral is `2πi·(inventory)`, so
the `b`-vertical equals the `a`-vertical + horizontals + `2πi·(all six residues)`. This is the
finite contour-shift skeleton underlying truncated Perron → residue evaluation; the remaining
analytic step (left vertical and horizontals vanish as `a → −∞`, `T → ∞`) is the retained
critical-strip error core. -/

/-- Vertical segment integral of `f` at real part `c`, height `T`: `I·∫_{-T}^{T} f(c+it) dt`. -/
noncomputable def vertSeg (f : ℂ → ℂ) (c T : ℝ) : ℂ := I • ∫ t : ℝ in (-T)..T, f (c + t * I)

/-- Horizontal segment integral of `f` at height `h`, from real part `a` to `b`. -/
noncomputable def horizSeg (f : ℂ → ℂ) (h a b : ℝ) : ℂ := ∫ x : ℝ in a..b, f (x + h * I)

/-- The rectangle boundary integral is the four segments: bottom − top + right − left. -/
lemma rectBoundary_eq_segments (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundary f a b T
      = horizSeg f (-T) a b - horizSeg f T a b + vertSeg f b T - vertSeg f a T := by
  simp only [rectBoundary, vertSeg, horizSeg, smul_eq_mul, Complex.ofReal_neg]

/-- **Contour-shift identity (generic).** The `b`-vertical segment equals the `a`-vertical plus the
horizontal segments plus the full boundary integral. -/
lemma vertSeg_shift (f : ℂ → ℂ) (a b T : ℝ) :
    vertSeg f b T
      = vertSeg f a T + horizSeg f T a b - horizSeg f (-T) a b + rectBoundary f a b T := by
  rw [rectBoundary_eq_segments]; ring

/-- **Skeleton B (superposition contour shift for `tildeD31·Φ`).** Moving the vertical line from `a`
to `b` across every pole picks up the two horizontal truncation segments and `2πi` times the full
six-layer residue inventory. -/
theorem tildeD31_phi_vertSeg_shift (N : ℕ) {a b T : ℝ}
    (h2 : a < (2 : ℂ).re ∧ (2 : ℂ).re < b ∧ -T < (2 : ℂ).im ∧ (2 : ℂ).im < T)
    (h1 : a < (1 : ℂ).re ∧ (1 : ℂ).re < b ∧ -T < (1 : ℂ).im ∧ (1 : ℂ).im < T)
    (hρ : ∀ ρ ∈ zetaZeros, a < ρ.re ∧ ρ.re < b ∧ -T < ρ.im ∧ ρ.im < T)
    (h1ρ : ∀ ρ ∈ zetaZeros,
      a < (1 + ρ).re ∧ (1 + ρ).re < b ∧ -T < (1 + ρ).im ∧ (1 + ρ).im < T) :
    vertSeg (fun s => tildeD31 N s * residuePhi N s) b T
      = vertSeg (fun s => tildeD31 N s * residuePhi N s) a T
        + horizSeg (fun s => tildeD31 N s * residuePhi N s) T a b
        - horizSeg (fun s => tildeD31 N s * residuePhi N s) (-T) a b
        + (2 * π * I : ℂ) *
          ((-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) * residuePhi N 2
            + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) * residuePhiDeriv N 2
            + (g0 : ℂ) * residuePhi N 1
            + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) * residuePhiDeriv N 1
            + R1 N
            + ∑ ρ ∈ zetaZeros, (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ρ) := by
  rw [vertSeg_shift, tildeD31_phi_full_residue N h2 h1 hρ h1ρ]

/-- **Skeleton B′ (entire `D31·Φ` shifts with no residue).** Since `D31·Φ` is entire, moving its
vertical line from `a` to `b` picks up only the horizontal segments — the pole-free counterpart of
Skeleton B, and the `D − tildeD = −tildeD` identity at the segment level. -/
theorem D31_phi_vertSeg_shift (N : ℕ) (a b T : ℝ) :
    vertSeg (fun s => D31 N s * residuePhi N s) b T
      = vertSeg (fun s => D31 N s * residuePhi N s) a T
        + horizSeg (fun s => D31 N s * residuePhi N s) T a b
        - horizSeg (fun s => D31 N s * residuePhi N s) (-T) a b := by
  rw [vertSeg_shift, rectBoundary_D31_phi_eq_zero N a b T]; ring

/-! ## Skeleton C: horizontal-segment decay engine (Appendix B.3, superposition form)

The horizontal truncation segments decay like `1/T` because each pole layer of `tildeD31` carries a
`1/(s-w)` factor with `‖s-w‖ ≥ |Im(s-w)| = T - w.im` on the line `Im s = T`. We build (1) a uniform
`Φ` majorant on the half-plane `Re s ≤ b`, and (2) a generic `1/(s-w)` horizontal-decay engine for
any bounded numerator. These are the finite engines behind the left-vertical / horizontal vanishing
step of the contour shift; the remaining `N`-uniform decay rate is the retained critical-strip core. -/

/-- **Uniform `Φ` strip majorant**: for `b ≥ 1`, `N ≥ 2`, `Re s ≤ b`,
`‖Φ(s)‖ ≤ (2N)^{b-1}·Σ|κ|`, combining the `Re s ≥ 1` and `Re s < 1` branches of Lemma 19.1. -/
lemma residuePhi_norm_le_strip (N : ℕ) (s : ℂ) (b : ℝ) (hb : 1 ≤ b) (hs : s.re ≤ b) (hN : 2 ≤ N) :
    ‖residuePhi N s‖
      ≤ (2 * (N : ℝ)) ^ (b - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := by
  have h2N : (1 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
    Finset.sum_nonneg (fun x _ => abs_nonneg _)
  by_cases hs1 : 1 ≤ s.re
  · refine (residuePhi_norm_le N s hs1).trans ?_
    apply mul_le_mul_of_nonneg_right _ hsum_nn
    exact Real.rpow_le_rpow_of_exponent_le h2N (by linarith)
  · push_neg at hs1
    refine (residuePhi_norm_le_of_lt_one N s hs1 hN).trans ?_
    have h2pow : (2 : ℝ) ^ (s.re - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have h2Npow : (1 : ℝ) ≤ (2 * (N : ℝ)) ^ (b - 1) := Real.one_le_rpow h2N (by linarith)
    calc (2 : ℝ) ^ (s.re - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|
        ≤ 1 * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
          mul_le_mul_of_nonneg_right h2pow hsum_nn
      _ = ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| := one_mul _
      _ ≤ (2 * (N : ℝ)) ^ (b - 1) * ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| :=
          le_mul_of_one_le_left hsum_nn h2Npow

/-- **Horizontal-segment decay engine**: if `‖g(x+iT)‖ ≤ M` on `[a,b]` and `w.im < T`, then
`‖∫_a^b g(x+iT)/(x+iT-w) dx‖ ≤ M·(b-a)/(T-w.im)`. The `1/(s-w)` factor supplies the `1/T` decay;
`g` is any bounded numerator (e.g. `c·Φ`). This is the superposition analogue of
`perronHoriz_norm_le_explicit`. -/
lemma horizSeg_div_sub_norm_le (g : ℂ → ℂ) (w : ℂ) (M T a b : ℝ)
    (hT : w.im < T) (hab : a ≤ b) (hM : 0 ≤ M)
    (hg : ∀ x ∈ uIcc a b, ‖g ((x : ℂ) + T * I)‖ ≤ M) :
    ‖horizSeg (fun s => g s / (s - w)) T a b‖ ≤ M * (b - a) / (T - w.im) := by
  have hden : (0 : ℝ) < T - w.im := by linarith
  have hpoint : ∀ x ∈ uIcc a b,
      ‖g ((x : ℂ) + T * I) / ((x : ℂ) + T * I - w)‖ ≤ M / (T - w.im) := by
    intro x hx
    have him : ((x : ℂ) + T * I - w).im = T - w.im := by simp
    have habs : |T - w.im| ≤ ‖(x : ℂ) + T * I - w‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + T * I - w)
      simpa [him] using this
    have hnorm : T - w.im ≤ ‖(x : ℂ) + T * I - w‖ := by
      rw [abs_of_pos hden] at habs; exact habs
    calc ‖g ((x : ℂ) + T * I) / ((x : ℂ) + T * I - w)‖
        = ‖g ((x : ℂ) + T * I)‖ / ‖(x : ℂ) + T * I - w‖ := norm_div _ _
      _ ≤ M / ‖(x : ℂ) + T * I - w‖ := div_le_div_of_nonneg_right (hg x hx) (norm_nonneg _)
      _ ≤ M / (T - w.im) := div_le_div_of_nonneg_left hM hden hnorm
  have hboundI : IntervalIntegrable (fun _ : ℝ => M / (T - w.im)) volume a b :=
    (continuous_const.intervalIntegrable a b)
  simp only [horizSeg]
  calc ‖∫ x : ℝ in a..b, g ((x : ℂ) + T * I) / ((x : ℂ) + T * I - w)‖
      ≤ ∫ x : ℝ in a..b, M / (T - w.im) :=
        intervalIntegral.norm_integral_le_of_norm_le hab
          (Eventually.of_forall (fun x hx =>
            hpoint x (by rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self hx))) hboundI
    _ = (b - a) * (M / (T - w.im)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ = M * (b - a) / (T - w.im) := by ring

/-- **Horizontal decay of a single `Φ`-weighted pole kernel** (Skeleton C application): for
`b ≥ 1`, `N ≥ 2`, `w.im < T`, `a ≤ b`,
`‖∫_a^b c·Φ(x+iT)/(x+iT-w) dx‖ ≤ ‖c‖·(2N)^{b-1}·Σ|κ|·(b-a)/(T-w.im)`.
This is the explicit `O(1/T)` horizontal truncation bound for one residue layer — the superposition
analogue of `perronVert_truncation_error`'s horizontal term. -/
lemma horizSeg_phi_pole_norm_le (N : ℕ) (c w : ℂ) (T a b : ℝ)
    (hb : 1 ≤ b) (hN : 2 ≤ N) (hT : w.im < T) (hab : a ≤ b) :
    ‖horizSeg (fun s => c * residuePhi N s / (s - w)) T a b‖
      ≤ ‖c‖ * (2 * (N : ℝ)) ^ (b - 1)
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) * (b - a) / (T - w.im) := by
  set K := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| with hK
  set M := ‖c‖ * (2 * (N : ℝ)) ^ (b - 1) * K with hM
  have hMnn : 0 ≤ M :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))
      (Finset.sum_nonneg (fun x _ => abs_nonneg _))
  have hg : ∀ x ∈ uIcc a b, ‖c * residuePhi N ((x : ℂ) + T * I)‖ ≤ M := by
    intro x hx
    have hxb : x ≤ b := by rw [Set.uIcc_of_le hab] at hx; exact hx.2
    have hre : ((x : ℂ) + T * I).re = x := by simp
    have hPhi := residuePhi_norm_le_strip N ((x : ℂ) + T * I) b hb (by rw [hre]; exact hxb) hN
    calc ‖c * residuePhi N ((x : ℂ) + T * I)‖
        = ‖c‖ * ‖residuePhi N ((x : ℂ) + T * I)‖ := norm_mul _ _
      _ ≤ ‖c‖ * ((2 * (N : ℝ)) ^ (b - 1) * K) := mul_le_mul_of_nonneg_left hPhi (norm_nonneg _)
      _ = M := by rw [hM]; ring
  exact horizSeg_div_sub_norm_le (fun s => c * residuePhi N s) w M T a b hT hab hMnn hg

/-- **Finite-sum linearity of the horizontal segment** (given edge integrability). -/
lemma horizSeg_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (T a b : ℝ)
    (hi : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => f i ((x : ℂ) + T * I)) volume a b) :
    horizSeg (fun s => ∑ i ∈ S, f i s) T a b = ∑ i ∈ S, horizSeg (f i) T a b := by
  simp only [horizSeg]
  exact intervalIntegral.integral_finsetSum hi

/-- **Horizontal decay of a finite superposition of `Φ`-weighted pole kernels** (Skeleton C,
sum form): for `b ≥ 1`, `N ≥ 2`, every `(w i).im < T`, `a ≤ b`, the horizontal segment of
`∑_i c_i·Φ(s)/(s-w_i)` is bounded by the sum of the single-layer `O(1/T)` bounds. This covers the
`ρ`-layer and zero-pole layer of `tildeD31` (finite sums of simple poles). -/
lemma horizSeg_phi_pole_sum_norm_le {ι : Type*} (N : ℕ) (S : Finset ι) (c : ι → ℂ) (w : ι → ℂ)
    (T a b : ℝ) (hb : 1 ≤ b) (hN : 2 ≤ N) (hT : ∀ i ∈ S, (w i).im < T) (hab : a ≤ b) :
    ‖horizSeg (fun s => ∑ i ∈ S, c i * residuePhi N s / (s - w i)) T a b‖
      ≤ ∑ i ∈ S, ‖c i‖ * (2 * (N : ℝ)) ^ (b - 1)
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) * (b - a) / (T - (w i).im) := by
  have hsum : horizSeg (fun s => ∑ i ∈ S, c i * residuePhi N s / (s - w i)) T a b
      = ∑ i ∈ S, horizSeg (fun s => c i * residuePhi N s / (s - w i)) T a b := by
    apply horizSeg_finset_sum
    intro i hi
    have hne : ∀ x : ℝ, (x : ℂ) + T * I ≠ w i := by
      intro x h; have := congrArg Complex.im h; simp at this; linarith [hT i hi]
    have hedge : Continuous (fun x : ℝ => (x : ℂ) + T * I) :=
      Complex.continuous_ofReal.add continuous_const
    have hcont : Continuous
        (fun x : ℝ => c i * residuePhi N ((x : ℂ) + T * I) / ((x : ℂ) + T * I - w i)) := by
      apply Continuous.div
      · exact continuous_const.mul ((differentiable_residuePhi N).continuous.comp hedge)
      · exact hedge.sub continuous_const
      · intro x; exact sub_ne_zero.mpr (hne x)
    exact hcont.intervalIntegrable a b
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  exact horizSeg_phi_pole_norm_le N (c i) (w i) T a b hb hN (hT i hi) hab

/-- **ρ-layer horizontal decay** (Skeleton C applied): the horizontal segment of the `ρ` simple-pole
layer `tildeD31_rhoLayer·Φ` obeys the explicit `O(1/T)` superposition bound. -/
lemma horizSeg_rhoLayer_phi_norm_le (N : ℕ) {T a b : ℝ} (hb : 1 ≤ b) (hN : 2 ≤ N)
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im < T) (hab : a ≤ b) :
    ‖horizSeg (fun s => tildeD31_rhoLayer N s * residuePhi N s) T a b‖
      ≤ ∑ ρ ∈ zetaZeros, ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (2 * (N : ℝ)) ^ (b - 1)
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) * (b - a) / (T - ρ.im) := by
  have hcong : (fun s => tildeD31_rhoLayer N s * residuePhi N s)
      = (fun s => ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N s / (s - ρ)) := by
    funext s; rw [tildeD31_rhoLayer_mul_phi]
  rw [hcong]
  exact horizSeg_phi_pole_sum_norm_le N zetaZeros
    (fun ρ => -(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) (fun ρ => ρ) T a b hb hN hρ hab

/-- **Zero-pole-layer horizontal decay** (Skeleton C applied): the horizontal segment of the `1+ρ`
simple-pole layer `tildeD31_zeroLayer·Φ` obeys the explicit `O(1/T)` superposition bound. -/
lemma horizSeg_zeroLayer_phi_norm_le (N : ℕ) {T a b : ℝ} (hb : 1 ≤ b) (hN : 2 ≤ N)
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im < T) (hab : a ≤ b) :
    ‖horizSeg (fun s => tildeD31_zeroLayer N s * residuePhi N s) T a b‖
      ≤ ∑ ρ ∈ zetaZeros, ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (2 * (N : ℝ)) ^ (b - 1)
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) * (b - a) / (T - (1 + ρ).im) := by
  have hcong : (fun s => tildeD31_zeroLayer N s * residuePhi N s)
      = (fun s => ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N s / (s - (1 + ρ))) := by
    funext s; rw [tildeD31_zeroLayer_mul_phi]
  rw [hcong]
  have hT : ∀ ρ ∈ zetaZeros, (1 + ρ).im < T := fun ρ hρ' => by simpa using hρ ρ hρ'
  exact horizSeg_phi_pole_sum_norm_le N zetaZeros
    (fun ρ => (zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (fun ρ => 1 + ρ) T a b hb hN hT hab

/-- **Simple-pole horizontal decay at arbitrary height**: if `w.im < h` and the numerator is
bounded by `M` on the horizontal segment, then the `1/(s-w)` kernel contributes at most
`M·(b-a)/(h-w.im)`.  Unlike `horizSeg_div_sub_norm_le`, this is stated for a general height `h`,
so it applies to both the top and bottom truncation edges. -/
lemma horizSeg_div_sub_norm_le_height (g : ℂ → ℂ) (w : ℂ) (M h a b : ℝ)
    (hpos : w.im < h) (hab : a ≤ b) (hM : 0 ≤ M)
    (hg : ∀ x ∈ uIcc a b, ‖g ((x : ℂ) + h * I)‖ ≤ M) :
    ‖horizSeg (fun s => g s / (s - w)) h a b‖ ≤ M * (b - a) / (h - w.im) := by
  have hden : 0 < h - w.im := by linarith
  have hpoint : ∀ x ∈ uIcc a b,
      ‖g ((x : ℂ) + h * I) / ((x : ℂ) + h * I - w)‖ ≤ M / (h - w.im) := by
    intro x hx
    have him : ((x : ℂ) + h * I - w).im = h - w.im := by simp
    have habs : |h - w.im| ≤ ‖(x : ℂ) + h * I - w‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + h * I - w)
      simpa [him] using this
    have hnorm : h - w.im ≤ ‖(x : ℂ) + h * I - w‖ := by
      rw [abs_of_pos hden] at habs
      exact habs
    calc
      ‖g ((x : ℂ) + h * I) / ((x : ℂ) + h * I - w)‖
          = ‖g ((x : ℂ) + h * I)‖ / ‖(x : ℂ) + h * I - w‖ := norm_div _ _
      _ ≤ M / ‖(x : ℂ) + h * I - w‖ :=
        div_le_div_of_nonneg_right (hg x hx) (norm_nonneg _)
      _ ≤ M / (h - w.im) := div_le_div_of_nonneg_left hM hden hnorm
  have hboundI : IntervalIntegrable (fun _ : ℝ => M / (h - w.im)) volume a b :=
    continuous_const.intervalIntegrable a b
  simp only [horizSeg]
  calc
    ‖∫ x : ℝ in a..b, g ((x : ℂ) + h * I) / ((x : ℂ) + h * I - w)‖
        ≤ ∫ x : ℝ in a..b, M / (h - w.im) :=
          intervalIntegral.norm_integral_le_of_norm_le hab
            (Eventually.of_forall (fun x hx =>
              hpoint x (by rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self hx))) hboundI
    _ = M * (b - a) / (h - w.im) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- **Double-pole horizontal decay**: the `1/(s-w)²` kernel contributes at most
`M·(b-a)/(h-w.im)²`.  This is the second-order counterpart of the simple-pole engine and is the
horizontal estimate needed for the `s=2` and `s=1` double-pole layers of `explicitPart`. -/
lemma horizSeg_div_sub_sq_norm_le (g : ℂ → ℂ) (w : ℂ) (M h a b : ℝ)
    (hpos : w.im < h) (hab : a ≤ b) (hM : 0 ≤ M)
    (hg : ∀ x ∈ uIcc a b, ‖g ((x : ℂ) + h * I)‖ ≤ M) :
    ‖horizSeg (fun s => g s / (s - w) ^ 2) h a b‖ ≤ M * (b - a) / (h - w.im) ^ 2 := by
  have hden : 0 < h - w.im := by linarith
  have hpoint : ∀ x ∈ uIcc a b,
      ‖g ((x : ℂ) + h * I) / ((x : ℂ) + h * I - w) ^ 2‖ ≤ M / (h - w.im) ^ 2 := by
    intro x hx
    have him : ((x : ℂ) + h * I - w).im = h - w.im := by simp
    have habs : |h - w.im| ≤ ‖(x : ℂ) + h * I - w‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + h * I - w)
      simpa [him] using this
    have hnorm : h - w.im ≤ ‖(x : ℂ) + h * I - w‖ := by
      rw [abs_of_pos hden] at habs
      exact habs
    have hsq : (h - w.im) ^ 2 ≤ ‖(x : ℂ) + h * I - w‖ ^ 2 :=
      pow_le_pow_left₀ hden.le hnorm 2
    calc
      ‖g ((x : ℂ) + h * I) / ((x : ℂ) + h * I - w) ^ 2‖
          = ‖g ((x : ℂ) + h * I)‖ / ‖(x : ℂ) + h * I - w‖ ^ 2 := by
            rw [norm_div, norm_pow]
      _ ≤ M / ‖(x : ℂ) + h * I - w‖ ^ 2 :=
        div_le_div_of_nonneg_right (hg x hx) (sq_nonneg _)
      _ ≤ M / (h - w.im) ^ 2 := div_le_div_of_nonneg_left hM (sq_pos_of_pos hden) hsq
  have hboundI : IntervalIntegrable (fun _ : ℝ => M / (h - w.im) ^ 2) volume a b :=
    continuous_const.intervalIntegrable a b
  simp only [horizSeg]
  calc
    ‖∫ x : ℝ in a..b, g ((x : ℂ) + h * I) / ((x : ℂ) + h * I - w) ^ 2‖
        ≤ ∫ x : ℝ in a..b, M / (h - w.im) ^ 2 :=
          intervalIntegral.norm_integral_le_of_norm_le hab
            (Eventually.of_forall (fun x hx =>
              hpoint x (by rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self hx))) hboundI
    _ = M * (b - a) / (h - w.im) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- **Double-pole horizontal decay for `c·Φ/(s-w)²`**, with the same explicit strip majorant as
the simple-pole engine. -/
lemma horizSeg_phi_double_pole_norm_le (N : ℕ) (c w : ℂ) (h a b : ℝ)
    (hb : 1 ≤ b) (hN : 2 ≤ N) (hpos : w.im < h) (hab : a ≤ b) :
    ‖horizSeg (fun s => c * residuePhi N s / (s - w) ^ 2) h a b‖
      ≤ ‖c‖ * (2 * (N : ℝ)) ^ (b - 1)
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)
          * (b - a) / (h - w.im) ^ 2 := by
  set K := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| with hK
  set M := ‖c‖ * (2 * (N : ℝ)) ^ (b - 1) * K with hM
  have hMnn : 0 ≤ M :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))
      (Finset.sum_nonneg (fun x _ => abs_nonneg _))
  have hg : ∀ x ∈ uIcc a b, ‖c * residuePhi N ((x : ℂ) + h * I)‖ ≤ M := by
    intro x hx
    have hxb : x ≤ b := by rw [Set.uIcc_of_le hab] at hx; exact hx.2
    have hre : ((x : ℂ) + h * I).re = x := by simp
    have hPhi := residuePhi_norm_le_strip N ((x : ℂ) + h * I) b hb (by rw [hre]; exact hxb) hN
    calc
      ‖c * residuePhi N ((x : ℂ) + h * I)‖
          = ‖c‖ * ‖residuePhi N ((x : ℂ) + h * I)‖ := norm_mul _ _
      _ ≤ ‖c‖ * ((2 * (N : ℝ)) ^ (b - 1) * K) :=
        mul_le_mul_of_nonneg_left hPhi (norm_nonneg _)
      _ = M := by rw [hM]; ring
  exact horizSeg_div_sub_sq_norm_le (fun s => c * residuePhi N s) w M h a b hpos hab hMnn hg

/-- **Horizontal decay of the four explicit scalar layers** (Skeleton C completed for `s=2,1`):
for any nonzero height `h`, the horizontal segment of `explicitPart·Φ` is bounded by
`((‖c₁‖+‖g₀‖)/|h| + (‖c₂‖+‖c₄‖)/|h|²)·(2N)^(b-1)·Σ|κ|·(b-a)`,
where `c₁,c₂,c₄` are exactly the four coefficients in `tildeD31_explicitPart`.  The proof uses one
pointwise majorant for the whole four-term sum, so it applies verbatim to both truncation edges. -/
lemma horizSeg_explicitPart_phi_norm_le (N : ℕ) {h a b : ℝ}
    (hh : h ≠ 0) (hb : 1 ≤ b) (hN : 2 ≤ N) (hab : a ≤ b) :
    ‖horizSeg (fun s => tildeD31_explicitPart N s * residuePhi N s) h a b‖
      ≤ (((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
          + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
            + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2)
          * (2 * (N : ℝ)) ^ (b - 1)
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)) * (b - a) := by
  set c1 : ℂ := -((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)) with hc1
  set c2 : ℂ := (M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ) with hc2
  set c4 : ℂ := -(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ) with hc4
  set K := ∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k| with hK
  set B0 := (2 * (N : ℝ)) ^ (b - 1) * K with hB0
  set Bpt := ((‖c1‖ + ‖(g0 : ℂ)‖) / |h| + (‖c2‖ + ‖c4‖) / |h| ^ 2) * B0 with hBpt
  have hB0nn : 0 ≤ B0 := by
    unfold B0 K
    positivity
  have hPhi : ∀ x ∈ uIcc a b, ‖residuePhi N ((x : ℂ) + h * I)‖ ≤ B0 := by
    intro x hx
    have hxb : x ≤ b := by rw [Set.uIcc_of_le hab] at hx; exact hx.2
    have hre : ((x : ℂ) + h * I).re = x := by simp
    simpa only [hB0, hK] using
      residuePhi_norm_le_strip N ((x : ℂ) + h * I) b hb (by rw [hre]; exact hxb) hN
  have hpoint : ∀ x ∈ uIcc a b,
      ‖tildeD31_explicitPart N ((x : ℂ) + h * I) * residuePhi N ((x : ℂ) + h * I)‖ ≤ Bpt := by
    intro x hx
    let s : ℂ := (x : ℂ) + h * I
    have hs2 : |h| ≤ ‖s - 2‖ := by
      have hi := Complex.abs_im_le_norm (s - 2)
      have him : (s - 2).im = h := by simp [s]
      simpa [him] using hi
    have hs1 : |h| ≤ ‖s - 1‖ := by
      have hi := Complex.abs_im_le_norm (s - 1)
      have him : (s - 1).im = h := by simp [s]
      simpa [him] using hi
    have hs2sq : |h| ^ 2 ≤ ‖s - 2‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg h) hs2 2
    have hs1sq : |h| ^ 2 ≤ ‖s - 1‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg h) hs1 2
    have h1 : ‖c1 * residuePhi N s / (s - 2)‖ ≤ ‖c1‖ * B0 / |h| := by
      calc
        ‖c1 * residuePhi N s / (s - 2)‖ = ‖c1‖ * ‖residuePhi N s‖ / ‖s - 2‖ := by
          rw [norm_div, norm_mul]
        _ ≤ ‖c1‖ * B0 / ‖s - 2‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hPhi x hx) (norm_nonneg _))
            (norm_nonneg _)
        _ ≤ ‖c1‖ * B0 / |h| :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hB0nn) (abs_pos.mpr hh) hs2
    have h2 : ‖c2 * residuePhi N s / (s - 2) ^ 2‖ ≤ ‖c2‖ * B0 / |h| ^ 2 := by
      calc
        ‖c2 * residuePhi N s / (s - 2) ^ 2‖ = ‖c2‖ * ‖residuePhi N s‖ / ‖s - 2‖ ^ 2 := by
          rw [norm_div, norm_mul, norm_pow]
        _ ≤ ‖c2‖ * B0 / ‖s - 2‖ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hPhi x hx) (norm_nonneg _))
            (sq_nonneg _)
        _ ≤ ‖c2‖ * B0 / |h| ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hB0nn) (sq_pos_of_pos (abs_pos.mpr hh)) hs2sq
    have h3 : ‖(g0 : ℂ) * residuePhi N s / (s - 1)‖ ≤ ‖(g0 : ℂ)‖ * B0 / |h| := by
      calc
        ‖(g0 : ℂ) * residuePhi N s / (s - 1)‖ = ‖(g0 : ℂ)‖ * ‖residuePhi N s‖ / ‖s - 1‖ := by
          rw [norm_div, norm_mul]
        _ ≤ ‖(g0 : ℂ)‖ * B0 / ‖s - 1‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hPhi x hx) (norm_nonneg _))
            (norm_nonneg _)
        _ ≤ ‖(g0 : ℂ)‖ * B0 / |h| :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hB0nn) (abs_pos.mpr hh) hs1
    have h4 : ‖c4 * residuePhi N s / (s - 1) ^ 2‖ ≤ ‖c4‖ * B0 / |h| ^ 2 := by
      calc
        ‖c4 * residuePhi N s / (s - 1) ^ 2‖ = ‖c4‖ * ‖residuePhi N s‖ / ‖s - 1‖ ^ 2 := by
          rw [norm_div, norm_mul, norm_pow]
        _ ≤ ‖c4‖ * B0 / ‖s - 1‖ ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hPhi x hx) (norm_nonneg _))
            (sq_nonneg _)
        _ ≤ ‖c4‖ * B0 / |h| ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hB0nn) (sq_pos_of_pos (abs_pos.mpr hh)) hs1sq
    change ‖tildeD31_explicitPart N s * residuePhi N s‖ ≤ Bpt
    rw [tildeD31_explicitPart_mul_phi]
    change ‖c1 * residuePhi N s / (s - 2) + c2 * residuePhi N s / (s - 2) ^ 2
      + (g0 : ℂ) * residuePhi N s / (s - 1) + c4 * residuePhi N s / (s - 1) ^ 2‖ ≤ Bpt
    calc
      _ ≤ ‖c1 * residuePhi N s / (s - 2)‖ + ‖c2 * residuePhi N s / (s - 2) ^ 2‖
          + ‖(g0 : ℂ) * residuePhi N s / (s - 1)‖ + ‖c4 * residuePhi N s / (s - 1) ^ 2‖ := by
            have h12 := norm_add_le (c1 * residuePhi N s / (s - 2))
              (c2 * residuePhi N s / (s - 2) ^ 2)
            have h123 := norm_add_le (c1 * residuePhi N s / (s - 2) + c2 * residuePhi N s / (s - 2) ^ 2)
              ((g0 : ℂ) * residuePhi N s / (s - 1))
            have hAll := norm_add_le
              (c1 * residuePhi N s / (s - 2) + c2 * residuePhi N s / (s - 2) ^ 2
                + (g0 : ℂ) * residuePhi N s / (s - 1))
              (c4 * residuePhi N s / (s - 1) ^ 2)
            linarith
      _ ≤ ‖c1‖ * B0 / |h| + ‖c2‖ * B0 / |h| ^ 2
          + ‖(g0 : ℂ)‖ * B0 / |h| + ‖c4‖ * B0 / |h| ^ 2 :=
            add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ = Bpt := by
        rw [hBpt]
        ring
  have hboundI : IntervalIntegrable (fun _ : ℝ => Bpt) volume a b :=
    continuous_const.intervalIntegrable a b
  simp only [horizSeg]
  calc
    ‖∫ x : ℝ in a..b, tildeD31_explicitPart N ((x : ℂ) + h * I) * residuePhi N ((x : ℂ) + h * I)‖
        ≤ ∫ x : ℝ in a..b, Bpt :=
          intervalIntegral.norm_integral_le_of_norm_le hab
            (Eventually.of_forall (fun x hx =>
              hpoint x (by rw [Set.uIcc_of_le hab]; exact Set.Ioc_subset_Icc_self hx))) hboundI
    _ = Bpt * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ = (((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
          + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
            + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2)
          * (2 * (N : ℝ)) ^ (b - 1)
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)) * (b - a) := by
      rw [hBpt, hB0, hK]
      dsimp only [c1, c2, c4]
      ring

/-- Horizontal linearity for integrable functions. -/
lemma horizSeg_add (f g : ℂ → ℂ) (h a b : ℝ)
    (hf : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + h * I)) volume a b)
    (hg : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + h * I)) volume a b) :
    horizSeg (fun s => f s + g s) h a b = horizSeg f h a b + horizSeg g h a b := by
  simp only [horizSeg]
  exact intervalIntegral.integral_add hf hg

/-- A `Φ`-weighted pole kernel is continuous on a horizontal line that avoids the pole. -/
lemma continuous_horizSeg_phi_pole (N : ℕ) (c w : ℂ) (k : ℕ) (h : ℝ) (hne : h ≠ w.im) :
    Continuous (fun x : ℝ => c * residuePhi N ((x : ℂ) + h * I)
      / (((x : ℂ) + h * I) - w) ^ k) := by
  have hsw : ∀ x : ℝ, (x : ℂ) + h * I ≠ w := by
    intro x hx
    apply hne
    have := congrArg Complex.im hx
    simpa [eq_comm] using this
  have hedge : Continuous (fun x : ℝ => (x : ℂ) + h * I) :=
    Complex.continuous_ofReal.add continuous_const
  apply Continuous.div
  · exact continuous_const.mul ((differentiable_residuePhi N).continuous.comp hedge)
  · exact (hedge.sub continuous_const).pow k
  · intro x
    exact pow_ne_zero k (sub_ne_zero.mpr (hsw x))

set_option maxHeartbeats 800000 in
/-- **Full horizontal decay of `tildeD31·Φ`** (Skeleton C, all three layers): on a horizontal
line `Im s = h` above every zero and away from `s=1,2`, the explicit scalar layers, the `1+ρ`
zero layer and the `ρ` layer each obey their proved `O(1/h)` / `O(1/h²)` bounds.  This is the
pole-term-by-pole horizontal estimate of Theorem 19.5(i), assembled into one explicit bound. -/
lemma horizSeg_tildeD31_phi_norm_le (N : ℕ) {h a b : ℝ}
    (hh : h ≠ 0) (hb : 1 ≤ b) (hN : 2 ≤ N)
    (hρ : ∀ ρ ∈ zetaZeros, ρ.im < h) (hab : a ≤ b) :
    ‖horizSeg (fun s => tildeD31 N s * residuePhi N s) h a b‖
      ≤ (((‖(-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))‖ + ‖(g0 : ℂ)‖) / |h|
          + (‖(M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)‖
            + ‖-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)‖) / |h| ^ 2)
          * (2 * (N : ℝ)) ^ (b - 1)
          * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|)) * (b - a)
        + (∑ ρ ∈ zetaZeros,
            ‖((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ))‖ * (2 * (N : ℝ)) ^ (b - 1)
              * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) * (b - a) / (h - (1 + ρ).im))
        + (∑ ρ ∈ zetaZeros,
            ‖(-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ))‖ * (2 * (N : ℝ)) ^ (b - 1)
              * (∑ k ∈ Finset.Icc (2 - (N : ℤ)) (N : ℤ), |kappa N k|) * (b - a) / (h - ρ.im)) := by
  have hIexp : IntervalIntegrable
      (fun x : ℝ => tildeD31_explicitPart N ((x : ℂ) + h * I) * residuePhi N ((x : ℂ) + h * I))
      volume a b := by
    apply Continuous.intervalIntegrable
    have hcong : (fun x : ℝ => tildeD31_explicitPart N ((x : ℂ) + h * I) * residuePhi N ((x : ℂ) + h * I))
        = (fun x : ℝ =>
          (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ)))
            * residuePhi N ((x : ℂ) + h * I) / ((x : ℂ) + h * I - 2)
          + ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ))
            * residuePhi N ((x : ℂ) + h * I) / ((x : ℂ) + h * I - 2) ^ 2
          + (g0 : ℂ) * residuePhi N ((x : ℂ) + h * I) / ((x : ℂ) + h * I - 1)
          + (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ))
            * residuePhi N ((x : ℂ) + h * I) / ((x : ℂ) + h * I - 1) ^ 2) := by
      funext x
      exact tildeD31_explicitPart_mul_phi N ((x : ℂ) + h * I)
    rw [hcong]
    have hc := ((((continuous_horizSeg_phi_pole N
        (-((M1U (paramP N : ℝ) : ℂ) + (constC0 : ℂ) / (logN N : ℂ))) 2 1 h (by simpa using hh)).add
      (continuous_horizSeg_phi_pole N ((M1U (paramP N : ℝ) : ℂ) / (logN N : ℂ)) 2 2 h (by simpa using hh))).add
      (continuous_horizSeg_phi_pole N (g0 : ℂ) 1 1 h (by simpa using hh))).add
      (continuous_horizSeg_phi_pole N (-(constC3 : ℂ) * (M1U (paramP N : ℝ) : ℂ)) 1 2 h (by simpa using hh)))
    convert hc using 1
    ext x
    simp only [Pi.add_apply, pow_one]
  have hIzero : IntervalIntegrable
      (fun x : ℝ => tildeD31_zeroLayer N ((x : ℂ) + h * I) * residuePhi N ((x : ℂ) + h * I))
      volume a b := by
    apply Continuous.intervalIntegrable
    have hcong : (fun x : ℝ => tildeD31_zeroLayer N ((x : ℂ) + h * I) * residuePhi N ((x : ℂ) + h * I))
        = (fun x : ℝ => ∑ ρ ∈ zetaZeros,
          ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) * residuePhi N ((x : ℂ) + h * I)
            / ((x : ℂ) + h * I - (1 + ρ))) := by
      funext x
      exact tildeD31_zeroLayer_mul_phi N ((x : ℂ) + h * I)
    rw [hcong]
    apply continuous_finsetSum
    intro ρ hρmem
    have hlt : (1 + ρ).im < h := by simpa using hρ ρ hρmem
    have hne : h ≠ (1 + ρ).im := sub_ne_zero.mp (ne_of_gt (sub_pos.mpr hlt))
    simpa only [pow_one] using
      (continuous_horizSeg_phi_pole N ((zetaZeroMult ρ : ℂ) / ((logN N : ℂ) * ρ)) (1 + ρ) 1 h
        (by simpa using hne))
  have hIrho : IntervalIntegrable
      (fun x : ℝ => tildeD31_rhoLayer N ((x : ℂ) + h * I) * residuePhi N ((x : ℂ) + h * I))
      volume a b := by
    apply Continuous.intervalIntegrable
    have hcong : (fun x : ℝ => tildeD31_rhoLayer N ((x : ℂ) + h * I) * residuePhi N ((x : ℂ) + h * I))
        = (fun x : ℝ => ∑ ρ ∈ zetaZeros,
          (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) * residuePhi N ((x : ℂ) + h * I)
            / ((x : ℂ) + h * I - ρ)) := by
      funext x
      exact tildeD31_rhoLayer_mul_phi N ((x : ℂ) + h * I)
    rw [hcong]
    apply continuous_finsetSum
    intro ρ hρmem
    have hlt : ρ.im < h := hρ ρ hρmem
    have hne : h ≠ ρ.im := sub_ne_zero.mp (ne_of_gt (sub_pos.mpr hlt))
    simpa only [pow_one] using
      (continuous_horizSeg_phi_pole N (-(constC3 : ℂ) * (zetaZeroMult ρ : ℂ)) ρ 1 h
        (by simpa using hne))
  have hEq : horizSeg (fun s => tildeD31 N s * residuePhi N s) h a b
      = horizSeg (fun s => tildeD31_explicitPart N s * residuePhi N s) h a b
        + horizSeg (fun s => tildeD31_zeroLayer N s * residuePhi N s) h a b
        + horizSeg (fun s => tildeD31_rhoLayer N s * residuePhi N s) h a b := by
    have hfun : (fun s => tildeD31 N s * residuePhi N s)
        = (fun s => tildeD31_explicitPart N s * residuePhi N s
          + tildeD31_zeroLayer N s * residuePhi N s
          + tildeD31_rhoLayer N s * residuePhi N s) := by
      funext s
      rw [tildeD31_layer_decomp]
      ring
    rw [hfun, horizSeg_add _ _ h a b (hIexp.add hIzero) hIrho,
      horizSeg_add _ _ h a b hIexp hIzero]
  rw [hEq]
  have htri :
      ‖horizSeg (fun s => tildeD31_explicitPart N s * residuePhi N s) h a b
        + horizSeg (fun s => tildeD31_zeroLayer N s * residuePhi N s) h a b
        + horizSeg (fun s => tildeD31_rhoLayer N s * residuePhi N s) h a b‖
      ≤ ‖horizSeg (fun s => tildeD31_explicitPart N s * residuePhi N s) h a b‖
        + ‖horizSeg (fun s => tildeD31_zeroLayer N s * residuePhi N s) h a b‖
        + ‖horizSeg (fun s => tildeD31_rhoLayer N s * residuePhi N s) h a b‖ := by
    have h12 := norm_add_le (horizSeg (fun s => tildeD31_explicitPart N s * residuePhi N s) h a b)
      (horizSeg (fun s => tildeD31_zeroLayer N s * residuePhi N s) h a b)
    have hAll := norm_add_le
      (horizSeg (fun s => tildeD31_explicitPart N s * residuePhi N s) h a b
        + horizSeg (fun s => tildeD31_zeroLayer N s * residuePhi N s) h a b)
      (horizSeg (fun s => tildeD31_rhoLayer N s * residuePhi N s) h a b)
    linarith
  exact htri.trans (add_le_add
    (add_le_add (horizSeg_explicitPart_phi_norm_le N hh hb hN hab)
      (horizSeg_zeroLayer_phi_norm_le N hb hN hρ hab))
    (horizSeg_rhoLayer_phi_norm_le N hb hN hρ hab))

end